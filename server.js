'use strict';
const http = require('http');
const { WebSocketServer } = require('ws');

// ---------- settings ----------
const PORT = process.env.PORT || 8080;
const MAX_PLAYERS = 30;
const TICK_MS = 66;              // about 15 snapshots per second
const PVP = true;                // players can shoot each other
const MAX_HP = 100;
const EYE = 4.6;
const ORIGIN_TOL = 8;
const RIFLE = { dmg: 25, rate: 0.1, mag: 30, reload: 2.0, range: 400 };
const KNIFE = { dmg: 60, cd: 0.45, range: 6 };
const RESPAWN_PLAYER = 3;        // seconds
const RESPAWN_BOT = 5;           // seconds, exact
const PLAYER_CAPSULE = { r: 1.1, h: 5.4 };
const BOT_CAPSULE = { r: 1.0, h: 6.6 };
const SKINS = ['dummy', 'soldier', 'robot'];
const SPAWNS = [[100, 100], [-100, 100], [100, -100], [-100, -100]];
const BOT_SPOTS = [
  [-70, -70], [-35, -85], [35, -85], [70, -70], [-90, -20], [-90, 30],
  [90, -20], [90, 30], [-20, 70], [20, 70], [-55, 85], [55, 85], [0, -60], [0, -100],
];

// Blocking boxes, same layout as the client arena (ramps are not included yet)
const SOLIDS = [
  { x0: -124, x1: 124, z0: -124, z1: -120, top: 20 },
  { x0: -124, x1: 124, z0: 120, z1: 124, top: 20 },
  { x0: 120, x1: 124, z0: -120, z1: 120, top: 20 },
  { x0: -124, x1: -120, z0: -120, z1: 120, top: 20 },
  { x0: -20, x1: 20, z0: -20, z1: 20, top: 8 },
];
for (const [x, z] of [[60, 40], [-60, 40], [60, -40], [-60, -40], [80, 80], [-80, -80]]) {
  SOLIDS.push({ x0: x - 4, x1: x + 4, z0: z - 4, z1: z + 4, top: 6 });
}
for (let i = 0; i < 6; i++) {
  const cx = 32 + 16 * i, top = 10 + 3 * i;
  SOLIDS.push({ x0: cx - 5, x1: cx + 5, z0: -5, z1: 5, top });
  SOLIDS.push({ x0: -cx - 5, x1: -cx + 5, z0: -5, z1: 5, top });
}

// ---------- state ----------
const players = new Map();  // id -> player data (no sockets inside)
const conns = new Map();    // id -> websocket
const bots = BOT_SPOTS.map((s, i) => ({ id: 1000 + i, x: s[0], z: s[1], alive: true, respawnAt: 0 }));
let nextId = 1;
let events = [];
let fx = [];

// ---------- helpers ----------
const nowS = () => Date.now() / 1000;
const clamp = (v, a, b) => Math.min(b, Math.max(a, v));
const r2 = (v) => Math.round(v * 100) / 100;
const isVec3 = (a) => Array.isArray(a) && a.length === 3 && a.every((v) => typeof v === 'number' && Number.isFinite(v));
const HEX = /^#[0-9a-fA-F]{6}$/;

function sanitizeName(s) {
  const t = String(s || '').replace(/[<>&"'`]/g, '').trim().slice(0, 16);
  return t || 'Player';
}
function sanitizeSkin(s) {
  const o = s && typeof s === 'object' ? s : {};
  const col = (k, d) => (typeof o[k] === 'string' && HEX.test(o[k]) ? o[k] : d);
  return {
    style: SKINS.includes(o.style) ? o.style : 'dummy',
    body: col('body', '#ff7a2a'),
    accent: col('accent', '#2b5be6'),
    head: col('head', '#ffdcb4'),
    legs: col('legs', '#2a2a36'),
  };
}
function send(ws, obj) {
  if (ws && ws.readyState === 1) ws.send(JSON.stringify(obj));
}

// ray vs axis-aligned box (full 3D); returns entry distance or Infinity
function rayBox(o, d, s, maxT) {
  const lo = [s.x0, 0, s.z0], hi = [s.x1, s.top, s.z1];
  let tmin = 0, tmax = maxT;
  for (let i = 0; i < 3; i++) {
    if (Math.abs(d[i]) < 1e-9) {
      if (o[i] < lo[i] || o[i] > hi[i]) return Infinity;
      continue;
    }
    let t1 = (lo[i] - o[i]) / d[i], t2 = (hi[i] - o[i]) / d[i];
    if (t1 > t2) { const tmp = t1; t1 = t2; t2 = tmp; }
    if (t1 > tmin) tmin = t1;
    if (t2 < tmax) tmax = t2;
    if (tmin > tmax) return Infinity;
  }
  return tmin;
}

// ray vs upright capsule approximated as a cylinder; returns distance or Infinity
function rayCapsule(o, d, cx, cz, y0, h, r) {
  const ox = o[0] - cx, oz = o[2] - cz;
  const a = d[0] * d[0] + d[2] * d[2];
  if (a < 1e-9) return Infinity;
  const b = 2 * (ox * d[0] + oz * d[2]);
  const c = ox * ox + oz * oz - r * r;
  const disc = b * b - 4 * a * c;
  if (disc < 0) return Infinity;
  const t = (-b - Math.sqrt(disc)) / (2 * a);
  if (t < 0) return Infinity;
  const y = o[1] + d[1] * t;
  return y >= y0 && y <= y0 + h ? t : Infinity;
}

function resolveShot(shooter, o, d, range) {
  let wallT = range;
  for (const s of SOLIDS) {
    const t = rayBox(o, d, s, range);
    if (t < wallT) wallT = t;
  }
  let best = null, bestT = wallT;
  if (PVP) {
    for (const p of players.values()) {
      if (p === shooter || !p.alive) continue;
      const t = rayCapsule(o, d, p.pos[0], p.pos[2], p.pos[1], PLAYER_CAPSULE.h, PLAYER_CAPSULE.r);
      if (t < bestT) { bestT = t; best = { kind: 'player', ref: p }; }
    }
  }
  for (const b of bots) {
    if (!b.alive) continue;
    const t = rayCapsule(o, d, b.x, b.z, 0, BOT_CAPSULE.h, BOT_CAPSULE.r);
    if (t < bestT) { bestT = t; best = { kind: 'bot', ref: b }; }
  }
  return best ? { kind: best.kind, ref: best.ref, t: bestT } : null;
}

function refreshAmmo(p, now) {
  if (p.reloadEnd && now >= p.reloadEnd) { p.ammo = RIFLE.mag; p.reloadEnd = 0; }
}

function damagePlayer(target, dmg, attacker, weapon) {
  if (!target.alive) return;
  target.hp = Math.max(0, target.hp - dmg);
  events.push({ k: 'hit', id: target.id, by: attacker.id, dmg });
  if (target.hp <= 0) {
    target.alive = false;
    target.deaths++;
    target.respawnAt = nowS() + RESPAWN_PLAYER;
    attacker.kills++;
    events.push({ k: 'kill', a: attacker.id, v: target.id, w: weapon });
  }
}

function hitBot(b, attacker) {
  if (!b.alive) return;
  b.alive = false;
  b.respawnAt = nowS() + RESPAWN_BOT;
  attacker.botHits++;
  events.push({ k: 'botDown', id: b.id, by: attacker.id });
}

function spawn(p) {
  const sp = SPAWNS[Math.floor(Math.random() * SPAWNS.length)];
  p.pos = [sp[0], 0, sp[1]];
  p.hp = MAX_HP;
  p.alive = true;
  p.slot = 1;
  p.ammo = RIFLE.mag;
  p.reloadEnd = 0;
  p.lastPosAt = nowS();
  events.push({ k: 'spawn', id: p.id });
}

// ---------- message handlers ----------
function handleJoin(ws, m) {
  if (ws.player) return;
  if (players.size >= MAX_PLAYERS) {
    send(ws, { t: 'full' });
    ws.close();
    return;
  }
  const id = nextId++;
  const sp = SPAWNS[Math.floor(Math.random() * SPAWNS.length)];
  const p = {
    id, name: sanitizeName(m.name), skin: sanitizeSkin(m.skin),
    pos: [sp[0], 0, sp[1]], yaw: 0, pitch: 0, slot: 1,
    hp: MAX_HP, alive: true, kills: 0, deaths: 0, botHits: 0,
    ammo: RIFLE.mag, reloadEnd: 0, nextFire: 0, knifeReady: 0, respawnAt: 0,
    lastPosAt: nowS(),
  };
  players.set(id, p);
  conns.set(id, ws);
  ws.player = p;
  events.push({ k: 'join', id, n: p.name, s: p.skin });
  send(ws, {
    t: 'welcome', id, mag: RIFLE.mag, reload: RIFLE.reload, max: MAX_PLAYERS, tick: TICK_MS,
    bots: bots.map((b) => ({ id: b.id, x: b.x, z: b.z })),
    players: [...players.values()].map((q) => ({ id: q.id, n: q.name, s: q.skin })),
  });
}

function handleLeave(ws) {
  const p = ws.player;
  if (!p) return;
  players.delete(p.id);
  conns.delete(p.id);
  events.push({ k: 'leave', id: p.id });
  ws.player = null;
}

function handlePos(p, m) {
  if (!isVec3(m.p)) return;
  const now = nowS();
  const dt = Math.max(0.02, now - p.lastPosAt);
  const dist = Math.hypot(m.p[0] - p.pos[0], m.p[1] - p.pos[1], m.p[2] - p.pos[2]);
  if (dist > 140 * dt + 6) return; // impossible jump: ignore
  p.pos = [clamp(m.p[0], -118, 118), clamp(m.p[1], -2, 40), clamp(m.p[2], -118, 118)];
  p.yaw = Number.isFinite(m.yaw) ? m.yaw : p.yaw;
  p.pitch = clamp(Number.isFinite(m.pitch) ? m.pitch : 0, -1.5, 1.5);
  p.lastPosAt = now;
}

function handleShot(p, m) {
  if (!p.alive) return;
  const now = nowS();
  const o = m.o, d = m.d;
  if (!isVec3(o) || !isVec3(d)) return;
  if (Math.abs(Math.hypot(d[0], d[1], d[2]) - 1) > 0.01) return;
  const eye = [p.pos[0], p.pos[1] + EYE, p.pos[2]];
  if (Math.hypot(o[0] - eye[0], o[1] - eye[1], o[2] - eye[2]) > ORIGIN_TOL) return;

  let weapon, range, dmg;
  if (m.w === 'knife') {
    if (p.slot !== 2 || now < p.knifeReady) return;
    p.knifeReady = now + KNIFE.cd * 0.9;
    weapon = 'knife'; range = KNIFE.range; dmg = KNIFE.dmg;
  } else {
    if (p.slot !== 1) return;
    refreshAmmo(p, now);
    if (p.reloadEnd || p.ammo <= 0 || now < p.nextFire) return;
    p.nextFire = now + RIFLE.rate * 0.9;
    p.ammo -= 1;
    weapon = 'rifle'; range = RIFLE.range; dmg = RIFLE.dmg;
  }

  const hit = resolveShot(p, o, d, range);
  const L = hit ? hit.t : range;
  const e = [o[0] + d[0] * L, o[1] + d[1] * L, o[2] + d[2] * L].map(r2);
  fx.push({ id: p.id, w: weapon, o: o.map(r2), e });
  if (hit) {
    if (hit.kind === 'player') damagePlayer(hit.ref, dmg, p, weapon);
    else hitBot(hit.ref, p);
  }
  send(conns.get(p.id), { t: 'shotRes', hit: !!hit, w: weapon });
}

function handleReload(p) {
  const now = nowS();
  refreshAmmo(p, now);
  if (!p.alive || p.slot !== 1 || p.reloadEnd || p.ammo >= RIFLE.mag) return;
  p.reloadEnd = now + RIFLE.reload;
}

function handleSwitch(p, m) {
  const s = m.slot === 2 ? 2 : 1;
  if (!p.alive || s === p.slot) return;
  p.slot = s;
  p.reloadEnd = 0;
}

function onMessage(ws, raw) {
  let m;
  try { m = JSON.parse(raw); } catch (e) { return; }
  if (!m || typeof m.t !== 'string') return;
  if (m.t === 'join') return handleJoin(ws, m);
  const p = ws.player;
  if (!p) return;
  if (m.t === 'pos') handlePos(p, m);
  else if (m.t === 'shot') handleShot(p, m);
  else if (m.t === 'reload') handleReload(p);
  else if (m.t === 'switch') handleSwitch(p, m);
}

// ---------- tick: respawns and snapshots ----------
setInterval(() => {
  const now = nowS();
  for (const p of players.values()) {
    if (!p.alive && now >= p.respawnAt) spawn(p);
  }
  for (const b of bots) {
    if (!b.alive && now >= b.respawnAt) {
      b.alive = true;
      events.push({ k: 'botUp', id: b.id });
    }
  }
  const snap = {
    t: 'snap',
    pl: [...players.values()].map((p) => ({
      id: p.id, p: p.pos.map(r2), y: r2(p.yaw), pi: r2(p.pitch),
      a: p.alive ? 1 : 0, hp: p.hp, w: p.slot, k: p.kills, d: p.deaths, bh: p.botHits,
    })),
    bo: bots.map((b) => (b.alive ? 1 : 0)),
    ev: events,
    fx,
  };
  events = [];
  fx = [];
  const msg = JSON.stringify(snap);
  for (const ws of conns.values()) {
    if (ws.readyState === 1) ws.send(msg);
  }
}, TICK_MS);

// ---------- server ----------
const server = http.createServer((req, res) => {
  res.writeHead(200, { 'content-type': 'text/plain; charset=utf-8' });
  res.end('arena server ok\n');
});
const wss = new WebSocketServer({ server });
wss.on('connection', (ws) => {
  let count = 0;
  const timer = setInterval(() => { count = 0; }, 1000);
  ws.on('message', (raw) => {
    if (++count > 80) return; // simple rate limit
    onMessage(ws, raw.toString());
  });
  ws.on('close', () => { clearInterval(timer); handleLeave(ws); });
  ws.on('error', () => {});
});
server.listen(PORT, () => console.log('Arena server on port', PORT));
