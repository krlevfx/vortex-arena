const express = require('express');
const http = require('http');
const { Server } = require('socket.io');
const path = require('path');

const app = express();
const server = http.createServer(app);
const io = new Server(server, {
  pingInterval: 10000,
  pingTimeout: 10000
});

app.use(express.static(path.join(__dirname, 'public')));

// ================= KONFIGURACIJA VELIKE SOBE (3400 x 2400) =================
const HOST_PIN = '2026';
const ROUND_SECONDS = 100;
const MAX_PLAYERS = 50;

const MAP_W = 3400;
const MAP_H = 2400;
const PLAYER_R = 24;
const BASE_SPEED = 365;
const TURBO_SPEED = 580;
const SLOW_SPEED = 185;
const MAX_ITEMS = 240;

const ITEM_TYPE_IDX = { dust: 0, paper: 1, crumbs: 2, gold: 3, turbo: 4 };

const SOLIDS = [
  { x: 45, y: 740, w: 150, h: 440, type: 'wardrobe' },
  { x: 45, y: 1320, w: 150, h: 360, type: 'bookshelf' },
  { x: 3205, y: 540, w: 145, h: 145, type: 'fridge' },
  { x: 3205, y: 1620, w: 150, h: 320, type: 'bookshelf' },
  { x: 1655, y: 1155, w: 90, h: 90, type: 'teacher' }, // Razredni u centru sobe!
  { x: 1210, y: 1140, w: 115, h: 115, type: 'beanbag', color: '#404040' },
  { x: 2075, y: 1140, w: 115, h: 115, type: 'beanbag', color: '#262626' },
  { x: 1642, y: 845, w: 115, h: 115, type: 'beanbag', color: '#525252' },
  { x: 1642, y: 1440, w: 115, h: 115, type: 'beanbag', color: '#1e293b' },
  { x: 645, y: 115, w: 85, h: 85, type: 'plant' },
  { x: 2670, y: 115, w: 85, h: 85, type: 'plant' },
  { x: 645, y: 2200, w: 85, h: 85, type: 'plant' },
  { x: 2670, y: 2200, w: 85, h: 85, type: 'plant' }
];

const UNDERBEDS = [
  { x: 120, y: 110, w: 460, h: 240, pillowSide: 'left' },
  { x: 120, y: 2050, w: 460, h: 240, pillowSide: 'left' },
  { x: 2820, y: 110, w: 460, h: 240, pillowSide: 'right' },
  { x: 2820, y: 2050, w: 460, h: 240, pillowSide: 'right' }
];

const UNDERDESKS = [
  { x: 840, y: 105, w: 430, h: 180 },
  { x: 2130, y: 105, w: 430, h: 180 },
  { x: 840, y: 2115, w: 430, h: 180 },
  { x: 2130, y: 2115, w: 430, h: 180 }
];

const UNDERMATS = [
  { x: 3255, y: 1090, w: 110, h: 220 },
  { x: 1610, y: 95, w: 180, h: 115 }
];

const HAZARDS = [
  { x: 740, y: 580, r: 34, type: 'cable' },
  { x: 2660, y: 580, r: 34, type: 'sock' },
  { x: 740, y: 1820, r: 34, type: 'sock' },
  { x: 2660, y: 1820, r: 34, type: 'cable' },
  { x: 1700, y: 540, r: 34, type: 'cable' },
  { x: 1700, y: 1860, r: 34, type: 'sock' },
  { x: 560, y: 1200, r: 34, type: 'cable' },
  { x: 2840, y: 1200, r: 34, type: 'sock' }
];

const MAP_CONFIG = {
  w: MAP_W,
  h: MAP_H,
  playerR: PLAYER_R,
  solids: SOLIDS,
  underbeds: UNDERBEDS,
  underdesks: UNDERDESKS,
  undermats: UNDERMATS,
  hazards: HAZARDS,
  rug: { x: 1080, y: 780, w: 1240, h: 840 },
  radiators: [
    { x: 1350, y: 14, w: 170, h: 24 },
    { x: 1880, y: 14, w: 170, h: 24 }
  ]
};

let gameState = 'lobby';
let timeLeft = ROUND_SECONDS;
let roundEndTime = 0;
let players = new Map();
let items = [];
let balls = [];
let lastBallThrow = 0;
let nextItemId = 1;
let nextNid = 1;
let pendingAddedItems = [];
let pendingRemovedIds = [];

function clamp(v, min, max) {
  return Math.max(min, Math.min(max, v));
}

function circleRectCollide(cx, cy, cr, rx, ry, rw, rh) {
  const closestX = clamp(cx, rx, rx + rw);
  const closestY = clamp(cy, ry, ry + rh);
  const dx = cx - closestX;
  const dy = cy - closestY;
  return dx * dx + dy * dy < cr * cr;
}

function resolveCircleRect(p, r) {
  const closestX = clamp(p.x, r.x, r.x + r.w);
  const closestY = clamp(p.y, r.y, r.y + r.h);
  const dx = p.x - closestX;
  const dy = p.y - closestY;
  const distSq = dx * dx + dy * dy;

  if (distSq < PLAYER_R * PLAYER_R) {
    const dist = Math.sqrt(distSq);
    if (dist === 0) {
      const leftPen = p.x - r.x;
      const rightPen = r.x + r.w - p.x;
      const topPen = p.y - r.y;
      const botPen = r.y + r.h - p.y;
      const m = Math.min(leftPen, rightPen, topPen, botPen);
      if (m === leftPen) p.x = r.x - PLAYER_R;
      else if (m === rightPen) p.x = r.x + r.w + PLAYER_R;
      else if (m === topPen) p.y = r.y - PLAYER_R;
      else p.y = r.y + r.h + PLAYER_R;
    } else {
      const overlap = PLAYER_R - dist;
      p.x += (dx / dist) * overlap;
      p.y += (dy / dist) * overlap;
    }
  }
}

function isInsideSolid(x, y, radius) {
  if (x < radius + 34 || x > MAP_W - radius - 34 || y < radius + 48 || y > MAP_H - radius - 34) {
    return true;
  }
  for (const s of SOLIDS) {
    if (circleRectCollide(x, y, radius, s.x, s.y, s.w, s.h)) return true;
  }
  return false;
}

function isUnderSecretZone(x, y) {
  for (const z of [...UNDERBEDS, ...UNDERDESKS, ...UNDERMATS]) {
    if (x >= z.x && x <= z.x + z.w && y >= z.y && y <= z.y + z.h) return true;
  }
  return false;
}

function getSafeSpawn() {
  for (let i = 0; i < 80; i++) {
    const x = 260 + Math.random() * (MAP_W - 520);
    const y = 340 + Math.random() * (MAP_H - 680);
    if (!isInsideSolid(x, y, PLAYER_R + 18)) return { x, y };
  }
  return { x: 900, y: 1200 };
}

function packItem(it) {
  return [it.id, Math.round(it.x), Math.round(it.y), ITEM_TYPE_IDX[it.type]];
}

function spawnItem(trackDelta = true) {
  const roll = Math.random();
  if (roll < 0.34) {
    const zones = [...UNDERBEDS, ...UNDERDESKS, ...UNDERMATS];
    const z = zones[Math.floor(Math.random() * zones.length)];
    const x = z.x + 25 + Math.random() * (z.w - 50);
    const y = z.y + 25 + Math.random() * (z.h - 50);
    const it = { id: nextItemId++, x, y, type: 'gold', pts: 3, r: 15 };
    items.push(it);
    if (trackDelta) pendingAddedItems.push(packItem(it));
    return;
  }

  let type = 'dust', pts = 1, r = 12;
  if (roll < 0.41) { type = 'turbo'; pts = 3; r = 16; }
  else if (roll < 0.58) { type = 'paper'; pts = 2; r = 13; }
  else if (roll < 0.74) { type = 'crumbs'; pts = 2; r = 13; }

  for (let tries = 0; tries < 25; tries++) {
    const x = 80 + Math.random() * (MAP_W - 160);
    const y = 80 + Math.random() * (MAP_H - 160);
    if (!isInsideSolid(x, y, r + 10)) {
      if (type === 'dust' && isUnderSecretZone(x, y)) {
        type = 'gold'; pts = 3; r = 15;
      }
      const it = { id: nextItemId++, x, y, type, pts, r };
      items.push(it);
      if (trackDelta) pendingAddedItems.push(packItem(it));
      return;
    }
  }
}

function refillItems(trackDelta = true) {
  let safety = 0;
  while (items.length < MAX_ITEMS && safety < 400) {
    spawnItem(trackDelta);
    safety++;
  }
}
refillItems(false);

function getLeaderboard() {
  return Array.from(players.values())
    .sort((a, b) => b.score - a.score || a.name.localeCompare(b.name))
    .map((p, idx) => ({
      rank: idx + 1, id: p.id, name: p.name, score: p.score, skin: p.skin
    }));
}

function getAllPlayerMetas() {
  return Array.from(players.values()).map((p) => [p.nid, p.id, p.name, p.skin]);
}

function sanitizeSkin(raw) {
  const s = raw && typeof raw === 'object' ? raw : {};
  return {
    color: typeof s.color === 'string' ? s.color.slice(0, 20) : '#181818',
    pattern: typeof s.pattern === 'string' ? s.pattern.slice(0, 20) : 'vortex',
    hat: typeof s.hat === 'string' ? s.hat.slice(0, 20) : 'none',
    glasses: typeof s.glasses === 'string' ? s.glasses.slice(0, 20) : 'none'
  };
}

io.on('connection', (socket) => {
  socket.emit('mapInit', {
    map: MAP_CONFIG,
    state: gameState,
    timeLeft: Math.ceil(timeLeft),
    metas: getAllPlayerMetas(),
    items: items.map(packItem)
  });

  socket.on('requestMeta', () => {
    socket.emit('allMeta', getAllPlayerMetas());
  });

  socket.on('joinPlayer', (payload) => {
    if (players.size >= MAX_PLAYERS && !players.has(socket.id)) {
      socket.emit('joinError', 'Soba je trenutno puna!');
      return;
    }
    const cleanName = String(payload?.name || '')
      .trim()
      .replace(/[<>]/g, '')
      .slice(0, 14) || `Vortex #${Math.floor(10 + Math.random() * 89)}`;

    const pos = getSafeSpawn();
    const nid = nextNid++;
    const p = {
      id: socket.id,
      nid,
      name: cleanName,
      x: pos.x,
      y: pos.y,
      angle: Math.random() * Math.PI * 2,
      ix: 0,
      iy: 0,
      score: 0,
      turboCharge: 45,
      turboUntil: 0,
      slowUntil: 0,
      slowCooldown: 0,
      hitUntil: 0,
      hitCooldown: 0,
      skin: sanitizeSkin(payload?.skin)
    };
    players.set(socket.id, p);
    socket.emit('joined', { id: socket.id, nid, playerCount: players.size });
    io.emit('playerMeta', [p.nid, p.id, p.name, p.skin]);
  });

  socket.on('joinHost', (pin) => {
    if (String(pin) === HOST_PIN) {
      socket.data.isHost = true;
      socket.emit('hostVerified', true);
    } else {
      socket.emit('hostVerified', false);
    }
  });

  socket.on('input', (data) => {
    const p = players.get(socket.id);
    if (!p || !data) return;
    let dx = Number(data.dx) || 0;
    let dy = Number(data.dy) || 0;
    const mag = Math.hypot(dx, dy);
    if (mag > 1) { dx /= mag; dy /= mag; }
    p.ix = dx;
    p.iy = dy;
  });

  socket.on('activateTurbo', () => {
    const p = players.get(socket.id);
    if (!p) return;
    const now = Date.now();
    if (p.turboCharge >= 100 && now > p.turboUntil) {
      p.turboCharge = 0;
      p.turboUntil = now + 3400;
      p.slowUntil = 0;
    }
  });

  socket.on('hostStart', () => {
    if (!socket.data.isHost) return;
    gameState = 'playing';
    timeLeft = ROUND_SECONDS;
    roundEndTime = Date.now() + ROUND_SECONDS * 1000;
    items = [];
    balls = [];
    lastBallThrow = Date.now();
    pendingAddedItems = [];
    pendingRemovedIds = [];
    refillItems(false);

    for (const p of players.values()) {
      const pos = getSafeSpawn();
      p.x = pos.x; p.y = pos.y;
      p.score = 0; p.turboCharge = 40; p.turboUntil = 0; p.slowUntil = 0; p.slowCooldown = 0;
      p.hitUntil = 0; p.hitCooldown = 0;
    }
    io.emit('roundStarted', { timeLeft: ROUND_SECONDS, items: items.map(packItem) });
  });

  socket.on('hostReset', () => {
    if (!socket.data.isHost) return;
    gameState = 'lobby';
    timeLeft = ROUND_SECONDS;
    items = [];
    balls = [];
    pendingAddedItems = [];
    pendingRemovedIds = [];
    refillItems(false);
    for (const p of players.values()) {
      p.score = 0; p.turboCharge = 45; p.turboUntil = 0; p.slowUntil = 0; p.slowCooldown = 0;
      p.hitUntil = 0; p.hitCooldown = 0;
    }
    io.emit('roundReset', { items: items.map(packItem) });
  });

  socket.on('disconnect', () => {
    const p = players.get(socket.id);
    if (p) {
      players.delete(socket.id);
      io.emit('playerLeft', p.nid);
    }
  });
});

// ================= GAME LOOP (25 FPS, kompaktan paket za 30+ telefona) =================
const DT = 0.04;
setInterval(() => {
  const now = Date.now();

  if (gameState === 'playing') {
    timeLeft = Math.max(0, (roundEndTime - now) / 1000);
    if (timeLeft <= 0) {
      gameState = 'ended';
      balls = [];
      io.emit('roundEnded', { leaderboard: getLeaderboard() });
    }
  }

  const pArr = Array.from(players.values());

  for (const p of pArr) {
    const isTurbo = now < p.turboUntil;
    const isSlow = !isTurbo && now < p.slowUntil;
    const speed = isTurbo ? TURBO_SPEED : (isSlow ? SLOW_SPEED : BASE_SPEED);

    if (Math.abs(p.ix) > 0.05 || Math.abs(p.iy) > 0.05) {
      p.x += p.ix * speed * DT;
      p.y += p.iy * speed * DT;
      p.angle = Math.atan2(p.iy, p.ix);
    }

    p.x = clamp(p.x, PLAYER_R + 28, MAP_W - PLAYER_R - 28);
    p.y = clamp(p.y, PLAYER_R + 42, MAP_H - PLAYER_R - 28);

    for (const s of SOLIDS) {
      resolveCircleRect(p, s);
    }

    if (!isTurbo && now > p.slowCooldown) {
      for (const h of HAZARDS) {
        if (Math.hypot(p.x - h.x, p.y - h.y) < PLAYER_R + h.r - 8) {
          p.slowUntil = now + 900;
          p.slowCooldown = now + 2600;
          break;
        }
      }
    }
  }

  for (let i = 0; i < pArr.length; i++) {
    for (let j = i + 1; j < pArr.length; j++) {
      const a = pArr[i], b = pArr[j];
      const dx = b.x - a.x, dy = b.y - a.y;
      const dist = Math.hypot(dx, dy);
      const minD = PLAYER_R * 2;
      if (dist > 0 && dist < minD) {
        const push = (minD - dist) * 0.5;
        const nx = dx / dist, ny = dy / dist;
        a.x -= nx * push; a.y -= ny * push;
        b.x += nx * push; b.y += ny * push;
      }
    }
  }

  // Razredni baca kosarkaske lopte tokom igre (-50 poena!)
  if (gameState === 'playing') {
    if (now - lastBallThrow > 1650 && pArr.length > 0) {
      lastBallThrow = now;
      const target = pArr[Math.floor(Math.random() * pArr.length)];
      const dx = target.x - 1700, dy = target.y - 1200;
      const d = Math.hypot(dx, dy) || 1;
      const spd = 560;
      balls.push({ x: 1700 + (dx / d) * 65, y: 1200 + (dy / d) * 65, vx: (dx / d) * spd, vy: (dy / d) * spd });
    }
    for (let i = balls.length - 1; i >= 0; i--) {
      const b = balls[i];
      b.x += b.vx * DT;
      b.y += b.vy * DT;
      let hit = false;
      for (const p of pArr) {
        if (now > p.hitCooldown && Math.hypot(p.x - b.x, p.y - b.y) < PLAYER_R + 24) {
          p.score = Math.max(0, p.score - 50);
          p.hitUntil = now + 500;
          p.hitCooldown = now + 1500;
          hit = true;
          break;
        }
      }
      if (hit || b.x < 35 || b.x > MAP_W - 35 || b.y < 35 || b.y > MAP_H - 35) {
        balls.splice(i, 1);
      }
    }
  } else {
    balls = [];
  }

  for (let idx = items.length - 1; idx >= 0; idx--) {
    const it = items[idx];
    for (const p of pArr) {
      const isTurbo = now < p.turboUntil;
      const pickupR = isTurbo ? PLAYER_R + 30 : PLAYER_R + 8;
      if (Math.hypot(p.x - it.x, p.y - it.y) < pickupR + it.r) {
        if (gameState === 'playing') p.score += it.pts;
        if (it.type === 'turbo') {
          p.turboCharge = 100;
          p.turboUntil = now + 3400;
        } else {
          p.turboCharge = Math.min(100, p.turboCharge + it.pts * 10);
        }
        pendingRemovedIds.push(it.id);
        items.splice(idx, 1);
        break;
      }
    }
  }
  refillItems(true);

  const payload = {
    st: gameState === 'lobby' ? 0 : (gameState === 'playing' ? 1 : 2),
    t: Math.ceil(timeLeft),
    p: pArr.map((p) => [
      p.nid,
      Math.round(p.x),
      Math.round(p.y),
      Math.round(p.angle * 100),
      p.score,
      Math.round(p.turboCharge),
      (now < p.turboUntil ? 1 : 0) | (now < p.slowUntil ? 2 : 0) | (now < p.hitUntil ? 4 : 0)
    ])
  };
  if (balls.length > 0) {
    payload.b = balls.map((b) => [Math.round(b.x), Math.round(b.y), Math.round(b.vx), Math.round(b.vy)]);
  }
  if (pendingRemovedIds.length > 0) payload.rm = pendingRemovedIds;
  if (pendingAddedItems.length > 0) payload.add = pendingAddedItems;

  io.emit('state', payload);
  pendingRemovedIds = [];
  pendingAddedItems = [];
}, 40);

const PORT = process.env.PORT || 3000;
server.listen(PORT, () => {
  console.log(`Vortex 3D Arena radi na portu ${PORT}`);
});
```

---

### Korak 2: Zameni `public/index.html` ovim kodom
*(Potpuno usklađeno sa tvojim brzim protokolom iz `server.js`!)*

```html
<!DOCTYPE html>
<html lang="sr">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, maximum-scale=1.0, user-scalable=no, viewport-fit=cover" />
  <meta name="mobile-web-app-capable" content="yes" />
  <meta name="apple-mobile-web-app-capable" content="yes" />
  <meta name="apple-mobile-web-app-status-bar-style" content="black-translucent" />
  <title>VORTEX — Turn Chaos Into Order</title>
  <style>
    * { box-sizing: border-box; -webkit-tap-highlight-color: transparent; }
    html, body {
      margin: 0; padding: 0;
      width: 100%; height: 100%; height: 100dvh;
      background: #0d0d0d; color: #f5f5f5;
      font-family: 'Segoe UI', Arial, sans-serif;
      overflow: hidden; touch-action: none;
      user-select: none; -webkit-user-select: none;
    }

    #lobby {
      width: 100%; height: 100dvh;
      overflow-y: auto; touch-action: pan-y;
      display: flex; flex-direction: column; align-items: center;
      padding: 12px 14px 28px;
      background: radial-gradient(circle at top, #202020 0%, #090909 78%);
    }
    .brand-title { font-size: 24px; font-weight: 900; letter-spacing: 3px; margin: 2px 0; text-align: center; }
    .brand-sub { font-size: 11px; color: #a3a3a3; letter-spacing: 1px; margin-bottom: 10px; text-align: center; }
    .card {
      width: 100%; max-width: 820px;
      background: #161616; border: 1px solid #2d2d2d;
      border-radius: 16px; padding: 14px;
      box-shadow: 0 14px 40px rgba(0,0,0,0.65);
      display: flex; flex-direction: column; gap: 12px;
    }
    @media (orientation: landscape) and (max-height: 560px) {
      #lobby { padding: 8px 12px; }
      .brand-title { font-size: 19px; }
      .brand-sub { margin-bottom: 6px; font-size: 10px; }
      .card { flex-direction: row; align-items: flex-start; gap: 14px; padding: 10px; }
      .lobby-left { width: 245px; flex-shrink: 0; }
      .lobby-right { flex: 1; max-height: 74dvh; overflow-y: auto; padding-right: 4px; }
    }
    .preview-row {
      display: flex; align-items: center; gap: 12px;
      background: #0f0f0f; border: 1px solid #2b2b2b;
      border-radius: 12px; padding: 10px; margin-bottom: 10px;
    }
    #previewWrap {
      width: 112px; height: 112px; border-radius: 12px;
      background: radial-gradient(circle at 50% 45%, #323232, #0d0d0d);
      flex-shrink: 0; overflow: hidden; cursor: grab;
      border: 1px solid #2e2e2e;
    }
    #previewWrap:active { cursor: grabbing; }
    #previewCanvas { width: 100%; height: 100%; display: block; }
    .drag-hint { font-size: 10px; color: #737373; text-align: center; margin-top: 2px; }
    .name-wrap { flex: 1; display: flex; flex-direction: column; gap: 8px; min-width: 0; }
    label { font-size: 11px; text-transform: uppercase; color: #9ca3af; font-weight: 700; letter-spacing: 0.7px; }
    input[type="text"] {
      width: 100%; padding: 9px 11px; border-radius: 10px;
      border: 1px solid #3a3a3a; background: #0b0b0b; color: #fff;
      font-size: 14px; font-weight: 600; outline: none;
    }
    input[type="text"]:focus { border-color: #ffffff; }
    .btn-rand {
      background: #262626; color: #fff; border: 1px solid #404040;
      border-radius: 8px; padding: 7px 10px; font-size: 12px; font-weight: 700; cursor: pointer;
    }
    .section-title {
      font-size: 11px; text-transform: uppercase; color: #9ca3af;
      font-weight: 700; letter-spacing: 0.8px; margin: 8px 0 5px;
    }
    .chip-grid { display: flex; flex-wrap: wrap; gap: 6px; }
    .color-dot {
      width: 28px; height: 28px; border-radius: 50%;
      border: 2px solid #333; cursor: pointer; transition: transform 0.1s;
    }
    .color-dot.active { border: 3px solid #fff; transform: scale(1.14); box-shadow: 0 0 10px rgba(255,255,255,0.6); }
    .chip {
      padding: 6px 10px; border-radius: 8px;
      background: #232323; border: 1px solid #353535;
      color: #d4d4d4; font-size: 12px; font-weight: 600; cursor: pointer;
    }
    .chip.active { background: #ffffff; color: #000000; border-color: #ffffff; font-weight: 800; }
    .btn-play {
      width: 100%; padding: 12px;
      border-radius: 12px; border: none;
      background: #ffffff; color: #000000;
      font-size: 15px; font-weight: 900; letter-spacing: 1px; cursor: pointer;
    }

    #gameScreen { display: none; position: relative; width: 100%; height: 100dvh; overflow: hidden; }
    #gameContainer { width: 100%; height: 100%; position: relative; }

    #hitFlash {
      display: none; position: absolute; inset: 0; pointer-events: none; z-index: 18;
      background: radial-gradient(circle, transparent 35%, rgba(220, 38, 38, 0.78) 100%);
    }

    .hud-top {
      position: absolute; top: 8px; left: 10px; right: 10px;
      display: flex; justify-content: space-between; align-items: flex-start;
      pointer-events: none; gap: 6px; z-index: 10;
    }
    .hud-right { display: flex; gap: 5px; align-items: center; }
    .pill {
      background: rgba(12, 12, 12, 0.80);
      border: 1px solid rgba(255,255,255,0.18);
      backdrop-filter: blur(8px);
      padding: 6px 10px; border-radius: 10px;
      font-size: 12px; font-weight: 700;
    }
    .cam-btn {
      pointer-events: auto; cursor: pointer;
      background: rgba(25, 25, 25, 0.88); color: #fff;
      border: 1px solid rgba(255,255,255,0.28);
      padding: 6px 9px; border-radius: 10px;
      font-size: 11.5px; font-weight: 700;
    }
    .timer-pill { font-size: 15px; font-weight: 900; letter-spacing: 1px; }
    .status-banner {
      position: absolute; top: 44px; left: 50%; transform: translateX(-50%);
      background: rgba(255, 255, 255, 0.94); color: #000;
      padding: 4px 12px; border-radius: 999px;
      font-size: 11px; font-weight: 800; pointer-events: none;
      white-space: nowrap; box-shadow: 0 4px 15px rgba(0,0,0,0.4); z-index: 10;
    }
    .alert-toast {
      display: none; position: absolute; top: 74px; left: 50%; transform: translateX(-50%);
      background: rgba(220, 38, 38, 0.94); color: #fff;
      padding: 5px 14px; border-radius: 999px; font-size: 12px; font-weight: 900;
      z-index: 19; pointer-events: none; white-space: nowrap;
      box-shadow: 0 4px 14px rgba(0,0,0,0.5);
    }

    #liveBoard {
      position: absolute; top: 44px; right: 10px;
      width: 170px; background: rgba(12,12,12,0.75);
      border: 1px solid rgba(255,255,255,0.15);
      backdrop-filter: blur(6px);
      border-radius: 10px; padding: 6px 8px;
      pointer-events: none; font-size: 11px; z-index: 10;
    }
    #liveBoard h4 { margin: 0 0 3px; font-size: 9.5px; color: #a3a3a3; text-transform: uppercase; letter-spacing: 0.7px; }
    .lb-row { display: flex; justify-content: space-between; margin-bottom: 2px; font-weight: 700; }
    .lb-row.me { color: #38bdf8; }

    #joystickZone {
      position: absolute; bottom: 14px; left: 16px;
      width: 116px; height: 116px; border-radius: 50%;
      background: rgba(255, 255, 255, 0.08);
      border: 2px solid rgba(255, 255, 255, 0.25);
      display: flex; align-items: center; justify-content: center; z-index: 10;
    }
    #joystickKnob {
      width: 46px; height: 46px; border-radius: 50%;
      background: rgba(255, 255, 255, 0.85);
      box-shadow: 0 4px 12px rgba(0,0,0,0.5);
      pointer-events: none;
    }

    #turboBtn {
      position: absolute; bottom: 16px; right: 16px;
      width: 88px; height: 88px; border-radius: 50%;
      border: 3px solid #525252;
      background: rgba(20, 20, 20, 0.84);
      color: #9ca3af; font-weight: 900; font-size: 11.5px;
      display: flex; flex-direction: column; align-items: center; justify-content: center;
      cursor: pointer; text-align: center; line-height: 1.2; z-index: 10;
    }
    #turboBtn.ready {
      border-color: #38bdf8;
      background: radial-gradient(circle, #0284c7, #0f172a);
      color: #ffffff;
      box-shadow: 0 0 22px rgba(56, 189, 248, 0.65);
      animation: pulse 1s infinite alternate;
    }
    @keyframes pulse { from { transform: scale(1); } to { transform: scale(1.06); } }

    @media (orientation: landscape) and (max-height: 520px) {
      .hud-top { top: 5px; left: 8px; right: 8px; }
      .pill { padding: 4px 8px; font-size: 11px; border-radius: 8px; }
      .timer-pill { font-size: 13px; }
      .cam-btn { padding: 4px 8px; font-size: 11px; border-radius: 8px; }
      .status-banner { top: 34px; font-size: 10px; padding: 3px 10px; }
      .alert-toast { top: 60px; font-size: 11px; }
      #liveBoard { top: 34px; right: 8px; width: 134px; padding: 4px 6px; font-size: 10px; }
      #liveBoard h4 { display: none; }
      #joystickZone { width: 94px; height: 94px; bottom: 10px; left: 12px; }
      #joystickKnob { width: 38px; height: 38px; }
      #turboBtn { width: 74px; height: 74px; bottom: 12px; right: 12px; font-size: 10.5px; }
    }

    #hostControls {
      display: none; position: absolute; bottom: 14px; left: 50%; transform: translateX(-50%);
      background: rgba(15, 15, 15, 0.92); border: 1px solid #404040;
      padding: 8px 14px; border-radius: 14px; gap: 10px; align-items: center; z-index: 25;
    }
    .hbtn { padding: 10px 16px; border-radius: 10px; border: none; font-weight: 800; font-size: 13px; cursor: pointer; }
    .hbtn-start { background: #22c55e; color: #000; }
    .hbtn-reset { background: #3f3f46; color: #fff; }

    #rotateOverlay {
      display: none; position: fixed; inset: 0;
      background: #0a0a0a; color: #ffffff; z-index: 999;
      flex-direction: column; align-items: center; justify-content: center;
      text-align: center; padding: 24px;
    }
    .rot-icon { font-size: 56px; margin-bottom: 14px; animation: rotAnim 1.8s infinite ease-in-out; }
    @keyframes rotAnim { 0%, 100% { transform: rotate(0deg); } 50% { transform: rotate(90deg); } }

    #celebrateUI {
      display: none; position: absolute; inset: 0; pointer-events: none; z-index: 15;
      flex-direction: column; justify-content: space-between; padding: 10px 14px 12px;
    }
    .cel-header {
      text-align: center;
      background: rgba(10, 10, 10, 0.72); border: 1px solid rgba(255,255,255,0.18);
      backdrop-filter: blur(6px); border-radius: 14px; padding: 6px 14px; align-self: center;
    }
    .cel-header h2 { margin: 0; font-size: 17px; font-weight: 900; letter-spacing: 1px; color: #facc15; }
    .cel-header p { margin: 2px 0 0; font-size: 11px; color: #e5e5e5; }
    .cel-footer { display: flex; flex-direction: column; align-items: center; gap: 6px; margin-bottom: 42px; }
    .cel-podium-strip { display: flex; gap: 6px; flex-wrap: wrap; justify-content: center; }
    .cel-badge {
      background: rgba(15, 15, 15, 0.85); border: 1px solid #404040;
      padding: 5px 10px; border-radius: 10px; font-size: 11.5px; font-weight: 800;
    }
    .cel-badge.g1 { border-color: #eab308; color: #fde047; }
    .cel-badge.g2 { border-color: #d4d4d8; color: #f4f4f5; }
    .cel-badge.g3 { border-color: #d97706; color: #fdba74; }
    .my-result {
      background: rgba(30, 41, 59, 0.9); border: 1px solid #475569;
      border-radius: 10px; padding: 5px 12px; font-size: 12px; font-weight: 700;
    }
  </style>

  <script type="importmap">
    {
      "imports": {
        "three": "https://cdn.jsdelivr.net/npm/three@0.174.0/build/three.module.js"
      }
    }
  </script>
</head>
<body>

  <div id="lobby">
    <div class="brand-title">VORTEX ARENA</div>
    <div class="brand-sub">TURN CHAOS INTO ORDER • ČUVAJ SE RAZREDNOG!</div>

    <div class="card">
      <div class="lobby-left">
        <div class="preview-row">
          <div>
            <div id="previewWrap"><canvas id="previewCanvas"></canvas></div>
            <div class="drag-hint">Okreni prstom</div>
          </div>
          <div class="name-wrap">
            <label for="playerName">Tvoje ime / nadimak</label>
            <input id="playerName" type="text" maxlength="14" placeholder="npr. Marko III-2" />
            <button class="btn-rand" id="btnRandom">🎲 Nasumičan skin</button>
          </div>
        </div>
        <button class="btn-play" id="btnJoin">UĐI U SOBU</button>
      </div>

      <div class="lobby-right">
        <div class="section-title">1. Boja kućišta</div>
        <div class="chip-grid" id="colorGrid"></div>

        <div class="section-title">2. Šara na poklopcu</div>
        <div class="chip-grid" id="patternGrid"></div>

        <div class="section-title">3. Kapa</div>
        <div class="chip-grid" id="hatGrid"></div>

        <div class="section-title">4. Naočare i oči</div>
        <div class="chip-grid" id="glassesGrid"></div>
      </div>
    </div>
  </div>

  <div id="gameScreen">
    <div id="gameContainer"></div>
    <div id="hitFlash"></div>

    <div class="hud-top" id="hudTop">
      <div class="pill" id="hudScore">Poeni: 0</div>
      <div class="pill timer-pill" id="hudTimer">100s</div>
      <div class="hud-right">
        <button class="cam-btn" id="btnSound">🔊</button>
        <button class="cam-btn" id="btnFullscreen">⛶</button>
        <button class="cam-btn" id="btnCamToggle">📷</button>
        <div class="pill" id="hudPlayers">Igrači: 0</div>
      </div>
    </div>

    <div class="status-banner" id="statusBanner">Zagrevanje — čekamo START na projektoru!</div>
    <div class="alert-toast" id="alertToast"></div>

    <div id="liveBoard">
      <h4>TOP 5 U SOBI</h4>
      <div id="lbList"></div>
    </div>

    <div id="joystickZone"><div id="joystickKnob"></div></div>
    <button id="turboBtn">TURBO<br><span id="turboPct">45%</span></button>

    <div id="hostControls">
      <button class="hbtn hbtn-start" id="btnHostStart">▶ START RUNDE (100s)</button>
      <button class="hbtn hbtn-reset" id="btnHostReset">↺ RESET U SOBU</button>
    </div>

    <div id="celebrateUI">
      <div class="cel-header">
        <h2>🏆 POBEDNICI RUNDE! 🍾</h2>
        <p>Haos je pretvoren u red — šampanjac za najbolje!</p>
      </div>
      <div class="cel-footer">
        <div class="cel-podium-strip" id="celBadges"></div>
        <div class="my-result" id="myResult"></div>
      </div>
    </div>
  </div>

  <div id="rotateOverlay">
    <div class="rot-icon">📱</div>
    <h2 style="margin:0 0 8px;">Okreni telefon horizontalno</h2>
    <p style="color:#a3a3a3; max-width:300px; margin:0; font-size:14px;">
      Igrica se igra položeno (vodoravno) da bi se lepo videla cela soba i kontrole sa obe ruke.
    </p>
  </div>

  <script src="/socket.io/socket.io.js"></script>
  <script type="module">
    import * as THREE from 'three';

    const socket = window.io();

    // ================= ZVUK I VIBRACIJA =================
    let audioCtx = null;
    let soundOn = true;

    function unlockAudio() {
      if (!audioCtx) {
        const AC = window.AudioContext || window.webkitAudioContext;
        if (AC) audioCtx = new AC();
      }
      if (audioCtx && audioCtx.state === 'suspended') {
        audioCtx.resume().catch(() => {});
      }
    }

    function buzz(pattern) {
      if (!isHost && navigator.vibrate) {
        try { navigator.vibrate(pattern); } catch (e) {}
      }
    }

    function playTone(freqStart, freqEnd, dur, type = 'sine', vol = 0.14) {
      if (!soundOn || !audioCtx) return;
      try {
        const osc = audioCtx.createOscillator();
        const gain = audioCtx.createGain();
        osc.type = type;
        const t = audioCtx.currentTime;
        osc.frequency.setValueAtTime(freqStart, t);
        osc.frequency.exponentialRampToValueAtTime(Math.max(40, freqEnd), t + dur);
        gain.gain.setValueAtTime(vol, t);
        gain.gain.exponentialRampToValueAtTime(0.001, t + dur);
        osc.connect(gain); gain.connect(audioCtx.destination);
        osc.start(t); osc.stop(t + dur);
      } catch (e) {}
    }

    function sfxPickup(isBig) {
      playTone(isBig ? 660 : 480, isBig ? 980 : 680, 0.11, 'triangle', 0.12);
      buzz(isBig ? 35 : 18);
    }
    function sfxTurbo() {
      playTone(260, 920, 0.35, 'sawtooth', 0.12);
      buzz([40, 30, 70]);
    }
    function sfxHitBall() {
      playTone(190, 55, 0.40, 'square', 0.24);
      buzz([170, 45, 170]);
    }
    function sfxSlow() {
      playTone(240, 110, 0.22, 'sawtooth', 0.10);
      buzz(65);
    }

    // ================= SKINOVI =================
    const COLORS = [
      { id: '#181818', name: 'Crna' },
      { id: '#f3f4f6', name: 'Bela' },
      { id: '#525252', name: 'Grafit' },
      { id: '#eab308', name: 'Zlatna' },
      { id: '#dc2626', name: 'Crvena' },
      { id: '#16a34a', name: 'Zelena' },
      { id: '#2563eb', name: 'Plava' },
      { id: '#0891b2', name: 'Cijan' },
      { id: '#7c3aed', name: 'Ljubičasta' },
      { id: '#db2777', name: 'Roze' },
      { id: '#ea580c', name: 'Narandžasta' },
      { id: '#0d9488', name: 'Tirkizna' }
    ];

    const PATTERNS = [
      { id: 'vortex', label: 'Vortex Mreža' },
      { id: 'carbon', label: 'Karbon' },
      { id: 'circuit', label: 'Matična ploča' },
      { id: 'matrix', label: 'Matrix kod' },
      { id: 'galaxy', label: 'Kosmos' },
      { id: 'lava', label: 'Magma' },
      { id: 'marble', label: 'Mermer' },
      { id: 'racing', label: 'Trkač' },
      { id: 'camo', label: 'Kamuflaža' },
      { id: 'hazard', label: 'Gradilište' }
    ];

    const HATS = [
      { id: 'none', label: 'Bez' },
      { id: 'crown', label: 'Kraljevska kruna' },
      { id: 'siren', label: 'Policijska rotacija' },
      { id: 'bunny', label: 'Zeka uši' },
      { id: 'ufo', label: 'UFO antena' },
      { id: 'propeller', label: 'Propeler' },
      { id: 'headphones', label: 'Gejmerske slušalice' },
      { id: 'cap', label: 'Kačket' },
      { id: 'tophat', label: 'Cilindar' },
      { id: 'viking', label: 'Vikinški šlem' },
      { id: 'wizard', label: 'Čarobnjak' },
      { id: 'beanie', label: 'Zimska kapa' },
      { id: 'halo', label: 'Oreol' }
    ];

    const GLASSES = [
      { id: 'none', label: 'Bez' },
      { id: 'googly', label: 'Lude oči' },
      { id: 'hypno', label: 'Hipno spirale' },
      { id: 'laser', label: 'Laser oči' },
      { id: 'angry', label: 'Ljutko' },
      { id: 'cyber', label: 'Sajber vizir' },
      { id: 'boss', label: 'Boss piksel' },
      { id: 'clout', label: 'Reper retro' },
      { id: 'topgun', label: 'Top Gun' },
      { id: 'nerd', label: 'Štreber' },
      { id: 'heart', label: 'Srca' },
      { id: 'star', label: 'Rok zvezda' },
      { id: 'monocle', label: 'Gospodin' }
    ];

    const selectedSkin = {
      color: '#181818',
      pattern: 'vortex',
      hat: 'siren',
      glasses: 'googly'
    };

    // ================= TEKSTURE =================
    const lidTexCache = new Map();
    function makeLidTexture(colorHex, pattern) {
      const key = `${colorHex}_${pattern}`;
      if (lidTexCache.has(key)) return lidTexCache.get(key);

      const c = document.createElement('canvas'); c.width = 512; c.height = 512;
      const g = c.getContext('2d');
      g.fillStyle = colorHex; g.fillRect(0, 0, 512, 512);

      const hex = colorHex.replace('#', '');
      const lum = (parseInt(hex.substr(0,2),16)*0.299 + parseInt(hex.substr(2,2),16)*0.587 + parseInt(hex.substr(4,2),16)*0.114);
      const hi = lum > 160 ? 'rgba(0,0,0,0.38)' : 'rgba(255,255,255,0.34)';
      const mid = lum > 160 ? 'rgba(0,0,0,0.18)' : 'rgba(255,255,255,0.16)';

      if (pattern === 'vortex') {
        g.strokeStyle = hi; g.lineWidth = 10;
        for (let i = -512; i <= 1024; i += 64) {
          g.beginPath(); g.moveTo(0, i); g.lineTo(512, i - 160); g.stroke();
          g.beginPath(); g.moveTo(i, 0); g.lineTo(i + 120, 512); g.stroke();
        }
      } else if (pattern === 'carbon') {
        for (let y = 0; y < 512; y += 16) {
          for (let x = 0; x < 512; x += 16) {
            const alt = ((x + y) / 16) % 2 === 0;
            g.fillStyle = alt ? 'rgba(0,0,0,0.42)' : 'rgba(255,255,255,0.12)'; g.fillRect(x, y, 16, 8);
            g.fillStyle = alt ? 'rgba(255,255,255,0.08)' : 'rgba(0,0,0,0.30)'; g.fillRect(x, y + 8, 16, 8);
          }
        }
      } else if (pattern === 'circuit') {
        g.strokeStyle = '#38bdf8'; g.fillStyle = '#7dd3fc'; g.lineWidth = 5;
        for (let k = 48; k < 512; k += 64) {
          g.beginPath(); g.moveTo(0, k); g.lineTo(k, k); g.lineTo(k + 60, k + 60); g.lineTo(512, k + 60); g.stroke();
          g.beginPath(); g.arc(k, k, 7, 0, Math.PI * 2); g.fill();
        }
      } else if (pattern === 'matrix') {
        g.fillStyle = 'rgba(0, 15, 5, 0.65)'; g.fillRect(0, 0, 512, 512);
        g.fillStyle = '#22c55e'; g.font = 'bold 22px monospace';
        const chars = '01VORTEX10';
        for (let x = 20; x < 500; x += 36) {
          for (let y = 30; y < 500; y += 32) {
            g.fillText(chars[(x + y) % chars.length], x, y);
          }
        }
      } else if (pattern === 'galaxy') {
        const rg = g.createRadialGradient(256, 256, 20, 256, 256, 260);
        rg.addColorStop(0, 'rgba(168, 85, 247, 0.75)'); rg.addColorStop(0.5, 'rgba(37, 99, 235, 0.45)'); rg.addColorStop(1, 'rgba(0,0,0,0.5)');
        g.fillStyle = rg; g.fillRect(0, 0, 512, 512);
        g.fillStyle = '#ffffff';
        for (let s = 0; s < 90; s++) {
          g.beginPath(); g.arc((Math.sin(s * 91.7) * 0.5 + 0.5) * 512, (Math.cos(s * 43.3) * 0.5 + 0.5) * 512, (s % 3) + 1, 0, Math.PI * 2); g.fill();
        }
      } else if (pattern === 'lava') {
        g.fillStyle = 'rgba(20, 5, 5, 0.55)'; g.fillRect(0, 0, 512, 512);
        g.strokeStyle = '#f97316'; g.lineWidth = 10;
        for (let i = 0; i < 12; i++) {
          g.beginPath(); g.moveTo(0, i * 44); g.bezierCurveTo(180, i * 38 + 45, 330, i * 45 - 45, 512, i * 42); g.stroke();
        }
        g.strokeStyle = '#facc15'; g.lineWidth = 4;
        for (let i = 0; i < 12; i++) {
          g.beginPath(); g.moveTo(0, i * 44); g.bezierCurveTo(180, i * 38 + 45, 330, i * 45 - 45, 512, i * 42); g.stroke();
        }
      } else if (pattern === 'marble') {
        g.strokeStyle = hi;
        for (let v = 0; v < 14; v++) {
          g.lineWidth = (v % 3) + 2;
          g.beginPath(); g.moveTo(0, v * 38); g.bezierCurveTo(170, v * 32 + 40, 340, v * 42 - 40, 512, v * 36); g.stroke();
        }
      } else if (pattern === 'racing') {
        g.fillStyle = hi; g.fillRect(0, 196, 512, 44); g.fillRect(0, 272, 512, 44);
        g.fillStyle = mid; g.fillRect(0, 180, 512, 8); g.fillRect(0, 324, 512, 8);
      } else if (pattern === 'camo') {
        const patches = [mid, hi, 'rgba(0,0,0,0.35)'];
        for (let i = 0; i < 36; i++) {
          g.fillStyle = patches[i % 3]; g.beginPath();
          g.ellipse((Math.sin(i * 19.3) * 0.5 + 0.5) * 512, (Math.cos(i * 37.1) * 0.5 + 0.5) * 512, 55 + (i % 3) * 20, 32 + (i % 2) * 18, i, 0, Math.PI * 2);
          g.fill();
        }
      } else if (pattern === 'hazard') {
        g.fillStyle = 'rgba(250, 204, 21, 0.85)';
        for (let i = -512; i < 1024; i += 72) {
          g.beginPath(); g.moveTo(i, 0); g.lineTo(i + 36, 0); g.lineTo(i - 200, 512); g.lineTo(i - 236, 512); g.closePath(); g.fill();
        }
      }

      g.strokeStyle = 'rgba(255,255,255,0.22)'; g.lineWidth = 10;
      g.beginPath(); g.arc(256, 256, 240, 0, Math.PI * 2); g.stroke();
      const gloss = g.createLinearGradient(0, 0, 512, 512);
      gloss.addColorStop(0, 'rgba(255,255,255,0.28)'); gloss.addColorStop(0.45, 'rgba(255,255,255,0.03)'); gloss.addColorStop(1, 'rgba(0,0,0,0.28)');
      g.fillStyle = gloss; g.fillRect(0, 0, 512, 512);

      const tex = new THREE.CanvasTexture(c);
      tex.colorSpace = THREE.SRGBColorSpace;
      lidTexCache.set(key, tex);
      return tex;
    }

    function makeVortexHoodieLogoTex() {
      const c = document.createElement('canvas'); c.width = 256; c.height = 110;
      const g = c.getContext('2d');
      g.fillStyle = '#0d0d0d';
      g.fillRect(6, 6, 244, 98);
      g.strokeStyle = '#3f3f46'; g.lineWidth = 4;
      for (let i = -50; i < 300; i += 34) {
        g.beginPath(); g.moveTo(i, 6); g.lineTo(i + 45, 104); g.stroke();
      }
      g.strokeStyle = '#f5f5f5'; g.lineWidth = 6;
      g.strokeRect(8, 8, 240, 94);
      g.fillStyle = '#ffffff';
      g.font = '900 54px Arial';
      g.textAlign = 'center'; g.textBaseline = 'middle';
      g.fillText('Vortex', 128, 57);
      const tex = new THREE.CanvasTexture(c);
      tex.colorSpace = THREE.SRGBColorSpace;
      return tex;
    }

    function makeBasketballTex() {
      const c = document.createElement('canvas'); c.width = 256; c.height = 128;
      const g = c.getContext('2d');
      g.fillStyle = '#ea580c'; g.fillRect(0, 0, 256, 128);
      g.strokeStyle = '#18181b'; g.lineWidth = 6;
      g.beginPath(); g.moveTo(0, 64); g.lineTo(256, 64); g.stroke();
      g.beginPath(); g.moveTo(128, 0); g.lineTo(128, 128); g.stroke();
      g.beginPath(); g.arc(64, 64, 48, -1.1, 1.1); g.stroke();
      g.beginPath(); g.arc(192, 64, 48, Math.PI - 1.1, Math.PI + 1.1); g.stroke();
      const tex = new THREE.CanvasTexture(c); tex.colorSpace = THREE.SRGBColorSpace; return tex;
    }

    function makeWoodFloorTexture() {
      const c = document.createElement('canvas'); c.width = 1024; c.height = 1024;
      const g = c.getContext('2d'); g.fillStyle = '#9c7248'; g.fillRect(0, 0, 1024, 1024);
      const plankH = 64, plankW = 256, shades = ['#9e754c', '#936a42', '#a67d53', '#8c633c'];
      for (let row = 0; row < 1024 / plankH; row++) {
        const offset = (row % 2) * (plankW / 2);
        for (let col = -1; col <= 1024 / plankW; col++) {
          const x = col * plankW + offset, y = row * plankH;
          g.fillStyle = shades[(row * 5 + col + 8) % shades.length]; g.fillRect(x, y, plankW, plankH);
          g.strokeStyle = 'rgba(65, 38, 15, 0.16)'; g.lineWidth = 1.5;
          for (let ln = 6; ln < plankH - 4; ln += 9) {
            g.beginPath(); g.moveTo(x + 4, y + ln);
            g.bezierCurveTo(x + plankW * 0.35, y + ln + 3, x + plankW * 0.65, y + ln - 3, x + plankW - 4, y + ln); g.stroke();
          }
          g.strokeStyle = 'rgba(42, 24, 8, 0.45)'; g.lineWidth = 2; g.strokeRect(x, y, plankW, plankH);
        }
      }
      const tex = new THREE.CanvasTexture(c);
      tex.wrapS = THREE.RepeatWrapping; tex.wrapT = THREE.RepeatWrapping; tex.repeat.set(6, 4.2);
      tex.colorSpace = THREE.SRGBColorSpace; return tex;
    }

    function makeWallTexture() {
      const c = document.createElement('canvas'); c.width = 512; c.height = 512;
      const g = c.getContext('2d'); g.fillStyle = '#e7e5de'; g.fillRect(0, 0, 512, 512);
      for (let i = 0; i < 3500; i++) {
        g.fillStyle = i % 2 === 0 ? 'rgba(0,0,0,0.035)' : 'rgba(255,255,255,0.06)';
        g.fillRect((Math.sin(i * 12.9898) * 0.5 + 0.5) * 512, (Math.cos(i * 78.233) * 0.5 + 0.5) * 512, 3, 3);
      }
      const tex = new THREE.CanvasTexture(c);
      tex.wrapS = THREE.RepeatWrapping; tex.wrapT = THREE.RepeatWrapping; tex.repeat.set(8, 1);
      tex.colorSpace = THREE.SRGBColorSpace; return tex;
    }

    function makeRugTexture() {
      const c = document.createElement('canvas'); c.width = 512; c.height = 384;
      const g = c.getContext('2d'); g.fillStyle = '#242426'; g.fillRect(0, 0, 512, 384);
      for (let y = 0; y < 384; y += 6) { g.fillStyle = y % 12 === 0 ? 'rgba(255,255,255,0.035)' : 'rgba(0,0,0,0.09)'; g.fillRect(0, y, 512, 3); }
      g.strokeStyle = '#52525b'; g.lineWidth = 10; g.strokeRect(18, 18, 476, 348);
      g.strokeStyle = '#3f3f46'; g.lineWidth = 3; g.strokeRect(32, 32, 448, 320);
      const tex = new THREE.CanvasTexture(c); tex.colorSpace = THREE.SRGBColorSpace; return tex;
    }

    function makeDoormatTexture() {
      const c = document.createElement('canvas'); c.width = 256; c.height = 128;
      const g = c.getContext('2d'); g.fillStyle = '#5c4632'; g.fillRect(0, 0, 256, 128);
      g.strokeStyle = '#291d12'; g.lineWidth = 10; g.strokeRect(5, 5, 246, 118);
      g.fillStyle = '#1f160d'; g.font = 'bold 26px Arial'; g.textAlign = 'center'; g.fillText('WELCOME', 128, 72);
      const tex = new THREE.CanvasTexture(c); tex.colorSpace = THREE.SRGBColorSpace; return tex;
    }

    function makeDuvetTexture() {
      const c = document.createElement('canvas'); c.width = 256; c.height = 256;
      const g = c.getContext('2d'); g.fillStyle = '#132a5e'; g.fillRect(0, 0, 256, 256);
      g.strokeStyle = 'rgba(255,255,255,0.06)'; g.lineWidth = 2;
      for (let i = 0; i < 256; i += 24) { g.beginPath(); g.moveTo(i, 0); g.lineTo(i, 256); g.stroke(); g.beginPath(); g.moveTo(0, i); g.lineTo(256, i); g.stroke(); }
      const tex = new THREE.CanvasTexture(c); tex.colorSpace = THREE.SRGBColorSpace; return tex;
    }

    function makeHypnoTexture() {
      const c = document.createElement('canvas'); c.width = 128; c.height = 128;
      const g = c.getContext('2d');
      g.fillStyle = '#ffffff'; g.fillRect(0, 0, 128, 128);
      g.strokeStyle = '#111111'; g.lineWidth = 8;
      g.beginPath();
      for (let a = 0; a < 22; a += 0.25) {
        const r = a * 2.8;
        const x = 64 + Math.cos(a) * r, y = 64 + Math.sin(a) * r;
        if (a === 0) g.moveTo(x, y); else g.lineTo(x, y);
      }
      g.stroke();
      const tex = new THREE.CanvasTexture(c); tex.colorSpace = THREE.SRGBColorSpace; return tex;
    }
    const HYPNO_TEX = makeHypnoTexture();

    function makeLabelSprite(text, bgCol = 'rgba(10,10,10,0.82)', txtCol = '#ffffff', scaleW = 1.25, yPos = 0.68) {
      const c = document.createElement('canvas'); c.width = 256; c.height = 64;
      const g = c.getContext('2d'); g.font = 'bold 25px Arial';
      const w = Math.min(242, g.measureText(text).width + 28);
      const x = 128 - w / 2, y = 12, h = 40, r = 12;
      g.fillStyle = bgCol;
      g.beginPath();
      g.moveTo(x + r, y); g.lineTo(x + w - r, y); g.quadraticCurveTo(x + w, y, x + w, y + r);
      g.lineTo(x + w, y + h - r); g.quadraticCurveTo(x + w, y + h, x + w - r, y + h);
      g.lineTo(x + r, y + h); g.quadraticCurveTo(x, y + h, x, y + h - r);
      g.lineTo(x, y + r); g.quadraticCurveTo(x, y, x + r, y);
      g.closePath(); g.fill();
      g.strokeStyle = 'rgba(255,255,255,0.32)'; g.lineWidth = 2; g.stroke();
      g.fillStyle = txtCol; g.textAlign = 'center'; g.textBaseline = 'middle';
      g.fillText(text, 128, 33);
      const tex = new THREE.CanvasTexture(c); tex.colorSpace = THREE.SRGBColorSpace;
      const sp = new THREE.Sprite(new THREE.SpriteMaterial({ map: tex, transparent: true, depthTest: false }));
      sp.scale.set(scaleW, scaleW * 0.25, 1);
      sp.position.y = yPos;
      sp.renderOrder = 999;
      return sp;
    }

    function makeHeartGeo() {
      const s = new THREE.Shape();
      s.moveTo(0, -0.025);
      s.bezierCurveTo(0.032, 0.002, 0.038, 0.032, 0.018, 0.035);
      s.bezierCurveTo(0.006, 0.036, 0, 0.022, 0, 0.020);
      s.bezierCurveTo(0, 0.022, -0.006, 0.036, -0.018, 0.035);
      s.bezierCurveTo(-0.038, 0.032, -0.032, 0.002, 0, -0.025);
      const geo = new THREE.ExtrudeGeometry(s, { depth: 0.014, bevelEnabled: true, bevelThickness: 0.004, bevelSize: 0.003, bevelSegments: 2 });
      geo.center(); return geo;
    }

    function makeStarGeo() {
      const s = new THREE.Shape();
      for (let i = 0; i < 10; i++) {
        const rad = i % 2 === 0 ? 0.044 : 0.019;
        const a = (i / 10) * Math.PI * 2 - Math.PI / 2;
        if (i === 0) s.moveTo(Math.cos(a) * rad, Math.sin(a) * rad);
        else s.lineTo(Math.cos(a) * rad, Math.sin(a) * rad);
      }
      s.closePath();
      const geo = new THREE.ExtrudeGeometry(s, { depth: 0.014, bevelEnabled: true, bevelThickness: 0.004, bevelSize: 0.003, bevelSegments: 2 });
      geo.center(); return geo;
    }

    const HEART_GEO = makeHeartGeo();
    const STAR_GEO = makeStarGeo();

    // ================= 3D RAZREDNI (ZICA) =================
    function buildTeacher3D() {
      const root = new THREE.Group();
      const bodyPivot = new THREE.Group();
      root.add(bodyPivot);

      const skinMat = new THREE.MeshStandardMaterial({ color: 0xe6b593, roughness: 0.65 });
      const hairMat = new THREE.MeshStandardMaterial({ color: 0x291a10, roughness: 0.85 });
      const pantsMat = new THREE.MeshStandardMaterial({ color: 0x18181b, roughness: 0.88 });
      const pocketMat = new THREE.MeshStandardMaterial({ color: 0x242428, roughness: 0.88 });
      const shoeMat = new THREE.MeshStandardMaterial({ color: 0xf8fafc, roughness: 0.4 });
      const hoodieMat = new THREE.MeshStandardMaterial({ color: 0xb91c1c, roughness: 0.78 });
      const hoodieDark = new THREE.MeshStandardMaterial({ color: 0x7f1d1d, roughness: 0.8 });

      for (const sx of [-0.14, 0.14]) {
        const shoe = new THREE.Mesh(new THREE.BoxGeometry(0.16, 0.12, 0.28), shoeMat);
        shoe.position.set(sx, 0.06, 0.04); shoe.castShadow = true; bodyPivot.add(shoe);
        const leg = new THREE.Mesh(new THREE.CylinderGeometry(0.105, 0.085, 0.62, 12), pantsMat);
        leg.position.set(sx, 0.43, 0); leg.castShadow = true; bodyPivot.add(leg);
        const cargo = new THREE.Mesh(new THREE.BoxGeometry(0.04, 0.16, 0.14), pocketMat);
        cargo.position.set(sx + (sx > 0 ? 0.095 : -0.095), 0.46, 0); bodyPivot.add(cargo);
      }

      const torso = new THREE.Mesh(new THREE.CylinderGeometry(0.27, 0.25, 0.64, 16), hoodieMat);
      torso.scale.set(1.12, 1, 0.78);
      torso.position.y = 1.04; torso.castShadow = true; bodyPivot.add(torso);

      const kengur = new THREE.Mesh(new THREE.BoxGeometry(0.32, 0.18, 0.06), hoodieDark);
      kengur.position.set(0, 0.86, 0.20); bodyPivot.add(kengur);

      const hoodCollar = new THREE.Mesh(new THREE.TorusGeometry(0.20, 0.065, 10, 18), hoodieDark);
      hoodCollar.rotation.x = Math.PI / 2 + 0.18;
      hoodCollar.position.set(0, 1.35, -0.04); bodyPivot.add(hoodCollar);

      const logoBadge = new THREE.Mesh(new THREE.PlaneGeometry(0.32, 0.14), new THREE.MeshBasicMaterial({ map: makeVortexHoodieLogoTex() }));
      logoBadge.position.set(0, 1.12, 0.22); bodyPivot.add(logoBadge);

      for (const lx of [-0.05, 0.05]) {
        const str = new THREE.Mesh(new THREE.CylinderGeometry(0.01, 0.01, 0.16, 6), hoodieDark);
        str.position.set(lx, 1.27, 0.22); bodyPivot.add(str);
      }

      const rightArm = new THREE.Group(); rightArm.position.set(-0.34, 1.28, 0);
      const rSleeve = new THREE.Mesh(new THREE.CylinderGeometry(0.08, 0.07, 0.48, 10), hoodieMat); rSleeve.position.y = -0.22; rightArm.add(rSleeve);
      const rHand = new THREE.Mesh(new THREE.SphereGeometry(0.075, 10, 10), skinMat); rHand.position.y = -0.48; rightArm.add(rHand);
      bodyPivot.add(rightArm);

      const leftArm = new THREE.Group(); leftArm.position.set(0.34, 1.28, 0);
      const lSleeve = new THREE.Mesh(new THREE.CylinderGeometry(0.08, 0.07, 0.48, 10), hoodieMat); lSleeve.position.y = -0.22; leftArm.add(lSleeve);
      const lHand = new THREE.Mesh(new THREE.SphereGeometry(0.075, 10, 10), skinMat); lHand.position.y = -0.48; leftArm.add(lHand);
      bodyPivot.add(leftArm);

      const headGroup = new THREE.Group(); headGroup.position.set(0, 1.62, 0); bodyPivot.add(headGroup);
      const head = new THREE.Mesh(new THREE.SphereGeometry(0.23, 20, 18), skinMat);
      head.scale.set(0.96, 1.05, 0.96); head.castShadow = true; headGroup.add(head);

      for (const sx of [-0.21, 0.21]) {
        const ear = new THREE.Mesh(new THREE.SphereGeometry(0.055, 10, 10), skinMat);
        ear.position.set(sx, 0.01, 0); headGroup.add(ear);
      }
      const hair = new THREE.Mesh(new THREE.SphereGeometry(0.238, 18, 14, 0, Math.PI * 2, 0, Math.PI * 0.56), hairMat);
      hair.position.set(0, 0.03, -0.01); hair.rotation.x = -0.18; headGroup.add(hair);

      const beard = new THREE.Mesh(new THREE.SphereGeometry(0.232, 18, 12, 0, Math.PI * 2, Math.PI * 0.56, Math.PI * 0.44), hairMat);
      beard.scale.set(0.98, 1.04, 1.0); beard.position.set(0, -0.02, 0.01); headGroup.add(beard);

      const eyeMat = new THREE.MeshStandardMaterial({ color: 0x050505, roughness: 0.1 });
      const shineMat = new THREE.MeshBasicMaterial({ color: 0xffffff });
      for (const ex of [-0.075, 0.075]) {
        const eye = new THREE.Mesh(new THREE.SphereGeometry(0.042, 12, 12), eyeMat); eye.position.set(ex, 0.045, 0.20); headGroup.add(eye);
        const shine = new THREE.Mesh(new THREE.SphereGeometry(0.014, 8, 8), shineMat); shine.position.set(ex + 0.015, 0.06, 0.235); headGroup.add(shine);
        const brow = new THREE.Mesh(new THREE.BoxGeometry(0.08, 0.025, 0.02), hairMat); brow.position.set(ex, 0.115, 0.21); headGroup.add(brow);
      }

      const smile = new THREE.Mesh(new THREE.BoxGeometry(0.11, 0.028, 0.02), new THREE.MeshBasicMaterial({ color: 0xffffff }));
      smile.position.set(0, -0.06, 0.22); headGroup.add(smile);

      root.add(makeLabelSprite('RAZREDNI (-50p)', 'rgba(185, 28, 28, 0.9)', '#ffffff', 1.55, 2.08));
      root.userData = { bodyPivot, rightArm, leftArm, headGroup };
      return root;
    }

    // ================= VORTEX MODEL =================
    function buildVortex3D(skin, nameText) {
      const root = new THREE.Group();
      const bodyGroup = new THREE.Group();
      root.add(bodyGroup);

      const R = 0.24, H = 0.175;
      const pts = [
        new THREE.Vector2(0.0, 0.006),
        new THREE.Vector2(R * 0.90, 0.006),
        new THREE.Vector2(R * 0.98, 0.03),
        new THREE.Vector2(R, 0.065),
        new THREE.Vector2(R, H * 0.84),
        new THREE.Vector2(R * 0.94, H),
        new THREE.Vector2(0.0, H)
      ];
      const chassisMat = new THREE.MeshStandardMaterial({ color: 0x262626, metalness: 0.75, roughness: 0.28 });
      const chassis = new THREE.Mesh(new THREE.LatheGeometry(pts, 28), chassisMat);
      chassis.castShadow = true; chassis.receiveShadow = true;
      bodyGroup.add(chassis);

      const rubberRing = new THREE.Mesh(new THREE.TorusGeometry(R * 0.99, 0.014, 8, 28), new THREE.MeshStandardMaterial({ color: 0x0f0f0f, roughness: 0.85 }));
      rubberRing.rotation.x = Math.PI / 2; rubberRing.position.y = 0.035; bodyGroup.add(rubberRing);

      const chromeRim = new THREE.Mesh(new THREE.TorusGeometry(R * 0.91, 0.008, 8, 28), new THREE.MeshStandardMaterial({ color: 0xd4d4d8, metalness: 0.9, roughness: 0.18 }));
      chromeRim.rotation.x = Math.PI / 2; chromeRim.position.y = H + 0.003; bodyGroup.add(chromeRim);

      const lidMat = new THREE.MeshStandardMaterial({ map: makeLidTexture(skin.color || '#181818', skin.pattern || 'vortex'), metalness: 0.35, roughness: 0.16 });
      const lidMesh = new THREE.Mesh(new THREE.CylinderGeometry(R * 0.90, R * 0.90, 0.01, 28), lidMat);
      lidMesh.position.y = H + 0.002; bodyGroup.add(lidMesh);

      const ledMat = new THREE.MeshStandardMaterial({ color: 0x60a5fa, emissive: 0x3b82f6, emissiveIntensity: 1.4 });
      const ledRing = new THREE.Mesh(new THREE.TorusGeometry(0.036, 0.006, 8, 20), ledMat);
      ledRing.rotation.x = Math.PI / 2; ledRing.position.y = H + 0.01; bodyGroup.add(ledRing);
      const centerBtn = new THREE.Mesh(new THREE.CylinderGeometry(0.028, 0.028, 0.012, 16), new THREE.MeshStandardMaterial({ color: 0x111111, metalness: 0.8, roughness: 0.2 }));
      centerBtn.position.y = H + 0.008; bodyGroup.add(centerBtn);

      const sensor = new THREE.Mesh(new THREE.BoxGeometry(0.03, 0.05, 0.13), new THREE.MeshStandardMaterial({ color: 0x050505, metalness: 0.9, roughness: 0.1 }));
      sensor.position.set(R * 0.97, 0.065, 0); bodyGroup.add(sensor);

      const brushes = [];
      const brushMat = new THREE.MeshStandardMaterial({ color: 0xa1a1aa });
      for (const side of [-1, 1]) {
        const bg = new THREE.Group();
        bg.position.set(R * 0.72, 0.014, side * R * 0.68);
        bg.add(new THREE.Mesh(new THREE.CylinderGeometry(0.018, 0.018, 0.015, 8), chassisMat));
        for (let b = 0; b < 3; b++) {
          const bristle = new THREE.Mesh(new THREE.BoxGeometry(0.115, 0.008, 0.012), brushMat);
          const ang = (b * Math.PI * 2) / 3;
          bristle.rotation.y = ang;
          bristle.position.set(Math.cos(ang) * 0.05, 0, -Math.sin(ang) * 0.05);
          bg.add(bristle);
        }
        bodyGroup.add(bg); brushes.push(bg);
      }

      const hatGroup = new THREE.Group();
      hatGroup.position.y = H + 0.005;
      bodyGroup.add(hatGroup);
      let propellerMesh = null, sirenPivot = null, bunnyEars = [], ufoOrb = null;

      const h = skin.hat;
      if (h === 'crown') {
        const gold = new THREE.MeshStandardMaterial({ color: 0xfacc15, metalness: 0.9, roughness: 0.18 });
        const velvet = new THREE.MeshStandardMaterial({ color: 0x991b1b, roughness: 0.9 });
        const base = new THREE.Mesh(new THREE.CylinderGeometry(0.125, 0.11, 0.045, 20), gold); base.position.y = 0.024; hatGroup.add(base);
        const cushion = new THREE.Mesh(new THREE.SphereGeometry(0.105, 14, 10, 0, Math.PI * 2, 0, Math.PI / 2), velvet); cushion.position.y = 0.03; hatGroup.add(cushion);
        for (let k = 0; k < 6; k++) {
          const ang = (k / 6) * Math.PI * 2;
          const sp = new THREE.Mesh(new THREE.ConeGeometry(0.024, 0.075, 6), gold); sp.position.set(Math.cos(ang) * 0.11, 0.075, Math.sin(ang) * 0.11); hatGroup.add(sp);
          const gem = new THREE.Mesh(new THREE.SphereGeometry(0.016, 8, 8), new THREE.MeshStandardMaterial({ color: k % 2 === 0 ? 0xef4444 : 0x3b82f6, emissive: k % 2 === 0 ? 0x7f1d1d : 0x1e3a8a }));
          gem.position.set(Math.cos(ang) * 0.11, 0.115, Math.sin(ang) * 0.11); hatGroup.add(gem);
        }
      } else if (h === 'siren') {
        const base = new THREE.Mesh(new THREE.CylinderGeometry(0.09, 0.10, 0.035, 16), new THREE.MeshStandardMaterial({ color: 0x18181b, metalness: 0.7 }));
        base.position.y = 0.018; hatGroup.add(base);
        sirenPivot = new THREE.Group(); sirenPivot.position.y = 0.075; hatGroup.add(sirenPivot);
        const redDome = new THREE.Mesh(new THREE.SphereGeometry(0.055, 12, 10), new THREE.MeshStandardMaterial({ color: 0xef4444, emissive: 0xdc2626, emissiveIntensity: 1.8 }));
        redDome.position.z = 0.03; sirenPivot.add(redDome);
        const blueDome = new THREE.Mesh(new THREE.SphereGeometry(0.055, 12, 10), new THREE.MeshStandardMaterial({ color: 0x3b82f6, emissive: 0x2563eb, emissiveIntensity: 1.8 }));
        blueDome.position.z = -0.03; sirenPivot.add(blueDome);
      } else if (h === 'bunny') {
        const white = new THREE.MeshStandardMaterial({ color: 0xfafafa, roughness: 0.85 });
        const pink = new THREE.MeshStandardMaterial({ color: 0xf472b6, roughness: 0.7 });
        for (const sz of [-0.065, 0.065]) {
          const earG = new THREE.Group(); earG.position.set(0, 0.01, sz);
          const outer = new THREE.Mesh(new THREE.CylinderGeometry(0.032, 0.036, 0.21, 12), white);
          outer.position.y = 0.11; outer.scale.x = 0.55; earG.add(outer);
          const inner = new THREE.Mesh(new THREE.CylinderGeometry(0.018, 0.02, 0.15, 10), pink);
          inner.position.set(0.012, 0.11, 0); inner.scale.x = 0.4; earG.add(inner);
          hatGroup.add(earG); bunnyEars.push({ earG, side: sz });
        }
      } else if (h === 'ufo') {
        const metal = new THREE.MeshStandardMaterial({ color: 0xd4d4d8, metalness: 0.85 });
        const stalk = new THREE.Mesh(new THREE.CylinderGeometry(0.012, 0.016, 0.14, 8), metal); stalk.position.y = 0.07; hatGroup.add(stalk);
        const dish = new THREE.Mesh(new THREE.CylinderGeometry(0.11, 0.05, 0.03, 16), metal); dish.position.y = 0.02; hatGroup.add(dish);
        ufoOrb = new THREE.Mesh(new THREE.SphereGeometry(0.042, 12, 12), new THREE.MeshStandardMaterial({ color: 0x22c55e, emissive: 0x16a34a, emissiveIntensity: 1.6 }));
        ufoOrb.position.y = 0.16; hatGroup.add(ufoOrb);
      } else if (h === 'cap') {
        const cloth = new THREE.MeshStandardMaterial({ color: 0xdc2626, roughness: 0.75 });
        const darkRed = new THREE.MeshStandardMaterial({ color: 0x991b1b, roughness: 0.7 });
        const dome = new THREE.Mesh(new THREE.SphereGeometry(0.135, 18, 12, 0, Math.PI * 2, 0, Math.PI / 2), cloth); dome.scale.set(1.08, 0.9, 1.0); hatGroup.add(dome);
        const btn = new THREE.Mesh(new THREE.SphereGeometry(0.018, 8, 8), darkRed); btn.position.y = 0.122; hatGroup.add(btn);
        const visor = new THREE.Mesh(new THREE.CylinderGeometry(0.13, 0.145, 0.016, 16, 1, false, -Math.PI * 0.42, Math.PI * 0.84), darkRed);
        visor.position.set(0.06, 0.008, 0); visor.rotation.y = Math.PI / 2; visor.rotation.x = 0.08; hatGroup.add(visor);
      } else if (h === 'tophat') {
        const blk = new THREE.MeshStandardMaterial({ color: 0x141414, roughness: 0.45 });
        const brim = new THREE.Mesh(new THREE.CylinderGeometry(0.175, 0.185, 0.014, 24), blk); brim.position.y = 0.008; hatGroup.add(brim);
        const crown = new THREE.Mesh(new THREE.CylinderGeometry(0.125, 0.105, 0.17, 20), blk); crown.position.y = 0.095; hatGroup.add(crown);
        const band = new THREE.Mesh(new THREE.CylinderGeometry(0.112, 0.108, 0.032, 20), new THREE.MeshStandardMaterial({ color: 0xb91c1c, roughness: 0.3 })); band.position.y = 0.035; hatGroup.add(band);
        const buckle = new THREE.Mesh(new THREE.BoxGeometry(0.015, 0.038, 0.045), new THREE.MeshStandardMaterial({ color: 0xfacc15, metalness: 0.9 })); buckle.position.set(0.11, 0.035, 0); hatGroup.add(buckle);
      } else if (h === 'headphones') {
        const padMat = new THREE.MeshStandardMaterial({ color: 0x18181b, roughness: 0.8 });
        const metal = new THREE.MeshStandardMaterial({ color: 0xd4d4d8, metalness: 0.85, roughness: 0.2 });
        const glow = new THREE.MeshStandardMaterial({ color: 0x38bdf8, emissive: 0x0284c7, emissiveIntensity: 1.0 });
        const arch = new THREE.Mesh(new THREE.TorusGeometry(0.215, 0.018, 8, 22, Math.PI), padMat); arch.rotation.y = Math.PI / 2; arch.position.y = -0.02; hatGroup.add(arch);
        for (const sz of [-0.225, 0.225]) {
          const cup = new THREE.Mesh(new THREE.CylinderGeometry(0.068, 0.068, 0.045, 14), metal); cup.rotation.x = Math.PI / 2; cup.position.set(0, -0.02, sz); hatGroup.add(cup);
          const ring = new THREE.Mesh(new THREE.TorusGeometry(0.045, 0.007, 6, 14), glow); ring.position.set(0, -0.02, sz + (sz > 0 ? 0.025 : -0.025)); hatGroup.add(ring);
        }
        const micArm = new THREE.Mesh(new THREE.CylinderGeometry(0.007, 0.007, 0.16, 6), metal); micArm.rotation.z = Math.PI / 2; micArm.position.set(0.09, -0.04, 0.21); hatGroup.add(micArm);
      } else if (h === 'viking') {
        const steel = new THREE.MeshStandardMaterial({ color: 0x9ca3af, metalness: 0.85, roughness: 0.25 });
        const rim = new THREE.MeshStandardMaterial({ color: 0xd97706, metalness: 0.8, roughness: 0.3 });
        const ivory = new THREE.MeshStandardMaterial({ color: 0xfef3c7, roughness: 0.4 });
        hatGroup.add(new THREE.Mesh(new THREE.SphereGeometry(0.145, 16, 12, 0, Math.PI * 2, 0, Math.PI / 2), steel));
        const band = new THREE.Mesh(new THREE.TorusGeometry(0.145, 0.014, 8, 20), rim); band.rotation.x = Math.PI / 2; band.position.y = 0.01; hatGroup.add(band);
        for (const sz of [-1, 1]) {
          const h1 = new THREE.Mesh(new THREE.ConeGeometry(0.032, 0.13, 10), ivory); h1.position.set(0, 0.08, sz * 0.15); h1.rotation.x = sz * 0.65; hatGroup.add(h1);
          const h2 = new THREE.Mesh(new THREE.ConeGeometry(0.02, 0.09, 8), ivory); h2.position.set(0, 0.145, sz * 0.205); h2.rotation.x = sz * 0.2; hatGroup.add(h2);
        }
      } else if (h === 'wizard') {
        const cloth = new THREE.MeshStandardMaterial({ color: 0x4c1d95, roughness: 0.8 });
        const brim = new THREE.Mesh(new THREE.CylinderGeometry(0.20, 0.21, 0.012, 22), cloth); brim.position.y = 0.008; hatGroup.add(brim);
        const c1 = new THREE.Mesh(new THREE.CylinderGeometry(0.065, 0.125, 0.13, 16), cloth); c1.position.y = 0.075; hatGroup.add(c1);
        const c2 = new THREE.Mesh(new THREE.ConeGeometry(0.065, 0.13, 14), cloth); c2.position.set(-0.02, 0.19, 0); c2.rotation.z = 0.28; hatGroup.add(c2);
        const belt = new THREE.Mesh(new THREE.CylinderGeometry(0.122, 0.126, 0.025, 16), new THREE.MeshStandardMaterial({ color: 0x18181b })); belt.position.y = 0.025; hatGroup.add(belt);
      } else if (h === 'beanie') {
        const knit = new THREE.MeshStandardMaterial({ color: 0x16a34a, roughness: 0.95 });
        const cuff = new THREE.Mesh(new THREE.TorusGeometry(0.125, 0.028, 8, 20), new THREE.MeshStandardMaterial({ color: 0x14532d, roughness: 0.95 })); cuff.rotation.x = Math.PI / 2; cuff.position.y = 0.02; hatGroup.add(cuff);
        const dome = new THREE.Mesh(new THREE.SphereGeometry(0.13, 14, 10, 0, Math.PI * 2, 0, Math.PI / 2), knit); dome.scale.y = 1.15; dome.position.y = 0.02; hatGroup.add(dome);
        const pom = new THREE.Mesh(new THREE.SphereGeometry(0.045, 10, 10), new THREE.MeshStandardMaterial({ color: 0xfafafa, roughness: 0.95 })); pom.position.y = 0.175; hatGroup.add(pom);
      } else if (h === 'propeller') {
        const blue = new THREE.MeshStandardMaterial({ color: 0x2563eb, roughness: 0.6 });
        hatGroup.add(new THREE.Mesh(new THREE.SphereGeometry(0.125, 14, 10, 0, Math.PI * 2, 0, Math.PI / 2), blue));
        const shaft = new THREE.Mesh(new THREE.CylinderGeometry(0.012, 0.012, 0.045, 8), new THREE.MeshStandardMaterial({ color: 0xd4d4d8, metalness: 0.8 })); shaft.position.y = 0.14; hatGroup.add(shaft);
        propellerMesh = new THREE.Group(); propellerMesh.position.y = 0.16;
        const bladeMat = new THREE.MeshStandardMaterial({ color: 0xfacc15, metalness: 0.3 });
        const b1 = new THREE.Mesh(new THREE.BoxGeometry(0.28, 0.01, 0.038), bladeMat); b1.rotation.x = 0.2; propellerMesh.add(b1);
        const b2 = new THREE.Mesh(new THREE.BoxGeometry(0.038, 0.01, 0.28), bladeMat); b2.rotation.z = 0.2; propellerMesh.add(b2);
        hatGroup.add(propellerMesh);
      } else if (h === 'halo') {
        const halo = new THREE.Mesh(new THREE.TorusGeometry(0.13, 0.018, 10, 24), new THREE.MeshStandardMaterial({ color: 0xfde047, emissive: 0xfacc15, emissiveIntensity: 1.2 }));
        halo.rotation.x = Math.PI / 2; halo.position.y = 0.145; hatGroup.add(halo);
        const wingMat = new THREE.MeshStandardMaterial({ color: 0xffffff, emissive: 0x52525b, roughness: 0.4 });
        for (const sz of [-1, 1]) {
          const w = new THREE.Mesh(new THREE.BoxGeometry(0.07, 0.015, 0.14), wingMat);
          w.position.set(-0.04, 0.04, sz * 0.20); w.rotation.x = sz * 0.35; w.rotation.y = sz * 0.3; hatGroup.add(w);
        }
      }

      const glGroup = new THREE.Group();
      glGroup.position.set(R + 0.028, H * 0.60, 0);
      bodyGroup.add(glGroup);
      let googlyPupils = [], hypnoDiscs = [], laserBeams = [], angryBrows = [], pulseHearts = [];

      const g = skin.glasses;
      if (g !== 'none' && g !== 'cyber') {
        const templeMat = new THREE.MeshStandardMaterial({ color: 0x18181b, metalness: 0.6 });
        for (const sz of [-0.14, 0.14]) {
          const arm = new THREE.Mesh(new THREE.BoxGeometry(0.18, 0.012, 0.012), templeMat);
          arm.position.set(-0.10, 0.01, sz); arm.rotation.y = sz > 0 ? -0.35 : 0.35; glGroup.add(arm);
        }
      }

      if (g === 'googly') {
        for (const sz of [-0.065, 0.065]) {
          const eye = new THREE.Mesh(new THREE.SphereGeometry(0.054, 12, 12), new THREE.MeshStandardMaterial({ color: 0xffffff, roughness: 0.2 })); eye.position.set(0, 0, sz); glGroup.add(eye);
          const pup = new THREE.Mesh(new THREE.SphereGeometry(0.025, 8, 8), new THREE.MeshStandardMaterial({ color: 0x050505 })); pup.position.set(0.040, 0, sz); glGroup.add(pup);
          googlyPupils.push({ mesh: pup, baseZ: sz });
        }
      } else if (g === 'hypno') {
        const hMat = new THREE.MeshBasicMaterial({ map: HYPNO_TEX });
        for (const sz of [-0.065, 0.065]) {
          const rim = new THREE.Mesh(new THREE.TorusGeometry(0.052, 0.008, 6, 16), new THREE.MeshStandardMaterial({ color: 0x18181b })); rim.rotation.y = Math.PI / 2; rim.position.set(0, 0, sz); glGroup.add(rim);
          const disc = new THREE.Mesh(new THREE.CircleGeometry(0.050, 16), hMat); disc.rotation.y = Math.PI / 2; disc.position.set(0.005, 0, sz); glGroup.add(disc);
          hypnoDiscs.push({ mesh: disc, dir: sz > 0 ? 1 : -1 });
        }
      } else if (g === 'laser') {
        for (const sz of [-0.065, 0.065]) {
          const eye = new THREE.Mesh(new THREE.SphereGeometry(0.036, 10, 10), new THREE.MeshStandardMaterial({ color: 0xef4444, emissive: 0xdc2626, emissiveIntensity: 2.0 })); eye.position.set(0, 0, sz); glGroup.add(eye);
          const beam = new THREE.Mesh(new THREE.CylinderGeometry(0.01, 0.025, 0.55, 8), new THREE.MeshBasicMaterial({ color: 0xef4444, transparent: true, opacity: 0.72 }));
          beam.rotation.z = -Math.PI / 2; beam.position.set(0.28, 0, sz); glGroup.add(beam);
          laserBeams.push(beam);
        }
      } else if (g === 'angry') {
        for (const sz of [-0.065, 0.065]) {
          const eye = new THREE.Mesh(new THREE.SphereGeometry(0.044, 10, 10), new THREE.MeshStandardMaterial({ color: 0xffffff })); eye.position.set(0, 0, sz); glGroup.add(eye);
          const pup = new THREE.Mesh(new THREE.SphereGeometry(0.022, 8, 8), new THREE.MeshStandardMaterial({ color: 0xdc2626, emissive: 0x991b1b })); pup.position.set(0.032, 0, sz); glGroup.add(pup);
          const brow = new THREE.Mesh(new THREE.BoxGeometry(0.02, 0.022, 0.095), new THREE.MeshStandardMaterial({ color: 0x111111 }));
          brow.position.set(0.02, 0.055, sz); brow.rotation.x = sz > 0 ? -0.35 : 0.35; glGroup.add(brow);
          angryBrows.push({ mesh: brow, side: sz > 0 ? -1 : 1 });
        }
      } else if (g === 'cyber') {
        const visorGeo = new THREE.CylinderGeometry(R + 0.022, R + 0.022, 0.068, 24, 1, true, -Math.PI * 0.32, Math.PI * 0.64);
        const visorMat = new THREE.MeshStandardMaterial({ color: 0x06b6d4, emissive: 0x0891b2, emissiveIntensity: 1.4, transparent: true, opacity: 0.9, side: THREE.DoubleSide });
        const vis = new THREE.Mesh(visorGeo, visorMat); vis.position.set(-(R + 0.028), 0, 0); vis.rotation.y = Math.PI / 2; glGroup.add(vis);
      } else if (g === 'boss') {
        const blk = new THREE.MeshStandardMaterial({ color: 0x050505, roughness: 0.25 });
        const rim = new THREE.Mesh(new THREE.BoxGeometry(0.018, 0.05, 0.24), blk); rim.position.set(0, 0.015, 0); glGroup.add(rim);
        for (const sz of [-0.065, 0.065]) {
          const sq = new THREE.Mesh(new THREE.BoxGeometry(0.02, 0.055, 0.088), blk); sq.position.set(0, -0.005, sz); glGroup.add(sq);
          const shine = new THREE.Mesh(new THREE.BoxGeometry(0.022, 0.015, 0.022), new THREE.MeshBasicMaterial({ color: 0xffffff })); shine.position.set(0.002, 0.01, sz - 0.02); glGroup.add(shine);
        }
      } else if (g === 'clout') {
        const white = new THREE.MeshStandardMaterial({ color: 0xfafafa, roughness: 0.2 });
        const lens = new THREE.MeshStandardMaterial({ color: 0x111111, metalness: 0.7 });
        for (const sz of [-0.068, 0.068]) {
          const fr = new THREE.Mesh(new THREE.TorusGeometry(0.048, 0.014, 8, 16), white);
          fr.rotation.y = Math.PI / 2; fr.scale.set(1.2, 0.85, 1); fr.position.set(0, 0, sz); glGroup.add(fr);
          const l = new THREE.Mesh(new THREE.CylinderGeometry(0.042, 0.042, 0.008, 14), lens);
          l.rotation.z = Math.PI / 2; l.scale.set(0.85, 1, 1.15); l.position.set(0, 0, sz); glGroup.add(l);
        }
      } else if (g === 'topgun') {
        const gold = new THREE.MeshStandardMaterial({ color: 0xd4af37, metalness: 0.9, roughness: 0.2 });
        const lens = new THREE.MeshStandardMaterial({ color: 0x0f172a, metalness: 0.85, roughness: 0.1 });
        for (const sz of [-0.068, 0.068]) {
          const fr = new THREE.Mesh(new THREE.TorusGeometry(0.048, 0.007, 8, 16), gold); fr.rotation.y = Math.PI / 2; fr.position.set(0, 0, sz); glGroup.add(fr);
          const l = new THREE.Mesh(new THREE.CylinderGeometry(0.045, 0.045, 0.008, 14), lens); l.rotation.z = Math.PI / 2; l.position.set(0, 0, sz); glGroup.add(l);
        }
        const bar = new THREE.Mesh(new THREE.BoxGeometry(0.01, 0.008, 0.15), gold); bar.position.set(0, 0.04, 0); glGroup.add(bar);
      } else if (g === 'nerd') {
        const blk = new THREE.MeshStandardMaterial({ color: 0x09090b, roughness: 0.4 });
        const glass = new THREE.MeshStandardMaterial({ color: 0xe0f2fe, transparent: true, opacity: 0.6, roughness: 0.1 });
        for (const sz of [-0.068, 0.068]) {
          const f = new THREE.Mesh(new THREE.BoxGeometry(0.018, 0.072, 0.092), blk); f.position.set(0, 0, sz); glGroup.add(f);
          const l = new THREE.Mesh(new THREE.BoxGeometry(0.022, 0.052, 0.072), glass); l.position.set(0, 0, sz); glGroup.add(l);
        }
        const tape = new THREE.Mesh(new THREE.BoxGeometry(0.024, 0.026, 0.048), new THREE.MeshStandardMaterial({ color: 0xfafafa }));
        tape.position.set(0.002, 0.01, 0); glGroup.add(tape);
      } else if (g === 'heart') {
        const pink = new THREE.MeshStandardMaterial({ color: 0xf43f5e, emissive: 0x9f1239, emissiveIntensity: 0.6, roughness: 0.25 });
        for (const sz of [-0.065, 0.065]) {
          const hMesh = new THREE.Mesh(HEART_GEO, pink); hMesh.rotation.y = Math.PI / 2; hMesh.scale.set(1.35, 1.35, 1.35);
          hMesh.position.set(0, 0, sz); glGroup.add(hMesh); pulseHearts.push(hMesh);
        }
      } else if (g === 'star') {
        const gold = new THREE.MeshStandardMaterial({ color: 0xfacc15, metalness: 0.85, roughness: 0.2 });
        for (const sz of [-0.068, 0.068]) {
          const sMesh = new THREE.Mesh(STAR_GEO, gold); sMesh.rotation.y = Math.PI / 2; sMesh.scale.set(1.3, 1.3, 1.3);
          sMesh.position.set(0, 0, sz); glGroup.add(sMesh);
        }
      } else if (g === 'monocle') {
        const gold = new THREE.MeshStandardMaterial({ color: 0xfacc15, metalness: 0.9, roughness: 0.2 });
        const lens = new THREE.MeshStandardMaterial({ color: 0xe0f2fe, transparent: true, opacity: 0.45 });
        const ring = new THREE.Mesh(new THREE.TorusGeometry(0.052, 0.009, 8, 18), gold); ring.rotation.y = Math.PI / 2; ring.position.set(0.004, 0, 0.065); glGroup.add(ring);
        const l = new THREE.Mesh(new THREE.CylinderGeometry(0.048, 0.048, 0.006, 14), lens); l.rotation.z = Math.PI / 2; l.position.set(0.004, 0, 0.065); glGroup.add(l);
        const stache = new THREE.Mesh(new THREE.BoxGeometry(0.02, 0.022, 0.14), new THREE.MeshStandardMaterial({ color: 0x291a10 }));
        stache.position.set(0.005, -0.05, 0); glGroup.add(stache);
      }

      const turboRing = new THREE.Mesh(new THREE.TorusGeometry(R + 0.08, 0.022, 8, 24), new THREE.MeshBasicMaterial({ color: 0x38bdf8, transparent: true, opacity: 0.9 }));
      turboRing.rotation.x = Math.PI / 2; turboRing.position.y = 0.06; turboRing.visible = false; root.add(turboRing);

      if (nameText) root.add(makeLabelSprite(nameText));

      root.userData = {
        bodyGroup, brushes, propellerMesh, sirenPivot, bunnyEars, ufoOrb,
        googlyPupils, hypnoDiscs, laserBeams, angryBrows, pulseHearts, turboRing, ledMat
      };
      return root;
    }

    function animateVortexDetails(ud, nowMs) {
      if (ud.propellerMesh) ud.propellerMesh.rotation.y = nowMs * 0.03;
      if (ud.sirenPivot) ud.sirenPivot.rotation.y = nowMs * 0.018;
      if (ud.ufoOrb) ud.ufoOrb.position.y = 0.16 + Math.sin(nowMs * 0.008) * 0.02;
      ud.bunnyEars.forEach(be => { be.earG.rotation.z = Math.sin(nowMs * 0.008 + be.side * 10) * 0.16; });
      ud.brushes.forEach((b, idx) => { b.rotation.y = nowMs * 0.02 * (idx === 0 ? -1 : 1); });
      ud.googlyPupils.forEach(gp => { gp.mesh.position.z = gp.baseZ + Math.sin(nowMs * 0.014 + gp.baseZ * 10) * 0.014; });
      ud.hypnoDiscs.forEach(hd => { hd.mesh.rotation.x = nowMs * 0.012 * hd.dir; });
      ud.laserBeams.forEach(lb => { lb.material.opacity = 0.45 + Math.abs(Math.sin(nowMs * 0.02)) * 0.45; });
      ud.angryBrows.forEach(ab => { ab.mesh.position.y = 0.055 + Math.sin(nowMs * 0.02) * 0.006; });
      ud.pulseHearts.forEach(ph => { const s = 1.25 + Math.sin(nowMs * 0.01) * 0.18; ph.scale.set(s, s, s); });
    }

    function buildCustomizer() {
      const cg = document.getElementById('colorGrid');
      COLORS.forEach(c => {
        const d = document.createElement('div');
        d.className = 'color-dot' + (c.id === selectedSkin.color ? ' active' : '');
        d.style.background = c.id;
        d.onclick = () => {
          selectedSkin.color = c.id;
          cg.querySelectorAll('.color-dot').forEach(x => x.classList.remove('active'));
          d.classList.add('active'); rebuildPreviewModel();
        };
        cg.appendChild(d);
      });
      function buildChips(containerId, list, key) {
        const box = document.getElementById(containerId);
        list.forEach(item => {
          const b = document.createElement('button');
          b.className = 'chip' + (item.id === selectedSkin[key] ? ' active' : '');
          b.textContent = item.label;
          b.onclick = () => {
            selectedSkin[key] = item.id;
            box.querySelectorAll('.chip').forEach(x => x.classList.remove('active'));
            b.classList.add('active'); rebuildPreviewModel();
          };
          box.appendChild(b);
        });
      }
      buildChips('patternGrid', PATTERNS, 'pattern');
      buildChips('hatGrid', HATS, 'hat');
      buildChips('glassesGrid', GLASSES, 'glasses');
    }
    buildCustomizer();

    const prevCanvas = document.getElementById('previewCanvas');
    let prevRenderer = new THREE.WebGLRenderer({ canvas: prevCanvas, antialias: true, alpha: true });
    prevRenderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 1.5));
    prevRenderer.setSize(112, 112, false);
    const prevScene = new THREE.Scene();
    const prevCam = new THREE.PerspectiveCamera(36, 1, 0.1, 20);
    prevCam.position.set(0.72, 0.40, 0.62); prevCam.lookAt(0, 0.14, 0);
    prevScene.add(new THREE.HemisphereLight(0xffffff, 0x333333, 1.45));
    const prevDir = new THREE.DirectionalLight(0xffffff, 1.85); prevDir.position.set(2, 3, 2); prevScene.add(prevDir);

    let prevModel = null, prevManualYaw = 0, prevDragging = false, prevLastX = 0;
    const prevWrap = document.getElementById('previewWrap');
    prevWrap.addEventListener('pointerdown', (e) => { prevDragging = true; prevLastX = e.clientX; });
    window.addEventListener('pointermove', (e) => {
      if (!prevDragging) return;
      prevManualYaw += (e.clientX - prevLastX) * 0.015; prevLastX = e.clientX;
    });
    window.addEventListener('pointerup', () => { prevDragging = false; });

    function rebuildPreviewModel() {
      if (prevModel) prevScene.remove(prevModel);
      prevModel = buildVortex3D(selectedSkin, '');
      prevScene.add(prevModel);
    }
    rebuildPreviewModel();

    document.getElementById('btnRandom').onclick = () => {
      selectedSkin.color = COLORS[Math.floor(Math.random() * COLORS.length)].id;
      selectedSkin.pattern = PATTERNS[Math.floor(Math.random() * PATTERNS.length)].id;
      selectedSkin.hat = HATS[Math.floor(Math.random() * HATS.length)].id;
      selectedSkin.glasses = GLASSES[Math.floor(Math.random() * GLASSES.length)].id;
      document.querySelectorAll('#colorGrid .color-dot').forEach((el, i) => el.classList.toggle('active', COLORS[i].id === selectedSkin.color));
      document.querySelectorAll('#patternGrid .chip').forEach((el, i) => el.classList.toggle('active', PATTERNS[i].id === selectedSkin.pattern));
      document.querySelectorAll('#hatGrid .chip').forEach((el, i) => el.classList.toggle('active', HATS[i].id === selectedSkin.hat));
      document.querySelectorAll('#glassesGrid .chip').forEach((el, i) => el.classList.toggle('active', GLASSES[i].id === selectedSkin.glasses));
      rebuildPreviewModel();
    };

    // ================= STANJE IGRE (DELTA PROTOKOL IZ server.js!) =================
    let mapCfg = null, myId = null, myNid = null, isHost = false, camMode = 0;
    let latestState = { st: 0, t: 100, p: [], b: [] };
    const playerMetas = new Map(); // nid -> { nid, id, name, skin }
    const itemsMap = new Map();    // itemId -> [id, x, y, typeIdx]
    let scene, camera, renderer, roomBuilt = false, teacherMesh = null;
    const fadeZones = [], playerMeshes = new Map(), smoothPos = new Map(), itemPool = [], ballPool = [];
    const camTarget = { x: 0, z: 0, initialized: false };
    let lastKnownScore = null, lastSlowState = 0, lastTurboState = 0, lastHitState = 0;
    let lastTimerTxt = '', lastLbHtml = '', alertTimer = null, lastMetaReq = 0;

    const celebrateGroup = new THREE.Group();
    celebrateGroup.position.set(0, 100, 0);
    celebrateGroup.visible = false;
    let celebrationActive = false, winnerAnimations = [], champagneParticles = [], champagneBottles = [];

    function to3DX(x) { return (x - mapCfg.w / 2) * 0.01; }
    function to3DZ(y) { return (y - mapCfg.h / 2) * 0.01; }

    function showToast(msg, flashRed = false) {
      const el = document.getElementById('alertToast');
      el.textContent = msg; el.style.display = 'block';
      if (flashRed) {
        const fl = document.getElementById('hitFlash');
        fl.style.display = 'block';
        setTimeout(() => { fl.style.display = 'none'; }, 360);
      }
      clearTimeout(alertTimer);
      alertTimer = setTimeout(() => { el.style.display = 'none'; }, 1600);
    }

    function loadMetas(list) {
      if (!Array.isArray(list)) return;
      for (const m of list) playerMetas.set(m[0], { nid: m[0], id: m[1], name: m[2], skin: m[3] });
    }
    function syncAllItems(list) {
      itemsMap.clear();
      if (!Array.isArray(list)) return;
      for (const it of list) itemsMap.set(it[0], it);
    }

    function makeChampagneBottle() {
      const g = new THREE.Group();
      const bottlePts = [
        new THREE.Vector2(0, 0), new THREE.Vector2(0.065, 0), new THREE.Vector2(0.065, 0.20),
        new THREE.Vector2(0.025, 0.30), new THREE.Vector2(0.025, 0.40),
        new THREE.Vector2(0.032, 0.415), new THREE.Vector2(0, 0.415)
      ];
      g.add(new THREE.Mesh(new THREE.LatheGeometry(bottlePts, 16), new THREE.MeshStandardMaterial({ color: 0x14532d, metalness: 0.3, roughness: 0.15 })));
      const foil = new THREE.Mesh(new THREE.CylinderGeometry(0.027, 0.027, 0.11, 12), new THREE.MeshStandardMaterial({ color: 0xfacc15, metalness: 0.85, roughness: 0.25 }));
      foil.position.y = 0.35; g.add(foil);
      const label = new THREE.Mesh(new THREE.CylinderGeometry(0.067, 0.067, 0.09, 16), new THREE.MeshStandardMaterial({ color: 0xfef3c7, roughness: 0.5 }));
      label.position.y = 0.11; g.add(label);
      return g;
    }

    function buildCelebrationStage(top3) {
      while (celebrateGroup.children.length > 0) celebrateGroup.remove(celebrateGroup.children[0]);
      winnerAnimations = []; champagneParticles = []; champagneBottles = [];
      celebrateGroup.add(new THREE.HemisphereLight(0xffffff, 0x222222, 1.3));
      const spot = new THREE.DirectionalLight(0xfffbeb, 1.8); spot.position.set(2, 6, 4); celebrateGroup.add(spot);

      const stageFloor = new THREE.Mesh(new THREE.CylinderGeometry(3.2, 3.4, 0.18, 30), new THREE.MeshStandardMaterial({ color: 0x171717, metalness: 0.4, roughness: 0.4 }));
      stageFloor.position.y = -0.09; celebrateGroup.add(stageFloor);

      const specs = [
        { idx: 0, x: 0, h: 0.95, col: 0xeab308, medal: '🥇 1. MESTO' },
        { idx: 1, x: -1.15, h: 0.65, col: 0xd4d4d8, medal: '🥈 2. MESTO' },
        { idx: 2, x: 1.15, h: 0.45, col: 0xd97706, medal: '🥉 3. MESTO' }
      ];
      specs.forEach((sp) => {
        const entry = top3[sp.idx]; if (!entry) return;
        const ped = new THREE.Mesh(new THREE.BoxGeometry(0.95, sp.h, 0.95), new THREE.MeshStandardMaterial({ color: 0x262626, roughness: 0.5 }));
        ped.position.set(sp.x, sp.h / 2, 0); celebrateGroup.add(ped);
        const trim = new THREE.Mesh(new THREE.BoxGeometry(0.99, 0.08, 0.99), new THREE.MeshStandardMaterial({ color: sp.col, metalness: 0.85, roughness: 0.2 }));
        trim.position.set(sp.x, sp.h - 0.04, 0); celebrateGroup.add(trim);
        const medal = new THREE.Mesh(new THREE.CylinderGeometry(0.16, 0.16, 0.04, 20), new THREE.MeshStandardMaterial({ color: sp.col, metalness: 0.9, roughness: 0.2, emissive: sp.col, emissiveIntensity: 0.25 }));
        medal.rotation.x = Math.PI / 2; medal.position.set(sp.x, sp.h * 0.52, 0.48); celebrateGroup.add(medal);

        const robot = buildVortex3D(entry.skin, '');
        robot.position.set(sp.x, sp.h, 0); robot.userData.bodyGroup.rotation.y = -Math.PI / 2; celebrateGroup.add(robot);

        const lbl = makeLabelSprite(`${sp.medal}: ${entry.name}`, 'rgba(10,10,10,0.9)', '#ffffff', 1.55, 0.72);
        lbl.position.set(sp.x, sp.h + 0.75, 0); celebrateGroup.add(lbl);

        const bottle = makeChampagneBottle();
        bottle.position.set(sp.x + 0.34, sp.h + 0.06, 0.14); bottle.rotation.z = -0.35; bottle.rotation.x = 0.25;
        celebrateGroup.add(bottle);
        champagneBottles.push({ bottle, basePos: bottle.position.clone(), phase: sp.idx * 1.4 });
        winnerAnimations.push({ robot, baseY: sp.h, phase: sp.idx * 1.7, nozzle: new THREE.Vector3(sp.x + 0.47, sp.h + 0.44, 0.22) });
      });

      const pGeo = new THREE.SphereGeometry(0.028, 6, 6);
      const confettiGeo = new THREE.BoxGeometry(0.055, 0.015, 0.055);
      const colors = [0xfef08a, 0xffffff, 0xfacc15, 0x38bdf8, 0xf43f5e];
      for (let i = 0; i < 160; i++) {
        const isFoam = i % 3 !== 0;
        const m = new THREE.Mesh(isFoam ? pGeo : confettiGeo, new THREE.MeshBasicMaterial({ color: isFoam ? (i % 2 === 0 ? 0xffffff : 0xfef9c3) : colors[i % colors.length] }));
        const src = winnerAnimations[i % Math.max(1, winnerAnimations.length)];
        const p = { mesh: m, src: src ? src.nozzle : new THREE.Vector3(0, 1, 0), vx: (Math.random() - 0.5) * 1.6, vy: 1.8 + Math.random() * 2.4, vz: (Math.random() - 0.5) * 1.6, life: Math.random() };
        m.position.copy(p.src); celebrateGroup.add(m); champagneParticles.push(p);
      }
    }

    function updateRendererSize() {
      if (!renderer) return;
      const container = document.getElementById('gameContainer');
      const w = container.clientWidth || window.innerWidth;
      const h = container.clientHeight || window.innerHeight;
      renderer.setPixelRatio(isHost ? Math.min(window.devicePixelRatio || 1, 2) : Math.min(window.devicePixelRatio || 1, 1.5));
      camera.aspect = w / h;
      camera.fov = isHost ? 48 : 54;
      camera.updateProjectionMatrix();
      renderer.setSize(w, h);
    }

    function initMain3D() {
      if (renderer) return;
      const container = document.getElementById('gameContainer');
      scene = new THREE.Scene();
      scene.background = new THREE.Color(0x0b0b0c);
      scene.fog = new THREE.Fog(0x0b0b0c, 30, 62);
      scene.add(celebrateGroup);

      camera = new THREE.PerspectiveCamera(54, 1, 0.1, 80);
      renderer = new THREE.WebGLRenderer({ antialias: isHost, powerPreference: 'high-performance' });
      renderer.shadowMap.enabled = isHost;
      renderer.shadowMap.type = THREE.PCFSoftShadowMap;
      container.appendChild(renderer.domElement);
      updateRendererSize();

      scene.add(new THREE.HemisphereLight(0xf8fafc, 0x3b2f24, 1.05));
      const sun = new THREE.DirectionalLight(0xfffbeb, 1.25);
      sun.position.set(7, 18, 9);
      if (isHost) {
        sun.castShadow = true; sun.shadow.mapSize.set(1024, 1024);
        sun.shadow.camera.left = -20; sun.shadow.camera.right = 20;
        sun.shadow.camera.top = 15; sun.shadow.camera.bottom = -15;
      }
      scene.add(sun);

      window.addEventListener('resize', () => { updateRendererSize(); checkOrientation(); });
      if (mapCfg && !roomBuilt) build3DRoom();
    }

    function build3DRoom() {
      if (!scene || !mapCfg || roomBuilt) return;
      roomBuilt = true;
      const W = mapCfg.w * 0.01, H = mapCfg.h * 0.01;

      const floor = new THREE.Mesh(new THREE.PlaneGeometry(W, H), new THREE.MeshStandardMaterial({ map: makeWoodFloorTexture(), roughness: 0.62, metalness: 0.06 }));
      floor.rotation.x = -Math.PI / 2; floor.receiveShadow = true; scene.add(floor);

      const wallMat = new THREE.MeshStandardMaterial({ map: makeWallTexture(), roughness: 0.92 });
      const baseMat = new THREE.MeshStandardMaterial({ color: 0x4a2c11, roughness: 0.7 });
      const wallH = 2.7;
      [
        [W + 0.5, wallH, 0.25, 0, wallH / 2, -H / 2 - 0.12],
        [W + 0.5, 0.35, 0.25, 0, 0.175, H / 2 + 0.12],
        [0.25, wallH, H, -W / 2 - 0.12, wallH / 2, 0],
        [0.25, wallH, H, W / 2 + 0.12, wallH / 2, 0]
      ].forEach(([bw, bh, bd, bx, by, bz], idx) => {
        const m = new THREE.Mesh(new THREE.BoxGeometry(bw, bh, bd), wallMat);
        m.position.set(bx, by, bz); m.receiveShadow = true; scene.add(m);
        if (idx !== 1) {
          const trim = new THREE.Mesh(new THREE.BoxGeometry(bw === 0.25 ? 0.28 : bw, 0.16, bd === 0.25 ? 0.28 : bd), baseMat);
          trim.position.set(bx, 0.08, bz); scene.add(trim);
        }
      });

      const posterColors = [0x18181b, 0x1e3a8a];
      [-9, 9].forEach((px, i) => {
        const frame = new THREE.Mesh(new THREE.BoxGeometry(1.5, 1.0, 0.04), new THREE.MeshStandardMaterial({ color: 0x111111 }));
        frame.position.set(px, 1.65, -H / 2 + 0.03); scene.add(frame);
        const art = new THREE.Mesh(new THREE.PlaneGeometry(1.32, 0.82), new THREE.MeshStandardMaterial({ color: posterColors[i] }));
        art.position.set(px, 1.65, -H / 2 + 0.055); scene.add(art);
      });

      for (const rad of (mapCfg.radiators || [])) {
        const rx = to3DX(rad.x + rad.w / 2), rw = rad.w * 0.01;
        const winFrame = new THREE.Mesh(new THREE.BoxGeometry(rw + 0.9, 1.35, 0.06), new THREE.MeshStandardMaterial({ color: 0xf8fafc }));
        winFrame.position.set(rx, 1.65, -H / 2 + 0.02); scene.add(winFrame);
        const glass = new THREE.Mesh(new THREE.PlaneGeometry(rw + 0.7, 1.15), new THREE.MeshBasicMaterial({ color: 0xbae6fd }));
        glass.position.set(rx, 1.65, -H / 2 + 0.055); scene.add(glass);
        for (let f = -rw / 2; f <= rw / 2; f += 0.12) {
          const fin = new THREE.Mesh(new THREE.BoxGeometry(0.06, 0.62, 0.16), new THREE.MeshStandardMaterial({ color: 0xf1f5f9, roughness: 0.3 }));
          fin.position.set(rx + f, 0.36, -H / 2 + 0.11); scene.add(fin);
        }
      }

      const rg = mapCfg.rug;
      const rug = new THREE.Mesh(new THREE.BoxGeometry(rg.w * 0.01, 0.02, rg.h * 0.01), new THREE.MeshStandardMaterial({ map: makeRugTexture(), roughness: 0.96 }));
      rug.position.set(to3DX(rg.x + rg.w / 2), 0.01, to3DZ(rg.y + rg.h / 2)); rug.receiveShadow = true; scene.add(rug);

      teacherMesh = buildTeacher3D();
      teacherMesh.position.set(0, 0, 0);
      scene.add(teacherMesh);

      const woodMat = new THREE.MeshStandardMaterial({ color: 0x9a6b42, roughness: 0.62 });
      const darkWood = new THREE.MeshStandardMaterial({ color: 0x5c381b, roughness: 0.68 });
      const bookCols = [0xdc2626, 0x2563eb, 0xeab308, 0x16a34a, 0x9333ea];

      for (const s of mapCfg.solids) {
        if (s.type === 'table' || s.type === 'teacher') continue;
        const sw = s.w * 0.01, sd = s.h * 0.01, sx = to3DX(s.x + s.w / 2), sz = to3DZ(s.y + s.h / 2);
        if (s.type === 'wardrobe') {
          const body = new THREE.Mesh(new THREE.BoxGeometry(sw, 2.1, sd), darkWood);
          body.position.set(sx, 1.05, sz); body.castShadow = true; scene.add(body);
          for (const dz of [-sd * 0.22, sd * 0.22]) {
            const handle = new THREE.Mesh(new THREE.BoxGeometry(0.05, 0.25, 0.04), new THREE.MeshStandardMaterial({ color: 0xd4d4d8, metalness: 0.8 }));
            handle.position.set(sx + sw / 2 + 0.02, 1.1, sz + dz); scene.add(handle);
          }
        } else if (s.type === 'bookshelf') {
          const frame = new THREE.Mesh(new THREE.BoxGeometry(sw, 1.9, sd), woodMat);
          frame.position.set(sx, 0.95, sz); frame.castShadow = true; scene.add(frame);
          for (let b = 0; b < 8; b++) {
            const bk = new THREE.Mesh(new THREE.BoxGeometry(sw * 0.7, 0.26, 0.14), new THREE.MeshStandardMaterial({ color: bookCols[b % bookCols.length] }));
            bk.position.set(sx, 2.02, sz - sd * 0.35 + b * 0.26); scene.add(bk);
          }
        } else if (s.type === 'fridge') {
          const fr = new THREE.Mesh(new THREE.BoxGeometry(sw, 1.45, sd), new THREE.MeshStandardMaterial({ color: 0xd4d4d8, metalness: 0.45, roughness: 0.3 }));
          fr.position.set(sx, 0.725, sz); fr.castShadow = true; scene.add(fr);
          const hnd = new THREE.Mesh(new THREE.BoxGeometry(0.05, 0.35, 0.05), new THREE.MeshStandardMaterial({ color: 0x52525b, metalness: 0.8 }));
          hnd.position.set(sx - sw / 2 - 0.02, 0.95, sz + 0.2); scene.add(hnd);
        } else if (s.type === 'beanbag') {
          const bb = new THREE.Mesh(new THREE.SphereGeometry(sw * 0.48, 16, 12), new THREE.MeshStandardMaterial({ color: s.color || '#404040', roughness: 0.92 }));
          bb.scale.y = 0.62; bb.position.set(sx, 0.25, sz); bb.castShadow = true; scene.add(bb);
        } else if (s.type === 'plant') {
          const pot = new THREE.Mesh(new THREE.CylinderGeometry(0.28, 0.20, 0.36, 14), new THREE.MeshStandardMaterial({ color: 0xb45309, roughness: 0.8 }));
          pot.position.set(sx, 0.18, sz); pot.castShadow = true; scene.add(pot);
          const leafMat = new THREE.MeshStandardMaterial({ color: 0x15803d, roughness: 0.6 });
          for (let lf = 0; lf < 7; lf++) {
            const ang = (lf / 7) * Math.PI * 2;
            const leaf = new THREE.Mesh(new THREE.ConeGeometry(0.11, 0.48, 6), leafMat);
            leaf.position.set(sx + Math.cos(ang) * 0.16, 0.52, sz + Math.sin(ang) * 0.16);
            leaf.rotation.z = -Math.cos(ang) * 0.45; leaf.rotation.x = Math.sin(ang) * 0.45; scene.add(leaf);
          }
        }
      }

      const duvetTex = makeDuvetTexture();
      for (const b of mapCfg.underbeds) {
        const bw = b.w * 0.01, bd = b.h * 0.01, bx = to3DX(b.x + b.w / 2), bz = to3DZ(b.y + b.h / 2);
        for (const lx of [-bw / 2 + 0.14, bw / 2 - 0.14]) {
          for (const lz of [-bd / 2 + 0.14, bd / 2 - 0.14]) {
            const leg = new THREE.Mesh(new THREE.CylinderGeometry(0.06, 0.05, 0.34, 8), darkWood);
            leg.position.set(bx + lx, 0.17, bz + lz); scene.add(leg);
          }
        }
        const matDuvet = new THREE.MeshStandardMaterial({ map: duvetTex, roughness: 0.85, transparent: true, opacity: 1.0 });
        const matSheet = new THREE.MeshStandardMaterial({ color: 0xf1f5f9, roughness: 0.85, transparent: true, opacity: 1.0 });
        const matFrame = new THREE.MeshStandardMaterial({ color: 0x6b4423, roughness: 0.7, transparent: true, opacity: 1.0 });
        const frame = new THREE.Mesh(new THREE.BoxGeometry(bw, 0.12, bd), matFrame); frame.position.set(bx, 0.38, bz); scene.add(frame);
        const mattress = new THREE.Mesh(new THREE.BoxGeometry(bw - 0.12, 0.24, bd - 0.12), matDuvet);
        mattress.position.set(bx, 0.54, bz); mattress.castShadow = true; scene.add(mattress);
        const px = b.pillowSide === 'left' ? bx - bw / 2 + 0.52 : bx + bw / 2 - 0.52;
        const pillow = new THREE.Mesh(new THREE.SphereGeometry(0.32, 14, 10), matSheet);
        pillow.scale.set(0.85, 0.35, 1.8); pillow.position.set(px, 0.70, bz); scene.add(pillow);
        fadeZones.push({ raw: b, mats: [matDuvet, matSheet, matFrame], hostOp: 0.62 });
      }

      for (const d of (mapCfg.underdesks || [])) {
        const dw = d.w * 0.01, dd = d.h * 0.01, dx = to3DX(d.x + d.w / 2), dz = to3DZ(d.y + d.h / 2);
        for (const lx of [-dw / 2 + 0.12, dw / 2 - 0.12]) {
          for (const lz of [-dd / 2 + 0.12, dd / 2 - 0.12]) {
            const leg = new THREE.Mesh(new THREE.BoxGeometry(0.08, 0.76, 0.08), darkWood);
            leg.position.set(dx + lx, 0.38, dz + lz); scene.add(leg);
          }
        }
        const mTop = new THREE.MeshStandardMaterial({ color: 0xb48356, roughness: 0.55, transparent: true, opacity: 1.0 });
        const mLap = new THREE.MeshStandardMaterial({ color: 0x1f2937, transparent: true, opacity: 1.0 });
        const mScr = new THREE.MeshStandardMaterial({ color: 0x38bdf8, emissive: 0x0284c7, emissiveIntensity: 0.7, transparent: true, opacity: 1.0 });
        const mLamp = new THREE.MeshStandardMaterial({ color: 0xfef08a, emissive: 0xfacc15, emissiveIntensity: 0.9, transparent: true, opacity: 1.0 });
        const top = new THREE.Mesh(new THREE.BoxGeometry(dw, 0.09, dd), mTop); top.position.set(dx, 0.80, dz); top.castShadow = true; scene.add(top);
        const lapBase = new THREE.Mesh(new THREE.BoxGeometry(0.72, 0.03, 0.48), mLap); lapBase.position.set(dx, 0.86, dz + 0.1); scene.add(lapBase);
        const lapScr = new THREE.Mesh(new THREE.BoxGeometry(0.72, 0.45, 0.03), mScr); lapScr.position.set(dx, 1.08, dz - 0.12); lapScr.rotation.x = -0.15; scene.add(lapScr);
        const lamp = new THREE.Mesh(new THREE.ConeGeometry(0.14, 0.18, 12), mLamp); lamp.position.set(dx - dw / 2 + 0.45, 1.08, dz - 0.25); scene.add(lamp);
        fadeZones.push({ raw: d, mats: [mTop, mLap, mScr, mLamp], hostOp: 0.58 });
      }

      const matTex = makeDoormatTexture();
      for (const om of (mapCfg.undermats || [])) {
        const ow = om.w * 0.01, od = om.h * 0.01, ox = to3DX(om.x + om.w / 2), oz = to3DZ(om.y + om.h / 2);
        const mMat = new THREE.MeshStandardMaterial({ map: matTex, roughness: 0.95, transparent: true, opacity: 1.0 });
        const mesh = new THREE.Mesh(new THREE.BoxGeometry(ow, 0.05, od), mMat);
        mesh.position.set(ox, 0.16, oz); mesh.rotation.z = 0.04; scene.add(mesh);
        fadeZones.push({ raw: om, mats: [mMat], hostOp: 0.65 });
      }

      for (const h of mapCfg.hazards) {
        const hx = to3DX(h.x), hz = to3DZ(h.y);
        if (h.type === 'cable') {
          const coil = new THREE.Mesh(new THREE.TorusGeometry(0.22, 0.035, 8, 16), new THREE.MeshStandardMaterial({ color: 0x111827, roughness: 0.6 }));
          coil.rotation.x = Math.PI / 2; coil.position.set(hx, 0.035, hz); scene.add(coil);
        } else {
          const sock = new THREE.Mesh(new THREE.BoxGeometry(0.36, 0.07, 0.17), new THREE.MeshStandardMaterial({ color: 0xe5e7eb, roughness: 0.9 }));
          sock.rotation.y = 0.55; sock.position.set(hx, 0.035, hz); scene.add(sock);
        }
      }

      const dustGeo = new THREE.DodecahedronGeometry(0.11, 0);
      const paperGeo = new THREE.IcosahedronGeometry(0.13, 0);
      const crumbsGeo = new THREE.BoxGeometry(0.16, 0.06, 0.16);
      const goldGeo = new THREE.OctahedronGeometry(0.155, 0);
      const turboGeo = new THREE.TorusGeometry(0.15, 0.045, 8, 16);

      const dustMat = new THREE.MeshStandardMaterial({ color: 0xd4d4d8, roughness: 0.9 });
      const paperMat = new THREE.MeshStandardMaterial({ color: 0xf8fafc, roughness: 0.8 });
      const crumbsMat = new THREE.MeshStandardMaterial({ color: 0xf59e0b, roughness: 0.7 });
      const goldMat = new THREE.MeshStandardMaterial({ color: 0xfacc15, emissive: 0xca8a04, emissiveIntensity: 0.95, metalness: 0.7 });
      const turboMat = new THREE.MeshStandardMaterial({ color: 0x38bdf8, emissive: 0x0284c7, emissiveIntensity: 1.3 });

      for (let i = 0; i < 260; i++) {
        const g = new THREE.Group();
        const mDust = new THREE.Mesh(dustGeo, dustMat);
        const mPaper = new THREE.Mesh(paperGeo, paperMat);
        const mCrumbs = new THREE.Mesh(crumbsGeo, crumbsMat);
        const mGold = new THREE.Mesh(goldGeo, goldMat);
        const mTurbo = new THREE.Mesh(turboGeo, turboMat);
        mTurbo.rotation.x = Math.PI / 2;
        g.add(mDust, mPaper, mCrumbs, mGold, mTurbo);
        g.visible = false; scene.add(g);
        itemPool.push({ g, mDust, mPaper, mCrumbs, mGold, mTurbo });
      }

      const bGeo = new THREE.SphereGeometry(0.22, 14, 12);
      const bMat = new THREE.MeshStandardMaterial({ map: makeBasketballTex(), roughness: 0.65 });
      for (let i = 0; i < 16; i++) {
        const bm = new THREE.Mesh(bGeo, bMat);
        bm.castShadow = true; bm.visible = false; scene.add(bm); ballPool.push(bm);
      }
    }

    function checkOrientation() {
      const ov = document.getElementById('rotateOverlay');
      const inGame = document.getElementById('gameScreen').style.display === 'block';
      if (!isHost && inGame && window.innerHeight > window.innerWidth) {
        ov.style.display = 'flex';
      } else {
        ov.style.display = 'none';
        setTimeout(() => { window.scrollTo(0, 1); updateRendererSize(); }, 100);
      }
    }
    window.addEventListener('orientationchange', checkOrientation);

    function enterFullscreenAndLandscape() {
      const el = document.documentElement;
      const req = el.requestFullscreen || el.webkitRequestFullscreen || el.msRequestFullscreen;
      if (req) {
        try {
          const p = req.call(el);
          if (p && p.then) {
            p.then(() => {
              if (screen.orientation && screen.orientation.lock) screen.orientation.lock('landscape').catch(() => {});
              updateRendererSize();
            }).catch(() => {});
          }
        } catch (e) {}
      }
      if (screen.orientation && screen.orientation.lock) screen.orientation.lock('landscape').catch(() => {});
    }

    function enterGameScreen() {
      if (prevRenderer) { prevRenderer.dispose(); prevRenderer = null; }
      document.getElementById('lobby').style.display = 'none';
      document.getElementById('gameScreen').style.display = 'block';
      initMain3D();
      checkOrientation();
    }

    document.getElementById('btnJoin').onclick = () => {
      unlockAudio();
      enterFullscreenAndLandscape();
      socket.emit('joinPlayer', { name: document.getElementById('playerName').value, skin: selectedSkin });
    };
    document.getElementById('btnFullscreen').onclick = enterFullscreenAndLandscape;
    document.getElementById('btnSound').onclick = () => {
      unlockAudio(); soundOn = !soundOn;
      document.getElementById('btnSound').textContent = soundOn ? '🔊' : '🔇';
    };

    socket.on('joined', ({ id, nid }) => { myId = id; myNid = nid; isHost = false; enterGameScreen(); });
    socket.on('joinError', (msg) => alert(msg));

    if (new URLSearchParams(window.location.search).get('host') === '1') {
      setTimeout(() => {
        const pin = prompt('Unesi Host PIN (2026):', '');
        if (pin !== null) socket.emit('joinHost', pin);
      }, 250);
    }

    socket.on('hostVerified', (ok) => {
      if (!ok) return alert('Pogrešan PIN!');
      isHost = true;
      enterGameScreen();
      document.getElementById('joystickZone').style.display = 'none';
      document.getElementById('turboBtn').style.display = 'none';
      document.getElementById('btnCamToggle').style.display = 'none';
      document.getElementById('btnFullscreen').style.display = 'none';
      document.getElementById('hostControls').style.display = 'flex';
      updateRendererSize();
    });

    document.getElementById('btnHostStart').onclick = () => socket.emit('hostStart');
    document.getElementById('btnHostReset').onclick = () => socket.emit('hostReset');
    document.getElementById('btnCamToggle').onclick = () => { camMode = (camMode + 1) % 2; };

    function setGameplayUI(show) {
      const disp = show ? '' : 'none';
      document.getElementById('hudTop').style.display = show ? 'flex' : 'none';
      document.getElementById('liveBoard').style.display = disp;
      if (!isHost) {
        document.getElementById('joystickZone').style.display = show ? 'flex' : 'none';
        document.getElementById('turboBtn').style.display = show ? 'flex' : 'none';
      }
    }

    socket.on('mapInit', (data) => {
      mapCfg = data.map;
      latestState.st = data.state === 'lobby' ? 0 : (data.state === 'playing' ? 1 : 2);
      latestState.t = data.timeLeft;
      loadMetas(data.metas);
      syncAllItems(data.items);
      if (scene && !roomBuilt) build3DRoom();
    });

    socket.on('allMeta', (metas) => loadMetas(metas));
    socket.on('playerMeta', (m) => playerMetas.set(m[0], { nid: m[0], id: m[1], name: m[2], skin: m[3] }));
    socket.on('playerLeft', (nid) => {
      playerMetas.delete(nid);
      const mesh = playerMeshes.get(nid);
      if (mesh && scene) { scene.remove(mesh); playerMeshes.delete(nid); smoothPos.delete(nid); }
    });

    socket.on('roundStarted', (data) => {
      celebrationActive = false; celebrateGroup.visible = false;
      lastKnownScore = 0; lastHitState = 0;
      if (data?.items) syncAllItems(data.items);
      document.getElementById('celebrateUI').style.display = 'none';
      setGameplayUI(true); camTarget.initialized = false;
    });

    socket.on('roundReset', (data) => {
      celebrationActive = false; celebrateGroup.visible = false;
      lastKnownScore = 0; lastHitState = 0;
      if (data?.items) syncAllItems(data.items);
      document.getElementById('celebrateUI').style.display = 'none';
      setGameplayUI(true);
    });

    socket.on('roundEnded', ({ leaderboard }) => {
      const top3 = leaderboard.slice(0, 3);
      buildCelebrationStage(top3);
      celebrationActive = true; celebrateGroup.visible = true;
      setGameplayUI(false);
      document.getElementById('statusBanner').style.display = 'none';
      playTone(523, 784, 0.28, 'triangle', 0.15);
      buzz([60, 40, 120]);

      document.getElementById('celBadges').innerHTML = top3.map((e, i) => {
        const cls = i === 0 ? 'g1' : (i === 1 ? 'g2' : 'g3');
        const med = i === 0 ? '🥇' : (i === 1 ? '🥈' : '🥉');
        return `<div class="cel-badge ${cls}">${med} ${e.rank}. ${e.name} — ${e.score}p</div>`;
      }).join('');

      const myBox = document.getElementById('myResult');
      if (isHost) {
        myBox.textContent = `Ukupno takmičara u sobi: ${leaderboard.length}`;
      } else {
        const me = leaderboard.find(x => x.id === myId);
        myBox.textContent = me ? `Tvoj rezultat: ${me.rank}. mesto • ${me.score} poena` : 'Runda završena!';
      }
      document.getElementById('celebrateUI').style.display = 'flex';
    });

    socket.on('state', (st) => {
      latestState = st;

      if (st.rm) for (const id of st.rm) itemsMap.delete(id);
      if (st.add) for (const it of st.add) itemsMap.set(it[0], it);

      const tTxt = `${st.t}s`;
      if (tTxt !== lastTimerTxt) {
        lastTimerTxt = tTxt;
        document.getElementById('hudTimer').textContent = tTxt;
        document.getElementById('hudPlayers').textContent = `Igrači: ${st.p.length}`;
      }

      const banner = document.getElementById('statusBanner');
      if (st.st === 0 && !celebrationActive) {
        banner.style.display = 'block';
        banner.textContent = 'Zagrevanje — čekamo START na projektoru!';
      } else {
        banner.style.display = 'none';
      }

      // Provera nedostajucih meta podataka
      let missingMeta = false;
      for (const p of st.p) if (!playerMetas.has(p[0])) { missingMeta = true; break; }
      if (missingMeta && Date.now() - lastMetaReq > 1000) {
        lastMetaReq = Date.now();
        socket.emit('requestMeta');
      }

      const sorted = [...st.p].sort((a, b) => b[4] - a[4]);
      const lbHtml = sorted.slice(0, 5).map((p, i) => {
        const meta = playerMetas.get(p[0]);
        const name = meta ? meta.name : `#${p[0]}`;
        return `<div class="lb-row ${p[0] === myNid ? 'me' : ''}"><span>${i + 1}. ${name}</span><span>${p[4]}</span></div>`;
      }).join('');
      if (lbHtml !== lastLbHtml) {
        lastLbHtml = lbHtml;
        document.getElementById('lbList').innerHTML = lbHtml;
      }

      const me = st.p.find(p => p[0] === myNid);
      if (me) {
        const score = me[4], tc = me[5], flags = me[6];
        const isTurbo = (flags & 1) !== 0;
        const isSlow = (flags & 2) !== 0;
        const isHit = (flags & 4) !== 0;

        if (isHit && !lastHitState) {
          sfxHitBall();
          showToast('🏀 POGODIO TE RAZREDNI! -50 POENA!', true);
        } else if (lastKnownScore !== null && score > lastKnownScore) {
          sfxPickup(score - lastKnownScore >= 3);
        }
        lastHitState = isHit ? 1 : 0;
        lastKnownScore = score;
        document.getElementById('hudScore').textContent = `Poeni: ${score}`;

        if (isSlow && !lastSlowState) { sfxSlow(); showToast('Zapleo se u kabl/čarapu!', false); }
        lastSlowState = isSlow ? 1 : 0;

        if (isTurbo && !lastTurboState) sfxTurbo();
        lastTurboState = isTurbo ? 1 : 0;

        const tb = document.getElementById('turboBtn');
        const pct = document.getElementById('turboPct');
        if (isTurbo) { tb.classList.add('ready'); pct.textContent = 'AKTIVNO!'; }
        else if (tc >= 100) { tb.classList.add('ready'); pct.textContent = 'KLIKNI!'; }
        else { tb.classList.remove('ready'); pct.textContent = `${tc}%`; }
      }
    });

    let inputX = 0, inputY = 0, joyTouchId = null;
    const joyZone = document.getElementById('joystickZone');
    const joyKnob = document.getElementById('joystickKnob');

    function sendInput() { if (!isHost && myId) socket.emit('input', { dx: inputX, dy: inputY }); }
    function updateJoy(clientX, clientY) {
      const rect = joyZone.getBoundingClientRect();
      const cx = rect.left + rect.width / 2, cy = rect.top + rect.height / 2;
      const maxR = rect.width / 2 - 12;
      let dx = clientX - cx, dy = clientY - cy;
      const dist = Math.hypot(dx, dy);
      if (dist > maxR) { dx = (dx / dist) * maxR; dy = (dy / dist) * maxR; }
      joyKnob.style.transform = `translate(${dx}px, ${dy}px)`;
      inputX = dx / maxR; inputY = dy / maxR; sendInput();
    }
    joyZone.addEventListener('touchstart', (e) => {
      e.preventDefault();
      if (joyTouchId === null && e.changedTouches.length > 0) {
        joyTouchId = e.changedTouches[0].identifier;
        updateJoy(e.changedTouches[0].clientX, e.changedTouches[0].clientY);
      }
    }, { passive: false });
    window.addEventListener('touchmove', (e) => {
      if (joyTouchId === null) return;
      for (const t of e.changedTouches) if (t.identifier === joyTouchId) { updateJoy(t.clientX, t.clientY); break; }
    }, { passive: false });
    function resetJoy(e) {
      for (const t of e.changedTouches) if (t.identifier === joyTouchId) {
        joyTouchId = null; joyKnob.style.transform = 'translate(0,0)'; inputX = 0; inputY = 0; sendInput(); break;
      }
    }
    window.addEventListener('touchend', resetJoy);
    window.addEventListener('touchcancel', resetJoy);

    let mouseDown = false;
    joyZone.addEventListener('mousedown', (e) => { mouseDown = true; updateJoy(e.clientX, e.clientY); });
    window.addEventListener('mousemove', (e) => { if (mouseDown) updateJoy(e.clientX, e.clientY); });
    window.addEventListener('mouseup', () => {
      if (mouseDown) { mouseDown = false; joyKnob.style.transform = 'translate(0,0)'; inputX = 0; inputY = 0; sendInput(); }
    });

    const keys = new Set();
    function updateKeys() {
      let kx = 0, ky = 0;
      if (keys.has('ArrowLeft') || keys.has('KeyA')) kx -= 1;
      if (keys.has('ArrowRight') || keys.has('KeyD')) kx += 1;
      if (keys.has('ArrowUp') || keys.has('KeyW')) ky -= 1;
      if (keys.has('ArrowDown') || keys.has('KeyS')) ky += 1;
      inputX = kx; inputY = ky; sendInput();
    }
    window.addEventListener('keydown', (e) => {
      if (['ArrowLeft','ArrowRight','ArrowUp','ArrowDown','KeyA','KeyD','KeyW','KeyS'].includes(e.code)) { keys.add(e.code); updateKeys(); }
      if (e.code === 'Space') socket.emit('activateTurbo');
    });
    window.addEventListener('keyup', (e) => { if (keys.has(e.code)) { keys.delete(e.code); updateKeys(); } });
    document.getElementById('turboBtn').addEventListener('touchstart', (e) => { e.preventDefault(); socket.emit('activateTurbo'); }, { passive: false });
    document.getElementById('turboBtn').addEventListener('click', () => socket.emit('activateTurbo'));

    function lerpAngle(a, b, t) {
      let diff = ((b - a + Math.PI) % (Math.PI * 2)) - Math.PI;
      if (diff < -Math.PI) diff += Math.PI * 2;
      return a + diff * t;
    }

    let lastFrameMs = performance.now();
    function animate(nowMs) {
      requestAnimationFrame(animate);
      const dt = Math.min(0.05, Math.max(0.001, (nowMs - lastFrameMs) / 1000));
      lastFrameMs = nowMs;

      if (prevRenderer && prevModel && document.getElementById('lobby').style.display !== 'none') {
        const autoSpin = prevDragging ? 0 : nowMs * 0.0007;
        prevModel.userData.bodyGroup.rotation.y = autoSpin + prevManualYaw;
        animateVortexDetails(prevModel.userData, nowMs);
        prevRenderer.render(prevScene, prevCam);
        return;
      }

      if (!renderer || !scene || !mapCfg || document.getElementById('gameScreen').style.display !== 'block') return;

      if (celebrationActive) {
        const t = nowMs * 0.001;
        winnerAnimations.forEach((w) => {
          w.robot.position.y = w.baseY + Math.abs(Math.sin(t * 5.2 + w.phase)) * 0.24;
          w.robot.rotation.z = Math.sin(t * 7.5 + w.phase) * 0.14;
          animateVortexDetails(w.robot.userData, nowMs);
        });
        champagneBottles.forEach((cb) => {
          cb.bottle.position.y = cb.basePos.y + Math.abs(Math.sin(t * 8 + cb.phase)) * 0.06;
          cb.bottle.rotation.z = -0.35 + Math.sin(t * 10 + cb.phase) * 0.08;
        });
        for (const cp of champagneParticles) {
          cp.life += dt * 0.95;
          if (cp.life >= 1) {
            cp.life = 0; cp.mesh.position.copy(cp.src);
            cp.vx = (Math.random() - 0.5) * 1.4; cp.vy = 1.9 + Math.random() * 2.2; cp.vz = (Math.random() - 0.5) * 1.4;
          } else {
            cp.vy -= 4.8 * dt;
            cp.mesh.position.x += cp.vx * dt; cp.mesh.position.y += cp.vy * dt; cp.mesh.position.z += cp.vz * dt;
            cp.mesh.rotation.x += 5 * dt; cp.mesh.rotation.y += 4 * dt;
          }
        }
        camera.position.set(Math.sin(t * 0.35) * 0.45, 101.45, 4.1);
        camera.lookAt(0, 100.75, 0);
        renderer.render(scene, camera);
        return;
      }

      // Razredni animacija
      const balls = latestState.b || [];
      if (teacherMesh) {
        const t = nowMs * 0.001;
        if (balls.length > 0) {
          const b0 = balls[balls.length - 1];
          teacherMesh.userData.bodyPivot.rotation.y = Math.atan2(b0[2] || 0, b0[3] || 1);
          teacherMesh.userData.rightArm.rotation.x = -0.8 + Math.sin(t * 9) * 0.8;
          teacherMesh.userData.leftArm.rotation.x = 0.4 - Math.sin(t * 9) * 0.4;
        } else {
          teacherMesh.userData.bodyPivot.rotation.y = Math.sin(t * 0.9) * 1.2;
          teacherMesh.userData.rightArm.rotation.x = Math.sin(t * 3) * 0.3;
          teacherMesh.userData.leftArm.rotation.x = -Math.sin(t * 3) * 0.3;
        }
      }

      // Kosarkaske lopte
      for (let i = 0; i < ballPool.length; i++) {
        const bm = ballPool[i];
        if (i >= balls.length) { bm.visible = false; continue; }
        const b = balls[i];
        bm.visible = true;
        bm.position.set(to3DX(b[0]), 0.24 + Math.abs(Math.sin(nowMs * 0.012 + i)) * 0.32, to3DZ(b[1]));
        bm.rotation.x += 10 * dt; bm.rotation.z += 8 * dt;
      }

      // Igraci ([nid, x, y, a100, score, tc, flags])
      const pLerp = 1 - Math.exp(-15 * dt);
      const aliveNids = new Set();

      for (const p of latestState.p) {
        const nid = p[0], px = p[1], py = p[2], ang = p[3] / 100, flags = p[6];
        aliveNids.add(nid);

        const meta = playerMetas.get(nid);
        let mesh = playerMeshes.get(nid);
        if (!mesh && meta) {
          mesh = buildVortex3D(meta.skin, meta.name);
          scene.add(mesh); playerMeshes.set(nid, mesh);
        }
        if (!mesh) continue;

        let sp = smoothPos.get(nid);
        if (!sp) { sp = { x: px, y: py, rot: -ang }; smoothPos.set(nid, sp); }
        sp.x += (px - sp.x) * pLerp;
        sp.y += (py - sp.y) * pLerp;
        sp.rot = lerpAngle(sp.rot, -ang, pLerp);

        mesh.position.set(to3DX(sp.x), 0, to3DZ(sp.y));
        const ud = mesh.userData;
        ud.bodyGroup.rotation.y = sp.rot;
        const isTurbo = (flags & 1) !== 0, isSlow = (flags & 2) !== 0;
        ud.turboRing.visible = isTurbo;
        ud.turboRing.rotation.z = nowMs * 0.01;
        ud.ledMat.color.setHex(isTurbo ? 0x38bdf8 : (isSlow ? 0xef4444 : 0x60a5fa));
        ud.ledMat.emissive.setHex(isTurbo ? 0x38bdf8 : (isSlow ? 0xef4444 : 0x3b82f6));
        animateVortexDetails(ud, nowMs);
      }
      for (const [nid, mesh] of playerMeshes.entries()) {
        if (!aliveNids.has(nid)) { scene.remove(mesh); playerMeshes.delete(nid); smoothPos.delete(nid); }
      }

      // Predmeti iz itemsMap ([id, x, y, typeIdx])
      let idx = 0;
      for (const it of itemsMap.values()) {
        if (idx >= itemPool.length) break;
        const poolObj = itemPool[idx++];
        poolObj.g.visible = true;
        poolObj.g.position.set(to3DX(it[1]), 0.14 + Math.sin(nowMs * 0.005 + it[0]) * 0.04, to3DZ(it[2]));
        poolObj.g.rotation.y = nowMs * 0.003 + it[0];
        poolObj.mDust.visible = (it[3] === 0);
        poolObj.mPaper.visible = (it[3] === 1);
        poolObj.mCrumbs.visible = (it[3] === 2);
        poolObj.mGold.visible = (it[3] === 3);
        poolObj.mTurbo.visible = (it[3] === 4);
      }
      for (let i = idx; i < itemPool.length; i++) itemPool[i].g.visible = false;

      const mePos = smoothPos.get(myNid);
      for (const fz of fadeZones) {
        const r = fz.raw;
        const meUnder = mePos && mePos.x >= r.x - 26 && mePos.x <= r.x + r.w + 26 &&
                        mePos.y >= r.y - 26 && mePos.y <= r.y + r.h + 26;
        const targetOp = meUnder ? 0.24 : (isHost ? fz.hostOp : 0.98);
        fz.mats.forEach(m => { m.opacity += (targetOp - m.opacity) * 0.2; });
      }

      if (isHost) {
        const aspect = window.innerWidth / window.innerHeight;
        const distScale = aspect < 1.5 ? 1.22 : 1.0;
        camera.position.set(0, 21.5 * distScale, 19.5 * distScale);
        camera.lookAt(0, 0, 0.8);
      } else if (mePos) {
        const mx = to3DX(mePos.x), mz = to3DZ(mePos.y);
        if (!camTarget.initialized) { camTarget.x = mx; camTarget.z = mz; camTarget.initialized = true; }
        const cLerp = 1 - Math.exp(-9 * dt);
        camTarget.x += (mx - camTarget.x) * cLerp;
        camTarget.z += (mz - camTarget.z) * cLerp;

        const offY = camMode === 0 ? 5.2 : 8.4;
        const offZ = camMode === 0 ? 4.4 : 7.0;
        camera.position.set(camTarget.x, offY, camTarget.z + offZ);
        camera.lookAt(camTarget.x, 0.14, camTarget.z);
      } else {
        camera.position.set(0, 10, 10);
        camera.lookAt(0, 0, 0);
      }

      renderer.render(scene, camera);
    }
    requestAnimationFrame(animate);
  </script>
</body>
</html>
