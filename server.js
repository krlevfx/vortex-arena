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
const SHOCK_SPEED = 115;
const MAX_ITEMS = 240;

const ITEM_TYPE_IDX = { dust: 0, paper: 1, crumbs: 2, gold: 3, turbo: 4 };

const SOLIDS = [
  { x: 45, y: 740, w: 150, h: 440, type: 'wardrobe' },
  { x: 45, y: 1320, w: 150, h: 360, type: 'bookshelf' },
  { x: 3205, y: 540, w: 145, h: 145, type: 'fridge' },
  { x: 3205, y: 1620, w: 150, h: 320, type: 'bookshelf' },
  { x: 1655, y: 1155, w: 90, h: 90, type: 'teacher' },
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
let zaps = [];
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
      zapProgress: 0,
      turboUntil: 0,
      slowUntil: 0,
      slowCooldown: 0,
      hitUntil: 0,
      hitCooldown: 0,
      shockUntil: 0,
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

  // STRUJA NA 100 SKUPLJENIH POENA (-50% osobi ispred tebe!)
  socket.on('activateZap', () => {
    const p = players.get(socket.id);
    if (!p || gameState !== 'playing') return;
    const now = Date.now();
    if (p.zapProgress < 100) return;

    p.zapProgress = 0;
    const dirX = Math.cos(p.angle);
    const dirY = Math.sin(p.angle);
    const maxRange = 360;

    let bestTarget = null;
    let bestDist = Infinity;

    for (const other of players.values()) {
      if (other.id === p.id) continue;
      const dx = other.x - p.x;
      const dy = other.y - p.y;
      const dist = Math.hypot(dx, dy);
      if (dist > maxRange || dist === 0) continue;
      const dot = (dx / dist) * dirX + (dy / dist) * dirY;
      // Svoj siroki luk ispred robota (ili ako je bas blizu)
      if ((dot > 0.35 || dist < 110) && dist < bestDist) {
        bestDist = dist;
        bestTarget = other;
      }
    }

    if (bestTarget) {
      const lost = Math.floor(bestTarget.score * 0.5);
      bestTarget.score = Math.max(0, bestTarget.score - lost);
      bestTarget.shockUntil = now + 1100;
      zaps.push({ x1: p.x, y1: p.y, x2: bestTarget.x, y2: bestTarget.y, until: now + 380 });
      socket.emit('zapFeedback', { hit: true, name: bestTarget.name, lost });
    } else {
      zaps.push({
        x1: p.x, y1: p.y,
        x2: p.x + dirX * 260, y2: p.y + dirY * 260,
        until: now + 320
      });
      socket.emit('zapFeedback', { hit: false });
    }
  });

  socket.on('hostStart', () => {
    if (!socket.data.isHost) return;
    gameState = 'playing';
    timeLeft = ROUND_SECONDS;
    roundEndTime = Date.now() + ROUND_SECONDS * 1000;
    items = [];
    balls = [];
    zaps = [];
    lastBallThrow = Date.now();
    pendingAddedItems = [];
    pendingRemovedIds = [];
    refillItems(false);

    for (const p of players.values()) {
      const pos = getSafeSpawn();
      p.x = pos.x; p.y = pos.y;
      p.score = 0; p.turboCharge = 40; p.zapProgress = 0;
      p.turboUntil = 0; p.slowUntil = 0; p.slowCooldown = 0;
      p.hitUntil = 0; p.hitCooldown = 0; p.shockUntil = 0;
    }
    io.emit('roundStarted', { timeLeft: ROUND_SECONDS, items: items.map(packItem) });
  });

  socket.on('hostReset', () => {
    if (!socket.data.isHost) return;
    gameState = 'lobby';
    timeLeft = ROUND_SECONDS;
    items = [];
    balls = [];
    zaps = [];
    pendingAddedItems = [];
    pendingRemovedIds = [];
    refillItems(false);
    for (const p of players.values()) {
      p.score = 0; p.turboCharge = 45; p.zapProgress = 0;
      p.turboUntil = 0; p.slowUntil = 0; p.slowCooldown = 0;
      p.hitUntil = 0; p.hitCooldown = 0; p.shockUntil = 0;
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

const DT = 0.04;
setInterval(() => {
  const now = Date.now();

  if (gameState === 'playing') {
    timeLeft = Math.max(0, (roundEndTime - now) / 1000);
    if (timeLeft <= 0) {
      gameState = 'ended';
      balls = [];
      zaps = [];
      io.emit('roundEnded', { leaderboard: getLeaderboard() });
    }
  }

  zaps = zaps.filter((z) => now < z.until);
  const pArr = Array.from(players.values());

  for (const p of pArr) {
    const isShocked = now < p.shockUntil;
    const isTurbo = !isShocked && now < p.turboUntil;
    const isSlow = !isTurbo && now < p.slowUntil;
    const speed = isShocked ? SHOCK_SPEED : (isTurbo ? TURBO_SPEED : (isSlow ? SLOW_SPEED : BASE_SPEED));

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
        if (gameState === 'playing') {
          p.score += it.pts;
          p.zapProgress = Math.min(100, p.zapProgress + it.pts);
        }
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
      (now < p.turboUntil ? 1 : 0) |
      (now < p.slowUntil ? 2 : 0) |
      (now < p.hitUntil ? 4 : 0) |
      (now < p.shockUntil ? 8 : 0),
      Math.round(p.zapProgress)
    ])
  };
  if (balls.length > 0) {
    payload.b = balls.map((b) => [Math.round(b.x), Math.round(b.y), Math.round(b.vx), Math.round(b.vy)]);
  }
  if (zaps.length > 0) {
    payload.z = zaps.map((z) => [Math.round(z.x1), Math.round(z.y1), Math.round(z.x2), Math.round(z.y2)]);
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
