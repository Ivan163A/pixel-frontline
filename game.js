"use strict";
/* Pixel Frontline v2 - pixel-art real-time grand strategy */
(function () {
const $ = id => document.getElementById(id);
const W = 160, H = 100;
const FAC = [
  { b: [63, 116, 200], l: "#aac0ff", n: ["藍", "Blue"] }, { b: [221, 90, 58], l: "#ffb3a7", n: ["紅", "Red"] },
  { b: [63, 158, 85], l: "#b4ebb9", n: ["綠", "Green"] }, { b: [217, 180, 58], l: "#f7e9a0", n: ["黃", "Yellow"] },
  { b: [150, 90, 190], l: "#dcc0f5", n: ["紫", "Purple"] }, { b: [50, 160, 170], l: "#b0e8ee", n: ["青", "Teal"] },
  { b: [226, 140, 50], l: "#ffd6a0", n: ["橙", "Orange"] }, { b: [200, 90, 140], l: "#f5bcd6", n: ["粉", "Pink"] } ];
const NEUT = [176, 168, 132], SEA = [29, 53, 87], INK = "#101216";
const rgb = b => `rgb(${b[0]},${b[1]},${b[2]})`;
let lang = localStorage.pf_lang || ((navigator.language || "").startsWith("zh") ? "zh" : "en");
const L = (zh, en) => lang === "zh" ? zh : en;
const fname = f => FAC[f].n[lang === "zh" ? 0 : 1];
const STANCE = [{ ratio: 1.8, fr: .45 }, { ratio: 1.3, fr: .65 }, { ratio: 1.0, fr: .85 }, { ratio: 1.0, fr: .97 }];
const stName = i => [L("謹慎", "Careful"), L("平衡", "Balanced"), L("激進", "Aggressive"), L("矛頭", "Spearhead")][i];
const COST = { rec: 20, fort: 60, depot: 60, fact: 80 };

/* ---------- utils ---------- */
function rng(seed) { return function () { seed |= 0; seed = seed + 0x6D2B79F5 | 0; let x = Math.imul(seed ^ seed >>> 15, 1 | seed);
  x = x + Math.imul(x ^ x >>> 7, 61 | x) ^ x; return ((x ^ x >>> 14) >>> 0) / 4294967296; }; }
function hash(x, y, s) { let h = Math.imul(x * 374761393 + y * 668265263 + s * 982451653, 1274126177); h ^= h >>> 13; return ((Math.imul(h, 1103515245) >>> 8) & 1023) / 1023; }
function vnoise(x, y, s) { const xi = Math.floor(x), yi = Math.floor(y), fx = x - xi, fy = y - yi;
  const u = fx * fx * (3 - 2 * fx), v = fy * fy * (3 - 2 * fy);
  const a = hash(xi, yi, s), b = hash(xi + 1, yi, s), c = hash(xi, yi + 1, s), d = hash(xi + 1, yi + 1, s);
  return a + (b - a) * u + (c - a) * v + (a - b - c + d) * u * v; }
class Heap { constructor() { this.a = []; }
  push(p, v) { const a = this.a; a.push([p, v]); let i = a.length - 1; while (i) { const q = (i - 1) >> 1; if (a[q][0] <= a[i][0]) break; [a[q], a[i]] = [a[i], a[q]]; i = q; } }
  pop() { const a = this.a, top = a[0], last = a.pop(); if (a.length) { a[0] = last; let i = 0; for (;;) { let l = 2 * i + 1, r = l + 1, m = i;
    if (l < a.length && a[l][0] < a[m][0]) m = l; if (r < a.length && a[r][0] < a[m][0]) m = r; if (m === i) break; [a[m], a[i]] = [a[i], a[m]]; i = m; } } return top; }
  get size() { return this.a.length; } }

/* ---------- map generation ---------- */
function genMap(seed, N) {
  const R = rng(seed), ns = seed & 0xffff;
  const val = new Float32Array(W * H);
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const n = vnoise(x * .045, y * .045, ns) * .6 + vnoise(x * .11, y * .11, ns + 1) * .3 + vnoise(x * .24, y * .24, ns + 2) * .1;
    const d = Math.hypot((x - W / 2) / (W / 2), (y - H / 2) / (H / 2));
    val[y * W + x] = n - d * .5; }
  const sorted = Float32Array.from(val).sort(), thr = sorted[Math.floor(W * H * 0.36)];
  const land = new Uint8Array(W * H); for (let i = 0; i < W * H; i++) land[i] = val[i] > thr ? 1 : 0;
  const landPx = []; for (let i = 0; i < W * H; i++) if (land[i]) landPx.push(i);
  const seeds = [];
  for (let k = 0; k < N; k++) { let best = -1, bd = -1;
    for (let c = 0; c < 14; c++) { const p = landPx[Math.floor(R() * landPx.length)], x = p % W, y = p / W | 0; let md = 1e9;
      for (const s of seeds) md = Math.min(md, Math.hypot(x - s[0], y - s[1])); if (md > bd) { bd = md; best = p; } }
    seeds.push([best % W, best / W | 0]); }
  const pid = new Int16Array(W * H).fill(-1), heap = new Heap();
  const pri = (x, y, k) => Math.hypot(x - seeds[k][0], y - seeds[k][1]) * (.8 + .4 * vnoise(x * .17, y * .17, ns + 7));
  seeds.forEach((s, k) => heap.push(0, [s[1] * W + s[0], k]));
  const done = new Uint8Array(W * H);
  while (heap.size) { const [, [p, k]] = heap.pop(); if (done[p]) continue; done[p] = 1; pid[p] = k;
    const x = p % W, y = p / W | 0;
    for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) { const nx = x + dx, ny = y + dy; if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
      const q = ny * W + nx; if (land[q] && !done[q]) heap.push(pri(nx, ny, k), [q, k]); } }
  const prov = seeds.map((s, i) => ({ id: i, cx: 0, cy: 0, size: 0, owner: -1, troops: 0, prod: 0, adj: new Set(), ferry: new Set(), sx: 0, sy: 0,
    cap: false, fort: false, depot: false, fact: false, auto: false, sup: true }));
  for (let p = 0; p < W * H; p++) { const k = pid[p]; if (k < 0) continue; const o = prov[k]; o.size++; o.sx += p % W; o.sy += p / W | 0; }
  for (const o of prov) { o.size = Math.max(1, o.size); o.sx /= o.size; o.sy /= o.size; o.cx = seeds[o.id][0]; o.cy = seeds[o.id][1]; }
  for (let p = 0; p < W * H; p++) { const k = pid[p]; if (k < 0) continue; const o = prov[k];
    if (pid[o.cy * W + o.cx] === k) { const x = p % W, y = p / W | 0; if (Math.hypot(x - o.sx, y - o.sy) < Math.hypot(o.cx - o.sx, o.cy - o.sy)) { o.cx = x; o.cy = y; } } }
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) { const a = pid[y * W + x]; if (a < 0) continue;
    if (x + 1 < W) { const b = pid[y * W + x + 1]; if (b >= 0 && b !== a) { prov[a].adj.add(b); prov[b].adj.add(a); } }
    if (y + 1 < H) { const b = pid[(y + 1) * W + x]; if (b >= 0 && b !== a) { prov[a].adj.add(b); prov[b].adj.add(a); } } }
  const ferries = [], uf = prov.map((_, i) => i), find = i => uf[i] === i ? i : (uf[i] = find(uf[i]));
  prov.forEach(a => a.adj.forEach(b => uf[find(a.id)] = find(b)));
  for (;;) { let best = null, bd = 1e9;
    for (const a of prov) for (const b of prov) if (a.id < b.id && find(a.id) !== find(b.id)) { const d = Math.hypot(a.cx - b.cx, a.cy - b.cy); if (d < bd) { bd = d; best = [a, b]; } }
    if (!best) break; best[0].adj.add(best[1].id); best[1].adj.add(best[0].id); best[0].ferry.add(best[1].id); best[1].ferry.add(best[0].id);
    ferries.push([best[0].id, best[1].id]); uf[find(best[0].id)] = find(best[1].id); }
  const avg = landPx.length / N;
  for (const o of prov) o.prod = .22 + .3 * o.size / avg;
  return { pid, prov, ferries, avg, R };
}

/* ---------- state ---------- */
let G = null, cfg = {}, unlocked = +(localStorage.pf_unlock || 1);
const off = document.createElement("canvas"); off.width = W; off.height = H;
const octx = off.getContext("2d"), img = octx.createImageData(W, H);
const cv = $("cv"), ctx = cv.getContext("2d");
let view = { s: 4, ox: 0, oy: 0 }, dirty = true, showSupply = false;

function levelCfg(o) {
  if (o.mode === "br") return { provs: 46, enemies: 7, garrison: 5, aiInt: 1.7, aiBonus: .95, ratio: 1.2 };
  if (o.mode === "dip") return { provs: 32, enemies: 3, garrison: 5, aiInt: 1.8, aiBonus: .95, ratio: 1.25 };
  const l = o.random ? 6 : o.level;
  return { provs: 14 + l * 3, enemies: l < 3 ? 1 : l < 6 ? 2 : 3, garrison: 3 + l * .8, aiInt: Math.max(.9, 2.8 - l * .2), aiBonus: .7 + l * .05, ratio: Math.max(1.05, 1.5 - l * .05) };
}
function setRel(a, b, v) { G.rel[a][b] = G.rel[b][a] = v; }

function build(o, seed) {
  const lc = levelCfg(o), m = genMap(seed, lc.provs), R = m.R, P = m.prov, nf = lc.enemies + 1;
  const rel = []; for (let i = 0; i < nf; i++) { rel.push([]); for (let j = 0; j < nf; j++) rel[i].push(i === j ? "self" : o.mode === "dip" ? "peace" : "war"); }
  G = { ...m, lc, nf, rel, moves: [], sel: -1, frac: .5, stance: 1, paused: false, speed: 1, time: 0, over: false, seed, o,
    ai: Array.from({ length: nf }, () => 1 + Math.random()), diplo: Array.from({ length: nf }, () => 8 + Math.random() * 8),
    gold: Array(nf).fill(40), inf: Array(nf).fill(0), autoT: 0, supT: 0, autoAll: false, anim: 0, spec: !!o.spectate };
  return { lc, R, P, nf };
}
function start(o) {
  cfg = o; const seed = o.random || o.mode ? (Math.random() * 1e9 | 0) : o.level * 7919 + 13;
  const { lc, R, P, nf } = build(o, seed);
  const picks = [P[Math.floor(R() * P.length)]];
  while (picks.length < nf) { let best = null, bd = -1;
    for (const p of P) { if (picks.includes(p)) continue; const d = Math.min(...picks.map(q => Math.hypot(p.cx - q.cx, p.cy - q.cy))); if (d > bd) { bd = d; best = p; } } picks.push(best); }
  P.forEach(p => { p.owner = -1; p.troops = Math.round(lc.garrison + R() * 4 + p.size / G.avg * 2); });
  picks.forEach((p, i) => { p.owner = i; p.troops = 20; p.prod *= 1.8; p.cap = true;
    const nb = [...p.adj].map(k => P[k]).filter(q => q.owner < 0 && !p.ferry.has(q.id)); if (nb.length) { const q = nb[Math.floor(R() * nb.length)]; q.owner = i; q.troops = 8; } });
  afterStart(); say(modeName(o));
}
function afterStart() { dirty = true; resize(); supply(); syncUi(); updateHud(); $("menu").classList.remove("show"); $("end").classList.remove("show"); $("dip").classList.remove("show"); setPause(false); }
function modeName(o) { return o.mode === "br" ? L("大逃殺", "Battle Royale") : o.mode === "dip" ? L("外交模式", "Diplomacy") : o.spectate ? L("觀戰模式", "Spectate") : o.random ? L("隨機地圖", "Random map") : L("關卡 ", "Level ") + o.level; }

/* ---------- save / load ---------- */
function save(quiet) { if (!G || G.over) return; try { localStorage.pf_save = JSON.stringify({ o: G.o, seed: G.seed, time: G.time, rel: G.rel, gold: G.gold, inf: G.inf, stance: G.stance, autoAll: G.autoAll,
  prov: G.prov.map(p => [p.owner, p.troops, +p.cap, +p.fort, +p.depot, +p.fact, +p.auto, p.prod]), moves: G.moves }); if (!quiet) say(L("已存檔", "Saved")); } catch (e) {} }
function load() { let s; try { s = JSON.parse(localStorage.pf_save); } catch (e) {} if (!s) return say(L("冇存檔", "No save"));
  cfg = s.o; const { P } = build(s.o, s.seed); G.time = s.time; G.rel = s.rel; G.gold = s.gold; G.inf = s.inf; G.stance = s.stance; G.autoAll = s.autoAll; G.moves = s.moves;
  s.prov.forEach((a, i) => { const p = P[i]; p.owner = a[0]; p.troops = a[1]; p.cap = !!a[2]; p.fort = !!a[3]; p.depot = !!a[4]; p.fact = !!a[5]; p.auto = !!a[6]; p.prod = a[7]; });
  afterStart(); say(L("已讀檔", "Loaded")); }

/* ---------- rendering ---------- */
function paintMap() {
  const d = img.data, pid = G.pid, P = G.prov;
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) { const i = y * W + x, k = pid[i], j = i * 4; let c;
    if (k < 0) { const s = hash(x >> 1, y >> 1, 3) * 10 - 5; c = [SEA[0] + s, SEA[1] + s, SEA[2] + s]; }
    else { const o = P[k].owner, b = o < 0 ? NEUT : FAC[o].b, s = (hash(x >> 2, y >> 2, 9) - .5) * 26; c = [b[0] + s, b[1] + s, b[2] + s];
      if (o >= 0 && !P[k].sup && (x + y) % 4 < 2) c = [c[0] * .6, c[1] * .6, c[2] * .6];
      const r = x + 1 < W ? pid[i + 1] : -1, dn = y + 1 < H ? pid[i + W] : -1, l = x > 0 ? pid[i - 1] : -1, u = y > 0 ? pid[i - W] : -1;
      if (r < 0 || dn < 0 || l < 0 || u < 0) c = [c[0] * .45, c[1] * .45, c[2] * .45];
      else if (r !== k || dn !== k) { const o2 = r !== k ? P[r].owner : P[dn].owner;
        if (o2 !== o) { if (((x + y) >> 1) % 3 < 2) c = [16, 18, 22]; } else c = [c[0] * .6, c[1] * .6, c[2] * .6]; } }
    d[j] = c[0]; d[j + 1] = c[1]; d[j + 2] = c[2]; d[j + 3] = 255; }
  octx.putImageData(img, 0, 0); dirty = false;
}
function resize() { const dpr = devicePixelRatio || 1, r = cv.getBoundingClientRect(); cv.width = r.width * dpr; cv.height = r.height * dpr;
  const tb = $("topbar").offsetHeight, bb = $("botbar").offsetHeight; const topPad = (tb + 4) * dpr, botPad = (bb + 4) * dpr, av = cv.height - topPad - botPad;
  view.s = Math.max(1, Math.min(cv.width / W, av / H)); if (view.s > 2) view.s = Math.floor(view.s * 4) / 4;
  view.ox = (cv.width - W * view.s) / 2; view.oy = topPad + (av - H * view.s) / 2; }
addEventListener("resize", resize);
const px = x => view.ox + x * view.s, py = y => view.oy + y * view.s;

function counter(x, y, n, fac, p, scale) {
  const u = view.s * (scale || 1), w = Math.max(36, u * 6) | 0, h = (w * .64) | 0; const hl = p && p.id === G.sel;
  x = Math.round(x - w / 2); y = Math.round(y - h / 2); const bw = Math.max(3, w / 10) | 0;
  ctx.fillStyle = "rgba(0,0,0,.3)"; ctx.fillRect(x + bw, y + bw, w, h);
  ctx.fillStyle = INK; ctx.fillRect(x, y, w, h); ctx.fillStyle = FAC[fac].l; ctx.fillRect(x + bw, y + bw, w - 2 * bw, h - 2 * bw);
  ctx.strokeStyle = INK; ctx.lineWidth = Math.max(2, bw / 2); ctx.beginPath(); ctx.moveTo(x + bw, y + bw); ctx.lineTo(x + w - bw, y + h - bw); ctx.moveTo(x + w - bw, y + bw); ctx.lineTo(x + bw, y + h - bw); ctx.stroke();
  const txt = String(Math.floor(n)), fs = (h * .52) | 0; ctx.font = "700 " + fs + "px 'Courier New', monospace"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
  const tw = ctx.measureText(txt).width + 8; ctx.fillStyle = FAC[fac].l; ctx.fillRect(x + w / 2 - tw / 2, y + h / 2 - fs / 2 - 1, tw, fs + 2);
  ctx.fillStyle = INK; ctx.fillText(txt, x + w / 2, y + h / 2 + 1);
  if (p) { const tags = (p.cap ? "★" : "") + (p.fort ? "F" : "") + (p.depot ? "D" : "") + (p.fact ? "I" : "") + (p.auto ? "»" : "");
    if (tags) { const f2 = Math.max(10, h * .4 | 0); ctx.font = "700 " + f2 + "px 'Courier New', monospace"; ctx.textBaseline = "top"; ctx.lineWidth = 3; ctx.strokeStyle = "rgba(255,255,255,.85)"; ctx.strokeText(tags, x + w / 2, y + h + 2); ctx.fillStyle = INK; ctx.fillText(tags, x + w / 2, y + h + 2); }
    if (!p.sup) { ctx.fillStyle = "#e22"; ctx.fillRect(x - 4, y - 4, bw * 2 + 4, bw * 2 + 4); ctx.fillStyle = "#fff"; ctx.font = "700 " + (bw * 2 + 2) + "px monospace"; ctx.textBaseline = "middle"; ctx.fillText("!", x - 4 + bw + 2, y - 4 + bw + 3); } }
  if (hl) { ctx.strokeStyle = "#fff"; ctx.lineWidth = 3; ctx.setLineDash([6, 4]); ctx.lineDashOffset = -G.anim * 20; ctx.strokeRect(x - 5, y - 5, w + 10, h + 10); ctx.setLineDash([]); }
}
function draw() {
  ctx.fillStyle = "#14161c"; ctx.fillRect(0, 0, cv.width, cv.height);
  if (!G) return; if (dirty) paintMap();
  ctx.imageSmoothingEnabled = false; ctx.drawImage(off, view.ox, view.oy, W * view.s, H * view.s);
  const P = G.prov, dpr = devicePixelRatio || 1;
  ctx.strokeStyle = INK; ctx.lineWidth = 3 * dpr; ctx.setLineDash([8 * dpr, 8 * dpr]);
  for (const [a, b] of G.ferries) { ctx.beginPath(); ctx.moveTo(px(P[a].cx), py(P[a].cy)); ctx.lineTo(px(P[b].cx), py(P[b].cy)); ctx.stroke(); } ctx.setLineDash([]);
  if (showSupply) { ctx.lineWidth = 4 * dpr; for (const p of P) if (p.owner >= 0) for (const k of p.adj) { const q = P[k]; if (q.owner === p.owner && k > p.id) {
    ctx.strokeStyle = p.sup && q.sup ? "#ffffff" : "#ee2222"; ctx.beginPath(); ctx.moveTo(px(p.cx), py(p.cy)); ctx.lineTo(px(q.cx), py(q.cy)); ctx.stroke(); } } }
  for (const m of G.moves) { const a = P[m.path[m.i]], b = P[m.path[m.i + 1]];
    ctx.strokeStyle = INK; ctx.lineWidth = 2 * dpr; ctx.setLineDash([5 * dpr, 5 * dpr]); ctx.beginPath(); ctx.moveTo(px(a.cx), py(a.cy)); ctx.lineTo(px(b.cx), py(b.cy)); ctx.stroke(); ctx.setLineDash([]); }
  const sel = G.sel >= 0 ? P[G.sel] : null;
  if (sel) { ctx.fillStyle = "rgba(255,255,255,.25)"; sel.adj.forEach(k => { const q = P[k]; ctx.beginPath(); ctx.arc(px(q.cx), py(q.cy), view.s * 3.4, 0, 7); ctx.fill(); }); }
  for (const p of P) { const x = px(p.cx), y = py(p.cy);
    if (p.owner < 0) { const s = view.s * 1.4; ctx.fillStyle = INK; ctx.fillRect(x - s, y - s, 2 * s, 2 * s); ctx.fillStyle = "#d8d0aa"; ctx.fillRect(x - s * .6, y - s * .6, s * 1.2, s * 1.2);
      ctx.font = "700 " + Math.max(11, view.s * 2.6 | 0) + "px 'Courier New', monospace"; ctx.textAlign = "center"; ctx.textBaseline = "top"; ctx.fillStyle = "rgba(16,18,22,.8)"; ctx.fillText(Math.floor(p.troops), x, y + s + 2); }
    else counter(x, y, p.troops, p.owner, p, p.cap ? 1.15 : 1); }
  for (const m of G.moves) { const a = P[m.path[m.i]], b = P[m.path[m.i + 1]], f = m.t / m.dur;
    counter(px(a.cx + (b.cx - a.cx) * f), py(a.cy + (b.cy - a.cy) * f), m.n, m.owner, null, .8); }
}

/* ---------- rules ---------- */
const defMul = o => 1.2 + (o.fort ? .6 : 0);
const canAttack = (f, o) => o.owner !== f && (o.owner < 0 || G.rel[f][o.owner] === "war");
const alive = () => { const s = new Set(); G.prov.forEach(p => p.owner >= 0 && s.add(p.owner)); G.moves.forEach(m => s.add(m.owner)); return s; };
const nProv = f => G.prov.reduce((a, p) => a + (p.owner === f), 0);
const warsOf = f => G.rel[f].filter(r => r === "war").length;
function declareWar(a, b) {
  const was = G.rel[a][b]; if (was === "war") return; setRel(a, b, "war"); if (was !== "war") G.inf[a] += 10;
  for (let x = 0; x < G.nf; x++) { if (x === a || x === b) continue;
    if (G.rel[x][b] === "ally" && G.rel[x][a] !== "ally") G.rel[x][a] = G.rel[a][x] = "war";
    if (G.rel[x][a] === "ally" && G.rel[x][b] !== "ally") G.rel[x][b] = G.rel[b][x] = "war"; }
  if (a === 0) say(L("你向 ", "You declared war on ") + fname(b) + L(" 宣戰", "")); else if (b === 0) say(fname(a) + L(" 向你宣戰！", " declared war on you!")); sfx(150, .3);
}
function supply() {
  const P = G.prov;
  for (let f = 0; f < G.nf; f++) { const mine = P.filter(p => p.owner === f); if (!mine.length) continue;
    if (!mine.some(p => p.cap || p.depot)) { const b = mine.reduce((a, c) => c.size > a.size ? c : a); b.cap = true; }
    const seen = new Set(), q = mine.filter(p => p.cap || p.depot); q.forEach(p => seen.add(p.id));
    while (q.length) { const c = q.pop(); for (const k of c.adj) if (!seen.has(k) && P[k].owner === f) { seen.add(k); q.push(P[k]); } }
    for (const p of mine) { const s = seen.has(p.id); if (s !== p.sup) { p.sup = s; dirty = true; } } }
  P.forEach(p => { if (p.owner < 0 && !p.sup) { p.sup = true; dirty = true; } });
}
function pathTo(from, to) {
  const P = G.prov, prev = new Map([[from, -1]]), q = [from];
  while (q.length) { const c = q.shift(); if (c === to) break;
    for (const k of P[c].adj) { if (prev.has(k)) continue; if (k !== to && P[k].owner !== P[from].owner) continue; prev.set(k, c); q.push(k); } }
  if (!prev.has(to)) return null; const path = []; for (let c = to; c !== -1; c = prev.get(c)) path.unshift(c); return path; }
function order(from, to, frac) {
  const P = G.prov, f = P[from], t = P[to];
  if (t.owner >= 0 && t.owner !== f.owner && G.rel[f.owner][t.owner] !== "war") {
    if (G.rel[f.owner][t.owner] === "ally") { say(L("盟友：先宣戰先可以進攻", "Ally: declare war first")); return false; }
    declareWar(f.owner, t.owner); }
  const path = t.owner === f.owner || !f.adj.has(to) ? pathTo(from, to) : [from, to];
  const n = Math.floor(f.troops * frac); if (n < 1 || !path || path.length < 2) return false;
  f.troops -= n; launch(f.owner, path, 0, n); return true; }
function launch(owner, path, i, n) { const P = G.prov, a = P[path[i]], b = P[path[i + 1]], ferry = a.ferry.has(b.id);
  G.moves.push({ owner, path, i, n, t: 0, dur: Math.max(.6, Math.hypot(a.cx - b.cx, a.cy - b.cy) / (ferry ? 12 : 10)) }); }
function arrive(m) {
  const P = G.prov, d = P[m.path[m.i + 1]];
  if (d.owner === m.owner) { if (m.i + 2 < m.path.length) launch(m.owner, m.path, m.i + 1, m.n); else d.troops += m.n; return; }
  if (d.owner >= 0 && G.rel[m.owner][d.owner] !== "war") { const h = P[m.path[m.i]]; if (h.owner === m.owner) h.troops += m.n; return; }
  const def = d.troops * defMul(d); sfx(d.owner < 0 ? 330 : 180, .12);
  if (m.n > def) { const was = d.owner; d.owner = m.owner; d.troops = Math.max(1, m.n - def); d.auto = m.owner === 0 && G.autoAll; dirty = true; sfx(520, .2); supply();
    if (m.owner === 0) say(L("佔領 ✓", "Captured ✓")); else if (was === 0) say(L("失守 ✗", "Lost ✗"));
    if (m.i + 2 < m.path.length && d.troops >= 2) { const go = Math.floor(d.troops / 2); d.troops -= go; launch(m.owner, m.path, m.i + 1, go); } }
  else d.troops = Math.max(0, (def - m.n) / defMul(d));
}
function buy(f, p, type) { if (p.owner !== f || G.gold[f] < COST[type]) return false;
  if (type !== "rec" && p[type]) return false; G.gold[f] -= COST[type]; if (type === "rec") p.troops += 10; else p[type] = true; if (type === "depot") supply(); return true; }

/* ---------- AI / automated fronts ---------- */
function distField(f) { const P = G.prov, dist = new Map(); let q = [];
  P.forEach(p => { if (canAttack(f, p)) { dist.set(p.id, 0); q.push(p.id); } });
  while (q.length) { const nq = []; for (const c of q) for (const k of P[c].adj) if (!dist.has(k)) { dist.set(k, dist.get(c) + 1); nq.push(k); } q = nq; } return dist; }
function actProvince(p, f, dist, ratio, frac) {
  const P = G.prov; if (p.troops < 5) return;
  let best = null, bs = -1e9;
  for (const k of p.adj) { const o = P[k]; if (!canAttack(f, o)) continue;
    const need = o.troops * defMul(o) * ratio + 1; if (p.troops * .9 < need) continue;
    const s = (o.owner >= 0 ? 4 : 0) + (o.cap ? 6 : 0) - o.troops * .2 + o.size / G.avg * 3 + Math.random() * 2; if (s > bs) { bs = s; best = o; } }
  if (best) { const need = best.troops * defMul(best) * ratio + 2, n = Math.floor(Math.min(p.troops - 1, Math.max(need, p.troops * frac))); if (n >= 1) { p.troops -= n; launch(f, [p.id, best.id], 0, n); } return; }
  let nxt = null, nd = dist.has(p.id) ? dist.get(p.id) : 99;
  for (const k of p.adj) if (P[k].owner === f && dist.has(k) && dist.get(k) < nd) { nd = dist.get(k); nxt = k; }
  if (nxt !== null && (!p.ferry.has(nxt) || p.troops > 12)) { const n = Math.floor(p.troops * .8); if (n >= 1) { p.troops -= n; launch(f, [p.id, nxt], 0, n); } }
}
function aiThink(f) {
  const P = G.prov, mine = P.filter(p => p.owner === f); if (!mine.length) return;
  const dist = distField(f); mine.sort((a, b) => b.troops - a.troops);
  for (const p of mine) actProvince(p, f, dist, G.lc.ratio, .6);
  const r = Math.random(), p = mine[Math.floor(Math.random() * mine.length)];   // economy
  if (r < .4) buy(f, p, "fact"); else if (r < .6 && [...p.adj].some(k => P[k].owner !== f)) buy(f, p, "fort"); else if (r < .7) buy(f, p, "depot"); else if (G.gold[f] > 40) buy(f, p, "rec");
}
function aiDiplo(f) {
  if (G.o.mode !== "dip") return; const P = G.prov, al = alive(); if (!al.has(f)) return;
  const nb = new Set(); P.forEach(p => { if (p.owner === f) p.adj.forEach(k => { const o = P[k].owner; if (o >= 0 && o !== f) nb.add(o); }); });
  for (const g of nb) if (G.rel[f][g] === "war" && (nProv(f) < nProv(g) * .7 || Math.random() < .08) && Math.random() < .5) { setRel(f, g, "peace"); if (g === 0) say(fname(f) + L(" 同你議和", " made peace with you")); }
  if (warsOf(f) === 0 && Math.random() < .5) { const c = [...nb].filter(g => G.rel[f][g] === "peace" && nProv(f) >= nProv(g) * .9).sort((a, b) => nProv(a) - nProv(b))[0];
    if (c !== undefined) declareWar(f, c); }
}
function step(dt) {
  if (!G || G.over || G.paused) return; dt *= G.speed; G.time += dt; const P = G.prov;
  for (const p of P) if (p.owner >= 0) { const cap = 25 + p.size / 6 + (p.cap ? 20 : 0), bonus = p.owner === 0 || G.spec && false ? 1 : G.lc.aiBonus + .3;
    if (p.sup) { if (p.troops < cap) p.troops += p.prod * (p.fact ? 1.5 : 1) * dt * bonus; G.gold[p.owner] += (.12 + .12 * p.size / G.avg) * dt * (p.owner === 0 ? 1 : bonus); }
    else if (p.troops > 1) p.troops = Math.max(1, p.troops - (p.troops * .025 + .05) * dt); }
  for (let i = G.moves.length - 1; i >= 0; i--) { const m = G.moves[i]; m.t += dt; if (m.t >= m.dur) { G.moves.splice(i, 1); arrive(m); } }
  for (let f = G.spec ? 0 : 1; f < G.nf; f++) { G.ai[f] -= dt; if (G.ai[f] <= 0) { G.ai[f] = G.lc.aiInt * (.7 + Math.random() * .6); aiThink(f); }
    G.diplo[f] -= dt; if (G.diplo[f] <= 0) { G.diplo[f] = 12 + Math.random() * 10; aiDiplo(f); } }
  G.autoT -= dt; if (G.autoT <= 0 && !G.spec) { G.autoT = 1.3; const st = STANCE[G.stance], dist = distField(0);
    P.filter(p => p.owner === 0 && p.auto).forEach(p => actProvince(p, 0, dist, st.ratio, st.fr)); }
  G.supT -= dt; if (G.supT <= 0) { G.supT = .5; supply(); }
  for (let f = 0; f < G.nf; f++) G.inf[f] = Math.max(0, G.inf[f] - .05 * dt);
  const al = alive(); updateHud();
  if (G.spec) { if (al.size <= 1) finish(true); return; }
  if (!al.has(0)) return finish(false);
  for (let f = 1; f < G.nf; f++) if (al.has(f) && G.rel[0][f] !== "ally") return; finish(true);
}
function finish(win) { G.over = true; G.sel = -1; sfx(win ? 700 : 120, .5); const o = cfg;
  if (win && !o.mode && !o.random && !o.spectate && o.level >= unlocked && o.level < 10) { unlocked = o.level + 1; localStorage.pf_unlock = unlocked; }
  const s = Math.round(G.time), m = (s / 60 | 0) + ":" + String(s % 60).padStart(2, "0"); const hasNext = win && !o.mode && !o.random && !o.spectate && o.level < 10;
  $("endP").innerHTML = `<h2>${win ? L("勝利！", "Victory!") : L("戰敗", "Defeat")}</h2><p>${L("用時", "Time")} ${m}</p><div class="row">` +
    (hasNext ? `<button class="btn big" id="eNext">${L("下一關", "Next level")}</button>` : "") + `<button class="btn" id="eRe">${L("再來一次", "Again")}</button><button class="btn" id="eMenu">${L("選單", "Menu")}</button></div>`;
  $("end").classList.add("show"); const nx = $("eNext"); if (nx) nx.onclick = () => start({ level: o.level + 1 });
  $("eRe").onclick = () => start(o); $("eMenu").onclick = openMenu; try { localStorage.removeItem("pf_save"); } catch (e) {} }

/* ---------- diplomacy UI ---------- */
function propose(kind, f, tribute) {
  const a = nProv(0), b = Math.max(1, nProv(f)); const score = a / b + .4 * (warsOf(f) - 1) + Math.random() * .5 - G.inf[0] * .03;
  if (kind === "peace") { if (tribute) { if (score > 1.7) { setRel(0, f, "peace"); const g = Math.min(80, Math.floor(G.gold[f])); G.gold[f] -= g; G.gold[0] += g + 40; say(L("對方簽約並繳納貢品 ", "Treaty signed, tribute paid ") + "+" + (g + 40)); } else say(L("對方拒絕繳納貢品", "They refuse tribute")); }
    else if (score > 1.0) { setRel(0, f, "peace"); say(L("和約簽訂", "Peace signed")); } else say(L("對方拒絕和談", "Peace refused")); }
  else if (kind === "ally") { const common = G.rel[0].some((r, x) => r === "war" && G.rel[f][x] === "war");
    if (G.inf[0] < 20 && (common || Math.random() < .3)) { setRel(0, f, "ally"); say(L("結盟成功", "Alliance formed")); } else say(L("對方拒絕結盟", "Alliance refused")); }
  else if (kind === "war") declareWar(0, f);
  else if (kind === "break") { setRel(0, f, "peace"); say(L("已解除同盟", "Alliance ended")); }
  openDiplo(); }
function openDiplo() {
  if (!G || G.spec) return; const al = alive(); let h = `<h2>${L("外交", "Diplomacy")}</h2><p>${L("惡名值", "Infamy")}: ${Math.round(G.inf[0])}</p><div class="dlist">`;
  for (let f = 1; f < G.nf; f++) { if (!al.has(f)) continue; const r = G.rel[0][f], rn = { war: L("交戰", "At war"), peace: L("和平", "Peace"), ally: L("同盟", "Allied") }[r];
    h += `<div class="drow"><span class="sw" style="background:${rgb(FAC[f].b)}"></span><span class="nm">${fname(f)} · ${L("領土", "land")} ${nProv(f)} · ${rn}</span>`;
    if (r === "war") h += `<button class="btn" data-a="peace" data-f="${f}">${L("求和", "Peace")}</button><button class="btn" data-a="tribute" data-f="${f}">${L("求和+貢品", "Peace+tribute")}</button>`;
    else if (r === "peace") h += `<button class="btn" data-a="ally" data-f="${f}">${L("結盟", "Ally")}</button><button class="btn" data-a="war" data-f="${f}">${L("宣戰", "War")}</button>`;
    else h += `<button class="btn" data-a="break" data-f="${f}">${L("解除同盟", "Break")}</button>`;
    h += `</div>`; }
  h += `</div><button class="btn big" id="dClose">${L("關閉", "Close")}</button>`; $("dipP").innerHTML = h; $("dip").classList.add("show");
  document.querySelectorAll("#dipP [data-a]").forEach(b => b.onclick = () => { const a = b.dataset.a; propose(a === "tribute" ? "peace" : a, +b.dataset.f, a === "tribute"); });
  $("dClose").onclick = () => $("dip").classList.remove("show"); }

/* ---------- UI ---------- */
let msgT; function say(s) { const e = $("msg"); e.textContent = s; e.classList.add("show"); clearTimeout(msgT); msgT = setTimeout(() => e.classList.remove("show"), 1800); }
let ac; function sfx(f, d) { try { ac = ac || new (window.AudioContext || window.webkitAudioContext)(); const o = ac.createOscillator(), g = ac.createGain();
  o.type = "square"; o.frequency.value = f; g.gain.setValueAtTime(.04, ac.currentTime); g.gain.exponentialRampToValueAtTime(.001, ac.currentTime + d); o.connect(g); g.connect(ac.destination); o.start(); o.stop(ac.currentTime + d); } catch (e) {} }
let bldKey = "";
function updateHud() { if (!G) return; const cnt = Array(G.nf + 1).fill(0); G.prov.forEach(p => cnt[p.owner < 0 ? G.nf : p.owner]++);
  const tot = G.prov.length; let h = ""; for (let i = 0; i <= G.nf; i++) if (cnt[i]) h += `<div style="width:${cnt[i] / tot * 100}%;background:${i === G.nf ? "#8a8468" : rgb(FAC[i].b)}"></div>`; $("share").innerHTML = h;
  $("lvl").textContent = modeName(cfg) + " · " + cnt[0] + "/" + tot; $("gold").textContent = "💰 " + Math.floor(G.gold[0]);
  const sp = G.prov[G.sel]; const key = G.sel + "|" + (sp ? [sp.owner, sp.fort, sp.depot, sp.fact, sp.auto].join() : "") + "|" + [20, 60, 60, 80].map(c => G.gold[0] >= c ? 1 : 0).join("") + lang;
  if (key !== bldKey) { bldKey = key; const el = $("bld");
    if (!sp || sp.owner !== 0 || G.spec) el.innerHTML = ""; else { const b = (t, c, on, lbl) => `<button class="btn ${on && G.gold[0] >= c ? "" : "dis"}" data-b="${t}">${lbl} <small>${c}</small></button>`;
      el.innerHTML = b("rec", 20, true, L("+10 兵", "+10 troops")) + b("fort", 60, !sp.fort, L("要塞", "Fort")) + b("depot", 60, !sp.depot, L("補給站", "Depot")) + b("fact", 80, !sp.fact, L("工廠", "Factory")); }
    el.querySelectorAll("[data-b]").forEach(x => x.onclick = () => { const s = G.prov[G.sel]; if (s && buy(0, s, x.dataset.b)) sfx(500, .08); else say(L("金錢不足或已建", "Can't build")); bldKey = ""; });
    $("bFront").classList.toggle("on", !!(sp && sp.auto)); resize(); } }
function setPause(p) { if (G) G.paused = p; $("bPause").textContent = p ? "▶" : "⏸"; $("bPause").classList.toggle("on", p); }
function syncUi() { document.querySelectorAll(".st").forEach(b => { b.classList.toggle("on", +b.dataset.s === G.stance); });
  document.querySelectorAll(".f").forEach(b => b.classList.toggle("on", +b.dataset.f === G.frac)); $("bFrontAll").classList.toggle("on", G.autoAll);
  $("bSpeed").textContent = G.speed + "x"; $("bSupply").classList.toggle("on", showSupply); labels(); bldKey = ""; }
function openMenu() { if (G) setPause(true); $("end").classList.remove("show"); $("dip").classList.remove("show");
  let lv = ""; for (let i = 1; i <= 10; i++) lv += `<button class="lv ${i < unlocked ? "done" : i > unlocked ? "lock" : ""}" data-l="${i}">${i}</button>`;
  const hasSave = !!localStorage.pf_save;
  $("menuP").innerHTML = `<h2>${L("像素前線", "Pixel Frontline")}</h2><p>${L("指揮師團、畫出前線、後勤補給、縱橫外交。", "Command divisions, set fronts, keep supply lines, play diplomacy.")}</p><div class="levels">${lv}</div>
   <div class="menu-modes"><button class="btn big" data-m="random">${L("隨機地圖", "Random map")}</button><button class="btn big" data-m="dip">${L("外交模式", "Diplomacy")}</button>
   <button class="btn big" data-m="br">${L("大逃殺 (8 國)", "Battle Royale (8)")}</button><button class="btn" data-m="spec">${L("觀戰", "Spectate")}</button>
   ${hasSave ? `<button class="btn" id="mLoad">${L("讀檔", "Load")}</button>` : ""}${G && !G.over ? `<button class="btn" id="mSave">${L("存檔", "Save")}</button><button class="btn" id="mRes">${L("繼續", "Resume")}</button>` : ""}<button class="btn" id="mLang">${L("English", "中文")}</button></div>
   <h3 style="margin:16px 0 0;font-weight:400">${L("玩法", "How to play")}</h3><ul>${[
    L("點選你嘅部隊，再點目標地區進攻；或由自己地區拖曳到目標（可跨多區調兵）", "Tap your division then a target, or drag from your region to a target (multi-hop reinforcement)"),
    L("「前線 »」令該省自動進攻／增援；「全軍前線」一鍵全部；姿態：謹慎／平衡／激進／矛頭", "“Front »” makes a region auto-attack/reinforce; “All fronts” does it for all; stances: Careful / Balanced / Aggressive / Spearhead"),
    L("補給：與首都★或補給站 D 斷開嘅地區（紅色!）停產並損耗兵力 — 包圍敵人就係切斷佢哋", "Supply: regions cut off from the capital ★ or a Depot D (red !) stop producing and bleed troops — encircle enemies by cutting them off"),
    L("金錢可建要塞 F（防守更強）、補給站 D、工廠 I（增產）或徵兵", "Spend gold on Forts F (stronger defence), Depots D, Factories I (more troops) or recruits"),
    L("外交：議和、貢品、結盟、宣戰；亂宣戰會增加惡名值", "Diplomacy: peace, tribute, alliances, war; reckless war raises infamy"),
    L("快速鍵：空白鍵暫停，1/2/3 出兵比例，Esc 取消", "Keys: Space pause, 1/2/3 send ratio, Esc deselect")].map(s => `<li>${s}</li>`).join("")}</ul>`;
  $("menu").classList.add("show");
  document.querySelectorAll(".lv").forEach(b => b.onclick = () => { const l = +b.dataset.l; if (l <= unlocked) start({ level: l }); });
  document.querySelectorAll("[data-m]").forEach(b => b.onclick = () => { const m = b.dataset.m; start(m === "random" ? { random: true } : m === "spec" ? { random: true, spectate: true } : { mode: m }); });
  const r = $("mRes"); if (r) r.onclick = () => { $("menu").classList.remove("show"); setPause(false); }; const sv = $("mSave"); if (sv) sv.onclick = () => { save(); }; const ld = $("mLoad"); if (ld) ld.onclick = load;
  $("mLang").onclick = () => { lang = lang === "zh" ? "en" : "zh"; localStorage.pf_lang = lang; labels(); openMenu(); bldKey = ""; if (G) updateHud(); }; }
function labels() { $("fLabel").textContent = L("出兵比例", "Send");
  document.querySelectorAll(".st").forEach(b => b.textContent = stName(+b.dataset.s)); $("bFront").textContent = L("前線 »", "Front »"); $("bFrontAll").textContent = L("全軍前線", "All fronts");
  $("bSupply").textContent = L("補給圖", "Supply"); $("bDiplo").textContent = L("外交", "Diplomacy"); document.documentElement.lang = lang === "zh" ? "zh-HK" : "en"; }

$("bMenu").onclick = openMenu;
$("bPause").onclick = () => G && setPause(!G.paused);
$("bSpeed").onclick = () => { if (!G) return; G.speed = G.speed >= 8 ? 1 : G.speed * 2; syncUi(); };
document.querySelectorAll(".f").forEach(b => b.onclick = () => { if (!G) return; G.frac = +b.dataset.f; syncUi(); });
document.querySelectorAll(".st").forEach(b => b.onclick = () => { if (!G) return; G.stance = +b.dataset.s; syncUi(); say(stName(G.stance)); });
$("bFront").onclick = () => { if (!G || G.sel < 0) return say(L("先揀一個你嘅地區", "Select one of your regions")); const p = G.prov[G.sel]; if (p.owner === 0) { p.auto = !p.auto; bldKey = ""; } };
$("bFrontAll").onclick = () => { if (!G) return; G.autoAll = !G.autoAll; G.prov.forEach(p => { if (p.owner === 0) p.auto = G.autoAll; }); syncUi(); };
$("bSupply").onclick = () => { showSupply = !showSupply; syncUi(); };
$("bDiplo").onclick = openDiplo;
addEventListener("keydown", e => { if (!G) return; if (e.key === "Escape") G.sel = -1; else if (e.key === " ") { e.preventDefault(); setPause(!G.paused); }
  else if ("123".includes(e.key) && e.key) { G.frac = [.25, .5, 1][+e.key - 1]; syncUi(); } });
function pick(e) { const r = cv.getBoundingClientRect(), dpr = devicePixelRatio || 1;
  const mx = ((e.clientX - r.left) * dpr - view.ox) / view.s, my = ((e.clientY - r.top) * dpr - view.oy) / view.s; let hit = -1, bd = 4;
  const x = Math.floor(mx), y = Math.floor(my); if (x >= 0 && y >= 0 && x < W && y < H) hit = G.pid[y * W + x];
  for (const p of G.prov) { const d = Math.hypot(p.cx - mx, p.cy - my); if (d < bd) { bd = d; hit = p.id; } } return hit; }
cv.addEventListener("contextmenu", e => { e.preventDefault(); if (G) G.sel = -1; });
let down = -1;
cv.addEventListener("pointerdown", e => { if (!G || G.over || G.paused || G.spec) return; down = pick(e); });
cv.addEventListener("pointerup", e => {
  if (!G || G.over || G.paused || G.spec) return; const hit = pick(e), P = G.prov, d0 = down; down = -1;
  if (hit < 0) { G.sel = -1; return; }
  if (d0 >= 0 && d0 !== hit && P[d0].owner === 0 && P[d0].troops >= 1) { if (order(d0, hit, G.frac)) { sfx(600, .06); G.sel = P[d0].troops >= 1 ? d0 : -1; } return; }
  const p = P[hit];
  if (G.sel < 0) { if (p.owner === 0 && p.troops >= 1) { G.sel = hit; sfx(440, .05); } else if (p.owner === 0) say(L("呢度冇部隊", "No troops here")); return; }
  if (hit === G.sel) { G.sel = -1; return; }
  if (p.owner === 0) { if (p.troops >= 1) G.sel = hit; return; }
  if (order(G.sel, hit, G.frac)) { sfx(600, .06); if (P[G.sel].troops < 1) G.sel = -1; } else G.sel = -1;
});

let last = performance.now(), saveT = 0;
function loop(now) { const dt = Math.min(.1, (now - last) / 1000); last = now; if (G) G.anim = (G.anim + dt * .5) % 1; step(dt);
  if (G && !G.over && !G.paused && (saveT += dt) > 20) { saveT = 0; save(true); } if (G) updateHud(); draw(); requestAnimationFrame(loop); }
labels(); resize(); openMenu(); requestAnimationFrame(loop);
window.__pf = { start, get G() { return G; }, save, load };
})();
