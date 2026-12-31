"use strict";
/* Pixel Frontline - real-time pixel territory strategy */
(function () {
const $ = id => document.getElementById(id);
const W = 160, H = 100;
const FAC = [
  { b: [63, 116, 200], l: "#aac0ff" }, { b: [221, 90, 58], l: "#ffb3a7" },
  { b: [63, 158, 85], l: "#b4ebb9" }, { b: [217, 180, 58], l: "#f7e9a0" } ];
const NEUT = [176, 168, 132], SEA = [29, 53, 87], INK = "#101216";

/* ---------- i18n ---------- */
const T = {
  zh: { title: "像素前線", sub: "揀一個關卡，征服整張地圖。", level: "關卡", random: "隨機地圖", how: "玩法", lang: "English",
    howList: ["點選你嘅藍色部隊（有數字嘅方塊）", "再點相鄰地區：移動或進攻；點遠處會沿住自己領土自動行軍", "進攻兵力要多過守軍 ×1.2 先攻得落", "城市會持續生產兵力；大地區產得更快", "吞併所有敵人就勝利"],
    resume: "繼續", restart: "重新開始", win: "勝利！", lose: "戰敗", next: "下一關", menu: "選單", all: "全選出擊", sel: "出兵比例",
    sent: "出兵", captured: "佔領", lost: "失守", noTroops: "呢度冇部隊", fer: "渡海", lvl: "關", paused: "已暫停", time: "用時" },
  en: { title: "Pixel Frontline", sub: "Pick a level and conquer the whole map.", level: "Level", random: "Random map", how: "How to play", lang: "中文",
    howList: ["Tap one of your blue divisions (the numbered block)", "Tap a neighbouring region to move or attack; far targets path through your own land", "Attackers need 1.2x the defenders to break through", "Cities keep producing troops; bigger regions produce faster", "Eliminate every enemy to win"],
    resume: "Resume", restart: "Restart", win: "Victory!", lose: "Defeat", next: "Next level", menu: "Menu", all: "Send all", sel: "Send",
    sent: "Sent", captured: "Captured", lost: "Lost", noTroops: "No troops here", fer: "by sea", lvl: "Lv", paused: "Paused", time: "Time" } };
let lang = localStorage.pf_lang || ((navigator.language || "").startsWith("zh") ? "zh" : "en");
const t = k => T[lang][k];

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
  const prov = seeds.map((s, i) => ({ id: i, cx: 0, cy: 0, size: 0, owner: -1, troops: 0, prod: 0, adj: new Set(), ferry: new Set(), sx: 0, sy: 0 }));
  for (let p = 0; p < W * H; p++) { const k = pid[p]; if (k < 0) continue; const o = prov[k]; o.size++; o.sx += p % W; o.sy += p / W | 0; }
  for (const o of prov) { o.sx /= o.size; o.sy /= o.size; o.cx = seeds[o.id][0]; o.cy = seeds[o.id][1]; }
  for (let p = 0; p < W * H; p++) { const k = pid[p]; if (k < 0) continue; const o = prov[k];       // move city to pixel nearest centroid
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

/* ---------- game state ---------- */
let G = null, cfg = { level: 1, random: false }, unlocked = +(localStorage.pf_unlock || 1);
const off = document.createElement("canvas"); off.width = W; off.height = H;
const octx = off.getContext("2d"), img = octx.createImageData(W, H);
const cv = $("cv"), ctx = cv.getContext("2d");
let view = { s: 4, ox: 0, oy: 0 }, dirty = true;

function levelCfg(l) { return { provs: 14 + l * 3, enemies: l < 3 ? 1 : l < 6 ? 2 : 3, garrison: 3 + l * .8, aiInt: Math.max(.9, 2.8 - l * .2), aiBonus: .7 + l * .05, ratio: Math.max(1.05, 1.5 - l * .05) }; }

function start(level, random) {
  cfg = { level, random }; const lc = levelCfg(random ? 6 : level);
  const seed = random ? (Math.random() * 1e9 | 0) : level * 7919 + 13;
  const m = genMap(seed, lc.provs), R = m.R, P = m.prov;
  const picks = [P[Math.floor(R() * P.length)]];
  while (picks.length < lc.enemies + 1) { let best = null, bd = -1;
    for (const p of P) { if (picks.includes(p)) continue; const d = Math.min(...picks.map(q => Math.hypot(p.cx - q.cx, p.cy - q.cy))); if (d > bd) { bd = d; best = p; } } picks.push(best); }
  P.forEach(p => { p.owner = -1; p.troops = Math.round(lc.garrison + R() * 4 + p.size / m.avg * 2); });
  picks.forEach((p, i) => { p.owner = i; p.troops = 20; p.prod *= 1.8; p.cap = true;
    const nb = [...p.adj].map(k => P[k]).filter(q => q.owner < 0 && !p.ferry.has(q.id)); if (nb.length) { const q = nb[Math.floor(R() * nb.length)]; q.owner = i; q.troops = 8; } });
  G = { ...m, lc, moves: [], sel: -1, frac: .5, paused: false, speed: 1, time: 0, over: false, ai: [0, 1, 2, 3].map(() => 1 + Math.random()), stats: { sent: 0 }, anim: 0 };
  dirty = true; resize(); updateHud(); $("menu").classList.remove("show"); $("end").classList.remove("show"); setPause(false);
  say(random ? t("random") : t("level") + " " + level);
}

/* ---------- rendering ---------- */
function paintMap() {
  const d = img.data, pid = G.pid, P = G.prov;
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) { const i = y * W + x, k = pid[i], j = i * 4; let c;
    if (k < 0) { const s = hash(x >> 1, y >> 1, 3) * 10 - 5; c = [SEA[0] + s, SEA[1] + s, SEA[2] + s]; }
    else { const o = P[k].owner, b = o < 0 ? NEUT : FAC[o].b, s = (hash(x >> 2, y >> 2, 9) - .5) * 26; c = [b[0] + s, b[1] + s, b[2] + s];
      const r = x + 1 < W ? pid[i + 1] : -1, dn = y + 1 < H ? pid[i + W] : -1, l = x > 0 ? pid[i - 1] : -1, u = y > 0 ? pid[i - W] : -1;
      const nb = [r, dn, l, u];
      if (nb.some(n => n < 0)) c = [c[0] * .45, c[1] * .45, c[2] * .45];
      else if ((r !== k && r >= 0) || (dn !== k && dn >= 0)) { const o2 = r !== k ? P[r].owner : P[dn].owner;
        if (o2 !== o) { if (((x + y) >> 1) % 3 < 2) c = [16, 18, 22]; } else c = [c[0] * .6, c[1] * .6, c[2] * .6]; } }
    d[j] = c[0]; d[j + 1] = c[1]; d[j + 2] = c[2]; d[j + 3] = 255; }
  octx.putImageData(img, 0, 0); dirty = false;
}
function resize() { const dpr = devicePixelRatio || 1, r = cv.getBoundingClientRect(); cv.width = r.width * dpr; cv.height = r.height * dpr;
  const topPad = 56 * dpr, botPad = 56 * dpr, av = cv.height - topPad - botPad;
  view.s = Math.max(1, Math.min(cv.width / W, av / H)); if (view.s > 2) view.s = Math.floor(view.s * 4) / 4;
  view.ox = (cv.width - W * view.s) / 2; view.oy = topPad + (av - H * view.s) / 2; }
addEventListener("resize", resize);
const px = x => view.ox + x * view.s, py = y => view.oy + y * view.s;

function counter(x, y, n, fac, hl, scale) {
  const u = view.s * (scale || 1), w = Math.max(36, u * 6) | 0, h = (w * .64) | 0;
  x = Math.round(x - w / 2); y = Math.round(y - h / 2); const bw = Math.max(3, w / 10) | 0;
  ctx.fillStyle = "rgba(0,0,0,.3)"; ctx.fillRect(x + bw, y + bw, w, h);
  ctx.fillStyle = INK; ctx.fillRect(x, y, w, h); ctx.fillStyle = FAC[fac].l; ctx.fillRect(x + bw, y + bw, w - 2 * bw, h - 2 * bw);
  ctx.strokeStyle = INK; ctx.lineWidth = Math.max(2, bw / 2); ctx.beginPath(); ctx.moveTo(x + bw, y + bw); ctx.lineTo(x + w - bw, y + h - bw); ctx.moveTo(x + w - bw, y + bw); ctx.lineTo(x + bw, y + h - bw); ctx.stroke();
  const txt = String(Math.floor(n)), fs = (h * .52) | 0; ctx.font = "700 " + fs + "px 'Courier New', monospace"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
  const tw = ctx.measureText(txt).width + 8; ctx.fillStyle = FAC[fac].l; ctx.fillRect(x + w / 2 - tw / 2, y + h / 2 - fs / 2 - 1, tw, fs + 2);
  ctx.fillStyle = INK; ctx.fillText(txt, x + w / 2, y + h / 2 + 1);
  if (hl) { ctx.strokeStyle = "#fff"; ctx.lineWidth = 3; ctx.setLineDash([6, 4]); ctx.lineDashOffset = -G.anim * 20; ctx.strokeRect(x - 5, y - 5, w + 10, h + 10); ctx.setLineDash([]); }
}
function draw() {
  ctx.fillStyle = "#14161c"; ctx.fillRect(0, 0, cv.width, cv.height);
  if (!G) return; if (dirty) paintMap();
  ctx.imageSmoothingEnabled = false; ctx.drawImage(off, view.ox, view.oy, W * view.s, H * view.s);
  const P = G.prov; const dpr = devicePixelRatio || 1;
  ctx.strokeStyle = INK; ctx.lineWidth = 3 * dpr; ctx.setLineDash([8 * dpr, 8 * dpr]);
  for (const [a, b] of G.ferries) { ctx.beginPath(); ctx.moveTo(px(P[a].cx), py(P[a].cy)); ctx.lineTo(px(P[b].cx), py(P[b].cy)); ctx.stroke(); } ctx.setLineDash([]);
  const sel = G.sel >= 0 ? P[G.sel] : null;
  if (sel) { ctx.fillStyle = "rgba(255,255,255,.25)"; sel.adj.forEach(k => { const q = P[k]; ctx.beginPath(); ctx.arc(px(q.cx), py(q.cy), view.s * 3.4, 0, 7); ctx.fill(); }); }
  for (const p of P) { // city dot
    const x = px(p.cx), y = py(p.cy); if (p.troops < 1 && p.owner >= 0) continue;
    if (p.owner < 0) { const s = view.s * 1.4; ctx.fillStyle = INK; ctx.fillRect(x - s, y - s, 2 * s, 2 * s); ctx.fillStyle = "#d8d0aa"; ctx.fillRect(x - s * .6, y - s * .6, s * 1.2, s * 1.2);
      ctx.font = "700 " + Math.max(11, view.s * 2.6 | 0) + "px 'Courier New', monospace"; ctx.textAlign = "center"; ctx.textBaseline = "top"; ctx.fillStyle = "rgba(16,18,22,.8)"; ctx.fillText(Math.floor(p.troops), x, y + s + 2); }
    else counter(x, y, p.troops, p.owner, p.id === G.sel, p.cap ? 1.15 : 1); }
  for (const m of G.moves) { const a = P[m.path[m.i]], b = P[m.path[m.i + 1]], f = m.t / m.dur;
    ctx.strokeStyle = INK; ctx.lineWidth = 2 * dpr; ctx.setLineDash([5 * dpr, 5 * dpr]); ctx.beginPath(); ctx.moveTo(px(a.cx), py(a.cy)); ctx.lineTo(px(b.cx), py(b.cy)); ctx.stroke(); ctx.setLineDash([]);
    counter(px(a.cx + (b.cx - a.cx) * f), py(a.cy + (b.cy - a.cy) * f), m.n, m.owner, false, .8); }
}

/* ---------- game logic ---------- */
function pathTo(from, to) { // BFS through own provinces; final hop may be anything
  const P = G.prov, prev = new Map([[from, -1]]), q = [from];
  while (q.length) { const c = q.shift(); if (c === to) break;
    for (const k of P[c].adj) { if (prev.has(k)) continue; if (k !== to && P[k].owner !== P[from].owner) continue; prev.set(k, c); q.push(k); } }
  if (!prev.has(to)) return null; const path = []; for (let c = to; c !== -1; c = prev.get(c)) path.unshift(c); return path; }
function order(from, to, frac) {
  const P = G.prov, f = P[from]; const path = P[to].owner === f.owner || !f.adj.has(to) ? pathTo(from, to) : [from, to];
  const n = Math.floor(f.troops * frac); if (n < 1 || !path || path.length < 2) return false;
  f.troops -= n; launch(f.owner, path, 0, n); return true; }
function launch(owner, path, i, n) { const P = G.prov, a = P[path[i]], b = P[path[i + 1]], ferry = a.ferry.has(b.id);
  const dur = Math.max(.6, Math.hypot(a.cx - b.cx, a.cy - b.cy) / (ferry ? 12 : 10));
  G.moves.push({ owner, path, i, n, t: 0, dur }); }
function arrive(m) {
  const P = G.prov, d = P[m.path[m.i + 1]];
  if (d.owner === m.owner) { if (m.i + 2 < m.path.length) { launch(m.owner, m.path, m.i + 1, m.n); } else d.troops += m.n; return; }
  const def = d.troops * 1.2; sfx(d.owner < 0 ? 330 : 180, .12);
  if (m.n > def) { const was = d.owner; d.owner = m.owner; d.troops = Math.max(1, m.n - def); dirty = true; sfx(520, .2);
    if (m.owner === 0) say(t("captured") + " ✓"); else if (was === 0) say(t("lost") + " ✗");
    if (m.i + 2 < m.path.length && d.troops >= 2) { const go = Math.floor(d.troops / 2); d.troops -= go; launch(m.owner, m.path, m.i + 1, go); } }
  else d.troops = Math.max(0, (def - m.n) / 1.2);
  if (d.owner >= 0 && d.troops <= 0) d.troops = 0;
}
function aiThink(f) {
  const P = G.prov, mine = P.filter(p => p.owner === f); if (!mine.length) return;
  const lc = G.lc, dist = new Map(); let q = [];
  P.forEach(p => { if (p.owner !== f) { dist.set(p.id, 0); q.push(p.id); } });
  while (q.length) { const nq = []; for (const c of q) for (const k of P[c].adj) if (!dist.has(k)) { dist.set(k, dist.get(c) + 1); nq.push(k); } q = nq; }
  mine.sort((a, b) => b.troops - a.troops);
  for (const p of mine) { if (p.troops < 5) continue;
    let best = null, bs = -1e9;
    for (const k of p.adj) { const o = P[k]; if (o.owner === f) continue;
      const need = o.troops * 1.2 * lc.ratio + 1; if (p.troops * .9 < need) continue;
      const s = (o.owner >= 0 ? 4 : 0) + (o.cap ? 6 : 0) - o.troops * .2 + o.size / G.avg * 3 + Math.random() * 2; if (s > bs) { bs = s; best = o; } }
    if (best) { const n = Math.min(p.troops - 1, Math.max(best.troops * 1.2 * lc.ratio + 2, p.troops * .6)); if (n >= 1) { p.troops -= Math.floor(n); launch(f, [p.id, best.id], 0, Math.floor(n)); } continue; }
    let nxt = null, nd = dist.get(p.id); // reinforce toward the front
    for (const k of p.adj) if (P[k].owner === f && dist.get(k) < nd) { nd = dist.get(k); nxt = k; }
    if (nxt !== null && !p.ferry.has(nxt) || nxt !== null && p.troops > 12) { const n = Math.floor(p.troops * .8); if (n >= 1) { p.troops -= n; launch(f, [p.id, nxt], 0, n); } } }
}
function step(dt) {
  if (!G || G.over || G.paused) return; dt *= G.speed; G.time += dt; const P = G.prov;
  for (const p of P) if (p.owner >= 0) { const cap = 25 + p.size / 6 + (p.cap ? 20 : 0);
    if (p.troops < cap) p.troops += p.prod * dt * (p.owner === 0 ? 1 : G.lc.aiBonus + .3); }
  for (let i = G.moves.length - 1; i >= 0; i--) { const m = G.moves[i]; m.t += dt; if (m.t >= m.dur) { G.moves.splice(i, 1); arrive(m); } }
  for (let f = 1; f <= G.lc.enemies; f++) { G.ai[f] -= dt; if (G.ai[f] <= 0) { G.ai[f] = G.lc.aiInt * (.7 + Math.random() * .6); aiThink(f); } }
  const alive = new Set(); P.forEach(p => p.owner >= 0 && alive.add(p.owner)); G.moves.forEach(m => alive.add(m.owner));
  updateHud(); if (!alive.has(0)) return finish(false);
  let enemies = false; for (let f = 1; f <= G.lc.enemies; f++) if (alive.has(f)) enemies = true; if (!enemies) finish(true);
}
function finish(win) { G.over = true; G.sel = -1; sfx(win ? 700 : 120, .5);
  if (win && !cfg.random) { if (cfg.level >= unlocked && cfg.level < 10) { unlocked = cfg.level + 1; localStorage.pf_unlock = unlocked; } G.cleared = cfg.level; }
  const s = Math.round(G.time), m = (s / 60 | 0) + ":" + String(s % 60).padStart(2, "0");
  $("endP").innerHTML = `<h2>${win ? t("win") : t("lose")}</h2><p>${t("time")} ${m}</p><div class="row">` +
    (win && !cfg.random && cfg.level < 10 ? `<button class="btn big" id="eNext">${t("next")}</button>` : "") +
    (cfg.random ? `<button class="btn big" id="eNext">${t("random")}</button>` : "") +
    `<button class="btn" id="eRe">${t("restart")}</button><button class="btn" id="eMenu">${t("menu")}</button></div>`;
  $("end").classList.add("show");
  const nx = $("eNext"); if (nx) nx.onclick = () => start(cfg.random ? 0 : cfg.level + 1, cfg.random);
  $("eRe").onclick = () => start(cfg.level, cfg.random); $("eMenu").onclick = openMenu; }

/* ---------- UI ---------- */
let msgT; function say(s) { const e = $("msg"); e.textContent = s; e.classList.add("show"); clearTimeout(msgT); msgT = setTimeout(() => e.classList.remove("show"), 1600); }
let ac; function sfx(f, d) { try { ac = ac || new (window.AudioContext || window.webkitAudioContext)(); const o = ac.createOscillator(), g = ac.createGain();
  o.type = "square"; o.frequency.value = f; g.gain.setValueAtTime(.04, ac.currentTime); g.gain.exponentialRampToValueAtTime(.001, ac.currentTime + d); o.connect(g); g.connect(ac.destination); o.start(); o.stop(ac.currentTime + d); } catch (e) {} }
function updateHud() { if (!G) return; const cnt = [0, 0, 0, 0, 0]; G.prov.forEach(p => cnt[p.owner < 0 ? 4 : p.owner] += 1);
  const tot = G.prov.length; const sh = $("share"); let h = ""; const cols = ["#3f74c8", "#dd5a3a", "#3f9e55", "#d9b43a", "#8a8468"];
  for (let i = 0; i < 5; i++) if (cnt[i]) h += `<div style="width:${cnt[i] / tot * 100}%;background:${cols[i]}"></div>`; sh.innerHTML = h;
  $("lvl").textContent = cfg.random ? t("random") : t("lvl") + " " + cfg.level + " · " + cnt[0] + "/" + tot; }
function setPause(p) { if (G) G.paused = p; $("bPause").textContent = p ? "▶" : "⏸"; $("bPause").classList.toggle("on", p); }
function openMenu() { if (G) setPause(true); $("end").classList.remove("show");
  let lv = ""; for (let i = 1; i <= 10; i++) lv += `<button class="lv ${i < unlocked ? "done" : i > unlocked ? "lock" : ""}" data-l="${i}">${i}</button>`;
  $("menuP").innerHTML = `<h2>${t("title")}</h2><p>${t("sub")}</p><div class="levels">${lv}</div>
   <div class="row"><button class="btn big" id="mRand">${t("random")}</button>${G && !G.over ? `<button class="btn" id="mRes">${t("resume")}</button>` : ""}<button class="btn" id="mLang">${t("lang")}</button></div>
   <h3 style="margin:16px 0 0;font-weight:400">${t("how")}</h3><ul>${t("howList").map(s => `<li>${s}</li>`).join("")}</ul>`;
  $("menu").classList.add("show");
  document.querySelectorAll(".lv").forEach(b => b.onclick = () => { const l = +b.dataset.l; if (l <= unlocked) start(l, false); });
  $("mRand").onclick = () => start(0, true); const r = $("mRes"); if (r) r.onclick = () => { $("menu").classList.remove("show"); setPause(false); };
  $("mLang").onclick = () => { lang = lang === "zh" ? "en" : "zh"; localStorage.pf_lang = lang; labels(); openMenu(); updateHud(); }; }
function labels() { $("fLabel").textContent = t("sel"); $("bAll").textContent = t("all"); document.documentElement.lang = lang === "zh" ? "zh-HK" : "en"; }

$("bMenu").onclick = openMenu;
$("bPause").onclick = () => G && setPause(!G.paused);
$("bSpeed").onclick = () => { if (!G) return; G.speed = G.speed === 1 ? 2 : G.speed === 2 ? 3 : 1; $("bSpeed").textContent = G.speed + "x"; };
document.querySelectorAll(".f").forEach(b => b.onclick = () => { G.frac = +b.dataset.f; document.querySelectorAll(".f").forEach(x => x.classList.toggle("on", x === b)); });
$("bAll").onclick = () => { if (!G) return; document.querySelectorAll(".f").forEach(x => x.classList.toggle("on", x.dataset.f === "1")); G.frac = 1; };
addEventListener("keydown", e => { if (e.key === "Escape" && G) G.sel = -1; else if (e.key === " ") { e.preventDefault(); G && setPause(!G.paused); }
  else if ("123".includes(e.key) && G) document.querySelectorAll(".f")[+e.key - 1].click(); });
cv.addEventListener("contextmenu", e => { e.preventDefault(); if (G) G.sel = -1; });
cv.addEventListener("pointerdown", e => {
  if (!G || G.over || G.paused) return; const r = cv.getBoundingClientRect(), dpr = devicePixelRatio || 1;
  const mx = ((e.clientX - r.left) * dpr - view.ox) / view.s, my = ((e.clientY - r.top) * dpr - view.oy) / view.s;
  const P = G.prov; let hit = -1;
  const x = Math.floor(mx), y = Math.floor(my); if (x >= 0 && y >= 0 && x < W && y < H) hit = G.pid[y * W + x];
  let bd = view.s * 5 / view.s; for (const p of P) { const d = Math.hypot(p.cx - mx, p.cy - my); if (d < 4 && d < bd + 100) { if (hit < 0 || d < 4) { hit = p.id; bd = d; } } }  // forgiving on counters
  if (hit < 0) { G.sel = -1; return; }
  const p = P[hit];
  if (G.sel < 0) { if (p.owner === 0 && p.troops >= 1) { G.sel = hit; sfx(440, .05); } else if (p.owner === 0) say(t("noTroops")); return; }
  if (hit === G.sel) { G.sel = -1; return; }
  if (p.owner === 0 && !P[G.sel].adj.has(hit) && p.troops >= 1 && false) return;
  if (order(G.sel, hit, G.frac)) { sfx(600, .06); G.stats.sent++; if (P[G.sel].troops < 1) G.sel = p.owner === 0 ? hit : -1; }
  else if (p.owner === 0 && p.troops >= 1) G.sel = hit; else G.sel = -1;
});

let last = performance.now();
function loop(now) { const dt = Math.min(.1, (now - last) / 1000); last = now; if (G) G.anim = (G.anim + dt * .5) % 1; step(dt); draw(); requestAnimationFrame(loop); }
labels(); resize(); openMenu(); requestAnimationFrame(loop);
window.__pf = { start, get G() { return G; } };
})();
