"use strict";
/* Pixel Frontline v4 - Pixel Conquest inspired visual & gameplay overhaul */
(function () {
const $ = id => document.getElementById(id);
const W = 160, H = 100, TICK = 0.05;
const BASE = [["#3f74c8", "藍色", "Blue"], ["#dd5a3a", "敵軍（紅色）", "Red"], ["#3f9e55", "綠色", "Green"], ["#d9b43a", "黃色", "Yellow"], ["#965abe", "紫色", "Purple"], ["#32a0aa", "青色", "Teal"], ["#e28c32", "橙色", "Orange"], ["#c85a8c", "粉色", "Pink"]];
const NEUT = [180, 174, 142], SEA = [141, 185, 220], SEA_DARK = [15, 29, 51], LAND_T = [108, 136, 98], INK = "#101216";
const hex = h => [1, 3, 5].map(i => parseInt(h.substr(i, 2), 16));
const light = b => "rgb(" + b.map(v => Math.round(v + (255 - v) * .58)).join(",") + ")";
const mkFac = (h, zh, en, extra) => { const b = hex(h); return Object.assign({ b, l: light(b), h, n: [zh, en] }, extra || {}); };
const rgb = b => `rgb(${b[0]},${b[1]},${b[2]})`;
let lang = localStorage.pf_lang || ((navigator.language || "").startsWith("zh") ? "zh" : "en");
const L = (zh, en) => lang === "zh" ? zh : en;
const hy = (a, b) => Math.sqrt(a * a + b * b);
const STANCE = [{ ratio: 1.8, fr: .45 }, { ratio: 1.3, fr: .65 }, { ratio: 1.0, fr: .85 }, { ratio: 1.0, fr: .97 }];
const stName = i => [L("謹慎", "Careful"), L("平衡", "Balanced"), L("激進", "Aggressive"), L("矛頭", "Spearhead")][i];
const COST = { inf: 20, arm: 40, art: 35, fort: 60, depot: 60, fact: 80, fleet: 50 };
const UNIT = { inf: [10, [1, 0, 0]], arm: [6, [0, 1, 0]], art: [8, [0, 0, 1]] };
const DIFFS = [
  { id: "easy", n: ["簡單", "Easy"], aiInt: 1.3, aiBonus: .75, ratio: 1.4 },
  { id: "norm", n: ["普通", "Normal"], aiInt: 1.0, aiBonus: 1.0, ratio: 1.2 },
  { id: "hard", n: ["困難", "Hard"], aiInt: .75, aiBonus: 1.25, ratio: 1.05 }
];
const PALETTE = ["#3f74c8", "#dd5a3a", "#3f9e55", "#d9b43a", "#965abe", "#32a0aa", "#e28c32", "#c85a8c", "#546e7a", "#8d6e63"];

/* ---------- user profile & prefs ---------- */
let prof = {
  name: localStorage.pf_name || "",
  color: localStorage.pf_color || "#3f74c8",
  trophies: +(localStorage.pf_trophy || 150),
  points: +(localStorage.pf_pts || 300),
  hideIcons: localStorage.pf_hide === "1",
  sfxOn: localStorage.pf_sfx !== "0",
  tileMode: localStorage.pf_tile === "1"
};
let unlocked = +(localStorage.pf_unlock || 1);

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
const N4 = [[1, 0], [-1, 0], [0, 1], [0, -1]];

/* ---------- map generation ---------- */
function newProv(i, x, y) { return { id: i, cx: x, cy: y, size: 0, owner: -1, troops: 0, morale: 1, prod: 0, inc: 0, adj: new Set(), ferry: new Set(), sx: 0, sy: 0,
  cap: false, fort: false, depot: false, fact: false, auto: false, sup: true, fleet: 0, coast: false, mix: [1, 0, 0], pop: 0, gdp: 0, state: -1, name: "" }; }
function assemble(pid, seeds) {
  const prov = seeds.map((s, i) => newProv(i, s[0], s[1]));
  let landN = 0;
  for (let p = 0; p < W * H; p++) { const k = pid[p]; if (k < 0) continue; landN++; const o = prov[k]; o.size++; o.sx += p % W; o.sy += p / W | 0; }
  for (const o of prov) { o.size = Math.max(1, o.size); o.sx /= o.size; o.sy /= o.size; }
  for (let p = 0; p < W * H; p++) { const k = pid[p]; if (k < 0) continue; const o = prov[k]; const x = p % W, y = p / W | 0;
    if (hy(x - o.sx, y - o.sy) < hy(o.cx - o.sx, o.cy - o.sy) - 1e-9 && pid[o.cy * W + o.cx] === k) { o.cx = x; o.cy = y; } }
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) { const a = pid[y * W + x]; if (a < 0) continue;
    if (x + 1 < W) { const b = pid[y * W + x + 1]; if (b >= 0 && b !== a) { prov[a].adj.add(b); prov[b].adj.add(a); } }
    if (y + 1 < H) { const b = pid[(y + 1) * W + x]; if (b >= 0 && b !== a) { prov[a].adj.add(b); prov[b].adj.add(a); } }
    if (x === 0 || y === 0 || x === W - 1 || y === H - 1 || pid[y * W + x + 1] < 0 || pid[y * W + x - 1] < 0 || pid[(y + 1) * W + x] < 0 || pid[(y - 1) * W + x] < 0) prov[a].coast = true; }
  const ferries = [], uf = prov.map((_, i) => i), find = i => uf[i] === i ? i : (uf[i] = find(uf[i]));
  prov.forEach(a => a.adj.forEach(b => uf[find(a.id)] = find(b)));
  for (;;) { let best = null, bd = 1e9;
    for (const a of prov) for (const b of prov) if (a.id < b.id && find(a.id) !== find(b.id)) { const d = hy(a.cx - b.cx, a.cy - b.cy); if (d < bd) { bd = d; best = [a, b]; } }
    if (!best) break; best[0].adj.add(best[1].id); best[1].adj.add(best[0].id); best[0].ferry.add(best[1].id); best[1].ferry.add(best[0].id);
    ferries.push([best[0].id, best[1].id]); uf[find(best[0].id)] = find(best[1].id); best[0].coast = best[1].coast = true; }
  const avg = landN / prov.length;
  for (const o of prov) { o.prod = .22 + .3 * o.size / avg; o.inc = .12 + .12 * o.size / avg; }
  return { pid, prov, ferries, avg };
}
function growth(pid, seeds, stateOf, land, heap, done, ns) {
  const pri = (x, y, k) => hy(x - seeds[k][0], y - seeds[k][1]) * (.8 + .4 * vnoise(x * .17, y * .17, ns + 7));
  while (heap.size) { const [, [p, k]] = heap.pop(); if (done[p]) continue; done[p] = 1; pid[p] = k; const x = p % W, y = p / W | 0;
    for (const [dx, dy] of N4) { const nx = x + dx, ny = y + dy; if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
      const q = ny * W + nx; if (land[q] && !done[q] && (!stateOf || stateOf[q] === stateOf[p])) heap.push(pri(nx, ny, k), [q, k]); } }
}
function genMap(seed, N) {
  const R = rng(seed), ns = seed & 0xffff, val = new Float32Array(W * H);
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const n = vnoise(x * .045, y * .045, ns) * .6 + vnoise(x * .11, y * .11, ns + 1) * .3 + vnoise(x * .24, y * .24, ns + 2) * .1;
    const d = hy((x - W / 2) / (W / 2), (y - H / 2) / (H / 2)); val[y * W + x] = n - d * .5; }
  const sorted = Float32Array.from(val).sort(), thr = sorted[Math.floor(W * H * 0.36)];
  const land = new Uint8Array(W * H); for (let i = 0; i < W * H; i++) land[i] = val[i] > thr ? 1 : 0;
  const landPx = []; for (let i = 0; i < W * H; i++) if (land[i]) landPx.push(i);
  const seeds = [];
  for (let k = 0; k < N; k++) { let best = -1, bd = -1;
    for (let c = 0; c < 14; c++) { const p = landPx[Math.floor(R() * landPx.length)], x = p % W, y = p / W | 0; let md = 1e9;
      for (const s of seeds) md = Math.min(md, hy(x - s[0], y - s[1])); if (md > bd) { bd = md; best = p; } }
    seeds.push([best % W, best / W | 0]); }
  const pid = new Int16Array(W * H).fill(-1), heap = new Heap(), done = new Uint8Array(W * H);
  seeds.forEach((s, k) => heap.push(0, [s[1] * W + s[0], k])); growth(pid, seeds, null, land, heap, done, ns);
  const m = assemble(pid, seeds); m.R = R; return m;
}
function genReal(sc, seed) {
  const R = rng(seed), M = MAPS[sc.map], bin = atob(M.grid), cg = new Uint8Array(W * H); for (let i = 0; i < W * H; i++) cg[i] = bin.charCodeAt(i);
  const C = M.c, iso2c = {}; C.forEach((c, i) => iso2c[c[0]] = i + 1);
  const cnt = new Array(C.length + 1).fill(0); for (let i = 0; i < W * H; i++) cnt[cg[i]]++;
  const groups = sc.groups.map(g => ({ ...g, ids: g.m.map(m => iso2c[m]).filter(id => id && cnt[id] > 0) })).filter(g => g.ids.length);
  const stateOf = new Array(C.length + 1).fill(-1), states = [];
  groups.forEach((g, gi) => { g.ids.forEach(id => stateOf[id] = gi); states.push({ name: g.n, pop: g.ids.reduce((a, id) => a + C[id - 1][2], 0), gdp: g.ids.reduce((a, id) => a + C[id - 1][3], 0), group: gi }); });
  for (let id = 1; id <= C.length; id++) if (cnt[id] > 0 && stateOf[id] < 0) { stateOf[id] = states.length; states.push({ name: [C[id - 1][1], C[id - 1][1]], pop: C[id - 1][2], gdp: C[id - 1][3], group: -1 }); }
  const st = new Int16Array(W * H).fill(-1), land = new Uint8Array(W * H); let landN = 0;
  for (let i = 0; i < W * H; i++) if (cg[i]) { st[i] = stateOf[cg[i]]; land[i] = 1; landN++; }
  const per = landN / (sc.provs || 80), cells = states.map(() => []); for (let i = 0; i < W * H; i++) if (st[i] >= 0) cells[st[i]].push(i);
  const seeds = [], seedState = [];
  states.forEach((s, si) => { const n = Math.max(1, Math.min(s.group >= 0 ? 16 : 3, Math.round(cells[si].length / per))), mine = [];
    for (let k = 0; k < n; k++) { let best = -1, bd = -1; for (let c = 0; c < 16; c++) { const p = cells[si][Math.floor(R() * cells[si].length)], x = p % W, y = p / W | 0; let md = 1e9;
      for (const q of mine) md = Math.min(md, hy(x - q[0], y - q[1])); if (md > bd) { bd = md; best = p; } }
      const sd = [best % W, best / W | 0]; mine.push(sd); seeds.push(sd); seedState.push(si); } });
  const pid = new Int16Array(W * H).fill(-1), heap = new Heap(), done = new Uint8Array(W * H), ns = seed & 0xffff;
  seeds.forEach((s, k) => heap.push(0, [s[1] * W + s[0], k]));
  const stateAt = new Int16Array(W * H); for (let i = 0; i < W * H; i++) stateAt[i] = st[i];
  growth(pid, seeds, stateAt, land, heap, done, ns);
  for (let guard = 0; guard < 40; guard++) {
    let added = false; const seen = new Uint8Array(W * H);
    for (let i = 0; i < W * H; i++) { if (!land[i] || done[i] || seen[i]) continue; const comp = [], q = [i]; seen[i] = 1;
      while (q.length) { const c = q.pop(); comp.push(c); const x = c % W, y = c / W | 0; for (const [dx, dy] of N4) { const nx = x + dx, ny = y + dy; if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
        const n2 = ny * W + nx; if (land[n2] && !done[n2] && !seen[n2] && st[n2] === st[c]) { seen[n2] = 1; q.push(n2); } } }
      if (comp.length < 3) { comp.forEach(c => { land[c] = 0; done[c] = 1; }); continue; }
      let sx = 0, sy = 0; comp.forEach(c => { sx += c % W; sy += c / W | 0; }); sx /= comp.length; sy /= comp.length;
      let bp = comp[0], bd = 1e9; comp.forEach(c => { const d = hy(c % W - sx, (c / W | 0) - sy); if (d < bd) { bd = d; bp = c; } });
      seeds.push([bp % W, bp / W | 0]); seedState.push(st[bp]); heap.push(0, [bp, seeds.length - 1]); added = true; }
    if (!added) break; growth(pid, seeds, stateAt, land, heap, done, ns); }
  const m = assemble(pid, seeds), P = m.prov; m.R = R;
  const tot = states.map(() => 0); P.forEach(p => { p.state = seedState[p.id]; tot[p.state] += p.size; });
  const totPop = states.reduce((a, s) => a + s.pop, 0), totGdp = states.reduce((a, s) => a + s.gdp, 0), avgPop = totPop / P.length, avgGdp = totGdp / P.length;
  P.forEach(p => { const s = states[p.state]; p.name = s.name; p.pop = s.pop * p.size / tot[p.state] / 1e6; p.gdp = s.gdp * p.size / tot[p.state] / 1000;
    p.prod = .18 + .3 * Math.min(3, p.pop * 1e6 / avgPop); p.inc = .05 + .12 * Math.min(4, p.gdp * 1000 / avgGdp); });
  m.groups = groups; m.states = states; return m;
}

/* ---------- scenarios ---------- */
const G_ = (key, zh, en, col, m, side) => ({ key, n: [zh, en], c: col, m, side });
function hslHex(h, s, l) { const a = s * Math.min(l, 1 - l), f = n => { const k = (n + h / 30) % 12; return Math.round(255 * (l - a * Math.max(-1, Math.min(k - 3, 9 - k, 1)))); };
  return "#" + [f(0), f(8), f(4)].map(v => v.toString(16).padStart(2, "0")).join(""); }
const SC = {
  e1913: { map: "europe", provs: 90, hot: false, n: ["第一次世界大戰 (1913)", "WWI (1913)"], groups: [
    G_("GBR", "大英帝國", "British Empire", "#f06856", ["GBR", "IRL"], "ent"), G_("FRA", "法國", "France", "#4e71e0", ["FRA"], "ent"),
    G_("RUS", "俄羅斯帝國", "Russian Empire", "#246e38", ["RUS", "UKR", "BLR", "POL", "LTU", "LVA", "EST", "FIN", "MDA", "GEO", "ARM", "AZE", "KAZ", "UZB", "TKM", "KGZ", "TJK"], "ent"),
    G_("DEU", "德意志帝國", "German Empire", "#4b4e54", ["DEU"], "cen"), G_("AUH", "奧匈帝國", "Austria-Hungary", "#d9a938", ["AUT", "HUN", "CZE", "SVK", "SVN", "HRV", "BIH"], "cen"),
    G_("OTT", "鄂圖曼", "Ottoman Empire", "#a8242c", ["TUR", "SYR", "IRQ", "LBN", "JOR", "CYN"], "cen"), G_("ITA", "意大利", "Italy", "#3ea854", ["ITA"]),
    G_("SRB", "塞爾維亞", "Serbia", "#8a5ac8", ["SRB", "MNE", "MKD", "KOS"], "ent"), G_("ROU", "羅馬尼亞", "Romania", "#f0c090", ["ROU"]),
    G_("BGR", "保加利亞", "Bulgaria", "#2f8f6f", ["BGR"], "cen"), G_("GRC", "希臘", "Greece", "#a0a8e0", ["GRC"], "ent"), G_("ESP", "西班牙", "Spain", "#b8a85c", ["ESP"]),
    G_("PRT", "葡萄牙", "Portugal", "#1e6e48", ["PRT"]), G_("SWE", "瑞典", "Sweden", "#266e9c", ["SWE"]), G_("NOR", "挪威", "Norway", "#8c1e28", ["NOR"]),
    G_("DNK", "丹麥", "Denmark", "#b82854", ["DNK"]), G_("NLD", "荷蘭", "Netherlands", "#e08a2a", ["NLD"]), G_("BEL", "比利時", "Belgium", "#d9b84a", ["BEL"], "ent"), G_("CHE", "瑞士", "Switzerland", "#e03a3a", ["CHE"]) ] },
  e1939: { map: "europe", provs: 90, hot: true, n: ["第二次世界大戰 (1939)", "WWII (1939)"], groups: [
    G_("GBR", "英國", "United Kingdom", "#f06856", ["GBR"], "all"), G_("FRA", "法國", "France", "#4e71e0", ["FRA"], "all"), G_("POL", "波蘭", "Poland", "#f090b8", ["POL"], "all"),
    G_("DEU", "德國", "Germany", "#4b4e54", ["DEU", "AUT", "CZE"], "axis"), G_("ITA", "意大利", "Italy", "#3ea854", ["ITA", "ALB"], "axis"), G_("HUN", "匈牙利", "Hungary", "#8c4a2a", ["HUN", "SVK"], "axis"),
    G_("ROU", "羅馬尼亞", "Romania", "#f0c090", ["ROU"], "axis"), G_("BGR", "保加利亞", "Bulgaria", "#2f8f6f", ["BGR"], "axis"),
    G_("SOV", "蘇聯", "Soviet Union", "#246e38", ["RUS", "UKR", "BLR", "MDA", "GEO", "ARM", "AZE", "KAZ", "UZB", "TKM", "KGZ", "TJK"]),
    G_("YUG", "南斯拉夫", "Yugoslavia", "#8a5ac8", ["SRB", "HRV", "BIH", "SVN", "MNE", "MKD", "KOS"]), G_("GRC", "希臘", "Greece", "#a0a8e0", ["GRC"], "all"), G_("TUR", "土耳其", "Turkey", "#a8242c", ["TUR"]),
    G_("ESP", "西班牙", "Spain", "#b8a85c", ["ESP"]), G_("PRT", "葡萄牙", "Portugal", "#1e6e48", ["PRT"]), G_("SWE", "瑞典", "Sweden", "#266e9c", ["SWE"]), G_("NOR", "挪威", "Norway", "#8c1e28", ["NOR"]),
    G_("DNK", "丹麥", "Denmark", "#b82854", ["DNK"]), G_("NLD", "荷蘭", "Netherlands", "#e08a2a", ["NLD"]), G_("BEL", "比利時", "Belgium", "#d9b84a", ["BEL"]), G_("FIN", "芬蘭", "Finland", "#58d4a8", ["FIN"]),
    G_("CHE", "瑞士", "Switzerland", "#e03a3a", ["CHE"]), G_("IRL", "愛爾蘭", "Ireland", "#58b060", ["IRL"]) ] },
  e1974: { map: "europe", provs: 90, hot: false, n: ["歐洲 1974 (冷戰)", "Europe 1974 (Cold War)"], groups: [
    G_("SOV", "蘇聯", "Soviet Union", "#246e38", ["RUS", "UKR", "BLR", "EST", "LVA", "LTU", "MDA", "GEO", "ARM", "AZE", "KAZ", "UZB", "TKM", "KGZ", "TJK"], "wp"),
    G_("POL", "波蘭", "Poland", "#f090b8", ["POL"], "wp"), G_("CSK", "捷克斯洛伐克", "Czechoslovakia", "#6aa0d8", ["CZE", "SVK"], "wp"), G_("HUN", "匈牙利", "Hungary", "#8c4a2a", ["HUN"], "wp"),
    G_("ROU", "羅馬尼亞", "Romania", "#f0c090", ["ROU"], "wp"), G_("BGR", "保加利亞", "Bulgaria", "#2f8f6f", ["BGR"], "wp"),
    G_("DEU", "德國", "Germany", "#4b4e54", ["DEU"], "nato"), G_("GBR", "英國", "United Kingdom", "#f06856", ["GBR"], "nato"), G_("FRA", "法國", "France", "#4e71e0", ["FRA"], "nato"),
    G_("ITA", "意大利", "Italy", "#3ea854", ["ITA"], "nato"), G_("ESP", "西班牙", "Spain", "#b8a85c", ["ESP"]), G_("PRT", "葡萄牙", "Portugal", "#1e6e48", ["PRT"], "nato"), G_("NOR", "挪威", "Norway", "#8c1e28", ["NOR"], "nato"),
    G_("DNK", "丹麥", "Denmark", "#b82854", ["DNK"], "nato"), G_("NLD", "荷蘭", "Netherlands", "#e08a2a", ["NLD"], "nato"), G_("BEL", "比利時", "Belgium", "#d9b84a", ["BEL", "LUX"], "nato"),
    G_("GRC", "希臘", "Greece", "#a0a8e0", ["GRC"], "nato"), G_("TUR", "土耳其", "Turkey", "#a8242c", ["TUR"], "nato"), G_("ISL", "冰島", "Iceland", "#d0cc54", ["ISL"], "nato"),
    G_("YUG", "南斯拉夫", "Yugoslavia", "#8a5ac8", ["SRB", "HRV", "BIH", "SVN", "MNE", "MKD", "KOS"]), G_("ALB", "阿爾巴尼亞", "Albania", "#aa3a3a", ["ALB"]), G_("SWE", "瑞典", "Sweden", "#266e9c", ["SWE"]),
    G_("FIN", "芬蘭", "Finland", "#58d4a8", ["FIN"]), G_("AUT", "奧地利", "Austria", "#62c088", ["AUT"]), G_("CHE", "瑞士", "Switzerland", "#e03a3a", ["CHE"]), G_("IRL", "愛爾蘭", "Ireland", "#58b060", ["IRL"]) ] },
  e2026: { map: "europe", provs: 90, hot: false, n: ["歐洲 2026", "Europe 2026"], groups: null },
  a1974: { map: "asia", provs: 72, hot: false, n: ["亞洲 1974", "Asia 1974"], groups: [
    G_("SOV", "蘇聯", "Soviet Union", "#246e38", ["RUS", "KAZ", "UZB", "TKM", "KGZ", "TJK"]), G_("CHN", "中國", "China", "#ebb44a", ["CHN"]), G_("IND", "印度", "India", "#e07a4a", ["IND"]), G_("JPN", "日本", "Japan", "#f0e4a8", ["JPN"]),
    G_("IDN", "印尼", "Indonesia", "#e85a5a", ["IDN"]), G_("PAK", "巴基斯坦", "Pakistan", "#1e6e3a", ["PAK"]), G_("MMR", "緬甸", "Burma", "#d0a878", ["MMR"]), G_("THA", "泰國", "Thailand", "#324aa8", ["THA"]),
    G_("VNM", "越南", "Vietnam", "#7a6830", ["VNM"]), G_("KOR", "南韓", "South Korea", "#687aa8", ["KOR"]), G_("PRK", "北韓", "North Korea", "#7a2434", ["PRK"]), G_("PHL", "菲律賓", "Philippines", "#7a8ad8", ["PHL"]),
    G_("MYS", "馬來西亞", "Malaysia", "#1c387a", ["MYS"]), G_("MNG", "蒙古", "Mongolia", "#965abe", ["MNG"]), G_("SAU", "沙特", "Saudi Arabia", "#4a9a4a", ["SAU"]), G_("IRN", "伊朗", "Iran", "#588a28", ["IRN"]),
    G_("AFG", "阿富汗", "Afghanistan", "#8c5c4a", ["AFG"]), G_("BGD", "孟加拉", "Bangladesh", "#268a5a", ["BGD"]), G_("NPL", "尼泊爾", "Nepal", "#9a2a3a", ["NPL"]), G_("LAO", "寮國", "Laos", "#6a3a7a", ["LAO"]),
    G_("KHM", "柬埔寨", "Cambodia", "#4a4a4a", ["KHM"]), G_("LKA", "斯里蘭卡", "Sri Lanka", "#a04a2a", ["LKA"]), G_("TWN", "台灣", "Taiwan", "#3a6ad8", ["TWN"]) ] },
  a2026: { map: "asia", provs: 72, hot: false, n: ["亞洲 2026", "Asia 2026"], groups: [
    G_("RUS", "俄羅斯", "Russia", "#246e38", ["RUS"]), G_("KAZ", "哈薩克", "Kazakhstan", "#1c98a8", ["KAZ"]), G_("CHN", "中國", "China", "#ebb44a", ["CHN"]), G_("IND", "印度", "India", "#e07a4a", ["IND"]),
    G_("JPN", "日本", "Japan", "#f0e4a8", ["JPN"]), G_("IDN", "印尼", "Indonesia", "#e85a5a", ["IDN"]), G_("PAK", "巴基斯坦", "Pakistan", "#1e6e3a", ["PAK"]), G_("MMR", "緬甸", "Myanmar", "#d0a878", ["MMR"]),
    G_("THA", "泰國", "Thailand", "#324aa8", ["THA"]), G_("VNM", "越南", "Vietnam", "#7a6830", ["VNM"]), G_("KOR", "南韓", "South Korea", "#687aa8", ["KOR"]), G_("PRK", "北韓", "North Korea", "#7a2434", ["PRK"]),
    G_("PHL", "菲律賓", "Philippines", "#7a8ad8", ["PHL"]), G_("MYS", "馬來西亞", "Malaysia", "#1c387a", ["MYS"]), G_("MNG", "蒙古", "Mongolia", "#965abe", ["MNG"]), G_("SAU", "沙特", "Saudi Arabia", "#4a9a4a", ["SAU"]),
    G_("IRN", "伊朗", "Iran", "#588a28", ["IRN"]), G_("AFG", "阿富汗", "Afghanistan", "#8c5c4a", ["AFG"]), G_("UZB", "烏茲別克", "Uzbekistan", "#5aaae0", ["UZB"]), G_("BGD", "孟加拉", "Bangladesh", "#268a5a", ["BGD"]),
    G_("NPL", "尼泊爾", "Nepal", "#9a2a3a", ["NPL"]), G_("LAO", "寮國", "Laos", "#6a3a7a", ["LAO"]), G_("KHM", "柬埔寨", "Cambodia", "#4a4a4a", ["KHM"]), G_("LKA", "斯里蘭卡", "Sri Lanka", "#a04a2a", ["LKA"]), G_("TWN", "台灣", "Taiwan", "#3a6ad8", ["TWN"]) ] },
  west: { map: "europe", provs: 90, hot: true, n: ["西線戰場", "Western Front"], groups: [
    G_("FRA", "法國", "France", "#4e71e0", ["FRA"], "all"), G_("GBR", "英國", "United Kingdom", "#f06856", ["GBR"], "all"),
    G_("DEU", "德國", "Germany", "#4b4e54", ["DEU"], "axis"), G_("BEL", "比利時", "Belgium", "#d9b84a", ["BEL"], "all"),
    G_("NLD", "荷蘭", "Netherlands", "#e08a2a", ["NLD"], "all"), G_("ITA", "意大利", "Italy", "#3ea854", ["ITA"], "axis"),
    G_("ESP", "西班牙", "Spain", "#b8a85c", ["ESP"]), G_("CHE", "瑞士", "Switzerland", "#e03a3a", ["CHE"]) ] }
};
const EUR_ISO = ["ALB", "AUT", "BLR", "BEL", "BIH", "BGR", "HRV", "CYP", "CZE", "DNK", "EST", "FIN", "FRA", "GEO", "DEU", "GRC", "HUN", "ISL", "IRL", "ITA", "LVA", "LTU", "MDA", "MNE", "NLD", "MKD", "NOR", "POL", "PRT", "ROU", "RUS", "SRB", "SVK", "SVN", "ESP", "SWE", "CHE", "TUR", "UKR", "GBR"];
const EUR_COL = { RUS: "#246e38", UKR: "#1f3e6e", DEU: "#4b4e54", FRA: "#4e71e0", GBR: "#f06856", POL: "#f090b8", ESP: "#b8a85c", ITA: "#3ea854", TUR: "#a8242c", SWE: "#266e9c", NOR: "#8c1e28", FIN: "#58d4a8", ROU: "#f0c090", GRC: "#a0a8e0", PRT: "#1e6e48", IRL: "#58b060", NLD: "#e08a2a", BEL: "#d9b84a", CHE: "#e03a3a", AUT: "#62c088", HUN: "#8c4a2a", CZE: "#6882c8", BGR: "#2f8f6f", BLR: "#6e5a1e" };
(function () { if (!window.MAPS) return; const names = {}; MAPS.europe.c.forEach(c => names[c[0]] = c[1]);
  SC.e2026.groups = EUR_ISO.map((iso, i) => G_(iso, names[iso] || iso, names[iso] || iso, EUR_COL[iso] || hslHex((i * 137.5) % 360, .55, .52), [iso])); })();

/* ---------- screen router ---------- */
function showScreen(id) {
  document.querySelectorAll(".screen").forEach(s => s.classList.toggle("show", s.id === id));
  if (id === "scrGame") resize();
}
function closeModals() { document.querySelectorAll(".modal").forEach(m => m.classList.remove("show")); }

/* ---------- core state ---------- */
let G = null, cfg = {};
const off = document.createElement("canvas"); off.width = W; off.height = H;
const octx = off.getContext("2d"), img = octx.createImageData(W, H);
const cv = $("cv"), ctx = cv.getContext("2d");
let view = { s: 4, ox: 0, oy: 0, zoom: 1, px: 0, py: 0 }, dirty = true, showSupply = false, uiFrac = .5, drawMode = false, drawPts = null;
let statsMode = "cas"; // "cas" | "eco"
const rnd = () => G.rnd();
const F = f => G.facs[f];
const fname = f => F(f).n[lang === "zh" ? 0 : 1];

function levelCfg(o) {
  const df = DIFFS.find(d => d.id === (o.diff || "norm")) || DIFFS[1];
  let c;
  if (o.mode === "br") c = { provs: 46, enemies: 7, garrison: 5, aiInt: 1.7, aiBonus: .95, ratio: 1.2 };
  else if (o.mode === "dip") c = { provs: 32, enemies: 3, garrison: 5, aiInt: 1.8, aiBonus: .95, ratio: 1.25 };
  else if (o.mode === "mp") c = { provs: 30, enemies: 3, garrison: 5, aiInt: 2, aiBonus: .9, ratio: 1.3 };
  else if (o.sc) c = { provs: 0, enemies: 0, garrison: 4, aiInt: 2.0, aiBonus: 1.0, ratio: 1.25 };
  else { const l = o.random ? 4 : o.level; c = { provs: 14 + l * 3, enemies: l < 3 ? 1 : l < 6 ? 2 : 3, garrison: 3 + l * .8, aiInt: Math.max(.9, 2.8 - l * .2), aiBonus: .7 + l * .05, ratio: Math.max(1.05, 1.5 - l * .05) }; }
  return { ...c, aiInt: c.aiInt * df.aiInt, aiBonus: c.aiBonus * df.aiBonus, ratio: c.ratio * (df.ratio / 1.2) };
}
function setRel(a, b, v) { G.rel[a][b] = G.rel[b][a] = v; }
function newGame(o, seed, m, facs, relInit, me, hum) {
  const nf = facs.length, rel = [];
  for (let i = 0; i < nf; i++) { rel.push([]); for (let j = 0; j < nf; j++) rel[i].push(i === j ? "self" : relInit(i, j)); }
  const lc = levelCfg(o);
  G = { ...m, lc, nf, rel, facs, me, hum: new Set(hum), moves: [], skulls: [], sel: -1, stance: Array(nf).fill(1), autoAll: Array(nf).fill(false), fronts: Array(nf).fill(null), master: Array(nf).fill(-1),
    paused: false, speed: 1, time: 0, tick: 0, acc: 0, over: false, seed, o, rnd: rng(seed ^ 0x5bd1e995), anim: 0, net: null, spec: !!o.spectate,
    gold: Array(nf).fill(40), inf: Array(nf).fill(0), cas: Array(nf).fill(0), supT: 0, autoT: 0, indT: 5, cscale: 1 };
  G.ai = Array.from({ length: nf }, () => 1 + rnd()); G.diplo = Array.from({ length: nf }, () => 8 + rnd() * 8);
  G.cscale = G.prov.length > 50 ? .72 : 1; cfg = o; view.zoom = 1; view.px = 0; view.py = 0; return G;
}
function startRandom(o, seed, me, hum) {
  seed = seed || (Math.random() * 1e9 | 0); const lc = levelCfg(o), m = genMap(seed, lc.provs), R = m.R, P = m.prov, nf = lc.enemies + 1;
  const facs = Array.from({ length: nf }, (_, i) => i === 0 && !o.spectate ? mkFac(prof.color, prof.name || BASE[0][1], prof.name || BASE[0][2]) : mkFac(BASE[i][0], BASE[i][1], BASE[i][2]));
  newGame(o, seed, m, facs, () => o.mode === "dip" ? "peace" : "war", me || 0, hum || (o.spectate ? [] : [me || 0]));
  const picks = [P[Math.floor(R() * P.length)]];
  while (picks.length < nf) { let best = null, bd = -1;
    for (const p of P) { if (picks.includes(p)) continue; const d = Math.min(...picks.map(q => hy(p.cx - q.cx, p.cy - q.cy))); if (d > bd) { bd = d; best = p; } } picks.push(best); }
  P.forEach(p => { p.owner = -1; p.troops = Math.round(lc.garrison + R() * 4 + p.size / G.avg * 2); });
  picks.forEach((p, i) => { p.owner = i; p.troops = 20; p.prod *= 1.8; p.cap = true;
    const nb = [...p.adj].map(k => P[k]).filter(q => q.owner < 0 && !p.ferry.has(q.id)); if (nb.length) { const q = nb[Math.floor(R() * nb.length)]; q.owner = i; q.troops = 8; } });
  afterStart(); say(modeName(o));
}
function startScenario(key, me, spectate, mode, diff) {
  const sc = SC[key], seed = 4242 + key.length * 77; const m = genReal(sc, seed), P = m.prov, groups = m.groups;
  const facs = groups.map(g => mkFac(g.c, g.n[0], g.n[1], { side: g.side }));
  const isBr = mode === "br";
  const o = { sc: key, spectate: !!spectate, scMode: isBr ? "br" : "dip", diff: diff || "norm" };
  newGame(o, seed, m, facs, (i, j) => {
    if (isBr) return "war";
    const a = facs[i].side, b = facs[j].side;
    if (a && a === b) return "ally";
    if (a && b && a !== b && sc.hot) return "war";
    return "peace";
  }, me, spectate ? [] : [me]);
  P.forEach(p => { const s = m.states[p.state]; if (s.group >= 0) { p.owner = s.group; p.troops = Math.round(4 + p.prod * 8); } else { p.owner = -1; p.troops = Math.round(3 + p.prod * 6); } });
  groups.forEach((g, gi) => { const mine = P.filter(p => p.owner === gi); if (!mine.length) return; const c = mine.reduce((a, b) => b.gdp > a.gdp ? b : a); c.cap = true; c.troops += 12; });
  afterStart(); say(sc.n[lang === "zh" ? 0 : 1]);
}
function afterStart() { dirty = true; drawMode = false; closeModals(); showScreen("scrGame"); $("statsPop").classList.remove("show"); $("spdDrop").classList.remove("show"); supply(); syncUi(); updateHud(); setPause(false); }
function modeName(o) { if (o.sc) return SC[o.sc].n[lang === "zh" ? 0 : 1]; return o.mode === "br" ? L("大逃殺", "Battle Royale") : o.mode === "dip" ? L("外交模式", "Diplomacy") : o.mode === "mp" ? L("多人對戰", "Multiplayer") : o.spectate ? L("觀戰模式", "Spectate") : o.random ? L("快速遊戲", "Quick Game") : L("第" + o.level + "關", "Level " + o.level); }

/* ---------- 6-slot Save / Load (matches IMG_1148) ---------- */
const SLOT_KEY = i => "pf_slot_" + i;
function makeSaveData() {
  return {
    v: 4, o: G.o, seed: G.seed, me: G.me, time: G.time, savedAt: new Date().toISOString().slice(0, 16).replace("T", " "),
    title: modeName(G.o) + (G.o.sc && !G.spec ? " - " + fname(G.me) : ""),
    flag: G.spec ? "#8db9dc" : F(G.me).h,
    rel: G.rel, gold: G.gold, inf: G.inf, cas: G.cas, stance: G.stance, autoAll: G.autoAll, fronts: G.fronts, master: G.master,
    prov: G.prov.map(p => [p.owner, p.troops, +p.cap, +p.fort, +p.depot, +p.fact, +p.auto, p.prod, p.fleet, p.mix, p.inc, p.morale]),
    moves: G.moves
  };
}
function loadSaveData(s) {
  if (s.o.sc) startScenario(s.o.sc, s.me, s.o.spectate, s.o.scMode, s.o.diff); else startRandom(s.o, s.seed, s.me);
  G.time = s.time || 0; G.rel = s.rel; G.gold = s.gold; G.inf = s.inf; G.cas = s.cas || Array(G.nf).fill(0);
  G.stance = s.stance; G.autoAll = s.autoAll; G.fronts = s.fronts; G.master = s.master; G.moves = s.moves || [];
  s.prov.forEach((a, i) => { const p = G.prov[i]; p.owner = a[0]; p.troops = a[1]; p.cap = !!a[2]; p.fort = !!a[3]; p.depot = !!a[4]; p.fact = !!a[5]; p.auto = !!a[6]; p.prod = a[7]; p.fleet = a[8]; p.mix = a[9]; p.inc = a[10]; p.morale = a[11] ?? 1; });
  afterStart(); say(L("已載入存檔", "Save loaded"));
}
let saveMode = "save", selSlot = 1;
function openSaveScreen(mode) {
  saveMode = mode; selSlot = 1; if (G) setPause(true);
  closeModals(); showScreen("scrSave");
  $("sTitle").textContent = mode === "save" ? L("儲存遊戲", "Save Game") : L("載入遊戲", "Load Game");
  $("sDesc").textContent = mode === "save" ? L("選擇一個存檔位。本局將被儲存並返回選單。", "Choose a slot. Your game will be saved and return to menu.") : L("選擇一個存檔位以繼續遊戲。", "Choose a save slot to resume.");
  $("sConfirm").textContent = mode === "save" ? L("儲存並離開", "Save & Exit") : L("載入", "Load");
  renderSaveSlots();
}
function renderSaveSlots() {
  let h = "";
  for (let i = 1; i <= 6; i++) {
    let s = null; try { s = JSON.parse(localStorage.getItem(SLOT_KEY(i))); } catch (e) {}
    const day = s ? Math.floor((s.time || 0) / 3) : 0;
    h += `<button class="save-slot ${selSlot === i ? "on" : ""}" data-sl="${i}">` +
      (s ? `<span class="sw" style="background:${s.flag}"></span><div><b>${L("存檔位", "Slot")} ${i} - ${s.title}</b><small>${L("第" + day + "天", "Day " + day)} · ${s.savedAt || ""}</small></div>`
         : `<div><b>${L("存檔位", "Slot")} ${i}</b><small>${L("空", "Empty")}</small></div>`) + `</button>`;
  }
  $("sSlots").innerHTML = h;
  document.querySelectorAll(".save-slot").forEach(b => b.onclick = () => { selSlot = +b.dataset.sl; renderSaveSlots(); });
  if (saveMode === "save" && G) {
    const day = Math.floor(G.time / 3);
    $("sCur").innerHTML = `${modeName(G.o)}<small>${L("第" + day + "天", "Day " + day)}</small>` +
      `<div style="margin-top:6px"><button class="pc-btn sm red" id="sExitNoSave">${L("不儲存直接離開", "Exit without saving")}</button></div>`;
    $("sExitNoSave").onclick = () => { G = null; showScreen("scrMenu"); refreshMenu(); };
  } else {
    let s = null; try { s = JSON.parse(localStorage.getItem(SLOT_KEY(selSlot))); } catch (e) {}
    $("sCur").innerHTML = s ? `${s.title}<small>${s.savedAt || ""}</small>` : L("此存檔位為空", "Empty slot");
  }
  drawSavePreview();
}
function drawSavePreview() {
  const scv = $("saveCv"), sctx = scv.getContext("2d");
  const r = scv.getBoundingClientRect(); scv.width = Math.max(240, r.width); scv.height = Math.max(150, r.height);
  sctx.fillStyle = rgb(SEA); sctx.fillRect(0, 0, scv.width, scv.height);
  let src = null;
  if (saveMode === "save" && G) { if (dirty) paintMap(); src = off; }
  else {
    let s = null; try { s = JSON.parse(localStorage.getItem(SLOT_KEY(selSlot))); } catch (e) {}
    if (s) {
      const m = s.o.sc ? genReal(SC[s.o.sc], s.seed) : genMap(s.seed, levelCfg(s.o).provs);
      const tc = document.createElement("canvas"); tc.width = W; tc.height = H; const tctx = tc.getContext("2d"), ti = tctx.createImageData(W, H), td = ti.data;
      const facs = s.o.sc ? SC[s.o.sc].groups.map(g => hex(g.c)) : BASE.map(b => hex(b[0]));
      for (let i = 0; i < W * H; i++) { const k = m.pid[i], j = i * 4; let c = SEA; if (k >= 0) { const ow = s.prov[k][0]; c = ow < 0 ? NEUT : (facs[ow] || NEUT); } td[j] = c[0]; td[j + 1] = c[1]; td[j + 2] = c[2]; td[j + 3] = 255; }
      tctx.putImageData(ti, 0, 0); src = tc;
    }
  }
  if (src) { const scale = Math.min(scv.width / W, scv.height / H); sctx.imageSmoothingEnabled = false; sctx.drawImage(src, (scv.width - W * scale) / 2, (scv.height - H * scale) / 2, W * scale, H * scale); }
}

/* ---------- Map Rendering (Pixel Conquest border-gradient aesthetic: IMG_1146/1147) ---------- */
const borderDist = new Uint8Array(W * H);
function paintMap() {
  const d = img.data, pid = G.pid, P = G.prov;
  // BFS distance from coast or foreign border (0..4) for soft faction edge tinting
  const q = []; borderDist.fill(255);
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const i = y * W + x, k = pid[i]; if (k < 0) continue;
    const o = P[k].owner;
    let edge = false;
    for (const [dx, dy] of N4) {
      const nx = x + dx, ny = y + dy;
      if (nx < 0 || ny < 0 || nx >= W || ny >= H) { edge = true; break; }
      const nk = pid[ny * W + nx]; if (nk < 0 || P[nk].owner !== o) { edge = true; break; }
    }
    if (edge) { borderDist[i] = 0; q.push(i); }
  }
  let head = 0;
  while (head < q.length) {
    const i = q[head++], dist = borderDist[i]; if (dist >= 4) continue;
    const x = i % W, y = i / W | 0, o = P[pid[i]].owner;
    for (const [dx, dy] of N4) {
      const nx = x + dx, ny = y + dy; if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
      const ni = ny * W + nx; if (pid[ni] >= 0 && P[pid[ni]].owner === o && borderDist[ni] > dist + 1) { borderDist[ni] = dist + 1; q.push(ni); }
    }
  }
  const useGrad = !G.o.sc; // Conquest/Random uses terrain-green interior + faction rim (IMG_1146/1147); Real-world uses vivid nation fill (IMG_1150)
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const i = y * W + x, k = pid[i], j = i * 4; let c;
    if (k < 0) { c = SEA; }
    else {
      const o = P[k].owner, b = o < 0 ? NEUT : F(o).b;
      if (useGrad && o >= 0) {
        const bd = borderDist[i], t = bd === 0 ? .88 : bd === 1 ? .66 : bd === 2 ? .42 : bd === 3 ? .25 : .16;
        const n = (hash(x >> 2, y >> 2, 9) - .5) * 14;
        c = [LAND_T[0] * (1 - t) + b[0] * t + n, LAND_T[1] * (1 - t) + b[1] * t + n, LAND_T[2] * (1 - t) + b[2] * t + n];
      } else {
        const n = (hash(x >> 2, y >> 2, 9) - .5) * 18;
        c = [b[0] + n, b[1] + n, b[2] + n];
      }
      if (o >= 0 && !P[k].sup && (x + y) % 4 < 2) c = [c[0] * .62, c[1] * .62, c[2] * .62];
      const r = x + 1 < W ? pid[i + 1] : -1, dn = y + 1 < H ? pid[i + W] : -1, l = x > 0 ? pid[i - 1] : -1, u = y > 0 ? pid[i - W] : -1;
      if (r < 0 || dn < 0 || l < 0 || u < 0) c = [18, 24, 34]; // crisp 1px coastline
      else if (r !== k || dn !== k) {
        const o2 = r !== k ? P[r].owner : P[dn].owner;
        if (o2 !== o) c = [20, 24, 32]; // crisp national border
        else c = [c[0] * .84, c[1] * .84, c[2] * .84]; // subtle county grid line
      }
    }
    d[j] = Math.max(0, Math.min(255, c[0])); d[j + 1] = Math.max(0, Math.min(255, c[1])); d[j + 2] = Math.max(0, Math.min(255, c[2])); d[j + 3] = 255;
  }
  octx.putImageData(img, 0, 0); dirty = false;
}
function resize() {
  const dpr = devicePixelRatio || 1, r = cv.getBoundingClientRect(); if (!r.width) return;
  cv.width = r.width * dpr; cv.height = r.height * dpr;
  const baseS = Math.max(1, Math.min(cv.width / W, (cv.height - 96 * dpr) / H));
  view.s = baseS * view.zoom;
  view.ox = (cv.width - W * view.s) / 2 + view.px * dpr;
  view.oy = (cv.height - H * view.s) / 2 + view.py * dpr;
}
addEventListener("resize", () => { if ($("scrGame").classList.contains("show")) resize(); if ($("scrPicker").classList.contains("show")) drawPickerMap(); });
const px = x => view.ox + x * view.s, py = y => view.oy + y * view.s;

/* Division counter matching IMG_1143 / IMG_1147 */
function counter(x, y, p, n, fac, mix, morale, scale) {
  const dpr = devicePixelRatio || 1;
  const u = Math.min(12 * dpr, Math.max(3.5 * dpr, view.s)) * (scale || 1) * (G.cscale || 1);
  const w = Math.max(24 * dpr, u * 4.4) | 0, h = (w * .62) | 0;
  const hl = p && p.id === G.sel;
  x = Math.round(x - w / 2); y = Math.round(y - h / 2); const bw = Math.max(2, Math.round(w / 14)), f = F(fac);
  // shadow + outer frame
  ctx.fillStyle = "rgba(0,0,0,.35)"; ctx.fillRect(x + bw, y + bw, w, h);
  ctx.fillStyle = INK; ctx.fillRect(x, y, w, h);
  ctx.fillStyle = f.l; ctx.fillRect(x + bw, y + bw, w - 2 * bw, h - 2 * bw);
  // NATO symbol based on dominant arm
  const m = mix || [1, 0, 0];
  ctx.strokeStyle = INK; ctx.fillStyle = INK; ctx.lineWidth = Math.max(1.5, bw);
  if (m[1] > .35) { // Armor oval
    ctx.beginPath(); ctx.ellipse(x + w / 2, y + h / 2, w * .28, h * .24, 0, 0, Math.PI * 2); ctx.stroke();
  } else if (m[2] > .35) { // Artillery dot
    ctx.beginPath(); ctx.arc(x + w / 2, y + h / 2, Math.max(3, h * .18), 0, Math.PI * 2); ctx.fill();
  } else { // Infantry X
    ctx.beginPath(); ctx.moveTo(x + bw, y + bw); ctx.lineTo(x + w - bw, y + h - bw); ctx.moveTo(x + w - bw, y + bw); ctx.lineTo(x + bw, y + h - bw); ctx.stroke();
  }
  // Green combat/morale bar below counter (IMG_1147)
  const mh = Math.max(3 * dpr, bw * 1.5);
  ctx.fillStyle = INK; ctx.fillRect(x, y + h, w, mh + 2);
  const mor = Math.max(0, Math.min(1, morale ?? 1));
  ctx.fillStyle = mor > .45 ? "#4bd159" : mor > .2 ? "#e5a93c" : "#e0483a";
  ctx.fillRect(x + 1, y + h + 1, Math.round((w - 2) * mor), mh);
  // Troop number ABOVE counter in crisp white with dark outline (IMG_1147)
  const txt = String(Math.floor(n * 100)), fs = Math.max(10 * dpr, Math.round(h * .55));
  ctx.font = "700 " + fs + "px 'DotGothic16', monospace"; ctx.textAlign = "center"; ctx.textBaseline = "bottom";
  ctx.lineWidth = 3 * dpr; ctx.strokeStyle = INK; ctx.strokeText(txt, x + w / 2, y - 1);
  ctx.fillStyle = "#fff"; ctx.fillText(txt, x + w / 2, y - 1);

  if (p) {
    const tags = (p.cap ? "★" : "") + (p.fort ? "F" : "") + (p.depot ? "D" : "") + (p.fact ? "I" : "") + (p.fleet ? "⚓" + p.fleet : "") + (p.auto ? "»" : "");
    if (tags) { const f2 = Math.max(9 * dpr, h * .42 | 0); ctx.font = "700 " + f2 + "px monospace"; ctx.textBaseline = "top"; ctx.lineWidth = 2.5 * dpr; ctx.strokeStyle = INK; ctx.strokeText(tags, x + w / 2, y + h + mh + 3); ctx.fillStyle = "#ffd984"; ctx.fillText(tags, x + w / 2, y + h + mh + 3); }
    if (!p.sup) { const sz = Math.max(10 * dpr, bw * 4); ctx.fillStyle = "#d92b2b"; ctx.fillRect(x - sz / 2, y - sz / 2, sz, sz); ctx.fillStyle = "#fff"; ctx.font = "700 " + (sz * .85 | 0) + "px monospace"; ctx.textBaseline = "middle"; ctx.fillText("!", x, y); }
  }
  if (hl) { ctx.strokeStyle = "#ffd984"; ctx.lineWidth = 2.5 * dpr; ctx.setLineDash([5 * dpr, 4 * dpr]); ctx.lineDashOffset = -G.anim * 20; ctx.strokeRect(x - 4, y - 4, w + 8, h + mh + 9); ctx.setLineDash([]); }
}
function drawLine(pts, col) { if (!pts || pts.length < 2) return; const dpr = devicePixelRatio || 1;
  ctx.lineJoin = "round"; for (const [w, c, dash] of [[6, INK, []], [3, col, [10, 8]]]) { ctx.lineWidth = w * dpr; ctx.strokeStyle = c; ctx.setLineDash(dash.map(v => v * dpr)); ctx.beginPath(); pts.forEach((q, i) => i ? ctx.lineTo(px(q[0]), py(q[1])) : ctx.moveTo(px(q[0]), py(q[1]))); ctx.stroke(); } ctx.setLineDash([]);
  const a = pts[pts.length - 2], b = pts[pts.length - 1], ang = Math.atan2(b[1] - a[1], b[0] - a[0]), X = px(b[0]), Y = py(b[1]), s = 9 * dpr;
  ctx.fillStyle = col; ctx.strokeStyle = INK; ctx.lineWidth = 2 * dpr; ctx.beginPath(); ctx.moveTo(X + Math.cos(ang) * s, Y + Math.sin(ang) * s); ctx.lineTo(X + Math.cos(ang + 2.5) * s, Y + Math.sin(ang + 2.5) * s); ctx.lineTo(X + Math.cos(ang - 2.5) * s, Y + Math.sin(ang - 2.5) * s); ctx.closePath(); ctx.fill(); ctx.stroke(); }

function draw() {
  if (!G || !$("scrGame").classList.contains("show")) return;
  ctx.fillStyle = rgb(SEA); ctx.fillRect(0, 0, cv.width, cv.height);
  if (dirty) paintMap();
  ctx.imageSmoothingEnabled = false; ctx.drawImage(off, view.ox, view.oy, W * view.s, H * view.s);
  const P = G.prov, dpr = devicePixelRatio || 1;
  // Ferry routes
  ctx.strokeStyle = "rgba(16,18,22,.65)"; ctx.lineWidth = 2 * dpr; ctx.setLineDash([6 * dpr, 6 * dpr]);
  for (const [a, b] of G.ferries) { ctx.beginPath(); ctx.moveTo(px(P[a].cx), py(P[a].cy)); ctx.lineTo(px(P[b].cx), py(P[b].cy)); ctx.stroke(); } ctx.setLineDash([]);
  // Supply overlay
  if (showSupply) { ctx.lineWidth = 3.5 * dpr; for (const p of P) if (p.owner >= 0) for (const k of p.adj) { const q = P[k]; if (q.owner === p.owner && k > p.id) {
    ctx.strokeStyle = p.sup && q.sup ? "#4bd159" : "#e0483a"; ctx.beginPath(); ctx.moveTo(px(p.cx), py(p.cy)); ctx.lineTo(px(q.cx), py(q.cy)); ctx.stroke(); } } }
  // March lines
  for (const m of G.moves) { const a = P[m.path[m.i]], b = P[m.path[m.i + 1]];
    ctx.strokeStyle = INK; ctx.lineWidth = 2 * dpr; ctx.setLineDash([4 * dpr, 4 * dpr]); ctx.beginPath(); ctx.moveTo(px(a.cx), py(a.cy)); ctx.lineTo(px(b.cx), py(b.cy)); ctx.stroke(); ctx.setLineDash([]); }
  // Faction names across territory centroid (IMG_1146 style)
  const cent = Array.from({ length: G.nf }, () => [0, 0, 0]);
  P.forEach(p => { if (p.owner >= 0) { cent[p.owner][0] += p.cx * p.size; cent[p.owner][1] += p.cy * p.size; cent[p.owner][2] += p.size; } });
  cent.forEach((c, fi) => {
    if (c[2] < (G.o.sc ? 45 : 30)) return;
    const x = px(c[0] / c[2]), y = py(c[1] / c[2]);
    const fs = Math.max(11 * dpr, Math.min(26 * dpr, Math.sqrt(c[2]) * view.s * .28));
    ctx.font = "700 " + (fs | 0) + "px 'DotGothic16', sans-serif"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
    ctx.lineWidth = 3.5 * dpr; ctx.strokeStyle = "rgba(15,24,36,.75)"; ctx.strokeText(fname(fi), x, y);
    ctx.fillStyle = "rgba(255,255,255,.82)"; ctx.fillText(fname(fi), x, y);
  });
  // Selected province target highlights
  const sel = G.sel >= 0 ? P[G.sel] : null;
  if (sel) { ctx.fillStyle = "rgba(255,220,110,.32)"; sel.adj.forEach(k => { const q = P[k]; ctx.beginPath(); ctx.arc(px(q.cx), py(q.cy), view.s * 3.2, 0, 7); ctx.fill(); }); }
  // Cities & divisions
  if (!prof.hideIcons) {
    for (const p of P) {
      const x = px(p.cx), y = py(p.cy);
      if (p.owner < 0) {
        const s = Math.max(3 * dpr, view.s * 1.1 * G.cscale);
        ctx.fillStyle = INK; ctx.fillRect(x - s, y - s, 2 * s, 2 * s);
        ctx.fillStyle = "#ece6c8"; ctx.fillRect(x - s * .55, y - s * .55, s * 1.1, s * 1.1);
        ctx.font = "700 " + Math.max(9 * dpr, view.s * 2 * G.cscale | 0) + "px monospace"; ctx.textAlign = "center"; ctx.textBaseline = "top";
        ctx.fillStyle = "rgba(16,18,22,.85)"; ctx.fillText(Math.floor(p.troops * 100), x, y + s + 1);
      } else {
        // City square (IMG_1147)
        if (p.cap || p.fact) { const cs = Math.max(4 * dpr, view.s * 1.0); ctx.fillStyle = INK; ctx.fillRect(x - cs * 1.7, y - cs * .5, cs * 1.2, cs * 1.2); ctx.fillStyle = F(p.owner).h; ctx.fillRect(x - cs * 1.7 + 1.5, y - cs * .5 + 1.5, cs * 1.2 - 3, cs * 1.2 - 3); ctx.fillStyle = "#fff"; ctx.fillRect(x - cs * 1.3, y - cs * .1, cs * .4, cs * .4); }
        counter(x, y, p, p.troops, p.owner, p.mix, p.morale, p.cap ? 1.1 : .95);
      }
    }
    for (const m of G.moves) { const a = P[m.path[m.i]], b = P[m.path[m.i + 1]], f = m.t / m.dur;
      counter(px(a.cx + (b.cx - a.cx) * f), py(a.cy + (b.cy - a.cy) * f), null, m.n, m.owner, m.mix, 1, .78); }
  }
  // Encirclement / wipeout skulls (IMG_1143)
  for (const sk of G.skulls) {
    const x = px(sk.x), y = py(sk.y) - (2.5 - sk.t) * 8 * dpr;
    ctx.globalAlpha = Math.min(1, sk.t);
    ctx.font = "700 " + (14 * dpr | 0) + "px monospace"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
    ctx.fillText("💀", x, y - 8 * dpr);
    ctx.lineWidth = 3 * dpr; ctx.strokeStyle = INK; ctx.strokeText("-" + sk.n, x, y + 8 * dpr);
    ctx.fillStyle = "#ff4d4d"; ctx.fillText("-" + sk.n, x, y + 8 * dpr);
    ctx.globalAlpha = 1;
  }
  if (!G.spec) drawLine(G.fronts[G.me], "#ffffff");
  if (drawPts) drawLine(drawPts, "#ffe14a");
}

/* ---------- rules ---------- */
const mixOf = p => p.mix || [1, 0, 0];
function mergeMix(a, na, b, nb) { const t = na + nb || 1; return [0, 1, 2].map(i => (a[i] * na + b[i] * nb) / t); }
function defMulOf(d, am) { return (1.2 + (d.fort ? .6 * (1 - .8 * am[2]) : 0)) * (1 + .25 * mixOf(d)[0] + .1 * mixOf(d)[1]) * (.65 + .35 * (d.morale ?? 1)); }
const canAttack = (f, o) => o.owner !== f && (o.owner < 0 || G.rel[f][o.owner] === "war");
const alive = () => { const s = new Set(); G.prov.forEach(p => p.owner >= 0 && s.add(p.owner)); G.moves.forEach(m => s.add(m.owner)); return s; };
const nProv = f => G.prov.reduce((a, p) => a + (p.owner === f), 0);
const warsOf = f => G.rel[f].filter(r => r === "war").length;
const sayf = (f, s) => { if (f === G.me && !G.spec) say(s); };
function declareWar(a, b) {
  const was = G.rel[a][b]; if (was === "war") return; setRel(a, b, "war"); if (G.master[b] === a) G.master[b] = -1; if (G.master[a] === b) G.master[a] = -1; G.inf[a] += 10;
  for (let x = 0; x < G.nf; x++) { if (x === a || x === b) continue;
    if ((G.rel[x][b] === "ally" || G.master[x] === b || G.master[b] === x) && G.rel[x][a] !== "ally") setRel(x, a, "war");
    if ((G.rel[x][a] === "ally" || G.master[x] === a || G.master[a] === x) && G.rel[x][b] !== "ally") setRel(x, b, "war"); }
  sayf(a, L("你向 ", "You declared war on ") + fname(b) + L(" 宣戰", "")); sayf(b, fname(a) + L(" 向你宣戰！", " declared war on you!")); }
function navalBal(a, b, f) { const mx = (a.cx + b.cx) / 2, my = (a.cy + b.cy) / 2; let mine = 0, en = 0;
  for (const p of G.prov) if (p.fleet > 0 && hy(p.cx - mx, p.cy - my) < 40) { if (p.owner === f) mine += p.fleet; else if (p.owner >= 0 && G.rel[f][p.owner] === "war") en += p.fleet; } return en > mine; }
function supply() {
  const P = G.prov;
  for (let f = 0; f < G.nf; f++) { const mine = P.filter(p => p.owner === f); if (!mine.length) continue;
    if (!mine.some(p => p.cap || p.depot)) { const b = mine.reduce((a, c) => c.size > a.size ? c : a); b.cap = true; }
    const seen = new Set(), q = mine.filter(p => p.cap || p.depot); q.forEach(p => seen.add(p.id));
    while (q.length) { const c = q.pop(); for (const k of c.adj) if (!seen.has(k) && P[k].owner === f) { if (c.ferry.has(k) && navalBal(c, P[k], f)) continue; seen.add(k); q.push(P[k]); } }
    for (const p of mine) { const s = seen.has(p.id); if (s !== p.sup) { p.sup = s; dirty = true; } } }
  P.forEach(p => { if (p.owner < 0 && !p.sup) { p.sup = true; dirty = true; } });
}
function pathTo(from, to) {
  const P = G.prov, prev = new Map([[from, -1]]), q = [from];
  while (q.length) { const c = q.shift(); if (c === to) break;
    for (const k of P[c].adj) { if (prev.has(k)) continue; if (k !== to && P[k].owner !== P[from].owner) continue; prev.set(k, c); q.push(k); } }
  if (!prev.has(to)) return null; const path = []; for (let c = to; c !== -1; c = prev.get(c)) path.unshift(c); return path; }
function order(f, from, to, frac) {
  const P = G.prov, s = P[from], t = P[to]; if (!s || !t || s.owner !== f || from === to) return false;
  if (t.owner >= 0 && t.owner !== f && G.rel[f][t.owner] !== "war") {
    if (G.rel[f][t.owner] === "ally" || G.rel[f][t.owner] === "puppet") { sayf(f, L("盟友／傀儡：先宣戰先可以進攻", "Ally/puppet: declare war first")); return false; }
    declareWar(f, t.owner); }
  const path = t.owner === f || !s.adj.has(to) ? pathTo(from, to) : [from, to];
  const n = Math.floor(s.troops * frac); if (n < 1 || !path || path.length < 2) return false;
  s.troops -= n; launch(f, path, 0, n, mixOf(s).slice()); return true; }
function launch(owner, path, i, n, mix) { const P = G.prov, a = P[path[i]], b = P[path[i + 1]], ferry = a.ferry.has(b.id);
  G.moves.push({ owner, path, i, n, mix, t: 0, dur: Math.max(.6, hy(a.cx - b.cx, a.cy - b.cy) / (ferry ? 12 : 10)) }); }
function arrive(m) {
  const P = G.prov, a = P[m.path[m.i]], d = P[m.path[m.i + 1]];
  if (a.ferry.has(d.id) && navalBal(a, d, m.owner)) { const lost = m.n * .5; m.n -= lost; G.cas[m.owner] += Math.round(lost * 100); sayf(m.owner, L("運輸艦遭封鎖攻擊！", "Transports hit by blockade!")); if (m.n < 1) return; }
  if (d.owner === m.owner) { if (m.i + 2 < m.path.length) launch(m.owner, m.path, m.i + 1, m.n, m.mix); else { d.mix = mergeMix(mixOf(d), d.troops, m.mix, m.n); d.troops += m.n; d.morale = Math.min(1, d.morale + .15); } return; }
  if (d.owner >= 0 && G.rel[m.owner][d.owner] !== "war") { const h = P[m.path[m.i]]; if (h.owner === m.owner) { h.mix = mergeMix(mixOf(h), h.troops, m.mix, m.n); h.troops += m.n; } return; }
  const A = m.n * (1 + .6 * m.mix[1]), dm = defMulOf(d, m.mix), D = d.troops * dm; sfx(d.owner < 0 ? 330 : 180, .12);
  if (A > D) {
    const was = d.owner, defLost = Math.round(d.troops * 100), rem = Math.max(1, (A - D) / (1 + .6 * m.mix[1])), atkLost = Math.round((m.n - rem) * 100);
    G.cas[m.owner] += Math.max(0, atkLost); if (was >= 0) G.cas[was] += defLost;
    if (was >= 0 && defLost >= 400) G.skulls.push({ x: d.cx, y: d.cy, n: defLost, t: 2.4 });
    d.owner = m.owner; d.troops = rem; d.morale = .75; d.mix = m.mix.slice(); d.auto = G.autoAll[m.owner]; d.fleet = 0; dirty = true; sfx(520, .2); supply();
    if (m.owner === G.me) say(L("佔領 ✓", "Captured ✓")); else if (was === G.me) say(L("失守 ✗", "Lost ✗"));
    if (m.i + 2 < m.path.length && d.troops >= 2) { const go = Math.floor(d.troops / 2); d.troops -= go; launch(m.owner, m.path, m.i + 1, go, d.mix.slice()); }
  } else {
    const remDef = Math.max(0, (D - A) / dm), defLost = Math.round((d.troops - remDef) * 100), atkLost = Math.round(m.n * 100);
    G.cas[m.owner] += atkLost; if (d.owner >= 0) G.cas[d.owner] += Math.max(0, defLost);
    d.troops = remDef; d.morale = Math.max(.2, (d.morale ?? 1) - .25);
    if (atkLost >= 400) G.skulls.push({ x: d.cx, y: d.cy, n: atkLost, t: 2.0 });
  }
}
function addUnits(p, k, n) { p.mix = mergeMix(mixOf(p), p.troops, UNIT[k][1], n); p.troops += n; p.morale = Math.min(1, (p.morale ?? 1) + .2); }
function buy(f, p, type) { if (!p || p.owner !== f || G.gold[f] < COST[type]) return false;
  if (UNIT[type]) { addUnits(p, type, UNIT[type][0]); } else if (type === "fleet") { if (!p.coast || p.fleet >= 5) return false; p.fleet++; } else { if (p[type]) return false; p[type] = true; }
  G.gold[f] -= COST[type]; if (type === "depot" || type === "fleet") supply(); return true; }

/* ---------- fronts / AI ---------- */
function nearLine(line, x, y, r) { for (let i = 0; i < line.length - 1; i++) { const [ax, ay] = line[i], [bx, by] = line[i + 1], dx = bx - ax, dy = by - ay; let t = ((x - ax) * dx + (y - ay) * dy) / (dx * dx + dy * dy || 1); t = Math.max(0, Math.min(1, t));
  if (hy(x - (ax + dx * t), y - (ay + dy * t)) < r) return true; } return false; }
function distField(f, line) { const P = G.prov, dist = new Map(); let q = [];
  P.forEach(p => { if (canAttack(f, p) && (!line || nearLine(line, p.cx, p.cy, 18))) { dist.set(p.id, 0); q.push(p.id); } });
  while (q.length) { const nq = []; for (const c of q) for (const k of P[c].adj) if (!dist.has(k)) { dist.set(k, dist.get(c) + 1); nq.push(k); } q = nq; } return dist; }
function actProvince(p, f, dist, ratio, frac, line) {
  const P = G.prov; if (p.troops < 5) return; const am = mixOf(p);
  let best = null, bs = -1e9;
  for (const k of p.adj) { const o = P[k]; if (!canAttack(f, o)) continue; if (line && !nearLine(line, o.cx, o.cy, 18)) continue;
    const need = o.troops * defMulOf(o, am) / (1 + .6 * am[1]) * ratio + 1; if (p.troops * .9 < need) continue;
    const s = (o.owner >= 0 ? 4 : 0) + (o.cap ? 6 : 0) - o.troops * .2 + o.size / G.avg * 3 + rnd() * 2; if (s > bs) { bs = s; best = o; } }
  if (best) { const need = best.troops * defMulOf(best, am) / (1 + .6 * am[1]) * ratio + 2, n = Math.floor(Math.min(p.troops - 1, Math.max(need, p.troops * frac))); if (n >= 1) { p.troops -= n; launch(f, [p.id, best.id], 0, n, am.slice()); } return; }
  let nxt = null, nd = dist.has(p.id) ? dist.get(p.id) : 99;
  for (const k of p.adj) if (P[k].owner === f && dist.has(k) && dist.get(k) < nd) { nd = dist.get(k); nxt = k; }
  if (nxt !== null && (!p.ferry.has(nxt) || p.troops > 12)) { const n = Math.floor(p.troops * .8); if (n >= 1) { p.troops -= n; launch(f, [p.id, nxt], 0, n, am.slice()); } }
}
function aiThink(f) {
  const P = G.prov, mine = P.filter(p => p.owner === f); if (!mine.length) return;
  const dist = distField(f); mine.sort((a, b) => b.troops - a.troops || a.id - b.id);
  for (const p of mine) actProvince(p, f, dist, G.lc.ratio, .6);
  const r = rnd(), p = mine[Math.floor(rnd() * mine.length)];
  if (r < .3) buy(f, p, "fact"); else if (r < .45 && [...p.adj].some(k => P[k].owner !== f)) buy(f, p, "fort"); else if (r < .55) buy(f, p, "depot"); else if (r < .62 && p.coast) buy(f, p, "fleet");
  else if (G.gold[f] > 40) buy(f, p, r < .75 ? "arm" : r < .85 ? "art" : "inf");
}
function aiDiplo(f) {
  if (!(G.o.mode === "dip" || (G.o.sc && G.o.scMode !== "br"))) return;
  const P = G.prov, al = alive(); if (!al.has(f)) return;
  const nb = new Set(); P.forEach(p => { if (p.owner === f) p.adj.forEach(k => { const o = P[k].owner; if (o >= 0 && o !== f) nb.add(o); }); });
  for (const g of nb) if (G.rel[f][g] === "war" && !G.hum.has(f) && (nProv(f) < nProv(g) * .7 || rnd() < .08) && rnd() < .5) {
    if (!G.hum.has(g)) setRel(f, g, "peace"); else if (rnd() < .3) { setRel(f, g, "peace"); sayf(g, fname(f) + L(" 同你議和", " made peace with you")); } }
  if (G.master[f] >= 0) return;
  if (warsOf(f) === 0 && rnd() < (G.o.sc ? .3 : .5)) { const c = [...nb].filter(g => G.rel[f][g] === "peace" && nProv(f) >= nProv(g) * .9 && G.master[g] !== f).sort((a, b) => nProv(a) - nProv(b) || a - b)[0]; if (c !== undefined) declareWar(f, c); }
}
function indepCheck() { for (let f = 0; f < G.nf; f++) { const m = G.master[f]; if (m < 0) continue; if (!nProv(f)) { G.master[f] = -1; continue; }
  if (nProv(f) >= nProv(m) * .6 || rnd() < .08) { if (rnd() < .5) { G.master[f] = -1; setRel(f, m, "war"); sayf(m, fname(f) + L(" 宣布獨立！", " declared independence!")); } } } }

/* ---------- commands (lockstep) ---------- */
function exec(c) { const f = c.f; if (G.over) return;
  if (c.t === "order") order(f, c.a, c.b, c.fr);
  else if (c.t === "buy") { if (!buy(f, G.prov[c.p], c.k)) sayf(f, L("補給不足或已建", "Not enough supply or built")); }
  else if (c.t === "auto") { const p = G.prov[c.p]; if (p.owner === f) p.auto = c.on; }
  else if (c.t === "autoall") { G.autoAll[f] = c.on; G.prov.forEach(p => { if (p.owner === f) p.auto = c.on; }); if (!c.on) G.fronts[f] = null; }
  else if (c.t === "stance") G.stance[f] = c.s;
  else if (c.t === "front") { G.fronts[f] = c.pts; G.autoAll[f] = false; G.prov.forEach(p => { if (p.owner === f && nearLine(c.pts, p.cx, p.cy, 24)) p.auto = true; }); sayf(f, L("防線已設定", "Front line set")); }
  else if (c.t === "dip") propose(c.k, f, c.g, c.tr);
}
function cmd(c) { c.f = G.me; if (G.net) G.net.pending.push(c); else exec(c); }
function propose(kind, f, g, tribute) {
  const a = nProv(f), b = Math.max(1, nProv(g)); const score = a / b + .4 * (warsOf(g) - 1) + rnd() * .5 - G.inf[f] * .03; const r = G.rel[f][g];
  if (kind === "peace" && r === "war") { if (tribute) { if (score > 1.7) { setRel(f, g, "peace"); const gg = Math.min(80, Math.floor(G.gold[g])); G.gold[g] -= gg; G.gold[f] += gg + 40; sayf(f, L("對方簽約並繳納貢品 +", "Treaty signed, tribute +") + (gg + 40)); } else sayf(f, L("對方拒絕繳納貢品", "They refuse tribute")); }
    else if (G.hum.has(g) || score > 1.0) { setRel(f, g, "peace"); sayf(f, L("和約簽訂", "Peace signed")); sayf(g, fname(f) + L(" 同你簽和約", " signed peace with you")); } else sayf(f, L("對方拒絕和談", "Peace refused")); }
  else if (kind === "puppet" && r === "war") { if (!G.hum.has(g) && a >= b * 2.2 && score > 2.2) { setRel(f, g, "puppet"); G.master[g] = f;
      for (let x = 0; x < G.nf; x++) if (x !== f && x !== g) { const rr = G.rel[f][x]; setRel(g, x, rr === "ally" || rr === "puppet" ? "peace" : rr); }
      sayf(f, fname(g) + L(" 成為你嘅傀儡國", " is now your puppet")); } else sayf(f, L("對方唔接受成為傀儡（需壓倒性優勢）", "Need overwhelming strength")); }
  else if (kind === "ally" && r === "peace") { const common = G.rel[f].some((x, i) => x === "war" && G.rel[g][i] === "war");
    if (!G.hum.has(g) && G.inf[f] < 20 && (common || rnd() < .3) || G.hum.has(g)) { setRel(f, g, "ally"); sayf(f, L("結盟成功", "Alliance formed")); } else sayf(f, L("對方拒絕結盟", "Alliance refused")); }
  else if (kind === "war") declareWar(f, g);
  else if (kind === "break" && r === "ally") { setRel(f, g, "peace"); sayf(f, L("已解除同盟", "Alliance ended")); }
  else if (kind === "release" && G.master[g] === f) { G.master[g] = -1; setRel(f, g, "peace"); sayf(f, fname(g) + L(" 已獲獨立", " released")); }
  if (f === G.me && $("dip").classList.contains("show")) openDiplo(); }

/* ---------- simulation tick ---------- */
function simTick(dt) {
  G.time += dt; const P = G.prov;
  for (const p of P) if (p.owner >= 0) {
    const cap = 25 + p.size / 6 + (p.cap ? 20 : 0), o = p.owner, bonus = G.hum.has(o) ? 1 : G.lc.aiBonus + .3;
    if (p.sup) {
      if (p.troops < cap) p.troops += p.prod * (p.fact ? 1.5 : 1) * dt * bonus;
      p.morale = Math.min(1, (p.morale ?? 1) + .06 * dt);
      let g = p.inc * dt * (G.hum.has(o) ? 1 : bonus); const m = G.master[o]; if (m >= 0) { G.gold[m] += g * .25; g *= .75; } G.gold[o] += g;
    } else if (p.troops > 1) {
      const bleed = (p.troops * .025 + .05) * dt; p.troops = Math.max(1, p.troops - bleed); p.morale = Math.max(.15, (p.morale ?? 1) - .04 * dt); G.cas[o] += Math.round(bleed * 100);
    }
  }
  for (let i = G.moves.length - 1; i >= 0; i--) { const m = G.moves[i]; m.t += dt; if (m.t >= m.dur) { G.moves.splice(i, 1); arrive(m); } }
  for (let i = G.skulls.length - 1; i >= 0; i--) { G.skulls[i].t -= dt; if (G.skulls[i].t <= 0) G.skulls.splice(i, 1); }
  for (let f = 0; f < G.nf; f++) { if (G.hum.has(f)) continue; G.ai[f] -= dt; if (G.ai[f] <= 0) { G.ai[f] = G.lc.aiInt * (.7 + rnd() * .6); aiThink(f); }
    G.diplo[f] -= dt; if (G.diplo[f] <= 0) { G.diplo[f] = 12 + rnd() * 10; aiDiplo(f); } }
  G.autoT -= dt; if (G.autoT <= 0) { G.autoT = 1.3; for (const f of [...G.hum].sort()) { const st = STANCE[G.stance[f]], line = G.fronts[f], dist = distField(f, line);
    P.filter(p => p.owner === f && p.auto).forEach(p => actProvince(p, f, dist, st.ratio, st.fr, line)); } }
  G.indT -= dt; if (G.indT <= 0) { G.indT = 20; indepCheck(); }
  G.supT -= dt; if (G.supT <= 0) { G.supT = .5; supply(); }
  for (let f = 0; f < G.nf; f++) G.inf[f] = Math.max(0, G.inf[f] - .05 * dt);
  const al = alive();
  if (G.spec) { if (al.size <= 1) finish(true); return; }
  if (!al.has(G.me)) return finish(false);
  for (const f of al) if (f !== G.me && G.rel[G.me][f] !== "ally" && G.rel[G.me][f] !== "puppet" && G.master[f] !== G.me) return; finish(true);
}
function step(dt) {
  if (!G || G.over || G.paused) return; G.acc += dt * G.speed; let n = 0;
  while (G.acc >= TICK && n++ < 12) {
    if (G.net) { const nt = G.net; nt.send(G.tick + nt.D); if (!nt.remote[G.tick]) { nt.stall += TICK; break; } nt.stall = 0;
      const cs = (nt.local[G.tick] || []).concat(nt.remote[G.tick]).sort((a, b) => a.f - b.f); delete nt.local[G.tick]; delete nt.remote[G.tick]; cs.forEach(exec); }
    simTick(TICK); G.tick++; G.acc -= TICK; if (G.over) break; }
  if (G.acc > 1) G.acc = 1;
}
function finish(win) {
  G.over = true; G.sel = -1; sfx(win ? 700 : 120, .5); const o = cfg;
  if (win) {
    const bonus = Math.max(20, Math.round(120 - G.time * .4));
    prof.trophies += bonus; prof.points += 100;
    localStorage.pf_trophy = prof.trophies; localStorage.pf_pts = prof.points;
    if (o.level && !o.mode && !o.random && !o.spectate && o.level >= unlocked && o.level < 10) { unlocked = o.level + 1; localStorage.pf_unlock = unlocked; }
  }
  const day = Math.floor(G.time / 3), hasNext = win && o.level && !o.mode && !o.random && !o.spectate && o.level < 10;
  $("endP").innerHTML = `<h2 class="modal-title">${win ? L("勝利！", "Victory!") : L("戰敗", "Defeat")}</h2><div class="gold-hr"></div>
    <p style="text-align:center">${L("第" + day + "天", "Day " + day)} · ${L("傷亡", "Casualties")}: ${G.cas[G.me]}</p>
    <div class="row">${hasNext ? `<button class="pc-btn gold" id="eNext">${L("下一關", "Next Level")}</button>` : ""}
    ${G.net ? "" : `<button class="pc-btn blue" id="eRe">${L("再來一次", "Again")}</button>`}
    <button class="pc-btn" id="eMenu">${L("返回主選單", "Main Menu")}</button></div>`;
  $("end").classList.add("show");
  const nx = $("eNext"); if (nx) nx.onclick = () => startRandom({ level: o.level + 1 });
  const re = $("eRe"); if (re) re.onclick = () => o.sc ? startScenario(o.sc, G.me, o.spectate, o.scMode, o.diff) : startRandom(o, null, G.me);
  $("eMenu").onclick = () => { closeModals(); showScreen("scrMenu"); refreshMenu(); };
  if (G.net) { try { G.net.dc.close(); } catch (e) {} }
}

/* ---------- Multiplayer P2P ---------- */
function mkNet(dc) { const nt = { dc, D: 6, local: {}, remote: {}, pending: [], sent: -1, stall: 0 };
  nt.send = function (k) { while (nt.sent < k) { const t = ++nt.sent, cs = t === k ? nt.pending.splice(0) : []; nt.local[t] = cs; try { dc.send(JSON.stringify({ k: "tick", t, c: cs })); } catch (e) {} } };
  nt.recv = function (msg) { if (msg.k === "tick") nt.remote[msg.t] = msg.c; };
  for (let t = 0; t < nt.D; t++) { nt.local[t] = []; nt.remote[t] = []; } nt.sent = nt.D - 1; return nt; }
let pc = null;
const ICE = { iceServers: [{ urls: "stun:stun.l.google.com:19302" }] };
const enc = o => btoa(unescape(encodeURIComponent(JSON.stringify(o)))), dec = s => JSON.parse(decodeURIComponent(escape(atob(s.trim()))));
function iceDone(c) { return new Promise(r => { if (c.iceGatheringState === "complete") return r(); c.addEventListener("icegatheringstatechange", () => c.iceGatheringState === "complete" && r()); setTimeout(r, 4000); }); }
function wireChannel(dc, host) {
  dc.onmessage = e => { const m = JSON.parse(e.data);
    if (m.k === "hello" && !host) { startRandom({ mode: "mp", random: true }, m.seed, 1, [0, 1]); G.net = mkNet(dc); G.speed = 1; netBind(dc); syncUi(); }
    else if (G && G.net) G.net.recv(m); };
  dc.onopen = () => { if (host) { const seed = (Math.random() * 1e9 | 0); startRandom({ mode: "mp", random: true }, seed, 0, [0, 1]); G.net = mkNet(dc); netBind(dc); dc.send(JSON.stringify({ k: "hello", seed })); syncUi(); } };
}
function netBind(dc) { dc.onclose = () => { if (G && G.net) { const other = G.me === 0 ? 1 : 0; G.net = null; G.hum.delete(other); say(L("對方斷線，改由 AI 接管", "Opponent left; AI takes over")); syncUi(); } }; }
function openNet(role) {
  $("netP").innerHTML = `<div class="modal-head"><h2 class="modal-title">${L("多人遊戲 (P2P)", "Multiplayer (P2P)")}</h2><button class="pc-btn sq" id="nClose">X</button></div><div class="gold-hr"></div>
    <p>${L("兩部裝置直接連線（支援同一 Wi-Fi 或互聯網），互相複製貼上連線碼即可開始。", "Direct peer-to-peer connection (same Wi-Fi or internet). Exchange the codes below.")}</p>
    <div id="nBody"></div>`;
  $("net").classList.add("show"); $("nClose").onclick = () => $("net").classList.remove("show");
  if (role === "host") startHost(); else startJoin();
}
async function startHost() {
  pc = new RTCPeerConnection(ICE); const dc = pc.createDataChannel("g"); wireChannel(dc, true); $("nBody").innerHTML = "<p>…</p>";
  await pc.setLocalDescription(await pc.createOffer()); await iceDone(pc);
  $("nBody").innerHTML = `<p>1. ${L("將呢段碼傳畀對方：", "Send this code to your friend:")}</p><textarea id="oOut" readonly rows="4">${enc(pc.localDescription)}</textarea><button class="pc-btn sm" id="oCopy">${L("複製", "Copy")}</button>
    <p>2. ${L("貼上對方回覆嘅碼：", "Paste their reply code:")}</p><textarea id="oIn" rows="4"></textarea><button class="pc-btn gold" id="oGo">${L("連線", "Connect")}</button>`;
  $("oCopy").onclick = () => navigator.clipboard && navigator.clipboard.writeText($("oOut").value);
  $("oGo").onclick = async () => { try { await pc.setRemoteDescription(dec($("oIn").value)); } catch (e) { alert(L("碼無效", "Invalid code")); } };
}
function startJoin() {
  $("nBody").innerHTML = `<p>1. ${L("貼上主機嘅碼：", "Paste the host's code:")}</p><textarea id="oIn" rows="4"></textarea><button class="pc-btn gold" id="oGo">${L("產生回覆碼", "Create reply")}</button><div id="oRes"></div>`;
  $("oGo").onclick = async () => { try { pc = new RTCPeerConnection(ICE); pc.ondatachannel = e => wireChannel(e.channel, false); await pc.setRemoteDescription(dec($("oIn").value));
    await pc.setLocalDescription(await pc.createAnswer()); await iceDone(pc);
    $("oRes").innerHTML = `<p>2. ${L("將呢段回覆碼傳返畀主機，之後等遊戲自動開始：", "Send this reply back to host; game starts automatically:")}</p><textarea readonly rows="4">${enc(pc.localDescription)}</textarea>`; } catch (e) { alert(L("碼無效", "Invalid code")); } };
}

/* ---------- Real-world Map Picker (IMG_1149 / 1150 / 1151 / 1152) ---------- */
const REGIONS = {
  europe: { n: ["歐洲", "Europe"], eras: ["e1913", "e1939", "e1974", "e2026"], lbls: [["第一次世界大戰", "WWI"], ["第二次世界大戰", "WWII"], ["1974", "1974"], ["2026", "2026"]], flip: false },
  asia:   { n: ["亞洲", "Asia"],   eras: ["a1974", "a2026"], lbls: [["1974", "1974"], ["2026", "2026"]], flip: true },
  west:   { n: ["西線戰場", "Western Front"], eras: ["west"], lbls: [["1939", "1939"]], flip: false }
};
let pk = { region: "europe", mode: "dip", eraIdx: 3, diff: "norm", selGroup: -1, cache: null };
function renderWorldThumbs() {
  if (!window.MAPS) return;
  const drawThumb = (cvId, scKey) => {
    const c = $(cvId), x = c.getContext("2d"), m = genReal(SC[scKey], 4242 + scKey.length * 77), id = x.createImageData(W, H), d = id.data;
    const cols = m.groups.map(g => hex(g.c));
    for (let i = 0; i < W * H; i++) {
      const k = m.pid[i], j = i * 4; let col = SEA;
      if (k >= 0) { const s = m.states[m.prov[k].state]; col = s.group >= 0 ? cols[s.group] : NEUT; }
      d[j] = col[0]; d[j + 1] = col[1]; d[j + 2] = col[2]; d[j + 3] = 255;
    }
    x.putImageData(id, 0, 0);
  };
  drawThumb("thumbEu", "e2026"); drawThumb("thumbAs", "a2026"); drawThumb("thumbWe", "west");
}
function openPicker(region) {
  pk.region = region; const rg = REGIONS[region];
  pk.eraIdx = rg.eras.length - 1; pk.selGroup = -1; pk.mode = "dip";
  closeModals(); showScreen("scrPicker");
  $("pickWrap").classList.toggle("asia-flip", !!rg.flip);
  $("pRegion").textContent = rg.n[lang === "zh" ? 0 : 1];
  const sl = $("pEra"); sl.max = Math.max(0, rg.eras.length - 1); sl.value = pk.eraIdx; sl.style.display = rg.eras.length > 1 ? "" : "none";
  $("pEraLbls").innerHTML = rg.lbls.map(l => `<span>${l[lang === "zh" ? 0 : 1]}</span>`).join("");
  $("pDiff").innerHTML = DIFFS.map(d => `<option value="${d.id}" ${pk.diff === d.id ? "selected" : ""}>${L("難度：", "Difficulty: ")}${d.n[lang === "zh" ? 0 : 1]}</option>`).join("");
  syncPicker();
}
function curScKey() { return REGIONS[pk.region].eras[pk.eraIdx] || REGIONS[pk.region].eras[0]; }
function syncPicker() {
  const key = curScKey(), sc = SC[key];
  pk.cache = genReal(sc, 4242 + key.length * 77);
  if (pk.selGroup >= pk.cache.groups.length) pk.selGroup = -1;
  $("pickFrame").classList.toggle("dark-sea", pk.mode === "br");
  $("pModeDip").classList.toggle("on", pk.mode === "dip");
  $("pModeBr").classList.toggle("on", pk.mode === "br");
  $("pDesc").textContent = pk.mode === "dip" ? L("所有國家以和平開局。各國會自行宣戰，你也可以。", "All nations start at peace. Declare wars or forge alliances.")
    : L("從葡萄牙到烏拉山，每個國家各自為戰。", "Every nation for itself in an all-out war.");
  const g = pk.selGroup >= 0 ? pk.cache.groups[pk.selGroup] : null;
  $("pNationTxt").textContent = g ? g.n[lang === "zh" ? 0 : 1] : L("點選以選擇", "Click map to select");
  $("pNationArrow").textContent = pk.region === "asia" ? "←" : "→";
  $("pStart").classList.toggle("ready", pk.selGroup >= 0);
  drawPickerMap();
}
function drawPickerMap() {
  if (!pk.cache) return;
  const pcv = $("pickCv"), pctx = pcv.getContext("2d"), r = pcv.getBoundingClientRect(); if (!r.width) return;
  pcv.width = r.width * (devicePixelRatio || 1); pcv.height = r.height * (devicePixelRatio || 1);
  const bg = pk.mode === "br" ? SEA_DARK : SEA;
  pctx.fillStyle = rgb(bg); pctx.fillRect(0, 0, pcv.width, pcv.height);
  const m = pk.cache, tc = document.createElement("canvas"); tc.width = W; tc.height = H;
  const tctx = tc.getContext("2d"), ti = tctx.createImageData(W, H), td = ti.data;
  const cols = m.groups.map(g => hex(g.c));
  const brRed = [214, 72, 62];
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const i = y * W + x, k = m.pid[i], j = i * 4; let col = bg;
    if (k >= 0) {
      const gi = m.states[m.prov[k].state].group;
      col = gi >= 0 ? cols[gi] : NEUT;
      if (gi === pk.selGroup) col = [Math.min(255, col[0] + 55), Math.min(255, col[1] + 55), Math.min(255, col[2] + 55)];
      const r1 = x + 1 < W ? m.pid[i + 1] : -1, d1 = y + 1 < H ? m.pid[i + W] : -1;
      if (r1 >= 0 && m.states[m.prov[r1].state].group !== gi || d1 >= 0 && m.states[m.prov[d1].state].group !== gi) {
        col = pk.mode === "br" ? brRed : [24, 34, 48];
      }
      if (gi === pk.selGroup && (r1 < 0 || d1 < 0 || m.states[m.prov[r1].state].group !== gi || m.states[m.prov[d1].state].group !== gi)) col = [255, 232, 120];
    }
    td[j] = col[0]; td[j + 1] = col[1]; td[j + 2] = col[2]; td[j + 3] = 255;
  }
  tctx.putImageData(ti, 0, 0);
  const s = Math.min(pcv.width / W, pcv.height / H);
  pk.s = s; pk.ox = (pcv.width - W * s) / 2; pk.oy = (pcv.height - H * s) / 2;
  pctx.imageSmoothingEnabled = false; pctx.drawImage(tc, pk.ox, pk.oy, W * s, H * s);
}

/* ---------- HUD, Stats, Diplomacy, Settings, How-to-Play ---------- */
let msgT; function say(s) { const e = $("msg"); e.textContent = s; e.classList.add("show"); clearTimeout(msgT); msgT = setTimeout(() => e.classList.remove("show"), 1800); }
let ac; function sfx(f, d) { if (!prof.sfxOn) return; try { ac = ac || new (window.AudioContext || window.webkitAudioContext)(); const o = ac.createOscillator(), g = ac.createGain();
  o.type = "square"; o.frequency.value = f; g.gain.setValueAtTime(.035, ac.currentTime); g.gain.exponentialRampToValueAtTime(.001, ac.currentTime + d); o.connect(g); g.connect(ac.destination); o.start(); o.stop(ac.currentTime + d); } catch (e) {} }
function renderSegs(elId, frac) {
  const n = Math.round(Math.max(0, Math.min(1, frac)) * 10);
  let h = ""; for (let i = 0; i < 10; i++) h += `<i class="${i < n ? "on" : ""}"></i>`;
  $(elId).innerHTML = h;
}
let bldKey = "", hudTick = 0;
function updateHud() {
  if (!G) return;
  const me = G.me, day = Math.floor(G.time / 3);
  $("bPause").textContent = (G.paused ? "▶ " : "⏸ ") + (lang === "zh" ? `第${day}天` : `Day ${day}`) + (G.net && G.net.stall > .6 ? " ⏳" : "");
  if (++hudTick % 6 === 0) {
    const cnt = Array(G.nf + 1).fill(0); let myTroops = 0, myCap = 0;
    G.prov.forEach(p => { cnt[p.owner < 0 ? G.nf : p.owner]++; if (p.owner === me) { myTroops += p.troops; myCap += 25 + p.size / 6 + (p.cap ? 20 : 0); } });
    const tot = G.prov.length; let h = "";
    for (let i = 0; i <= G.nf; i++) if (cnt[i]) h += `<div style="width:${cnt[i] / tot * 100}%;background:${i === G.nf ? "#8a8468" : rgb(F(i).b)}"></div>`;
    $("share").innerHTML = h;
    const popNow = Math.round(myTroops * 100), popMax = Math.max(1000, Math.round(myCap * 100));
    $("popVal").textContent = G.spec ? L("觀戰中", "Spectating") : `${popNow} / ${popMax}`;
    renderSegs("popSegs", popNow / popMax);
    const supNow = Math.floor(G.gold[me] * 10), supMax = Math.max(2000, cnt[me] * 600);
    $("supVal").textContent = G.spec ? "-" : `${supNow} / ${supMax}`;
    renderSegs("supSegs", supNow / supMax);
    if ($("statsPop").classList.contains("show")) renderStats();
  }
  const sp = G.prov[G.sel];
  $("info").textContent = sp && G.o.sc ? sp.name[lang === "zh" ? 0 : 1] + " · 👥 " + sp.pop.toFixed(1) + "M · $" + sp.gdp.toFixed(0) + "B" : "";
  const key = G.sel + "|" + (sp ? [sp.owner, sp.fort, sp.depot, sp.fact, sp.auto, sp.fleet].join() : "") + "|" + Object.values(COST).map(c => G.gold[me] >= c ? 1 : 0).join("") + lang + G.me;
  if (key !== bldKey) {
    bldKey = key; const el = $("bld");
    if (!sp || sp.owner !== me || G.spec) el.innerHTML = "";
    else {
      const b = (t, on, lbl) => `<button class="pc-btn ${on && G.gold[me] >= COST[t] ? "" : "dis"}" data-b="${t}">${lbl}<small>${COST[t] * 10}</small></button>`;
      el.innerHTML = b("inf", true, L("步兵", "Inf")) + b("arm", true, L("裝甲", "Armor")) + b("art", true, L("炮兵", "Art")) +
        b("fort", !sp.fort, L("要塞", "Fort")) + b("depot", !sp.depot, L("補給站", "Depot")) + b("fact", !sp.fact, L("工廠", "Factory")) +
        (sp.coast ? b("fleet", sp.fleet < 5, L("艦隊", "Fleet")) : "") +
        `<button class="pc-btn ${sp.auto ? "on" : ""}" id="bAutoOne">${L("前線 »", "Front »")}</button>`;
      el.querySelectorAll("[data-b]").forEach(x => x.onclick = () => { if (G.sel >= 0) { cmd({ t: "buy", p: G.sel, k: x.dataset.b }); sfx(500, .08); } bldKey = ""; });
      $("bAutoOne").onclick = () => { if (G.sel >= 0) { cmd({ t: "auto", p: G.sel, on: !G.prov[G.sel].auto }); bldKey = ""; } };
    }
  }
}
function renderStats() {
  if (!G) return;
  const al = [...alive()];
  $("statsTitle").textContent = statsMode === "cas" ? L("總傷亡", "Total Casualties") : L("經濟與領土", "Economy & Land");
  $("bStatMode").textContent = statsMode === "cas" ? L("經濟統計", "Economy") : L("總傷亡", "Casualties");
  const rows = al.sort((a, b) => statsMode === "cas" ? G.cas[b] - G.cas[a] : nProv(b) - nProv(a)).slice(0, 12);
  $("statsList").innerHTML = rows.map(f => `<div class="stat-row"><span class="sw" style="background:${F(f).h}"></span><span class="nm">${fname(f)}</span><b>${statsMode === "cas" ? G.cas[f] : nProv(f) + " / " + Math.floor(G.gold[f] * 10)}</b></div>`).join("");
}
function setPause(p) { if (G) G.paused = G.net ? false : p; }
function syncUi() {
  if (!G) return;
  document.querySelectorAll(".st").forEach(b => b.classList.toggle("on", +b.dataset.s === G.stance[G.me]));
  document.querySelectorAll(".f").forEach(b => b.classList.toggle("on", +b.dataset.f === uiFrac));
  $("bFrontAll").classList.toggle("on", G.autoAll[G.me]);
  $("bSupply").classList.toggle("on", showSupply);
  $("bDraw").classList.toggle("on", drawMode);
  const spTxt = { 0.25: "1/4X", 0.5: "1/2X", 1: "1X", 2: "2X", 4: "4X", 8: "8X" }[G.speed] || (G.speed + "X");
  $("bSpeed").textContent = spTxt;
  document.querySelectorAll("#spdDrop button").forEach(b => b.classList.toggle("on", +b.dataset.sp === G.speed));
  labels(); bldKey = "";
}
function openDiplo() {
  if (!G || G.spec) return; const al = alive(), me = G.me;
  let h = `<div class="modal-head"><h2 class="modal-title">${L("外交", "Diplomacy")}</h2><button class="pc-btn sq" id="dClose">X</button></div><div class="gold-hr"></div>
    <p>${L("惡名值", "Infamy")}: ${Math.round(G.inf[me])}${G.master[me] >= 0 ? " · " + L("你係 ", "Puppet of ") + fname(G.master[me]) : ""}</p><div class="dlist">`;
  for (const f of [...al].filter(f => f !== me).sort((a, b) => nProv(b) - nProv(a))) {
    const r = G.rel[me][f], rn = { war: L("交戰", "At war"), peace: L("和平", "Peace"), ally: L("同盟", "Allied"), puppet: G.master[f] === me ? L("你嘅傀儡", "Puppet") : L("宗主國", "Overlord") }[r];
    h += `<div class="drow"><span class="sw" style="background:${F(f).h}"></span><span class="nm">${fname(f)}${G.hum.has(f) ? " 👤" : ""} · ${L("領土", "land")} ${nProv(f)} · ${rn}</span>`;
    if (r === "war") h += `<button class="pc-btn sm" data-a="peace" data-f="${f}">${L("求和", "Peace")}</button><button class="pc-btn sm" data-a="tribute" data-f="${f}">${L("+貢品", "+Tribute")}</button><button class="pc-btn sm" data-a="puppet" data-f="${f}">${L("傀儡", "Puppet")}</button>`;
    else if (r === "peace") h += `<button class="pc-btn sm" data-a="ally" data-f="${f}">${L("結盟", "Ally")}</button><button class="pc-btn sm red" data-a="war" data-f="${f}">${L("宣戰", "War")}</button>`;
    else if (r === "ally") h += `<button class="pc-btn sm" data-a="break" data-f="${f}">${L("解除同盟", "Break")}</button><button class="pc-btn sm red" data-a="war" data-f="${f}">${L("宣戰", "War")}</button>`;
    else if (G.master[f] === me) h += `<button class="pc-btn sm" data-a="release" data-f="${f}">${L("釋放獨立", "Release")}</button><button class="pc-btn sm red" data-a="war" data-f="${f}">${L("宣戰", "War")}</button>`;
    h += `</div>`;
  }
  h += `</div>`; $("dipP").innerHTML = h; $("dip").classList.add("show");
  document.querySelectorAll("#dipP [data-a]").forEach(b => b.onclick = () => { const a = b.dataset.a; cmd({ t: "dip", k: a === "tribute" ? "peace" : a, g: +b.dataset.f, tr: a === "tribute" }); if (G.net) setTimeout(openDiplo, 600); });
  $("dClose").onclick = () => $("dip").classList.remove("show");
}

/* ---------- How to Play 4 tabs (IMG_1142-1145) ---------- */
const HOW = {
  ctrl: [
    ["⚔", ["點擊一個師將其選取，再點目標地區進攻；或直接由自己地區拖曳至目標。", "Tap a division then a target to move/attack, or drag directly to a target."]],
    ["✎", ["點擊「✎ 防線」並在地圖畫一條線，附近師團會自動沿線推進。", "Click 'Draw Front' and drag a line on the map; nearby divisions auto-advance."]],
    ["+", ["點擊底部「+」可一鍵開關全軍自動前線；亦可切換謹慎／平衡／激進／矛頭四種姿態。", "Toggle '+' for all-front auto advance, and pick Careful / Balanced / Aggressive / Spearhead."]],
    ["⚓", ["要渡海，派師前往有虛線航線連接嘅對岸地區；沿岸可建造艦隊封鎖航線。", "Cross sea lanes via dashed routes; build fleets on coasts to blockade enemies."]]
  ],
  war: [
    ["🟩", ["師下方嘅綠色條代表戰力與士氣。交戰會消耗戰力，休整時慢慢恢復。", "The green bar under each division shows combat strength & morale."]],
    ["!", ["與首都★或補給站 D 斷開連接（紅色 !）會停止產兵並觸發損耗。包圍敵人即可殲滅佢哋！", "Units cut off from the capital ★ or a depot D (red !) suffer attrition. Encircle enemies to wipe them out!"]],
    ["🛡", ["步兵擅長防守、裝甲攻擊 +60%、炮兵可大幅削弱敵方要塞防禦。", "Infantry excels at defence, Armor deals +60% attack, Artillery shatters forts."]],
    ["💀", ["骷髏標出一個師被殲滅嘅位置，紅色數字係該次戰鬥陣亡人數。", "Skulls mark wiped divisions with red casualty numbers."]]
  ],
  eco: [
    ["🔧", ["頂部綠色條係補給／工業儲備，用於徵募新兵同建造建築。", "The top green bar is Supply, used to recruit units and construct buildings."]],
    ["🏭", ["選取自己領土後可建造工廠 I（+50% 產兵）、要塞 F（加強防禦）、補給站 D（延伸補給線）。", "Select your province to build Factories I, Forts F, or Supply Depots D."]],
    ["👤", ["頂部黃色條顯示兵力與上限。真實地圖劇本中，人口決定產兵速度，GDP 決定補給收入。", "The yellow bar shows manpower. In real-world maps, population drives troops and GDP drives supply."]]
  ],
  dip: [
    ["🏳", ["外交模式下各國和平開局，可點擊「外交」宣戰、求和或提議結盟。盟友會互相參戰。", "In Diplomacy mode nations start at peace. Declare war, sign peace, or form alliances."]],
    ["👑", ["壓倒性優勢時可要求敵國成為傀儡，傀儡會繳納 25% 收入，但坐大後可能宣布獨立。", "Demand puppet status when overwhelmingly stronger (25% income tribute; may rebel if strong)."]],
    ["📊", ["右上角「統計」可即時查看各國總傷亡及經濟領土排行。", "Open 'Stats' at top-right to view total casualties and economy rankings."]]
  ]
};
function renderHow(tab) {
  document.querySelectorAll(".how-tab").forEach(b => b.classList.toggle("on", b.dataset.t === tab));
  $("howBody").innerHTML = HOW[tab].map(([ic, txt]) => `<div class="how-row"><div class="how-ico">${ic}</div><div>${txt[lang === "zh" ? 0 : 1]}</div></div>`).join("");
}

/* ---------- Menu & i18n refresh ---------- */
function labels() {
  document.documentElement.lang = lang === "zh" ? "zh-HK" : "en";
  $("stTrophy").textContent = prof.trophies; $("stPoints").textContent = prof.points;
  $("mHint").textContent = L("贏得越快，獎盃越多", "Faster wins earn more trophies");
  $("bLangTop").textContent = lang === "zh" ? "EN" : "中";
  $("mcMp").textContent = L("多人遊戲", "MULTIPLAYER");
  $("mcOnline").textContent = L("線上", "Online");
  $("bMpHost").textContent = $("bWifiHost").textContent = L("建立", "Create");
  $("bMpJoin").textContent = $("bWifiJoin").textContent = L("加入", "Join");
  $("mcConq").textContent = L("征服", "CONQUEST");
  $("myFlag").style.background = prof.color;
  $("myNameTxt").textContent = prof.name || L("為國家命名", "Name Country");
  $("bQuick").textContent = L("快速遊戲", "Quick Game");
  $("bConq").textContent = L("征服", "Conquest");
  $("mcWorld").textContent = L("真實世界", "REAL WORLD");
  $("bWorld").textContent = L("真實世界地圖", "Real World Maps");
  $("bLoadMain").textContent = L("載入遊戲", "Load Game");
  $("mwTitle").textContent = L("真實世界地圖", "Real World Maps");
  $("mwEu").textContent = L("歐洲", "Europe"); $("mwAs").textContent = L("亞洲", "Asia"); $("mwSc").textContent = L("劇本", "Scenarios"); $("mwScSub").textContent = L("西線戰場", "Western Front");
  $("mwTile").textContent = L("試用地塊戰鬥", "Tile Combat"); $("mwTileDesc").textContent = L("在新遊戲中，師以郡為單位移動和作戰。", "Divisions fight county by county.");
  $("mwBack").textContent = $("pBack").textContent = $("sBack").textContent = L("返回", "Back");
  $("pModeDip").textContent = L("外交", "Diplomacy"); $("pModeBr").textContent = L("大逃殺", "Battle Royale");
  $("pRand").textContent = L("🎲 隨機", "🎲 Random"); $("pSpec").textContent = L("👁 觀戰", "👁 Spectate");
  $("pStart").textContent = L("開始", "Start");
  $("bStats").textContent = L("統計", "Stats"); $("bDiplo").textContent = L("外交", "Diplomacy"); $("bLeave").textContent = L("離開", "Leave");
  $("bIndep").textContent = L("獨立師", "Divisions"); $("bDraw").textContent = L("✎ 防線", "✎ Front"); $("bSupply").textContent = L("補給", "Supply");
  document.querySelectorAll(".st").forEach(b => b.textContent = stName(+b.dataset.s));
  $("msTitle").textContent = L("設定", "Settings"); $("msHow").textContent = L("ⓘ 玩法說明", "ⓘ How to Play");
  $("msIcons").textContent = L("隱藏圖示：", "Hide Icons: ") + (prof.hideIcons ? L("開", "ON") : L("關", "OFF"));
  $("msSfx").textContent = L("音效：", "SFX: ") + (prof.sfxOn ? L("開", "ON") : L("關", "OFF"));
  $("msLang").textContent = L("語言：繁體中文", "Language: English");
  $("mhTitle").textContent = L("玩法說明", "How to Play");
  const ht = { ctrl: ["操作", "Controls"], war: ["戰爭", "War"], eco: ["經濟", "Economy"], dip: ["外交", "Diplomacy"] };
  document.querySelectorAll(".how-tab").forEach(b => b.textContent = ht[b.dataset.t][lang === "zh" ? 0 : 1]);
  $("mlTitle").textContent = L("征服關卡 (1–10)", "Conquest Levels (1–10)");
  $("mnTitle").textContent = L("為國家命名", "Name Your Country"); $("mnSave").textContent = L("確定", "Save");
}
function refreshMenu() { labels(); }

/* ---------- Event bindings ---------- */
$("bLangTop").onclick = $("msLang").onclick = () => { lang = lang === "zh" ? "en" : "zh"; localStorage.pf_lang = lang; labels(); if ($("modHow").classList.contains("show")) renderHow("ctrl"); if ($("scrPicker").classList.contains("show")) openPicker(pk.region); };
$("bSettingsTop").onclick = $("bGear").onclick = () => { labels(); $("modSet").classList.add("show"); };
$("msClose").onclick = () => $("modSet").classList.remove("show");
$("msHow").onclick = () => { $("modSet").classList.remove("show"); renderHow("ctrl"); $("modHow").classList.add("show"); };
$("mhClose").onclick = () => $("modHow").classList.remove("show");
document.querySelectorAll(".how-tab").forEach(b => b.onclick = () => renderHow(b.dataset.t));
$("msIcons").onclick = () => { prof.hideIcons = !prof.hideIcons; localStorage.pf_hide = prof.hideIcons ? "1" : "0"; labels(); };
$("msSfx").onclick = () => { prof.sfxOn = !prof.sfxOn; localStorage.pf_sfx = prof.sfxOn ? "1" : "0"; labels(); };

// Main menu buttons
$("bMpHost").onclick = $("bWifiHost").onclick = () => openNet("host");
$("bMpJoin").onclick = $("bWifiJoin").onclick = () => openNet("join");
$("bQuick").onclick = () => startRandom({ random: true });
$("bConq").onclick = () => {
  let h = ""; for (let i = 1; i <= 10; i++) h += `<button class="lv ${i < unlocked ? "done" : i > unlocked ? "lock" : ""}" data-l="${i}">${i}</button>`;
  $("mlGrid").innerHTML = h; $("modLevels").classList.add("show");
  document.querySelectorAll(".lv").forEach(b => b.onclick = () => { const l = +b.dataset.l; if (l <= unlocked) startRandom({ level: l }); });
};
$("mlClose").onclick = () => $("modLevels").classList.remove("show");
$("bName").onclick = () => {
  $("mnInput").value = prof.name;
  $("mnColors").innerHTML = PALETTE.map(c => `<div class="col-dot ${prof.color === c ? "on" : ""}" style="background:${c}" data-c="${c}"></div>`).join("");
  document.querySelectorAll(".col-dot").forEach(d => d.onclick = () => { prof.color = d.dataset.c; document.querySelectorAll(".col-dot").forEach(x => x.classList.toggle("on", x === d)); });
  $("modName").classList.add("show");
};
$("mnClose").onclick = () => $("modName").classList.remove("show");
$("mnSave").onclick = () => { prof.name = $("mnInput").value.trim(); localStorage.pf_name = prof.name; localStorage.pf_color = prof.color; $("modName").classList.remove("show"); labels(); };
$("bWorld").onclick = () => { $("chkTile").checked = prof.tileMode; $("modWorld").classList.add("show"); renderWorldThumbs(); };
$("mwBack").onclick = () => $("modWorld").classList.remove("show");
$("chkTile").onchange = e => { prof.tileMode = e.target.checked; localStorage.pf_tile = prof.tileMode ? "1" : "0"; };
document.querySelectorAll(".w-card").forEach(c => c.onclick = () => openPicker(c.dataset.region));
$("bLoadMain").onclick = () => openSaveScreen("load");

// Real-world picker events
$("pBack").onclick = () => { showScreen("scrMenu"); $("modWorld").classList.add("show"); renderWorldThumbs(); };
$("pModeDip").onclick = () => { pk.mode = "dip"; syncPicker(); };
$("pModeBr").onclick = () => { pk.mode = "br"; syncPicker(); };
$("pEra").oninput = e => { pk.eraIdx = +e.target.value; syncPicker(); };
$("pDiff").onchange = e => { pk.diff = e.target.value; };
$("pRand").onclick = () => { if (!pk.cache) return; pk.selGroup = Math.floor(Math.random() * pk.cache.groups.length); syncPicker(); };
$("pSpec").onclick = () => startScenario(curScKey(), 0, true, pk.mode, pk.diff);
$("pStart").onclick = () => { if (pk.selGroup < 0) pk.selGroup = 0; startScenario(curScKey(), pk.selGroup, false, pk.mode, pk.diff); };
$("pickCv").addEventListener("pointerdown", e => {
  if (!pk.cache) return;
  const r = $("pickCv").getBoundingClientRect(), dpr = devicePixelRatio || 1;
  const mx = Math.floor(((e.clientX - r.left) * dpr - pk.ox) / pk.s), my = Math.floor(((e.clientY - r.top) * dpr - pk.oy) / pk.s);
  if (mx < 0 || my < 0 || mx >= W || my >= H) return;
  const k = pk.cache.pid[my * W + mx]; if (k < 0) return;
  const gi = pk.cache.states[pk.cache.prov[k].state].group;
  if (gi >= 0) { pk.selGroup = gi; syncPicker(); }
});

// Save / Load screen events
$("sBack").onclick = () => { if (saveMode === "save" && G) { showScreen("scrGame"); setPause(false); } else showScreen("scrMenu"); };
$("sConfirm").onclick = () => {
  if (saveMode === "save" && G) {
    try { localStorage.setItem(SLOT_KEY(selSlot), JSON.stringify(makeSaveData())); } catch (e) {}
    G = null; showScreen("scrMenu"); refreshMenu();
  } else {
    let s = null; try { s = JSON.parse(localStorage.getItem(SLOT_KEY(selSlot))); } catch (e) {}
    if (!s) return alert(L("此存檔位為空", "Empty slot"));
    loadSaveData(s);
  }
};

// Battle HUD events
$("bPause").onclick = () => G && !G.net && setPause(!G.paused);
$("bSpeed").onclick = () => { if (!G || G.net) return; $("spdDrop").classList.toggle("show"); };
document.querySelectorAll("#spdDrop button").forEach(b => b.onclick = () => { if (!G || G.net) return; G.speed = +b.dataset.sp; $("spdDrop").classList.remove("show"); syncUi(); });
$("bStats").onclick = () => { $("statsPop").classList.toggle("show"); if ($("statsPop").classList.contains("show")) renderStats(); };
$("bStatClose").onclick = () => $("statsPop").classList.remove("show");
$("bStatMode").onclick = () => { statsMode = statsMode === "cas" ? "eco" : "cas"; renderStats(); };
$("bDiplo").onclick = openDiplo;
$("bLeave").onclick = () => { if (G && !G.net && !G.over) openSaveScreen("save"); else { G = null; showScreen("scrMenu"); refreshMenu(); } };
$("bIndep").onclick = () => { if (!G || G.spec) return; const mine = G.prov.filter(p => p.owner === G.me && p.troops >= 1); if (!mine.length) return; const idx = mine.findIndex(p => p.id === G.sel); G.sel = mine[(idx + 1) % mine.length].id; bldKey = ""; };
$("bFrontAll").onclick = () => { if (!G || G.spec) return; cmd({ t: "autoall", on: !G.autoAll[G.me] }); setTimeout(syncUi, 50); };
$("bDraw").onclick = () => { if (!G || G.spec) return; drawMode = !drawMode; drawPts = null; G.sel = -1; syncUi(); if (drawMode) say(L("喺地圖上拖曳畫出防線", "Drag on map to draw front line")); };
$("bSupply").onclick = () => { showSupply = !showSupply; syncUi(); };
document.querySelectorAll(".f").forEach(b => b.onclick = () => { uiFrac = +b.dataset.f; if (G) syncUi(); });
document.querySelectorAll(".st").forEach(b => b.onclick = () => { if (!G || G.spec) return; cmd({ t: "stance", s: +b.dataset.s }); say(stName(+b.dataset.s)); syncUi(); });
$("bZoomIn").onclick = () => { view.zoom = Math.min(3.2, view.zoom * 1.25); resize(); };
$("bZoomOut").onclick = () => { view.zoom = Math.max(.85, view.zoom / 1.25); resize(); };
$("bResetCam").onclick = () => { view.zoom = 1; view.px = 0; view.py = 0; resize(); };

// Keyboard & Canvas interaction (pan, zoom, select, drag-order, draw-front)
addEventListener("keydown", e => {
  if (!G || !$("scrGame").classList.contains("show")) return;
  if (e.key === "Escape") { G.sel = -1; drawMode = false; $("spdDrop").classList.remove("show"); syncUi(); }
  else if (e.key === " ") { e.preventDefault(); $("bPause").onclick(); }
  else if ("123".includes(e.key) && e.key) { uiFrac = [.25, .5, 1][+e.key - 1]; syncUi(); }
});
cv.addEventListener("wheel", e => { e.preventDefault(); view.zoom = Math.max(.85, Math.min(3.2, view.zoom * (e.deltaY < 0 ? 1.12 : .89))); resize(); }, { passive: false });
function mapXY(e) { const r = cv.getBoundingClientRect(), dpr = devicePixelRatio || 1; return [((e.clientX - r.left) * dpr - view.ox) / view.s, ((e.clientY - r.top) * dpr - view.oy) / view.s]; }
function pick(e) { const [mx, my] = mapXY(e); let hit = -1, bd = 4 * (G.cscale < 1 ? .6 : 1);
  const x = Math.floor(mx), y = Math.floor(my); if (x >= 0 && y >= 0 && x < W && y < H) hit = G.pid[y * W + x];
  for (const p of G.prov) { const d = hy(p.cx - mx, p.cy - my); if (d < bd) { bd = d; hit = p.id; } } return hit; }
cv.addEventListener("contextmenu", e => { e.preventDefault(); if (G) G.sel = -1; });
let down = -1, panStart = null, panned = false;
cv.addEventListener("pointerdown", e => {
  if (!G || G.over || !$("scrGame").classList.contains("show")) return;
  $("spdDrop").classList.remove("show");
  if (drawMode && !G.spec) { drawPts = [mapXY(e)]; cv.setPointerCapture(e.pointerId); return; }
  down = pick(e);
  if (e.button === 2 || down < 0 || G.spec || (G.prov[down].owner !== G.me && G.sel < 0)) {
    panStart = { x: e.clientX, y: e.clientY, px: view.px, py: view.py }; panned = false;
  } else panStart = null;
});
cv.addEventListener("pointermove", e => {
  if (drawPts) { const q = mapXY(e), l = drawPts[drawPts.length - 1]; if (hy(q[0] - l[0], q[1] - l[1]) > 2) drawPts.push(q); return; }
  if (panStart) { const dx = e.clientX - panStart.x, dy = e.clientY - panStart.y; if (Math.abs(dx) + Math.abs(dy) > 5) panned = true;
    view.px = panStart.px + dx; view.py = panStart.py + dy; resize(); }
});
cv.addEventListener("pointerup", e => {
  if (panStart) { panStart = null; if (panned) { down = -1; return; } }
  if (!G || G.over || G.paused || G.spec) return;
  if (drawPts) { const pts = drawPts; drawPts = null; if (pts.length > 2) { const s = [], stp = Math.max(1, Math.floor(pts.length / 14)); for (let i = 0; i < pts.length; i += stp) s.push([Math.round(pts[i][0] * 2) / 2, Math.round(pts[i][1] * 2) / 2]); const l = pts[pts.length - 1]; s.push([Math.round(l[0] * 2) / 2, Math.round(l[1] * 2) / 2]); cmd({ t: "front", pts: s }); drawMode = false; syncUi(); } return; }
  const hit = pick(e), P = G.prov, d0 = down, me = G.me; down = -1;
  if (hit < 0) { G.sel = -1; return; }
  if (d0 >= 0 && d0 !== hit && P[d0].owner === me && P[d0].troops >= 1) { cmd({ t: "order", a: d0, b: hit, fr: uiFrac }); sfx(600, .06); return; }
  const p = P[hit];
  if (G.sel < 0) { if (p.owner === me && p.troops >= 1) { G.sel = hit; sfx(440, .05); } else if (p.owner === me) say(L("呢度冇部隊", "No troops here")); return; }
  if (hit === G.sel) { G.sel = -1; return; }
  if (p.owner === me) { if (p.troops >= 1) G.sel = hit; return; }
  cmd({ t: "order", a: G.sel, b: hit, fr: uiFrac }); sfx(600, .06); if (P[G.sel].troops * (1 - uiFrac) < 1) G.sel = -1;
});

/* ---------- Main loop ---------- */
let last = performance.now();
function loop(now) {
  const dt = Math.min(.1, (now - last) / 1000); last = now;
  if (G && $("scrGame").classList.contains("show")) { G.anim = (G.anim + dt * .5) % 1; step(dt); updateHud(); draw(); }
  requestAnimationFrame(loop);
}
refreshMenu(); requestAnimationFrame(loop);
window.__pf = { startRandom, startScenario, get G() { return G; }, SC, openPicker, openSaveScreen };
})();
