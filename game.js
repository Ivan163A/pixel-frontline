"use strict";
/* Pixel Frontline v3 - pixel-art real-time grand strategy
   deterministic lockstep simulation (supports P2P multiplayer), real-world maps, divisions, navy, puppets, drawn fronts */
(function () {
const $ = id => document.getElementById(id);
const W = 160, H = 100, TICK = 0.05;
const BASE = [["#3f74c8", "藍", "Blue"], ["#dd5a3a", "紅", "Red"], ["#3f9e55", "綠", "Green"], ["#d9b43a", "黃", "Yellow"], ["#965abe", "紫", "Purple"], ["#32a0aa", "青", "Teal"], ["#e28c32", "橙", "Orange"], ["#c85a8c", "粉", "Pink"]];
const NEUT = [176, 168, 132], SEA = [29, 53, 87], INK = "#101216";
const hex = h => [1, 3, 5].map(i => parseInt(h.substr(i, 2), 16));
const light = b => "rgb(" + b.map(v => Math.round(v + (255 - v) * .6)).join(",") + ")";
const mkFac = (h, zh, en, extra) => { const b = hex(h); return Object.assign({ b, l: light(b), n: [zh, en] }, extra || {}); };
const rgb = b => `rgb(${b[0]},${b[1]},${b[2]})`;
let lang = localStorage.pf_lang || ((navigator.language || "").startsWith("zh") ? "zh" : "en");
const L = (zh, en) => lang === "zh" ? zh : en;
const hy = (a, b) => Math.sqrt(a * a + b * b);
const STANCE = [{ ratio: 1.8, fr: .45 }, { ratio: 1.3, fr: .65 }, { ratio: 1.0, fr: .85 }, { ratio: 1.0, fr: .97 }];
const stName = i => [L("謹慎", "Careful"), L("平衡", "Balanced"), L("激進", "Aggressive"), L("矛頭", "Spearhead")][i];
const COST = { inf: 20, arm: 40, art: 35, fort: 60, depot: 60, fact: 80, fleet: 50 };
const UNIT = { inf: [10, [1, 0, 0]], arm: [6, [0, 1, 0]], art: [8, [0, 0, 1]] };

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
function newProv(i, x, y) { return { id: i, cx: x, cy: y, size: 0, owner: -1, troops: 0, prod: 0, inc: 0, adj: new Set(), ferry: new Set(), sx: 0, sy: 0,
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
  for (let guard = 0; guard < 40; guard++) { // islands / exclaves with no seed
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
  P.forEach(p => { const s = states[p.state]; p.name = s.name; p.pop = s.pop * p.size / tot[p.state] / 1e6; p.gdp = s.gdp * p.size / tot[p.state] / 1000;   // M people, $B
    p.prod = .18 + .3 * Math.min(3, p.pop * 1e6 / avgPop); p.inc = .05 + .12 * Math.min(4, p.gdp * 1000 / avgGdp); });
  m.groups = groups; m.states = states; return m;
}

/* ---------- scenarios ---------- */
const G_ = (key, zh, en, col, m, side) => ({ key, n: [zh, en], c: col, m, side });
const NEU_EU = [];
const SC = {
  e1913: { map: "europe", provs: 90, hot: false, n: ["歐洲 1913：一戰前夕", "Europe 1913: eve of WWI"], groups: [
    G_("GBR", "大英帝國", "British Empire", "#d0485e", ["GBR", "IRL"], "ent"), G_("FRA", "法蘭西", "France", "#4a78d6", ["FRA"], "ent"),
    G_("RUS", "俄羅斯帝國", "Russian Empire", "#5a8a4a", ["RUS", "UKR", "BLR", "POL", "LTU", "LVA", "EST", "FIN", "MDA", "GEO", "ARM", "AZE", "KAZ", "UZB", "TKM", "KGZ", "TJK"], "ent"),
    G_("DEU", "德意志帝國", "German Empire", "#7a7f8a", ["DEU"], "cen"), G_("AUH", "奧匈帝國", "Austria-Hungary", "#d9b43a", ["AUT", "HUN", "CZE", "SVK", "SVN", "HRV", "BIH"], "cen"),
    G_("OTT", "鄂圖曼", "Ottoman Empire", "#3fa08a", ["TUR", "SYR", "IRQ", "LBN", "JOR", "CYN"], "cen"), G_("ITA", "意大利", "Italy", "#4aa86a", ["ITA"]),
    G_("SRB", "塞爾維亞", "Serbia", "#8a5ac8", ["SRB", "MNE", "MKD", "KOS"], "ent"), G_("ROU", "羅馬尼亞", "Romania", "#e2a03a", ["ROU"]),
    G_("BGR", "保加利亞", "Bulgaria", "#2f8f3f", ["BGR"], "cen"), G_("GRC", "希臘", "Greece", "#5aaee0", ["GRC"], "ent"), G_("ESP", "西班牙", "Spain", "#e07a3a", ["ESP"]),
    G_("PRT", "葡萄牙", "Portugal", "#2a7a5a", ["PRT"]), G_("SWE", "瑞典", "Sweden", "#e0cc3a", ["SWE"]), G_("NOR", "挪威", "Norway", "#b04a4a", ["NOR"]),
    G_("DNK", "丹麥", "Denmark", "#c86a6a", ["DNK"]), G_("NLD", "荷蘭", "Netherlands", "#e08a2a", ["NLD"]), G_("BEL", "比利時", "Belgium", "#2a2a2a", ["BEL"], "ent"), G_("CHE", "瑞士", "Switzerland", "#e04a4a", ["CHE"]) ] },
  e1939: { map: "europe", provs: 90, hot: true, n: ["歐洲 1939：二戰爆發", "Europe 1939: outbreak of WWII"], groups: [
    G_("GBR", "英國", "United Kingdom", "#d0485e", ["GBR"], "all"), G_("FRA", "法國", "France", "#4a78d6", ["FRA"], "all"), G_("POL", "波蘭", "Poland", "#e86a8a", ["POL"], "all"),
    G_("DEU", "德國", "Germany", "#6a6f7a", ["DEU", "AUT", "CZE"], "axis"), G_("ITA", "意大利", "Italy", "#4aa86a", ["ITA", "ALB"], "axis"), G_("HUN", "匈牙利", "Hungary", "#d9b43a", ["HUN", "SVK"], "axis"),
    G_("ROU", "羅馬尼亞", "Romania", "#e2a03a", ["ROU"], "axis"), G_("BGR", "保加利亞", "Bulgaria", "#2f8f3f", ["BGR"], "axis"),
    G_("SOV", "蘇聯", "Soviet Union", "#b02a2a", ["RUS", "UKR", "BLR", "MDA", "GEO", "ARM", "AZE", "KAZ", "UZB", "TKM", "KGZ", "TJK"]),
    G_("YUG", "南斯拉夫", "Yugoslavia", "#8a5ac8", ["SRB", "HRV", "BIH", "SVN", "MNE", "MKD", "KOS"]), G_("GRC", "希臘", "Greece", "#5aaee0", ["GRC"], "all"), G_("TUR", "土耳其", "Turkey", "#3fa08a", ["TUR"]),
    G_("ESP", "西班牙", "Spain", "#e07a3a", ["ESP"]), G_("PRT", "葡萄牙", "Portugal", "#2a7a5a", ["PRT"]), G_("SWE", "瑞典", "Sweden", "#e0cc3a", ["SWE"]), G_("NOR", "挪威", "Norway", "#b04a4a", ["NOR"]),
    G_("DNK", "丹麥", "Denmark", "#c86a6a", ["DNK"]), G_("NLD", "荷蘭", "Netherlands", "#e08a2a", ["NLD"]), G_("BEL", "比利時", "Belgium", "#2a2a2a", ["BEL"]), G_("FIN", "芬蘭", "Finland", "#7ab8e8", ["FIN"]),
    G_("CHE", "瑞士", "Switzerland", "#e04a4a", ["CHE"]), G_("IRL", "愛爾蘭", "Ireland", "#4fb060", ["IRL"]) ] },
  e1974: { map: "europe", provs: 90, hot: false, n: ["歐洲 1974：冷戰", "Europe 1974: Cold War"], groups: [
    G_("SOV", "蘇聯", "Soviet Union", "#b02a2a", ["RUS", "UKR", "BLR", "EST", "LVA", "LTU", "MDA", "GEO", "ARM", "AZE", "KAZ", "UZB", "TKM", "KGZ", "TJK"], "wp"),
    G_("POL", "波蘭", "Poland", "#e86a8a", ["POL"], "wp"), G_("CSK", "捷克斯洛伐克", "Czechoslovakia", "#6aa0d8", ["CZE", "SVK"], "wp"), G_("HUN", "匈牙利", "Hungary", "#d9b43a", ["HUN"], "wp"),
    G_("ROU", "羅馬尼亞", "Romania", "#e2a03a", ["ROU"], "wp"), G_("BGR", "保加利亞", "Bulgaria", "#2f8f3f", ["BGR"], "wp"),
    G_("DEU", "德國 (東西合計)", "Germany (E+W)", "#6a6f7a", ["DEU"], "nato"), G_("GBR", "英國", "United Kingdom", "#d0485e", ["GBR"], "nato"), G_("FRA", "法國", "France", "#4a78d6", ["FRA"], "nato"),
    G_("ITA", "意大利", "Italy", "#4aa86a", ["ITA"], "nato"), G_("ESP", "西班牙", "Spain", "#e07a3a", ["ESP"]), G_("PRT", "葡萄牙", "Portugal", "#2a7a5a", ["PRT"], "nato"), G_("NOR", "挪威", "Norway", "#b04a4a", ["NOR"], "nato"),
    G_("DNK", "丹麥", "Denmark", "#c86a6a", ["DNK"], "nato"), G_("NLD", "荷蘭", "Netherlands", "#e08a2a", ["NLD"], "nato"), G_("BEL", "比利時", "Belgium", "#2a2a2a", ["BEL", "LUX"], "nato"),
    G_("GRC", "希臘", "Greece", "#5aaee0", ["GRC"], "nato"), G_("TUR", "土耳其", "Turkey", "#3fa08a", ["TUR"], "nato"), G_("ISL", "冰島", "Iceland", "#8ac0e0", ["ISL"], "nato"),
    G_("YUG", "南斯拉夫", "Yugoslavia", "#8a5ac8", ["SRB", "HRV", "BIH", "SVN", "MNE", "MKD", "KOS"]), G_("ALB", "阿爾巴尼亞", "Albania", "#aa3a3a", ["ALB"]), G_("SWE", "瑞典", "Sweden", "#e0cc3a", ["SWE"]),
    G_("FIN", "芬蘭", "Finland", "#7ab8e8", ["FIN"]), G_("AUT", "奧地利", "Austria", "#d86a6a", ["AUT"]), G_("CHE", "瑞士", "Switzerland", "#e04a4a", ["CHE"]), G_("IRL", "愛爾蘭", "Ireland", "#4fb060", ["IRL"]) ] },
  eubr: { map: "europe", provs: 90, hot: false, all: "war", n: ["現代歐洲大逃殺 (40 國)", "Modern Europe Battle Royale (40)"], groups: null },
  asia1974: { map: "asia", provs: 70, hot: false, n: ["亞洲 1974", "Asia 1974"], groups: [
    G_("SOV", "蘇聯", "Soviet Union", "#6a1f3a", ["RUS", "KAZ", "UZB", "TKM", "KGZ", "TJK"]), G_("CHN", "中國", "China", "#d8403a", ["CHN"]), G_("IND", "印度", "India", "#e2a03a", ["IND"]), G_("JPN", "日本", "Japan", "#e8e8e8", ["JPN"]),
    G_("IDN", "印尼", "Indonesia", "#c85a3a", ["IDN"]), G_("PAK", "巴基斯坦", "Pakistan", "#2f8f3f", ["PAK"]), G_("MMR", "緬甸", "Burma", "#d9b43a", ["MMR"]), G_("THA", "泰國", "Thailand", "#5a6ad8", ["THA"]),
    G_("VNM", "越南", "Vietnam", "#d86a3a", ["VNM"]), G_("KOR", "南韓", "South Korea", "#4a78d6", ["KOR"]), G_("PRK", "北韓", "North Korea", "#9a3a3a", ["PRK"]), G_("PHL", "菲律賓", "Philippines", "#3a9ad8", ["PHL"]),
    G_("MYS", "馬來西亞", "Malaysia", "#e0c03a", ["MYS"]), G_("MNG", "蒙古", "Mongolia", "#4aa8a0", ["MNG"]), G_("SAU", "沙特", "Saudi Arabia", "#4a9a4a", ["SAU"]), G_("IRN", "伊朗", "Iran", "#8a6ac8", ["IRN"]),
    G_("AFG", "阿富汗", "Afghanistan", "#7a5a3a", ["AFG"]), G_("BGD", "孟加拉", "Bangladesh", "#3a8a5a", ["BGD"]), G_("NPL", "尼泊爾", "Nepal", "#c84a6a", ["NPL"]), G_("LAO", "寮國", "Laos", "#b0603a", ["LAO"]),
    G_("KHM", "柬埔寨", "Cambodia", "#6a4ac8", ["KHM"]), G_("LKA", "斯里蘭卡", "Sri Lanka", "#a08a3a", ["LKA"]), G_("TWN", "台灣", "Taiwan", "#3a6ad8", ["TWN"]) ] } };
const EUR_ISO = ["ALB", "AUT", "BLR", "BEL", "BIH", "BGR", "HRV", "CYP", "CZE", "DNK", "EST", "FIN", "FRA", "GEO", "DEU", "GRC", "HUN", "ISL", "IRL", "ITA", "LVA", "LTU", "MDA", "MNE", "NLD", "MKD", "NOR", "POL", "PRT", "ROU", "RUS", "SRB", "SVK", "SVN", "ESP", "SWE", "CHE", "TUR", "UKR", "GBR"];
(function () { if (!window.MAPS) return; const names = {}; MAPS.europe.c.forEach(c => names[c[0]] = c[1]);
  SC.eubr.groups = EUR_ISO.map((iso, i) => { const h = (i * 137.5) % 360; const c = hslHex(h, .55, .5 + (i % 3) * .06); return G_(iso, names[iso] || iso, names[iso] || iso, c, [iso]); }); })();
function hslHex(h, s, l) { const a = s * Math.min(l, 1 - l), f = n => { const k = (n + h / 30) % 12; return Math.round(255 * (l - a * Math.max(-1, Math.min(k - 3, 9 - k, 1)))); };
  return "#" + [f(0), f(8), f(4)].map(v => v.toString(16).padStart(2, "0")).join(""); }

/* ---------- state ---------- */
let G = null, cfg = {}, unlocked = +(localStorage.pf_unlock || 1);
const off = document.createElement("canvas"); off.width = W; off.height = H;
const octx = off.getContext("2d"), img = octx.createImageData(W, H);
const cv = $("cv"), ctx = cv.getContext("2d");
let view = { s: 4, ox: 0, oy: 0 }, dirty = true, showSupply = false, uiFrac = .5, drawMode = false, drawPts = null;
const rnd = () => G.rnd();
const F = f => G.facs[f];
const fname = f => F(f).n[lang === "zh" ? 0 : 1];

function levelCfg(o) {
  if (o.mode === "br") return { provs: 46, enemies: 7, garrison: 5, aiInt: 1.7, aiBonus: .95, ratio: 1.2 };
  if (o.mode === "dip") return { provs: 32, enemies: 3, garrison: 5, aiInt: 1.8, aiBonus: .95, ratio: 1.25 };
  if (o.mode === "mp") return { provs: 30, enemies: 3, garrison: 5, aiInt: 2, aiBonus: .9, ratio: 1.3 };
  if (o.sc) return { provs: 0, enemies: 0, garrison: 4, aiInt: 2, aiBonus: 1, ratio: 1.25 };
  const l = o.random ? 6 : o.level;
  return { provs: 14 + l * 3, enemies: l < 3 ? 1 : l < 6 ? 2 : 3, garrison: 3 + l * .8, aiInt: Math.max(.9, 2.8 - l * .2), aiBonus: .7 + l * .05, ratio: Math.max(1.05, 1.5 - l * .05) };
}
function setRel(a, b, v) { G.rel[a][b] = G.rel[b][a] = v; }
function newGame(o, seed, m, facs, relInit, me, hum) {
  const nf = facs.length, rel = [];
  for (let i = 0; i < nf; i++) { rel.push([]); for (let j = 0; j < nf; j++) rel[i].push(i === j ? "self" : relInit(i, j)); }
  const lc = levelCfg(o);
  G = { ...m, lc, nf, rel, facs, me, hum: new Set(hum), moves: [], sel: -1, stance: Array(nf).fill(1), autoAll: Array(nf).fill(false), fronts: Array(nf).fill(null), master: Array(nf).fill(-1),
    paused: false, speed: 1, time: 0, tick: 0, acc: 0, over: false, seed, o, rnd: rng(seed ^ 0x5bd1e995), anim: 0, net: null, spec: !!o.spectate, gold: Array(nf).fill(40), inf: Array(nf).fill(0), supT: 0, autoT: 0, indT: 5, cscale: 1 };
  G.ai = Array.from({ length: nf }, () => 1 + rnd()); G.diplo = Array.from({ length: nf }, () => 8 + rnd() * 8);
  G.cscale = G.prov.length > 50 ? .7 : 1; cfg = o; return G;
}
function startRandom(o, seed, me, hum) {
  seed = seed || (Math.random() * 1e9 | 0); const lc = levelCfg(o), m = genMap(seed, lc.provs), R = m.R, P = m.prov, nf = lc.enemies + 1;
  const facs = Array.from({ length: nf }, (_, i) => mkFac(BASE[i][0], BASE[i][1], BASE[i][2]));
  newGame(o, seed, m, facs, () => o.mode === "dip" ? "peace" : "war", me || 0, hum || (o.spectate ? [] : [me || 0]));
  const picks = [P[Math.floor(R() * P.length)]];
  while (picks.length < nf) { let best = null, bd = -1;
    for (const p of P) { if (picks.includes(p)) continue; const d = Math.min(...picks.map(q => hy(p.cx - q.cx, p.cy - q.cy))); if (d > bd) { bd = d; best = p; } } picks.push(best); }
  P.forEach(p => { p.owner = -1; p.troops = Math.round(lc.garrison + R() * 4 + p.size / G.avg * 2); });
  picks.forEach((p, i) => { p.owner = i; p.troops = 20; p.prod *= 1.8; p.cap = true;
    const nb = [...p.adj].map(k => P[k]).filter(q => q.owner < 0 && !p.ferry.has(q.id)); if (nb.length) { const q = nb[Math.floor(R() * nb.length)]; q.owner = i; q.troops = 8; } });
  afterStart(); say(modeName(o));
}
function startScenario(key, me, spectate) {
  const sc = SC[key], seed = 4242 + key.length * 77; const m = genReal(sc, seed), P = m.prov, groups = m.groups;
  const facs = groups.map(g => mkFac(g.c, g.n[0], g.n[1], { side: g.side }));
  const o = { sc: key, spectate: !!spectate };
  newGame(o, seed, m, facs, (i, j) => { const a = facs[i].side, b = facs[j].side; if (a && a === b || (a === "all" && b === "all")) return "ally"; if (a && b && a !== b && sc.hot && !(a === "all" && b === "all")) return "war"; return sc.all === "war" ? "war" : "peace"; },
    me, spectate ? [] : [me]);
  P.forEach(p => { const s = m.states[p.state]; if (s.group >= 0) { p.owner = s.group; p.troops = Math.round(4 + p.prod * 8); } else { p.owner = -1; p.troops = Math.round(3 + p.prod * 6); } });
  groups.forEach((g, gi) => { const mine = P.filter(p => p.owner === gi); if (!mine.length) return; const c = mine.reduce((a, b) => b.gdp > a.gdp ? b : a); c.cap = true; c.troops += 12; });
  afterStart(); say(sc.n[lang === "zh" ? 0 : 1]);
}
function afterStart() { dirty = true; drawMode = false; resize(); supply(); syncUi(); updateHud(); for (const id of ["menu", "end", "dip", "net"]) $(id).classList.remove("show"); setPause(false); }
function modeName(o) { if (o.sc) return SC[o.sc].n[lang === "zh" ? 0 : 1]; return o.mode === "br" ? L("大逃殺", "Battle Royale") : o.mode === "dip" ? L("外交模式", "Diplomacy") : o.mode === "mp" ? L("多人對戰", "Multiplayer") : o.spectate ? L("觀戰模式", "Spectate") : o.random ? L("隨機地圖", "Random map") : L("關卡 ", "Level ") + o.level; }

/* ---------- save / load ---------- */
function save(quiet) { if (!G || G.over || G.net) return; try { localStorage.pf_save = JSON.stringify({ o: G.o, seed: G.seed, me: G.me, time: G.time, rel: G.rel, gold: G.gold, inf: G.inf, stance: G.stance, autoAll: G.autoAll, fronts: G.fronts, master: G.master,
  prov: G.prov.map(p => [p.owner, p.troops, +p.cap, +p.fort, +p.depot, +p.fact, +p.auto, p.prod, p.fleet, p.mix, p.inc]), moves: G.moves, facs: G.facs.map(f => f.n.concat([rgb(f.b)])) }); if (!quiet) say(L("已存檔", "Saved")); } catch (e) {} }
function load() { let s; try { s = JSON.parse(localStorage.pf_save); } catch (e) {} if (!s) return say(L("冇存檔", "No save"));
  if (s.o.sc) startScenario(s.o.sc, s.me, s.o.spectate); else startRandom(s.o, s.seed, s.me);
  G.time = s.time; G.rel = s.rel; G.gold = s.gold; G.inf = s.inf; G.stance = s.stance; G.autoAll = s.autoAll; G.fronts = s.fronts; G.master = s.master; G.moves = s.moves;
  s.prov.forEach((a, i) => { const p = G.prov[i]; p.owner = a[0]; p.troops = a[1]; p.cap = !!a[2]; p.fort = !!a[3]; p.depot = !!a[4]; p.fact = !!a[5]; p.auto = !!a[6]; p.prod = a[7]; p.fleet = a[8]; p.mix = a[9]; p.inc = a[10]; });
  afterStart(); say(L("已讀檔", "Loaded")); }

/* ---------- rendering ---------- */
function paintMap() {
  const d = img.data, pid = G.pid, P = G.prov;
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) { const i = y * W + x, k = pid[i], j = i * 4; let c;
    if (k < 0) { const s = hash(x >> 1, y >> 1, 3) * 10 - 5; c = [SEA[0] + s, SEA[1] + s, SEA[2] + s]; }
    else { const o = P[k].owner, b = o < 0 ? NEUT : F(o).b, s = (hash(x >> 2, y >> 2, 9) - .5) * 26; c = [b[0] + s, b[1] + s, b[2] + s];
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

function counter(x, y, p, n, fac, mix, scale) {
  const u = view.s * (scale || 1) * (G.cscale || 1), w = Math.max(G.cscale < 1 ? 26 : 36, u * 6) | 0, h = (w * .64) | 0; const hl = p && p.id === G.sel;
  x = Math.round(x - w / 2); y = Math.round(y - h / 2); const bw = Math.max(3, w / 10) | 0, f = F(fac);
  ctx.fillStyle = "rgba(0,0,0,.3)"; ctx.fillRect(x + bw, y + bw, w, h);
  ctx.fillStyle = INK; ctx.fillRect(x, y, w, h); ctx.fillStyle = f.l; ctx.fillRect(x + bw, y + bw, w - 2 * bw, h - 2 * bw);
  ctx.strokeStyle = INK; ctx.lineWidth = Math.max(2, bw / 2); ctx.beginPath(); ctx.moveTo(x + bw, y + bw); ctx.lineTo(x + w - bw, y + h - bw); ctx.moveTo(x + w - bw, y + bw); ctx.lineTo(x + bw, y + h - bw); ctx.stroke();
  const txt = String(Math.floor(n)), fs = (h * .52) | 0; ctx.font = "700 " + fs + "px 'Courier New', monospace"; ctx.textAlign = "center"; ctx.textBaseline = "middle";
  const tw = ctx.measureText(txt).width + 6; ctx.fillStyle = f.l; ctx.fillRect(x + w / 2 - tw / 2, y + h / 2 - fs / 2 - 1, tw, fs + 2);
  ctx.fillStyle = INK; ctx.fillText(txt, x + w / 2, y + h / 2 + 1);
  if (mix && (mix[1] > .02 || mix[2] > .02)) { const bh = Math.max(3, bw / 2) | 0, iw = w - 2 * bw; let xx = x + bw; [[mix[0], "#4a5568"], [mix[1], "#3f8f4a"], [mix[2], "#c0392b"]].forEach(([v, c]) => { ctx.fillStyle = c; const ww = Math.round(iw * v); ctx.fillRect(xx, y + h - bw - bh, ww, bh); xx += ww; }); }
  if (p) { const tags = (p.cap ? "★" : "") + (p.fort ? "F" : "") + (p.depot ? "D" : "") + (p.fact ? "I" : "") + (p.fleet ? "⚓" + p.fleet : "") + (p.auto ? "»" : "");
    if (tags) { const f2 = Math.max(10, h * .4 | 0); ctx.font = "700 " + f2 + "px 'Courier New', monospace"; ctx.textBaseline = "top"; ctx.lineWidth = 3; ctx.strokeStyle = "rgba(255,255,255,.85)"; ctx.strokeText(tags, x + w / 2, y + h + 2); ctx.fillStyle = INK; ctx.fillText(tags, x + w / 2, y + h + 2); }
    if (p.cap && G.o.sc) { const f2 = Math.max(10, h * .38 | 0); ctx.font = "700 " + f2 + "px Lato, sans-serif"; ctx.textBaseline = "bottom"; ctx.lineWidth = 3; ctx.strokeStyle = "rgba(0,0,0,.8)"; const nm = fname(p.owner); ctx.strokeText(nm, x + w / 2, y - 2); ctx.fillStyle = "#fff"; ctx.fillText(nm, x + w / 2, y - 2); }
    if (!p.sup) { ctx.fillStyle = "#e22"; ctx.fillRect(x - 4, y - 4, bw * 2 + 4, bw * 2 + 4); ctx.fillStyle = "#fff"; ctx.font = "700 " + (bw * 2 + 2) + "px monospace"; ctx.textBaseline = "middle"; ctx.fillText("!", x - 4 + bw + 2, y - 4 + bw + 3); } }
  if (hl) { ctx.strokeStyle = "#fff"; ctx.lineWidth = 3; ctx.setLineDash([6, 4]); ctx.lineDashOffset = -G.anim * 20; ctx.strokeRect(x - 5, y - 5, w + 10, h + 10); ctx.setLineDash([]); }
}
function drawLine(pts, col) { if (!pts || pts.length < 2) return; const dpr = devicePixelRatio || 1;
  ctx.lineJoin = "round"; for (const [w, c, dash] of [[7, INK, []], [3, col, [10, 8]]]) { ctx.lineWidth = w * dpr; ctx.strokeStyle = c; ctx.setLineDash(dash.map(v => v * dpr)); ctx.beginPath(); pts.forEach((q, i) => i ? ctx.lineTo(px(q[0]), py(q[1])) : ctx.moveTo(px(q[0]), py(q[1]))); ctx.stroke(); } ctx.setLineDash([]);
  const a = pts[pts.length - 2], b = pts[pts.length - 1], ang = Math.atan2(b[1] - a[1], b[0] - a[0]), X = px(b[0]), Y = py(b[1]), s = 10 * dpr;
  ctx.fillStyle = col; ctx.strokeStyle = INK; ctx.lineWidth = 2 * dpr; ctx.beginPath(); ctx.moveTo(X + Math.cos(ang) * s, Y + Math.sin(ang) * s); ctx.lineTo(X + Math.cos(ang + 2.5) * s, Y + Math.sin(ang + 2.5) * s); ctx.lineTo(X + Math.cos(ang - 2.5) * s, Y + Math.sin(ang - 2.5) * s); ctx.closePath(); ctx.fill(); ctx.stroke(); }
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
    if (p.owner < 0) { const s = view.s * 1.4 * G.cscale; ctx.fillStyle = INK; ctx.fillRect(x - s, y - s, 2 * s, 2 * s); ctx.fillStyle = "#d8d0aa"; ctx.fillRect(x - s * .6, y - s * .6, s * 1.2, s * 1.2);
      ctx.font = "700 " + Math.max(10, view.s * 2.4 * G.cscale | 0) + "px 'Courier New', monospace"; ctx.textAlign = "center"; ctx.textBaseline = "top"; ctx.fillStyle = "rgba(16,18,22,.85)"; ctx.fillText(Math.floor(p.troops) + (G.o.sc ? " " + p.name[lang === "zh" ? 0 : 1].slice(0, 9) : ""), x, y + s + 2); }
    else counter(x, y, p, p.troops, p.owner, p.mix, p.cap ? 1.15 : 1); }
  for (const m of G.moves) { const a = P[m.path[m.i]], b = P[m.path[m.i + 1]], f = m.t / m.dur;
    counter(px(a.cx + (b.cx - a.cx) * f), py(a.cy + (b.cy - a.cy) * f), null, m.n, m.owner, m.mix, .8); }
  if (!G.spec) drawLine(G.fronts[G.me], "#ffffff"); if (drawPts) drawLine(drawPts, "#ffe14a");
}

/* ---------- rules ---------- */
const mixOf = p => p.mix || [1, 0, 0];
function mergeMix(a, na, b, nb) { const t = na + nb || 1; return [0, 1, 2].map(i => (a[i] * na + b[i] * nb) / t); }
function defMulOf(d, am) { return (1.2 + (d.fort ? .6 * (1 - .8 * am[2]) : 0)) * (1 + .25 * mixOf(d)[0] + .1 * mixOf(d)[1]); }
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
  if (a.ferry.has(d.id) && navalBal(a, d, m.owner)) { m.n *= .5; sayf(m.owner, L("運輸艦遭封鎖攻擊！", "Transports hit by blockade!")); if (m.n < 1) return; }
  if (d.owner === m.owner) { if (m.i + 2 < m.path.length) launch(m.owner, m.path, m.i + 1, m.n, m.mix); else { d.mix = mergeMix(mixOf(d), d.troops, m.mix, m.n); d.troops += m.n; } return; }
  if (d.owner >= 0 && G.rel[m.owner][d.owner] !== "war") { const h = P[m.path[m.i]]; if (h.owner === m.owner) { h.mix = mergeMix(mixOf(h), h.troops, m.mix, m.n); h.troops += m.n; } return; }
  const A = m.n * (1 + .6 * m.mix[1]), dm = defMulOf(d, m.mix), D = d.troops * dm; sfx(d.owner < 0 ? 330 : 180, .12);
  if (A > D) { const was = d.owner; d.owner = m.owner; d.troops = Math.max(1, (A - D) / (1 + .6 * m.mix[1])); d.mix = m.mix.slice(); d.auto = G.autoAll[m.owner]; d.fleet = 0; dirty = true; sfx(520, .2); supply();
    if (m.owner === G.me) say(L("佔領 ✓", "Captured ✓")); else if (was === G.me) say(L("失守 ✗", "Lost ✗"));
    if (m.i + 2 < m.path.length && d.troops >= 2) { const go = Math.floor(d.troops / 2); d.troops -= go; launch(m.owner, m.path, m.i + 1, go, d.mix.slice()); } }
  else d.troops = Math.max(0, (D - A) / dm);
}
function addUnits(p, k, n) { p.mix = mergeMix(mixOf(p), p.troops, UNIT[k][1], n); p.troops += n; }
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
  if (!(G.o.mode === "dip" || G.o.sc)) return; const P = G.prov, al = alive(); if (!al.has(f) || G.spec && false) return;
  const nb = new Set(); P.forEach(p => { if (p.owner === f) p.adj.forEach(k => { const o = P[k].owner; if (o >= 0 && o !== f) nb.add(o); }); });
  for (const g of nb) if (G.rel[f][g] === "war" && !G.hum.has(f) && (nProv(f) < nProv(g) * .7 || rnd() < .08) && rnd() < .5 && (!G.hum.has(g) || !G.hum.has(f))) { if (!G.hum.has(g)) { setRel(f, g, "peace"); } else if (rnd() < .3) { setRel(f, g, "peace"); sayf(g, fname(f) + L(" 同你議和", " made peace with you")); } }
  if (G.master[f] >= 0) return;
  if (warsOf(f) === 0 && rnd() < (G.o.sc ? .3 : .5)) { const c = [...nb].filter(g => G.rel[f][g] === "peace" && nProv(f) >= nProv(g) * .9 && G.master[g] !== f).sort((a, b) => nProv(a) - nProv(b) || a - b)[0]; if (c !== undefined) declareWar(f, c); }
}
function indepCheck() { for (let f = 0; f < G.nf; f++) { const m = G.master[f]; if (m < 0) continue; if (!nProv(f)) { G.master[f] = -1; continue; }
  if (nProv(f) >= nProv(m) * .6 || rnd() < .08) { if (rnd() < .5) { G.master[f] = -1; setRel(f, m, "war"); sayf(m, fname(f) + L(" 宣布獨立！", " declared independence!")); } } } }

/* ---------- commands (deterministic) ---------- */
function exec(c) { const f = c.f; if (G.over) return;
  if (c.t === "order") order(f, c.a, c.b, c.fr);
  else if (c.t === "buy") { if (!buy(f, G.prov[c.p], c.k)) sayf(f, L("金錢不足或已建", "Can't build")); }
  else if (c.t === "auto") { const p = G.prov[c.p]; if (p.owner === f) p.auto = c.on; }
  else if (c.t === "autoall") { G.autoAll[f] = c.on; G.prov.forEach(p => { if (p.owner === f) p.auto = c.on; }); if (!c.on) G.fronts[f] = null; }
  else if (c.t === "stance") G.stance[f] = c.s;
  else if (c.t === "front") { G.fronts[f] = c.pts; G.autoAll[f] = false; G.prov.forEach(p => { if (p.owner === f && nearLine(c.pts, p.cx, p.cy, 24)) p.auto = true; }); sayf(f, L("前線已設定", "Front set")); }
  else if (c.t === "dip") propose(c.k, f, c.g, c.tr);
}
function cmd(c) { c.f = G.me; if (G.net) G.net.pending.push(c); else exec(c); }
function propose(kind, f, g, tribute) {
  const a = nProv(f), b = Math.max(1, nProv(g)); const score = a / b + .4 * (warsOf(g) - 1) + rnd() * .5 - G.inf[f] * .03; const r = G.rel[f][g];
  if (kind === "peace" && r === "war") { if (tribute) { if (score > 1.7) { setRel(f, g, "peace"); const gg = Math.min(80, Math.floor(G.gold[g])); G.gold[g] -= gg; G.gold[f] += gg + 40; sayf(f, L("對方簽約並繳納貢品 +", "Treaty signed, tribute +") + (gg + 40)); } else sayf(f, L("對方拒絕繳納貢品", "They refuse tribute")); }
    else if (G.hum.has(g) || score > 1.0) { setRel(f, g, "peace"); sayf(f, L("和約簽訂", "Peace signed")); sayf(g, fname(f) + L(" 同你簽和約", " signed peace with you")); } else sayf(f, L("對方拒絕和談", "Peace refused")); }
  else if (kind === "puppet" && r === "war") { if (!G.hum.has(g) && a >= b * 2.2 && score > 2.2) { setRel(f, g, "puppet"); G.master[g] = f;
      for (let x = 0; x < G.nf; x++) if (x !== f && x !== g) { const rr = G.rel[f][x]; setRel(g, x, rr === "ally" || rr === "puppet" ? "peace" : rr); }
      sayf(f, fname(g) + L(" 成為你嘅傀儡國", " is now your puppet")); } else sayf(f, L("對方唔接受成為傀儡（需壓倒性優勢）", "They refuse vassalage (need overwhelming strength)")); }
  else if (kind === "ally" && r === "peace") { const common = G.rel[f].some((x, i) => x === "war" && G.rel[g][i] === "war");
    if (!G.hum.has(g) && G.inf[f] < 20 && (common || rnd() < .3) || G.hum.has(g)) { setRel(f, g, "ally"); sayf(f, L("結盟成功", "Alliance formed")); } else sayf(f, L("對方拒絕結盟", "Alliance refused")); }
  else if (kind === "war") declareWar(f, g);
  else if (kind === "break" && r === "ally") { setRel(f, g, "peace"); sayf(f, L("已解除同盟", "Alliance ended")); }
  else if (kind === "release" && G.master[g] === f) { G.master[g] = -1; setRel(f, g, "peace"); sayf(f, fname(g) + L(" 已獲獨立", " released")); }
  if (f === G.me && $("dip").classList.contains("show")) openDiplo(); }

/* ---------- simulation tick ---------- */
function simTick(dt) {
  G.time += dt; const P = G.prov;
  for (const p of P) if (p.owner >= 0) { const cap = 25 + p.size / 6 + (p.cap ? 20 : 0), o = p.owner, bonus = G.hum.has(o) ? 1 : G.lc.aiBonus + .3;
    if (p.sup) { if (p.troops < cap) p.troops += p.prod * (p.fact ? 1.5 : 1) * dt * bonus; let g = p.inc * dt * (G.hum.has(o) ? 1 : bonus); const m = G.master[o]; if (m >= 0) { G.gold[m] += g * .25; g *= .75; } G.gold[o] += g; }
    else if (p.troops > 1) p.troops = Math.max(1, p.troops - (p.troops * .025 + .05) * dt); }
  for (let i = G.moves.length - 1; i >= 0; i--) { const m = G.moves[i]; m.t += dt; if (m.t >= m.dur) { G.moves.splice(i, 1); arrive(m); } }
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
function finish(win) { G.over = true; G.sel = -1; sfx(win ? 700 : 120, .5); const o = cfg;
  if (win && o.level && !o.mode && !o.random && !o.spectate && o.level >= unlocked && o.level < 10) { unlocked = o.level + 1; localStorage.pf_unlock = unlocked; }
  const s = Math.round(G.time), m = (s / 60 | 0) + ":" + String(s % 60).padStart(2, "0"); const hasNext = win && o.level && !o.mode && !o.random && !o.spectate && o.level < 10;
  $("endP").innerHTML = `<h2>${win ? L("勝利！", "Victory!") : L("戰敗", "Defeat")}</h2><p>${L("用時", "Time")} ${m}</p><div class="row">` +
    (hasNext ? `<button class="btn big" id="eNext">${L("下一關", "Next level")}</button>` : "") + `${G.net ? "" : `<button class="btn" id="eRe">${L("再來一次", "Again")}</button>`}<button class="btn" id="eMenu">${L("選單", "Menu")}</button></div>`;
  $("end").classList.add("show"); const nx = $("eNext"); if (nx) nx.onclick = () => startRandom({ level: o.level + 1 });
  const re = $("eRe"); if (re) re.onclick = () => o.sc ? startScenario(o.sc, G.me, o.spectate) : startRandom(o, null, G.me); $("eMenu").onclick = openMenu; try { localStorage.removeItem("pf_save"); } catch (e) {}
  if (G.net) { try { G.net.dc.close(); } catch (e) {} } }

/* ---------- multiplayer (WebRTC, manual signalling; works on LAN or internet) ---------- */
function mkNet(dc, me) { const nt = { dc, D: 6, local: {}, remote: {}, pending: [], sent: -1, stall: 0 };
  nt.send = function (k) { while (nt.sent < k) { const t = ++nt.sent, cs = t === k ? nt.pending.splice(0) : []; nt.local[t] = cs; try { dc.send(JSON.stringify({ k: "tick", t, c: cs })); } catch (e) {} } };
  nt.recv = function (msg) { if (msg.k === "tick") nt.remote[msg.t] = msg.c; };
  for (let t = 0; t < nt.D; t++) { nt.local[t] = []; nt.remote[t] = []; } nt.sent = nt.D - 1; return nt; }
let pc = null;
const ICE = { iceServers: [{ urls: "stun:stun.l.google.com:19302" }] };
const enc = o => btoa(unescape(encodeURIComponent(JSON.stringify(o)))), dec = s => JSON.parse(decodeURIComponent(escape(atob(s.trim()))));
function iceDone(c) { return new Promise(r => { if (c.iceGatheringState === "complete") return r(); c.addEventListener("icegatheringstatechange", () => c.iceGatheringState === "complete" && r()); setTimeout(r, 4000); }); }
function wireChannel(dc, host) {
  dc.onmessage = e => { const m = JSON.parse(e.data);
    if (m.k === "hello" && !host) { startRandom({ mode: "mp", random: true }, m.seed, 1, [0, 1]); G.net = mkNet(dc, 1); G.speed = 1; G.net.dc = dc; netBind(dc); syncUi(); }
    else if (G && G.net) G.net.recv(m); };
  dc.onopen = () => { if (host) { const seed = (Math.random() * 1e9 | 0); startRandom({ mode: "mp", random: true }, seed, 0, [0, 1]); G.net = mkNet(dc, 0); netBind(dc); dc.send(JSON.stringify({ k: "hello", seed })); syncUi(); } };
}
function netBind(dc) { dc.onclose = () => { if (G && G.net) { const other = G.me === 0 ? 1 : 0; G.net = null; G.hum.delete(other); say(L("對方斷線，改由 AI 接管", "Opponent left; AI takes over")); syncUi(); } }; }
function openNet() { $("end").classList.remove("show");
  $("netP").innerHTML = `<h2>${L("多人對戰 (P2P)", "Multiplayer (P2P)")}</h2><p>${L("兩部裝置直接連線，冇伺服器：同一 Wi-Fi 或互聯網都得。互相複製貼上連線碼。", "Two devices connect directly, no server: same Wi-Fi or over the internet. Exchange the codes by copy/paste.")}</p>
   <div class="row"><button class="btn big" id="nHost">${L("我做主機", "Host a game")}</button><button class="btn big" id="nJoin">${L("我加入", "Join a game")}</button></div><div id="nBody"></div>
   <div class="row"><button class="btn" id="nClose">${L("返回", "Back")}</button></div>`; $("net").classList.add("show"); $("nClose").onclick = () => { $("net").classList.remove("show"); };
  $("nHost").onclick = async () => { pc = new RTCPeerConnection(ICE); const dc = pc.createDataChannel("g"); wireChannel(dc, true); $("nBody").innerHTML = "<p>…</p>";
    await pc.setLocalDescription(await pc.createOffer()); await iceDone(pc);
    $("nBody").innerHTML = `<p>1. ${L("將呢段碼傳畀對方：", "Send this code to your friend:")}</p><textarea id="oOut" readonly rows="4">${enc(pc.localDescription)}</textarea><button class="btn" id="oCopy">${L("複製", "Copy")}</button>
      <p>2. ${L("貼上對方回覆嘅碼：", "Paste their reply code:")}</p><textarea id="oIn" rows="4"></textarea><button class="btn big" id="oGo">${L("連線", "Connect")}</button>`;
    $("oCopy").onclick = () => navigator.clipboard && navigator.clipboard.writeText($("oOut").value);
    $("oGo").onclick = async () => { try { await pc.setRemoteDescription(dec($("oIn").value)); say(L("連線中…", "Connecting…")); } catch (e) { say(L("碼無效", "Invalid code")); } }; };
  $("nJoin").onclick = () => { $("nBody").innerHTML = `<p>1. ${L("貼上主機嘅碼：", "Paste the host's code:")}</p><textarea id="oIn" rows="4"></textarea><button class="btn big" id="oGo">${L("產生回覆碼", "Create reply")}</button><div id="oRes"></div>`;
    $("oGo").onclick = async () => { try { pc = new RTCPeerConnection(ICE); pc.ondatachannel = e => wireChannel(e.channel, false); await pc.setRemoteDescription(dec($("oIn").value));
      await pc.setLocalDescription(await pc.createAnswer()); await iceDone(pc);
      $("oRes").innerHTML = `<p>2. ${L("將呢段回覆碼傳返畀主機，之後等遊戲自動開始：", "Send this reply code back to the host; the game starts automatically:")}</p><textarea readonly rows="4">${enc(pc.localDescription)}</textarea>`; } catch (e) { say(L("碼無效", "Invalid code")); } }; }; }

/* ---------- diplomacy / UI ---------- */
function openDiplo() {
  if (!G || G.spec) return; const al = alive(), me = G.me; let h = `<h2>${L("外交", "Diplomacy")}</h2><p>${L("惡名值", "Infamy")}: ${Math.round(G.inf[me])}${G.master[me] >= 0 ? " · " + L("你係 ", "You are a puppet of ") + fname(G.master[me]) + L(" 嘅傀儡", "") : ""}</p><div class="dlist">`;
  const list = [...al].filter(f => f !== me).sort((a, b) => nProv(b) - nProv(a));
  for (const f of list) { const r = G.rel[me][f], rn = { war: L("交戰", "At war"), peace: L("和平", "Peace"), ally: L("同盟", "Allied"), puppet: G.master[f] === me ? L("你嘅傀儡", "Your puppet") : L("宗主國", "Overlord") }[r], hum = G.hum.has(f) ? " 👤" : "";
    h += `<div class="drow"><span class="sw" style="background:${rgb(F(f).b)}"></span><span class="nm">${fname(f)}${hum} · ${L("領土", "land")} ${nProv(f)} · ${rn}</span>`;
    if (r === "war") h += `<button class="btn" data-a="peace" data-f="${f}">${L("求和", "Peace")}</button><button class="btn" data-a="tribute" data-f="${f}">${L("+貢品", "+Tribute")}</button><button class="btn" data-a="puppet" data-f="${f}">${L("傀儡", "Puppet")}</button>`;
    else if (r === "peace") h += `<button class="btn" data-a="ally" data-f="${f}">${L("結盟", "Ally")}</button><button class="btn" data-a="war" data-f="${f}">${L("宣戰", "War")}</button>`;
    else if (r === "ally") h += `<button class="btn" data-a="break" data-f="${f}">${L("解除同盟", "Break")}</button><button class="btn" data-a="war" data-f="${f}">${L("宣戰", "War")}</button>`;
    else if (G.master[f] === me) h += `<button class="btn" data-a="release" data-f="${f}">${L("釋放獨立", "Release")}</button><button class="btn" data-a="war" data-f="${f}">${L("宣戰", "War")}</button>`;
    h += `</div>`; }
  h += `</div><button class="btn big" id="dClose">${L("關閉", "Close")}</button>`; $("dipP").innerHTML = h; $("dip").classList.add("show");
  document.querySelectorAll("#dipP [data-a]").forEach(b => b.onclick = () => { const a = b.dataset.a; cmd({ t: "dip", k: a === "tribute" ? "peace" : a, g: +b.dataset.f, tr: a === "tribute" }); if (G.net) setTimeout(openDiplo, 600); });
  $("dClose").onclick = () => $("dip").classList.remove("show"); }
let msgT; function say(s) { const e = $("msg"); e.textContent = s; e.classList.add("show"); clearTimeout(msgT); msgT = setTimeout(() => e.classList.remove("show"), 1800); }
let ac; function sfx(f, d) { try { ac = ac || new (window.AudioContext || window.webkitAudioContext)(); const o = ac.createOscillator(), g = ac.createGain();
  o.type = "square"; o.frequency.value = f; g.gain.setValueAtTime(.04, ac.currentTime); g.gain.exponentialRampToValueAtTime(.001, ac.currentTime + d); o.connect(g); g.connect(ac.destination); o.start(); o.stop(ac.currentTime + d); } catch (e) {} }
let bldKey = "";
function updateHud() { if (!G) return; const cnt = Array(G.nf + 1).fill(0); G.prov.forEach(p => cnt[p.owner < 0 ? G.nf : p.owner]++);
  const tot = G.prov.length; let h = ""; for (let i = 0; i <= G.nf; i++) if (cnt[i]) h += `<div style="width:${cnt[i] / tot * 100}%;background:${i === G.nf ? "#8a8468" : rgb(F(i).b)}"></div>`; $("share").innerHTML = h;
  const me = G.me; $("lvl").textContent = modeName(cfg) + " · " + (G.spec ? G.prov.length : cnt[me] + "/" + tot) + (G.net && G.net.stall > .6 ? " ⏳" : ""); $("gold").textContent = G.spec ? "👁" : "💰 " + Math.floor(G.gold[me]);
  const sp = G.prov[G.sel]; $("info").textContent = sp && G.o.sc ? sp.name[lang === "zh" ? 0 : 1] + " · 👥 " + sp.pop.toFixed(1) + "M · $" + sp.gdp.toFixed(0) + "B" : "";
  const key = G.sel + "|" + (sp ? [sp.owner, sp.fort, sp.depot, sp.fact, sp.auto, sp.fleet].join() : "") + "|" + Object.values(COST).map(c => G.gold[me] >= c ? 1 : 0).join("") + lang + G.me;
  if (key !== bldKey) { bldKey = key; const el = $("bld");
    if (!sp || sp.owner !== me || G.spec) el.innerHTML = ""; else { const b = (t, on, lbl) => `<button class="btn ${on && G.gold[me] >= COST[t] ? "" : "dis"}" data-b="${t}">${lbl} <small>${COST[t]}</small></button>`;
      el.innerHTML = b("inf", true, L("步兵+10", "Inf+10")) + b("arm", true, L("裝甲+6", "Armor+6")) + b("art", true, L("炮兵+8", "Art+8")) + b("fort", !sp.fort, L("要塞", "Fort")) + b("depot", !sp.depot, L("補給站", "Depot")) + b("fact", !sp.fact, L("工廠", "Factory")) + (sp.coast ? b("fleet", sp.fleet < 5, L("艦隊", "Fleet")) : ""); }
    el.querySelectorAll("[data-b]").forEach(x => x.onclick = () => { if (G.sel >= 0) { cmd({ t: "buy", p: G.sel, k: x.dataset.b }); sfx(500, .08); } bldKey = ""; });
    $("bFront").classList.toggle("on", !!(sp && sp.auto)); resize(); } }
function setPause(p) { if (G) G.paused = G.net ? false : p; $("bPause").textContent = G && G.paused ? "▶" : "⏸"; $("bPause").classList.toggle("on", !!(G && G.paused)); }
function syncUi() { if (!G) return; document.querySelectorAll(".st").forEach(b => b.classList.toggle("on", +b.dataset.s === G.stance[G.me]));
  document.querySelectorAll(".f").forEach(b => b.classList.toggle("on", +b.dataset.f === uiFrac)); $("bFrontAll").classList.toggle("on", G.autoAll[G.me]);
  $("bSpeed").textContent = G.speed + "x"; $("bSupply").classList.toggle("on", showSupply); $("bDraw").classList.toggle("on", drawMode); labels(); bldKey = ""; }
function showPick(key) { const sc = SC[key]; const m = genReal(sc, 4242 + key.length * 77), gs = m.groups.map((g, i) => ({ g, i, pop: m.states.find(s => s.group === i).pop, gdp: m.states.find(s => s.group === i).gdp })).sort((a, b) => b.gdp - a.gdp);
  $("menuP").innerHTML = `<h2>${sc.n[lang === "zh" ? 0 : 1]}</h2><p>${L("揀你嘅國家。人口同 GDP 取自 Natural Earth（現代數據，作相對國力參考，唔係歷史數字）。", "Pick your nation. Population & GDP come from Natural Earth (modern values, used as relative strength - not historical figures).")}</p><div class="dlist">` +
    gs.map(x => `<div class="drow"><span class="sw" style="background:${x.g.c}"></span><span class="nm">${x.g.n[lang === "zh" ? 0 : 1]} · 👥 ${(x.pop / 1e6).toFixed(0)}M · $${(x.gdp / 1000).toFixed(0)}B</span><button class="btn" data-g="${x.i}">${L("選擇", "Play")}</button></div>`).join("") +
    `</div><div class="row"><button class="btn" id="pSpec">${L("觀戰", "Spectate")}</button><button class="btn" id="pBack">${L("返回", "Back")}</button></div>`;
  document.querySelectorAll("#menuP [data-g]").forEach(b => b.onclick = () => startScenario(key, +b.dataset.g)); $("pSpec").onclick = () => startScenario(key, 0, true); $("pBack").onclick = openMenu; }
function openMenu() { if (G) setPause(true); $("end").classList.remove("show"); $("dip").classList.remove("show");
  let lv = ""; for (let i = 1; i <= 10; i++) lv += `<button class="lv ${i < unlocked ? "done" : i > unlocked ? "lock" : ""}" data-l="${i}">${i}</button>`;
  const hasSave = !!localStorage.pf_save, hasMaps = !!window.MAPS;
  $("menuP").innerHTML = `<h2>${L("像素前線", "Pixel Frontline")}</h2><p>${L("指揮師團、畫出前線、後勤補給、縱橫外交。", "Command divisions, draw fronts, keep supply lines, play diplomacy.")}</p><div class="levels">${lv}</div>
   <div class="menu-modes"><button class="btn big" data-m="random">${L("隨機地圖", "Random map")}</button><button class="btn big" data-m="dip">${L("外交模式", "Diplomacy")}</button>
   <button class="btn big" data-m="br">${L("大逃殺 (8 國)", "Battle Royale (8)")}</button><button class="btn" data-m="spec">${L("觀戰", "Spectate")}</button><button class="btn big" id="mMp">${L("多人對戰 P2P", "Multiplayer P2P")}</button></div>
   ${hasMaps ? `<h3 style="margin:14px 0 4px;font-weight:400">${L("真實地圖劇本", "Real-world scenarios")}</h3><div class="menu-modes">${Object.keys(SC).map(k => `<button class="btn" data-s="${k}">${SC[k].n[lang === "zh" ? 0 : 1]}</button>`).join("")}</div>` : ""}
   <div class="menu-modes" style="margin-top:14px">${hasSave ? `<button class="btn" id="mLoad">${L("讀檔", "Load")}</button>` : ""}${G && !G.over ? `<button class="btn" id="mSave">${L("存檔", "Save")}</button><button class="btn" id="mRes">${L("繼續", "Resume")}</button>` : ""}<button class="btn" id="mLang">${L("English", "中文")}</button></div>
   <h3 style="margin:16px 0 0;font-weight:400">${L("玩法", "How to play")}</h3><ul>${[
    L("點選部隊再點目標；或由自己地區拖曳到目標（可跨多區調兵）", "Tap a division then a target, or drag from your region to a target (multi-hop)"),
    L("「畫前線」：開啟後喺地圖畫一條線，附近地區會自動向線嗰邊推進；「前線 »」「全軍前線」另有自動模式；四種姿態", "“Draw front”: draw a line on the map; regions near it auto-push there. “Front »” / “All fronts” toggle auto mode; four stances"),
    L("兵種：步兵（守）、裝甲（攻擊 +60%）、炮兵（削弱要塞）；方塊底部條紋顯示編制", "Units: infantry (defence), armor (+60% attack), artillery (breaks forts); the stripe at the bottom of a counter shows the mix"),
    L("補給：同首都★／補給站 D 斷開（紅 !）停產並損耗；艦隊 ⚓ 可封鎖渡海航線同補給", "Supply: regions cut from the capital ★ / depot D (red !) stop producing and bleed; fleets ⚓ blockade sea lanes and supply"),
    L("外交：議和、貢品、傀儡（需壓倒性優勢，會繳 25% 收入，傀儡坐大會獨立）、結盟、宣戰", "Diplomacy: peace, tribute, puppets (need overwhelming strength; they pay 25% income and may declare independence), alliances, war"),
    L("真實劇本：人口／GDP 決定產兵同收入；邊界按現代國界近似", "Real scenarios: population/GDP drive troop and income output; borders approximate modern frontiers")].map(s => `<li>${s}</li>`).join("")}</ul>`;
  $("menu").classList.add("show");
  document.querySelectorAll(".lv").forEach(b => b.onclick = () => { const l = +b.dataset.l; if (l <= unlocked) startRandom({ level: l }); });
  document.querySelectorAll("[data-m]").forEach(b => b.onclick = () => { const m = b.dataset.m; startRandom(m === "random" ? { random: true } : m === "spec" ? { random: true, spectate: true } : { mode: m }); });
  document.querySelectorAll("[data-s]").forEach(b => b.onclick = () => showPick(b.dataset.s)); $("mMp").onclick = openNet;
  const r = $("mRes"); if (r) r.onclick = () => { $("menu").classList.remove("show"); setPause(false); }; const sv = $("mSave"); if (sv) sv.onclick = () => save(); const ld = $("mLoad"); if (ld) ld.onclick = load;
  $("mLang").onclick = () => { lang = lang === "zh" ? "en" : "zh"; localStorage.pf_lang = lang; labels(); openMenu(); bldKey = ""; if (G) updateHud(); }; }
function labels() { $("fLabel").textContent = L("出兵比例", "Send");
  document.querySelectorAll(".st").forEach(b => b.textContent = stName(+b.dataset.s)); $("bFront").textContent = L("前線 »", "Front »"); $("bFrontAll").textContent = L("全軍前線", "All fronts");
  $("bSupply").textContent = L("補給圖", "Supply"); $("bDiplo").textContent = L("外交", "Diplomacy"); $("bDraw").textContent = L("✎ 畫前線", "✎ Draw front"); document.documentElement.lang = lang === "zh" ? "zh-HK" : "en"; }

$("bMenu").onclick = openMenu;
$("bPause").onclick = () => G && !G.net && setPause(!G.paused);
$("bSpeed").onclick = () => { if (!G || G.net) return; G.speed = G.speed >= 8 ? 1 : G.speed * 2; syncUi(); };
document.querySelectorAll(".f").forEach(b => b.onclick = () => { uiFrac = +b.dataset.f; if (G) syncUi(); });
document.querySelectorAll(".st").forEach(b => b.onclick = () => { if (!G || G.spec) return; cmd({ t: "stance", s: +b.dataset.s }); say(stName(+b.dataset.s)); if (!G.net) syncUi(); else b.parentNode.querySelectorAll(".st").forEach(x => x.classList.toggle("on", x === b)); });
$("bFront").onclick = () => { if (!G || G.spec) return; if (G.sel < 0) return say(L("先揀一個你嘅地區", "Select one of your regions")); const p = G.prov[G.sel]; if (p.owner === G.me) { cmd({ t: "auto", p: p.id, on: !p.auto }); bldKey = ""; } };
$("bFrontAll").onclick = () => { if (!G || G.spec) return; cmd({ t: "autoall", on: !G.autoAll[G.me] }); setTimeout(syncUi, 50); };
$("bDraw").onclick = () => { if (!G || G.spec) return; drawMode = !drawMode; drawPts = null; G.sel = -1; syncUi(); if (drawMode) say(L("喺地圖上拖曳畫出前線", "Drag on the map to draw a front line")); };
$("bSupply").onclick = () => { showSupply = !showSupply; syncUi(); };
$("bDiplo").onclick = openDiplo;
addEventListener("keydown", e => { if (!G) return; if (e.key === "Escape") { G.sel = -1; drawMode = false; syncUi(); } else if (e.key === " ") { e.preventDefault(); $("bPause").onclick(); }
  else if ("123".includes(e.key) && e.key) { uiFrac = [.25, .5, 1][+e.key - 1]; syncUi(); } });
function mapXY(e) { const r = cv.getBoundingClientRect(), dpr = devicePixelRatio || 1; return [((e.clientX - r.left) * dpr - view.ox) / view.s, ((e.clientY - r.top) * dpr - view.oy) / view.s]; }
function pick(e) { const [mx, my] = mapXY(e); let hit = -1, bd = 4 * (G.cscale < 1 ? .6 : 1);
  const x = Math.floor(mx), y = Math.floor(my); if (x >= 0 && y >= 0 && x < W && y < H) hit = G.pid[y * W + x];
  for (const p of G.prov) { const d = hy(p.cx - mx, p.cy - my); if (d < bd) { bd = d; hit = p.id; } } return hit; }
cv.addEventListener("contextmenu", e => { e.preventDefault(); if (G) G.sel = -1; });
let down = -1;
cv.addEventListener("pointerdown", e => { if (!G || G.over || G.paused || G.spec) return; if (drawMode) { drawPts = [mapXY(e)]; cv.setPointerCapture(e.pointerId); return; } down = pick(e); });
cv.addEventListener("pointermove", e => { if (drawPts) { const q = mapXY(e), l = drawPts[drawPts.length - 1]; if (hy(q[0] - l[0], q[1] - l[1]) > 2) drawPts.push(q); } });
cv.addEventListener("pointerup", e => {
  if (!G || G.over || G.paused || G.spec) return;
  if (drawPts) { const pts = drawPts; drawPts = null; if (pts.length > 2) { const s = []; const stp = Math.max(1, Math.floor(pts.length / 14)); for (let i = 0; i < pts.length; i += stp) s.push([Math.round(pts[i][0] * 2) / 2, Math.round(pts[i][1] * 2) / 2]); const l = pts[pts.length - 1]; s.push([Math.round(l[0] * 2) / 2, Math.round(l[1] * 2) / 2]); cmd({ t: "front", pts: s }); drawMode = false; syncUi(); } return; }
  const hit = pick(e), P = G.prov, d0 = down, me = G.me; down = -1;
  if (hit < 0) { G.sel = -1; return; }
  if (d0 >= 0 && d0 !== hit && P[d0].owner === me && P[d0].troops >= 1) { cmd({ t: "order", a: d0, b: hit, fr: uiFrac }); sfx(600, .06); return; }
  const p = P[hit];
  if (G.sel < 0) { if (p.owner === me && p.troops >= 1) { G.sel = hit; sfx(440, .05); } else if (p.owner === me) say(L("呢度冇部隊", "No troops here")); return; }
  if (hit === G.sel) { G.sel = -1; return; }
  if (p.owner === me) { if (p.troops >= 1) G.sel = hit; return; }
  cmd({ t: "order", a: G.sel, b: hit, fr: uiFrac }); sfx(600, .06); if (P[G.sel].troops * (1 - uiFrac) < 1) G.sel = -1;
});

let last = performance.now(), saveT = 0;
function loop(now) { const dt = Math.min(.1, (now - last) / 1000); last = now; if (G) { G.anim = (G.anim + dt * .5) % 1; step(dt); if (!G.over && !G.paused && !G.net && (saveT += dt) > 20) { saveT = 0; save(true); } updateHud(); } draw(); requestAnimationFrame(loop); }
labels(); resize(); openMenu(); requestAnimationFrame(loop);
window.__pf = { startRandom, startScenario, get G() { return G; }, save, load, SC, exec, mkNet };
})();
