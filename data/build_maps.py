#!/usr/bin/env python3
"""Rasterise Natural Earth countries into 160x100 grids for the game (build step, output: maps.js)."""
import json, math, base64
from PIL import Image, ImageDraw
import numpy as np

W, H, SS = 160, 100, 4
MAPS = {"europe": (-26, 75, 33, 72), "asia": (55, 168, -11, 55)}
feats = json.load(open("ne.geojson"))["features"]

def rings(g):
    if g["type"] == "Polygon": return [g["coordinates"]]
    return g["coordinates"]

out = {}
for name, (lon0, lon1, lat0, lat1) in MAPS.items():
    # keep countries whose bbox intersects
    idx = []; info = []
    img = Image.new("L", (W * SS, H * SS), 0)
    dr = ImageDraw.Draw(img)
    def pt(c): return ((c[0] - lon0) / (lon1 - lon0) * W * SS, (lat1 - c[1]) / (lat1 - lat0) * H * SS)
    cand = []
    for f in feats:
        p = f["properties"]; g = f["geometry"]
        area = 0
        for poly in rings(g):
            xs = [c[0] for c in poly[0]]; ys = [c[1] for c in poly[0]]
            if max(xs) < lon0 or min(xs) > lon1 or max(ys) < lat0 or min(ys) > lat1: continue
            area += (max(xs) - min(xs)) * (max(ys) - min(ys))
        if area: cand.append((area, f))
    cand.sort(key=lambda t: -t[0])  # big first, small drawn on top
    for area, f in cand:
        p = f["properties"]; i = len(info) + 1
        if i > 250: break
        info.append([p["ADM0_A3"], p["NAME"], int(p["POP_EST"]), int(p["GDP_MD"])])
        for poly in rings(f["geometry"]):
            dr.polygon([pt(c) for c in poly[0]], fill=i)
            for hole in poly[1:]: dr.polygon([pt(c) for c in hole], fill=0)
    a = np.array(img).reshape(H, SS, W, SS).transpose(0, 2, 1, 3).reshape(H, W, SS * SS)
    grid = np.zeros((H, W), dtype=np.uint8)
    for y in range(H):
        for x in range(W):
            v = np.bincount(a[y, x], minlength=256)
            if v[0] > SS * SS * 0.55: grid[y, x] = 0
            else:
                v[0] = 0; grid[y, x] = int(v.argmax())
    used = sorted(set(grid.flatten()) - {0})
    remap = {old: n + 1 for n, old in enumerate(used)}
    g2 = np.zeros_like(grid)
    for o, n in remap.items(): g2[grid == o] = n
    countries = [info[o - 1] for o in used]
    out[name] = {"grid": base64.b64encode(g2.tobytes()).decode(), "c": countries}
    print(name, len(countries), "countries")
open("maps.js", "w").write("window.MAPS=" + json.dumps(out, ensure_ascii=False, separators=(",", ":")) + ";\n")
