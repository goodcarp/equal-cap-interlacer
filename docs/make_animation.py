#!/usr/bin/env python3
"""Writes docs/zeros.svg: the zeros of H for slices of the 8-dimensional cube, moving between the
points of the grid. Needs mpmath.    python3 docs/make_animation.py"""
import sys
from pathlib import Path
from mpmath import mp, mpf, polyroots, log, atan2, pi, sin
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.dont_write_bytecode = True
from check_slice import numerator
mp.dps = 40
N, W, LEFT = 8, 880, 40
phi = lambda x: float(N / pi * atan2(pi, -log(x)))
X = lambda p: LEFT + p * (W - 2 * LEFT) / N
walls = [X(phi((sin(j * pi / N) / sin((j + mpf(1) / 2) * pi / N)) ** (2 * N))) for j in range(1, N - 1)]
steps = [(2, 8), (3, 8), (4, 8), (8, 8), (12, 12), (16, 16), (40, 40), (10, 40), (8, 32), (6, 24),
         (5, 20), (4, 16), (3, 12), (3, 10), (3, 9), (2, 8)]
rows = []
for r, k in steps:
    zs = polyroots([mpf(v) for v in reversed(numerator(N, r, k))], maxsteps=500, extraprec=200)
    assert all(abs(z.imag) < mpf(10) ** -25 and z.real < 0 for z in zs)
    row = sorted(X(phi(-z.real)) for z in zs)
    ends = [X(0)] + walls + [X(N)]
    assert all(a < z < b for a, z, b in zip(ends, row, ends[1:])), (r, k)
    rows.append(row)
T, m = 1.6 * (len(steps) - 1), len(steps) - 1
css, body = [], []
hue = ["#0b7a75", "#19647e", "#28587b", "#5b5f97", "#8f4e8b", "#b5446e", "#c8553d"]
ends = [X(0)] + walls + [X(N)]
for i in range(N - 1):
    body.append(f'<rect x="{ends[i]:.1f}" y="62" width="{ends[i + 1] - ends[i]:.1f}" height="86" fill="{hue[i]}" opacity=".10"/>')
body.append(f'<line class="axis" x1="{X(0):.0f}" y1="105" x2="{X(N):.0f}" y2="105"/>')
for j, w in enumerate(walls, 1):
    body.append(f'<line class="wall" x1="{w:.1f}" y1="54" x2="{w:.1f}" y2="156"/>')
    body.append(f'<text class="s" x="{w:.1f}" y="174" text-anchor="middle">−x<tspan dy="3" font-size="9">{j}</tspan></text>')
body.append(f'<text class="s" x="{X(0):.0f}" y="174" text-anchor="middle">0</text><text class="s" x="{X(N):.0f}" y="174" text-anchor="middle">−∞</text>')
for i in range(N - 1):
    keys = "".join(f"{100 * a / m:.2f}%,{100 * (a + (.45 if a < m else 0)) / m:.2f}%{{transform:translateX({rows[a][i] - rows[0][i]:.2f}px)}}" for a in range(m + 1))
    css.append(f"@keyframes z{i}{{{keys}}}#z{i}{{animation:z{i} {T}s ease-in-out infinite}}")
    body.append(f'<circle id="z{i}" cx="{rows[0][i]:.2f}" cy="105" r="8.5" fill="{hue[i]}"/>')
for a, (r, k) in enumerate(steps[:-1]):
    a0, a1 = 100 * (a - .28) / m, 100 * (a + .72) / m
    if a == 0:
        keys = f"0%,{a1:.2f}%{{opacity:1}}{a1 + .01:.2f}%,{100 - .28 * 100 / m:.2f}%{{opacity:0}}{100 - .28 * 100 / m + .01:.2f}%,100%{{opacity:1}}"
    else:
        keys = f"0%,{a0:.2f}%{{opacity:0}}{a0 + .01:.2f}%,{a1:.2f}%{{opacity:1}}{a1 + .01:.2f}%,100%{{opacity:0}}"
    css.append(f"@keyframes t{a}{{{keys}}}#t{a}{{opacity:{int(a == 0)};animation:t{a} {T}s linear infinite}}")
    body.append(f'<text id="t{a}" class="b" x="{W / 2}" y="32" text-anchor="middle">cap r = {r},  level k = {k}</text>')
style = ("text{font-family:Georgia,'Times New Roman',serif;fill:#22313d}.b{font-size:19px}.s{font-size:13px}"
         ".wall{stroke:#22313d;stroke-width:2.2}.axis{stroke:#22313d;stroke-width:1;opacity:.45}"
         + "".join(css) + "@media(prefers-reduced-motion:reduce){*{animation:none!important}}")
svg = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} 186" role="img" aria-labelledby="t d"><title id="t">Seven zeros, six walls</title>'
       f'<desc id="d">The seven zeros of H for slices of the 8-dimensional cube. As the cap and the level change, the zeros move, each between two fixed points of the grid.</desc>'
       f"<style>{style}</style><rect width='{W}' height='186' rx='10' fill='#fbfcfc'/>{''.join(body)}</svg>\n")
(ROOT / "docs" / "zeros.svg").write_text(svg)
print(len(svg), "bytes", len(steps), "slices")
