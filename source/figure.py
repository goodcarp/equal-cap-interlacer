"""Writes figure.tex: the zeros of H for equal-cap slices with n = 8, in the coordinate
Phi(x) = (n/pi) arg(-log x + i pi), against the points x_{8,j}.  Needs mpmath."""
import sys
from math import comb
from mpmath import mp, mpf, polyroots, log, atan2, pi, sin
mp.dps = 40
n = 8
def h_star(r, k):
    E = []
    for m in range(n):
        total = 0
        for q in range(n + 1):
            N = k * m - q * (r * m + 1)
            if N < 0:
                break
            total += (-1) ** q * comb(n, q) * comb(N + n - 1, n - 1)
        E.append(total)
    return [sum((-1) ** i * comb(n, i) * E[a - i] for i in range(a + 1)) for a in range(n)]
phi = lambda x: float(n / pi * atan2(pi, -log(x)))
X = lambda v: 1.62 * v
out = [r"\begin{center}\begin{tikzpicture}[x=1cm,y=1cm]"]
rows = list(range(8, 41, 4))
top = 0.42 * (len(rows) - 1) + 0.35
for j in range(1, n - 1):
    x = (sin(j * pi / n) / sin((j + mpf(1) / 2) * pi / n)) ** (2 * n)
    out.append(r"\draw[black!55,line width=.5pt] (%.4f,-.35)--(%.4f,%.3f);" % (X(phi(x)), X(phi(x)), top))
    out.append(r"\node[font=\scriptsize,anchor=south] at (%.4f,%.3f){$x_{8,%d}$};" % (X(phi(x)), top, j))
for a, k in enumerate(rows):
    y = 0.42 * a
    out.append(r"\node[font=\scriptsize,anchor=east] at (.35,%.3f){$k=%d$};" % (y, k))
    for r in range(2, k + 1):
        if 2 * k > r * n:
            continue
        H = h_star(r, k)
        zeros = polyroots([mpf(v) for v in reversed(H)], maxsteps=500, extraprec=200)
        assert all(abs(z.imag) < mpf(10) ** -25 and z.real < 0 for z in zeros)
        for z in zeros:
            out.append(r"\fill (%.4f,%.3f) circle[radius=.62pt];" % (X(phi(-z.real)), y))
out.append(r"\end{tikzpicture}\end{center}")
open(sys.argv[1], "w").write("\n".join(out) + "\n")
print(len(out), "lines")
