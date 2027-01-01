#!/usr/bin/env python3
"""Tests the reduction in certificate.py against direct lattice-point counts.

For every integer slice {x in [0,r]^n : sum x_i = k} with n = 3..NMAX, n <= k <= KMAX and
1 <= k/r <= n/2 it
  (a) counts the lattice points of the first n-1 dilations directly and forms the h*-polynomial H;
  (b) checks that H has degree n-1 and a positive leading coefficient;
  (c) checks (-1)^j H(-x_{n,j}) > 0 for j = 1..n-2 from (a) alone;
  (d) evaluates the double sum over B[j,p,s,h] w^s u^h from certificate.py at the point (w,u) of
      the slice, on every stretch [p, min(p+1, n/2)] that contains k/r, and checks that it equals
      (-1)^j d! (2p + 2 z1 u)^d H(-x_{n,j}).  At the upper end (u = infinity) the coefficients of
      u^d are used.
  (e) does the same for the two matrices of second_certificate.py: with y = r/k = (a_p + b_p v)/(1+v)
      the sum over W[j,l] k^l C_p[l,h] v^h must be (-1)^j d! (h_p (1+v))^d H(-x_{n,j}) / (1+x_{n,j})^d,
      where h_p is the common denominator that clears C_p.
Usage:  python3 -E -B validate.py [NMAX [KMAX]]        (default 10 30, ten seconds)
Needs:  python-flint.
"""
import sys
from math import comb, factorial, lcm
from pathlib import Path

from flint import arb, ctx, fmpq, fmpz_poly

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import coefficients, grid
from second_certificate import cap_matrix, node_weights


def h_star(n, r, k):
    E = [1] + [int((fmpz_poly([1] * (r * m + 1)) ** n)[k * m]) for m in range(1, n)]
    return [sum((-1) ** i * comb(n, i) * E[a - i] for i in range(a + 1)) for a in range(n)]


def main(nmax=10, kmax=30):
    slices = compared = 0
    half = fmpq(1, 2)
    for n in range(3, nmax + 1):
        d = n - 1
        B = {}
        for js, block in coefficients(n, half, 400, 400):
            for a, j in enumerate(js):
                B[j + 1] = [[block[a * n + s, c] for c in range(block.ncols())] for s in range(n)]
        x = grid(n, half)
        W2 = node_weights(n)
        C2 = {p: [[int(v) for v in row] for row in cap_matrix(n, p, d)] for p in range(1, (n - 1) // 2 + 1)}
        for k in range(n, kmax + 1):
            for r in range(1, k + 1):
                if 2 * k > r * n:
                    continue
                slices += 1
                H = h_star(n, r, k)
                assert len(H) == n and H[d] > 0
                w, z = arb(fmpq(k - n, n)), fmpq(k, r)
                for j in range(1, n - 1):
                    value = (-1) ** j * sum(H[i] * (-x[j - 1]) ** i for i in range(n))
                    assert value > 0, (n, r, k, j)
                    for p in range(1, (n - 1) // 2 + 1):
                        lo, hi = 2 * p, min(2 * p + 2, n)
                        if not lo <= 2 * z <= hi:
                            continue
                        rows = [B[j][s][(p - 1) * n:p * n] for s in range(n)]
                        if 2 * z == hi:
                            total = sum(rows[s][d] * w ** s for s in range(n))
                            scale = factorial(d) * hi ** d
                        else:
                            u = (2 * z - lo) / (hi - 2 * z)
                            total = sum(rows[s][h] * w ** s * arb(u) ** h for s in range(n) for h in range(n))
                            scale = arb(factorial(d) * (lo + hi * u) ** d)
                        gap = total - scale * value
                        assert gap.contains(0) and abs(gap) < arb(2) ** -40 * scale * value, (n, r, k, j, p)
                        compared += 1
                        top, bottom = (2, n) if 2 * (p + 1) > n else (1, p + 1)      # a_p = top/bottom
                        ap, bp, y = fmpq(top, bottom), fmpq(1, p), fmpq(r, k)
                        if y == bp:                                                  # v = infinity
                            row = [arb(C2[p][l][d]) for l in range(n)]
                            size = arb(1)
                        else:
                            v = (y - ap) / (bp - y)
                            row = [sum(C2[p][l][h] * arb(v) ** h for h in range(n)) for l in range(n)]
                            size = arb(1 + v) ** d
                        total = sum(W2[j - 1][l] * k ** l * row[l] for l in range(n))
                        aim = factorial(d) * lcm(bottom, p) ** d * size * value / (1 + x[j - 1]) ** d
                        gap = total - aim
                        assert gap.contains(0) and abs(gap) < arb(2) ** -40 * aim, ("second", n, r, k, j, p)
                        compared += 1
        print(f"n={n} ok", flush=True)
    print(f"ALL CHECKS PASSED: {slices} integer slices, {compared} comparisons, n = 3..{nmax}, k <= {kmax}")


if __name__ == "__main__":
    ctx.prec = 400
    main(*[int(a) for a in sys.argv[1:]])
