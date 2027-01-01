#!/usr/bin/env python3
"""A second certificate for the same statement, by another route.

It uses the ratio y = r/k in place of k/r, Eulerian numerators in place of values of the Ehrhart
polynomial, and 96-bit balls in the last matrix product.  With d = n-1, k = n(1+w) and
y = (a_p + b_p v)/(1+v), a_p = max(2/n, 1/(p+1)), b_p = 1/p, the coefficient of w^s v^h is
        sum_l W[j,l] binom(l,s) n^l C_p[l,h],      W[j,l] = (-1)^j A_l(-x_{n,j}) / (1+x_{n,j})^l,
where sum_m m^l t^m = A_l(t)/(1-t)^(l+1).

Usage:  python3 -E -B second_certificate.py NMIN NMAX [WORKERS]
Needs:  python-flint.
"""
import sys
import time
from math import comb, factorial, lcm
from multiprocessing import Pool

from flint import arb as R, arb_mat as RM, ctx, fmpz_poly as P


def eulerian(d):
    rows = [[1]]
    for i in range(1, d + 1):
        prev = rows[-1] + [0]
        rows.append([0] + [j * prev[j] + (i - j + 1) * prev[j - 1] for j in range(1, i + 1)])
    return rows


def cap_matrix(n, p, d):
    """Exact integer rows l = 0..d of C_p, up to one positive factor per row."""
    A, B = (2, n) if 2 * (p + 1) > n else (1, p + 1)
    H = lcm(B, p)
    a, b = A * (H // B), H // p
    C = [P([]) for _ in range(d + 1)]
    for q in range(p + 1):
        pol = P([(-1) ** q * comb(n, q)])
        for i in range(1, d + 1):
            pol *= P([i - q, 1])
        power, lin = P([1]), P([H - q * a, H - q * b])
        for i in range(d + 1):
            C[i] += power * pol[i]
            power *= lin
    F = P([H, H])
    return [(C[i] * F ** (d - i)).coeffs() for i in range(d + 1)]


def node_weights(n):
    E, out = eulerian(n - 1), []
    for j in range(1, n - 1):
        x = ((R(j) / n).sin_pi() / ((R(2 * j + 1) / (2 * n)).sin_pi())) ** (2 * n)
        vs = [R(1)]
        for _ in range(1, n):
            vs.append(vs[-1] * (-x))
        out.append([(-1) ** j * (1 + x) ** (-l) * sum(E[l][a] * vs[a] for a in range(l + 1)) for l in range(n)])
    return out


def run(n):
    t0 = time.monotonic()
    ctx.prec = 4 * n + 150
    W = node_weights(n)
    ctx.prec = 96
    f = [factorial(i) for i in range(n)]
    left = []
    for row in W:
        w = [R(a) / f[i] for i, a in enumerate(row)]
        assert all(a.rel_accuracy_bits() > 65 or a.is_zero() for a in w)
        for s in range(n):
            left.append([R(0)] * s + [w[l] * comb(l, s) for l in range(s, n)])
    right = []
    for p in range(1, (n - 1) // 2 + 1):
        C = cap_matrix(n, p, n - 1)
        for l, row in enumerate(C):
            assert len(row) == n            # the top coefficient carries the end point v = infinity
            C[l] = [int(v) * f[l] * n ** l for v in row]
        right.extend(zip(*C))
    V = RM(right).transpose() * R(1)
    count = bad = 0
    for i in range(0, len(left), 350):
        for v in (RM(left[i:i + 350]) * V).entries():
            count += 1
            bad += not v > 0
    return n, count, bad, time.monotonic() - t0


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    total = failed = 0
    with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 1) as pool:
        for n, count, bad, secs in pool.imap(run, range(lo, hi + 1)):
            total, failed = total + count, failed + bad
            print(f"n={n} inequalities={count} failures={bad} seconds={secs:.1f}", flush=True)
    print(f"TOTAL n={lo}..{hi} inequalities={total} failures={failed}", flush=True)
    sys.exit(failed > 0)
