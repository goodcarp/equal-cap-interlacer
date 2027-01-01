#!/usr/bin/env python3
"""Certificate for "One interlacer for every equal-cap slice", one dimension n at a time.

For x_{n,j} = (sin(j pi/n) / sin((j+1/2) pi/n))^(2n) it certifies
        (-1)^j H_{r,n,k}(-x_{n,j}) > 0      for 1 <= j <= n-2
at every real k >= n and every real ratio z = k/r in [1, n/2].  This contains every integer
slice with n <= k <= rn/2, because r > k gives the same slice as r = k.

With d = n-1 and k = n(1+w), on the stretch p <= z <= z1 = min(p+1, n/2) put
z = (p + z1 u)/(1+u).  Section 3 of the note shows that (-1)^j d! (p+z1 u)^d H(-x_{n,j}) is
        sum_{s,h} B[j,p,s,h] w^s u^h,
        B[j,p,s,h] = sum_l binom(l,s) V[j,l] M_p[l,h],
        V[j,l]     = (-1)^j sum_m c_m(x_{n,j}) (n m)^l,
        c_m(x)     = (-x)^m sum_{i <= d-m} binom(n,i) x^i,
        M_p[l,h]   = [u^h] sum_{q<=p} (-1)^q binom(n,q) e_{q,l} ((p-q)+(z1-q)u)^l (p+z1 u)^(d-l),
        e_{q,l}    = [X^l] prod_{i=1}^{d} (X+i-q).
The M_p are exact integers (after clearing a factor 2^d).  The V[j,l] are Arb balls.  The sign holds
if every B is positive, and every B is tested through a rigorous lower bound.

Usage:  python3 -E -B certificate.py NMIN NMAX [--workers W] [--control]
        --control moves the grid by using 1/4 in place of 1/2.  It must fail.
Needs:  python-flint.
"""
import argparse
import sys
import time
from math import comb

from flint import arb, arb_mat, ctx, fmpq, fmpz_poly


def shifted_rising(n, q):
    """e[l] = [X^l] prod_{i=1}^{n-1} (X + i - q), l = 0..n-1."""
    p = fmpz_poly([1])
    for i in range(1, n):
        p *= fmpz_poly([i - q, 1])
    c = [int(v) for v in p.coeffs()]
    return c + [0] * (n - len(c))


def cap_rows(n, p):
    """The exact integer matrix 2^d M_p, as n rows (index l) of n entries (index h)."""
    d, z0, z1 = n - 1, 2 * p, min(2 * p + 2, n)
    base = [fmpz_poly([1])]
    for _ in range(d):
        base.append(base[-1] * fmpz_poly([z0, z1]))
    rows = [fmpz_poly([]) for _ in range(n)]
    for q in range(p + 1):
        e = shifted_rising(n, q)
        f = (-1) ** q * comb(n, q)
        lin, power = fmpz_poly([z0 - 2 * q, z1 - 2 * q]), fmpz_poly([1])
        for l in range(n):
            if e[l]:
                rows[l] += power * base[d - l] * (f * e[l])
            power *= lin
    out = []
    for r in rows:
        c = [int(v) for v in r.coeffs()]
        out.append(c + [0] * (n - len(c)))
    return out


def grid(n, offset):
    return [((arb(fmpq(j, n)).sin_pi() / (arb(fmpq(j, n)) + arb(offset) / n).sin_pi()) ** (2 * n))
            for j in range(1, n - 1)]


def moments(n, offset):
    """V[j,l] as Arb balls at the current precision, j = 1..n-2."""
    d = n - 1
    rows = []
    for j, x in enumerate(grid(n, offset), 1):
        partial, acc, xp = [], arb(0), arb(1)
        for i in range(n):
            acc += comb(n, i) * xp
            partial.append(acc)
            xp *= x
        row, mx = [], arb((-1) ** j)
        for m in range(n):
            row.append(mx * partial[d - m])
            mx *= -x
        rows.append(row)
    powers = arb_mat([[(n * m) ** l for l in range(n)] for m in range(n)])
    return arb_mat(rows) * powers


def coefficients(n, offset, prec, work):
    """Yield (j, list of rows): for each j the matrix B[j, p, s, h], rows s, columns (p, h)."""
    ctx.prec = prec
    V = moments(n, offset)
    ctx.prec = work
    pieces = [cap_rows(n, p) for p in range(1, (n - 1) // 2 + 1)]
    M = arb_mat([[v for P in pieces for v in P[l]] for l in range(n)])
    step = max(1, 400 // n)
    for a in range(0, n - 2, step):
        js = range(a, min(n - 2, a + step))
        G = arb_mat([[V[j, l] * comb(l, s) if l >= s else 0 for l in range(n)] for j in js for s in range(n)])
        yield js, G * M


def certify(n, offset=fmpq(1, 2)):
    """(n, inequalities, failures, seconds, digits): digits is the least relative accuracy in bits."""
    t0 = time.monotonic()
    prec, work = 6 * n + 160, 160
    while True:
        count = bad = undecided = 0
        least = 10 ** 9
        for _, B in coefficients(n, offset, prec, work):
            for v in B.entries():
                count += 1
                if v > 0:
                    least = min(least, v.rel_accuracy_bits())
                elif v < 0:
                    bad += 1
                else:
                    undecided += 1
        if undecided == 0 or work > 4000:
            break
        prec, work = 2 * prec, 2 * work
    assert count == n * n * (n - 2) * ((n - 1) // 2)
    return n, count, bad + undecided, time.monotonic() - t0, least


def job(a):
    return certify(a[0], fmpq(1, 4) if a[1] else fmpq(1, 2))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("nmin", type=int)
    ap.add_argument("nmax", type=int)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--control", action="store_true")
    a = ap.parse_args()
    from multiprocessing import Pool
    total = failed = 0
    with Pool(a.workers) as pool:
        for n, count, bad, secs, least in pool.imap(job, [(n, a.control) for n in range(a.nmin, a.nmax + 1)]):
            total, failed = total + count, failed + bad
            print(f"n={n} inequalities={count} failures={bad} seconds={secs:.1f} least_accuracy_bits={least}", flush=True)
    print(f"TOTAL n={a.nmin}..{a.nmax} inequalities={total} failures={failed}", flush=True)
    return int(failed > 0)


if __name__ == "__main__":
    sys.exit(main())
