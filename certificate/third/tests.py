#!/usr/bin/env python3
"""tests.py -- tests of certificate3.py.  Exact arithmetic; the direct counts E(m) come from a
dynamic programme that shares no code with certificate3.py.

    python3 -B tests.py            all tests
    python3 -B tests.py count      only the parts named (count random numbers statement sines routes)
"""
import random
import sys
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial

import certificate3 as c3


def counts(n, cap, top):
    """w[S] = number of x in {0..cap}^n with sum S, S = 0..top (windowed prefix sums)."""
    w = [1] + [0] * top
    for _ in range(n):
        acc = list(accumulate(w))
        w = [acc[S] - (acc[S - cap - 1] if S > cap else 0) for S in range(top + 1)]
    return w


def h_direct(n, r, ks, extra=2):
    """{k: coefficients of (1-t)^n sum E(m) t^m, up to t^(n-1+extra)} from the direct counts."""
    M = n - 1 + extra
    E = {k: [] for k in ks}
    top = max(ks)
    for m in range(M + 1):
        w = counts(n, r * m, top * m)
        for k in ks:
            E[k].append(w[k * m])
    sg = [(-1) ** i * comb(n, i) for i in range(n + 1)]
    return {k: [sum(sg[i] * E[k][m - i] for i in range(min(n, m) + 1)) for m in range(M + 1)] for k in ks}


def place(n, r, k):
    """(s, a, b) of the reduction for 2k <= rn; s = 0 when r >= k.  All cells that contain (r,k)."""
    out = []
    if r >= k:
        out.append((0, k, 0))
    for s, g, h in c3.cells(n):
        a = k - s * r
        b = r - 2 * a if 2 * s == n - 1 else r - a
        if a >= 0 and b >= 0:
            assert g[0] * a + h[0] * b == k
            assert all(g[i] * a + h[i] * b == k - i * r for i in range(s + 1))
            out.append((s, a, b))
    return out


class Reduction:
    """The formula of the reduction, evaluated with the functions of certificate3.py."""

    def __init__(self, n):
        self.n, self.N = n, n - 1
        self.e = c3.term_polynomials(n, (n - 1) // 2)
        self.P = c3.derivative_polynomials(n)
        self.G = {s: c3.cell_forms(n, s, g, h, self.e) for s, g, h in c3.cells(n)}
        # (1-t)^n T^q = (1-t)^(n-q)
        self.pw = [[(-1) ** u * comb(n - q, u) for u in range(n - q + 1)] for q in range(n + 1)]
        self.T0 = (random.randrange(1, 50), 50 + random.randrange(1, 9))
        self.d = {}

    def h_poly(self, s, a, b):
        """coefficients of H from sum_p P_p(T) k^p (...), as a polynomial in t."""
        n, N = self.n, self.N
        out = [Fraction(0)] * n
        k = a if s == 0 else c3.cells(n)[s - 1][1][0] * a + c3.cells(n)[s - 1][2][0] * b
        for p in range(n):
            if s == 0:
                val = Fraction(self.e[0][p] * k ** p)
            else:
                val = Fraction(sum(v * a ** (N - l) * b ** l for l, v in enumerate(self.G[s][p])), k ** (N - p))
            val /= factorial(N)
            if val:
                for q, z in enumerate(self.P[p]):
                    if z:
                        for u, v in enumerate(self.pw[q]):
                            if u < n:
                                out[u] += val * z * v
                            else:
                                assert False
        return out

    def by_coefficients(self, s, a, b):
        """(value of the certificate's polynomial at T0 through its coefficients in (y; a, b))."""
        n, N = self.n, self.N
        c, d = self.T0
        if s not in self.d:
            D = [sum(z * c ** q * d ** (n - q) for q, z in enumerate(pl)) * n ** p for p, pl in enumerate(self.P)]
            D = D[::-1]
            if s == 0:
                self.d[s] = [c3.shift_by_one([x * y for x, y in zip(self.e[0][::-1], D)])]
            else:
                cols = [list(z)[::-1] for z in zip(*self.G[s])]
                self.d[s] = [c3.shift_by_one([x * y for x, y in zip(col, D)]) for col in cols]
        k = a if s == 0 else c3.cells(n)[s - 1][1][0] * a + c3.cells(n)[s - 1][2][0] * b
        y = Fraction(k, n) - 1
        tot = Fraction(0)
        for l, row in enumerate(self.d[s]):
            v = Fraction(0)
            for z in reversed(row):
                v = v * y + z
            tot += v if s == 0 else v * Fraction(a, k) ** (N - l) * Fraction(b, k) ** l
        return tot / factorial(N) / d ** n

    def h_at_T0(self, poly):
        """T0^n H(t0) with T0 = 1/(1-t0)."""
        T = Fraction(*self.T0)
        t = 1 - 1 / T
        return T ** self.n * sum(v * t ** m for m, v in enumerate(poly))


def compare(red, r, k, direct, full=True):
    n = red.n
    assert all(v == 0 for v in direct[n:]), "degree"
    num = 0
    for s, a, b in place(n, r, min(k, r * n - k)):
        if full:
            assert red.h_poly(s, a, b) == direct[:n], (n, r, k, s)
        assert red.by_coefficients(s, a, b) == red.h_at_T0(direct[:n]), (n, r, k, s)
        num += 1
    assert num >= 1
    return num


def test_count():
    slices = placed = 0
    for n in range(3, 9):
        red = Reduction(n)
        rmax = {3: 24, 4: 20, 5: 16, 6: 13, 7: 11, 8: 10}[n]
        for r in range(1, rmax + 1):
            ks = list(range(1, r * n))
            H = h_direct(n, r, ks)
            for k in ks:
                placed += compare(red, r, k, H[k])
                slices += 1
    print("count: %d slices (every k from 1 to rn-1; n<=8, r<=24,20,16,13,11,10), %d with cells, all equal"
          % (slices, placed), flush=True)


def test_random(num=300):
    random.seed(20261229)
    placed = 0
    reds = {}
    for it in range(num):
        n = random.randrange(9, 15)
        red = reds.setdefault(n, Reduction(n))
        r = random.randrange(1, 26)
        if it % 10 == 0:                        # the ends of the cells: k = s r and k = r n/2
            s = random.randrange(1, (n - 1) // 2 + 1)
            r = 2 * r if n & 1 else r
            k = s * r if it % 20 else r * n // 2
        else:
            k = random.randrange(1, r * n)
        placed += compare(red, r, k, h_direct(n, r, [k])[k])
    print("random: %d slices with 9<=n<=14, r<=50, %d with cells, all equal" % (num, placed), flush=True)


def cheb_sign(n, kind, c, D):
    """same with rational recurrences scaled by D^m: X_m = D^m x_m, X_(m+1) = 2c X_m - D^2 X_(m-1)."""
    if kind == 0:
        u, v = 1, c                                    # T_0, D T_1
        steps = n - 1
    else:
        u, v = 1, 2 * c                                # U_0, D U_1
        steps = n - 2
    for _ in range(steps):
        u, v = v, 2 * c * v - D * D * u
    return (v > 0) - (v < 0)


def test_sines(lo=3, hi=100):
    """At the working precision of the long run for n=3..100, and of the exact route for n<=40.  Exact algebraic proof that every sine enclosure used is right (halves only, x_{n,j} with 1/2).
    sin(m pi/2n) = cos(c pi/2n), c = n-m.  For c odd these are the positive roots of T_n, for c even,
    c >= 2, the positive roots of U_(n-1).  Disjoint intervals in decreasing order, each with a sign
    change, as many as there are positive roots, must hold exactly these roots in this order."""
    tot = 0
    for n, bits in [(n, c3.fast_bits(n)) for n in range(lo, hi + 1)] + [(n, c3.default_bits(n)) for n in range(lo, 41)]:
        P = c3.derivative_polynomials(n)
        L = max(sum(q * abs(z) for q, z in enumerate(pl)) for pl in P)
        w = bits + L.bit_length() + 16 + 64      # the precision used by p_values
        pib = c3.pi_bounds(w)
        D = 1 << w
        iv = {m: c3.sin_bounds(m, 2 * n, w, pib) for m in range(1, 2 * n)}
        for m in range(1, n):
            assert iv[m] == iv[2 * n - m]
        assert iv[n][0] <= D <= iv[n][1]
        for kind, cs in ((0, list(range(1, n, 2))), (1, list(range(2, n, 2)))):
            assert len(cs) == (n // 2 if kind == 0 else (n - 1) // 2)
            last = None
            for c in cs:
                a, b = iv[n - c]
                assert 0 < a < b and (last is None or b < last)
                last = a
                assert cheb_sign(n, kind, a, D) * cheb_sign(n, kind, b, D) == -1, (n, c)
                tot += 1
    print("sines: %d enclosures (n=%d..%d) confirmed by sign changes of Chebyshev polynomials" % (tot, lo, hi), flush=True)


def test_numbers():
    """number of inequalities equals the closed formula, counted here a second way; P_p identity."""
    for n in range(3, 21):
        r = c3.certify(n, seed=12345678901234567890123456789)
        want = 0
        for j in range(1, n - 1):
            want += n
            s = 1
            while 2 * s < n:                    # cells s = 1.. with s < n/2
                want += n * n
                s += 1
        assert r["count"] == want == c3.expected_count(n) and r["failures"] == 0, n
    # P_p(T) = sum_m m^p t^m with T = 1/(1-t), as power series in t
    for p, pl in enumerate(c3.derivative_polynomials(12)):
        for m in range(30):
            assert sum(z * comb(q - 1 + m, m) for q, z in enumerate(pl) if q) == (m ** p if p or m else 1)
    print("numbers: count formula (n-2)(n+floor((n-1)/2)n^2) holds for n=3..20; series of P_p checked for p<12", flush=True)


def test_statement():
    """C(n) itself on small slices, from the direct counts and the enclosures of T_j alone."""
    num = 0
    for n in range(3, 9):
        enc = c3.t_enclosure(n, 400)
        for r in range(2, {3: 24, 4: 20, 5: 16, 6: 13, 7: 11, 8: 10}[n] + 1):
            ks = list(range(n, r * n - n + 1))
            H = h_direct(n, r, ks, 0)
            for k in ks:
                for j, (c, d) in enumerate(enc, 1):
                    sg = set()
                    for e in (c - d, c + d):           # H(-x)/(1+x)^(n-1) with x = 1/T - 1
                        x = Fraction(1 << 400, e) - 1
                        sg.add(sum(v * (-x) ** m for m, v in enumerate(H[k])) * (-1) ** j > 0)
                    assert sg == {True}, (n, r, k, j)
                    num += 1
    print("statement: %d signs (-1)^j H(-x_{n,j}) > 0 seen directly at both ends of the enclosure" % num, flush=True)


def test_routes(hi=32):
    """All inequalities: whole computation in Python integers (no rounding of the products, another
    working precision) against the route through the Rust kernel."""
    tot = 0
    for n in range(3, hi + 1):
        a = c3.certify(n, margins=True)
        b = c3.certify_fast(n)
        x = Fraction(*a["rel"])
        assert a["count"] == b["count"] == c3.expected_count(n) and a["failures"] == b["failures"] == 0
        assert abs(x / Fraction(b["rel"]) - 1) < Fraction(1, 10 ** 6), n
        tot += a["count"]
    print("routes: n=3..%d, %d inequalities, both routes without failure, same least relative margin" % (hi, tot), flush=True)


if __name__ == "__main__":
    which = sys.argv[1:] or ["count", "random", "numbers", "statement", "sines", "routes"]
    random.seed(1)
    for w in which:
        globals()["test_" + w]()
    print("tests passed:", " ".join(which))
