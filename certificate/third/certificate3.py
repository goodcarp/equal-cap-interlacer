#!/usr/bin/env python3
"""certificate3.py -- exact-integer certificate of C(n).  See REDUCTION.md.

Only integers are used (standard library, no numerical package, no float in any decision).

    python3 -B certificate3.py 3 100 run.log      n = 3..100, skipping n already in run.log;
                                                  the long loop runs in kernel/kernel (Rust)
    python3 -B certificate3.py 7                  one n, printed only
    python3 -B certificate3.py --exact 3 20       same inequalities, whole computation in Python integers

Notation of REDUCTION.md:  N = n-1,  T_j = 1/(1+x_{n,j}),
  P_0 = T, P_{p+1} = (T^2-T) P_p'(T)                      (derivative polynomials)
  F_i(X) = prod_{c=1}^{N} (X+c-i) = sum_p e[i][p] X^p     (term i of the inclusion-exclusion)
  cell (g,h):  k - i r = g_i a + h_i b,  a,b >= 0,  k = g_0 a + h_0 b
  G_p(a,b) = (g_0 a + h_0 b)^(N-p) * sum_i (-1)^i C(n,i) e[i][p] (g_i a + h_i b)^p
The inequalities are  (-1)^j [y^q][a^(N-l) b^l]  sum_p P_p(T_j) k0^p (1+y)^p G_p(a,b) > 0, k0 = n.
"""
import os
import struct
import subprocess
import sys
import time
from itertools import accumulate
from math import comb
from operator import gt, mul

PRIME = (1 << 61) - 1


# ---------------------------------------------------------------- enclosures
def pi_bounds(bits):
    """Integers lo <= 2^bits * pi <= hi, by pi = 16 atan(1/5) - 4 atan(1/239)."""
    g = bits + 32

    def atan_inv(m):
        # atan(1/m) = sum (-1)^k / ((2k+1) m^(2k+1)), alternating and decreasing.
        # Each term is a floor of a floor (error in [0,2)); the tail is below the first
        # omitted term, which is < 2 when the loop stops.
        total, power, k = 0, (1 << g) // m, 0
        while power:
            term = power // (2 * k + 1)
            total += -term if k & 1 else term
            power //= m * m
            k += 1
        return total, 2 * k + 2

    a, ea = atan_inv(5)
    b, eb = atan_inv(239)
    mid, err = 16 * a - 4 * b, 16 * ea + 4 * eb
    return (mid - err) >> 32, -((-(mid + err)) >> 32)


def sin_bounds(m, den, bits, pib):
    """Integers lo <= 2^bits sin(m pi/den) <= hi, 0 < m < den."""
    m = min(m, den - m)                       # sin(pi - z) = sin z, now 0 < z <= pi/2
    zlo, zhi = m * pib[0] // den, -(-m * pib[1] // den)

    def series(z):
        # sin at the rational z/2^bits; terms z^(2k+1)/(2k+1)! decrease since z < 2.
        total, term, k, steps = 0, z, 0, 0
        zz = z * z
        while term:
            total += -term if k & 1 else term
            k += 1
            # exact value of the next term is (term + err) * z^2 / (4^bits (2k)(2k+1));
            # z^2 < 4 and (2k)(2k+1) >= 6, so err' <= (2/3) err + 1, hence err < 3 always
            term = (term * zz >> (2 * bits)) // (2 * k * (2 * k + 1))
            steps += 1
        return total, 3 * steps + 3           # last 3: the tail, below the first omitted term

    # sin is increasing on [0, pi/2]; the rational zhi may exceed pi/2 by < 2/2^bits, where sin still
    # moves by less than that, so both ends are widened by 4.
    lo, el = series(zlo)
    hi, eh = series(zhi)
    return lo - el - 4, hi + eh + 4


def t_enclosure(n, bits, num=1, dnm=2):
    """For j = 1..n-2 pairs (c, d) with |2^bits T_j - c| <= d, T_j = 1/(1+x_{n,j}).
    The shift 1/2 in x_{n,j} is num/dnm (other values only in controls)."""
    w = bits + 64
    pib = pi_bounds(w)
    den = dnm * n
    out = []
    for j in range(1, n - 1):
        ulo, uhi = sin_bounds(dnm * j, den, w, pib)          # numerator of x^(1/2n)
        vlo, vhi = sin_bounds(dnm * j + num, den, w, pib)    # denominator
        assert 0 < ulo <= uhi and 0 < vlo <= vhi
        e = 2 * n
        # T = v^e/(u^e+v^e) grows with v and falls with u
        A, B = vlo ** e, uhi ** e
        lo = (A << bits) // (A + B)
        A, B = vhi ** e, ulo ** e
        hi = -((-A << bits) // (A + B))
        c = (lo + hi) >> 1
        out.append((c, hi - c + 1))
    return out


def derivative_polynomials(n):
    """P_0..P_{n-1} as coefficient lists in T."""
    P = [[0, 1]]
    for _ in range(n - 1):
        old = P[-1]
        new = [0] * (len(old) + 1)
        for q in range(1, len(old)):
            new[q + 1] += q * old[q]
            new[q] -= q * old[q]
        P.append(new)
    return P


def p_values(n, bits, num=1, dnm=2):
    """V[j-1][p], R[p] integers with |2^bits P_p(T_j) - V| <= R for all j."""
    P = derivative_polynomials(n)
    # |P_p(T)-P_p(T0)| <= L_p |T-T0| for T, T0 in [0,1], L_p = sum q |coef_q|
    L = [sum(q * abs(c) for q, c in enumerate(pl)) for pl in P]
    tb = bits + max(L).bit_length() + 16
    V, R = [], [0] * n
    for c, d in t_enclosure(n, tb, num, dnm):
        assert 0 <= c - d and c + d <= 1 << tb
        row = []
        for p, pl in enumerate(P):
            # fixed-point Horner with 0 <= c/2^tb <= 1: each floor adds < 1, old errors do not grow,
            # so |acc - 2^tb P_p(c/2^tb)| < number of steps <= n+1
            acc = 0
            for z in reversed(pl):
                acc = (acc * c >> tb) + (z << tb)
            row.append(acc >> (tb - bits))        # floor: error < 1
            R[p] = max(R[p], 1 - (-(L[p] * d + n + 1) >> (tb - bits)))
        V.append(row)
    return V, R


# ---------------------------------------------------------------- cells
def cells(n):
    """List of (s, g, h): on the cell k - i r = g[i] a + h[i] b for i = 0..s, s >= 1."""
    out = []
    for s in range(1, (n - 1) // 2 + 1):
        h = [s - i for i in range(s + 1)]
        if 2 * s == n - 1:                 # n odd, last half cell: r = 2a + b, k = s r + a
            g = [n - 2 * i for i in range(s + 1)]
        else:                              # r = a + b, k = s r + a
            g = [s + 1 - i for i in range(s + 1)]
        out.append((s, g, h))
    return out


def term_polynomials(n, upto):
    """e[i][p], coefficients of F_i(X) = prod_{c=1}^{n-1} (X + c - i)."""
    e = []
    for i in range(upto + 1):
        c = [1]
        for z in range(1 - i, n - i):
            c = [z * u + v for u, v in zip(c + [0], [0] + c)]
        e.append(c)
    return e


def cell_forms(n, s, g, h, e, drop=None):
    """G[p][l], l = 0..N: coefficient of a^(N-l) b^l in G_p.  drop: control (term left out)."""
    N = n - 1
    w = [0 if i == drop else (-1) ** i * comb(n, i) for i in range(s + 1)]
    gp, hp = [], []
    for i in range(s + 1):
        gp.append(list(accumulate([1] + [g[i]] * N, mul)))
        hp.append(list(accumulate([1] + [h[i]] * N, mul)))
    # Horner in the linear form k = g0 a + h0 b would mix p, so each p is elevated separately,
    # from the closed binomial form of k^(N-p).
    G = []
    for p in range(n):
        form = [0] * (p + 1)
        for i in range(s + 1):
            f = w[i] * e[i][p]
            if f:
                gi, hi = gp[i], hp[i]
                for l in range(p + 1):
                    form[l] += f * gi[p - l] * hi[l]
        form = [comb(p, l) * v for l, v in enumerate(form)]
        g0, h0 = g[0], h[0]
        for _ in range(N - p):
            form = [g0 * u + h0 * v for u, v in zip(form + [0], [0] + form)]
        G.append(form)
    return G


def shift_by_one(rev):
    """rev = [c_N,...,c_0]; returns [d_0,...,d_N] with sum c_p (1+y)^p = sum d_q y^q."""
    out = []
    while rev:
        rev = list(accumulate(rev))
        out.append(rev.pop())
    return out


# ---------------------------------------------------------------- the certificate for one n
def expected_count(n):
    return (n - 2) * (n + ((n - 1) // 2) * n * n)


def default_bits(n):
    return 2 * n + 64


def certify(n, bits=None, num=1, dnm=2, k0=None, drop=None, tamper=None, seed=None, margins=False):
    """Returns dict: count, failures, worst (bits of value/radius), relmargin, list of a few failures.
    num/dnm, k0, drop, tamper exist for controls.py only."""
    N = n - 1
    bits = bits or default_bits(n)
    k0 = k0 or n
    V, R = p_values(n, bits, num, dnm)
    e = term_polynomials(n, (n - 1) // 2)
    kp = [k0 ** p for p in range(n)]
    # signed middles with the factor k0^p, indexed by p descending
    U = [[(v if j % 2 == 0 else -v) * kp[p] for p, v in enumerate(row)][::-1]
         for j, row in enumerate(V, 1)]
    Rk = [r * u for r, u in zip(R, kp)][::-1]
    rnd = int.from_bytes(os.urandom(16), "big") if seed is None else seed
    y0, z0 = rnd % PRIME, (rnd >> 61) % PRIME       # random point of the identity check
    ypow = [pow(y0, q, PRIME) for q in range(n)]
    zpow = [pow(z0, l, PRIME) for l in range(n)]
    count = bad = 0
    ratio = None                   # least value/radius, as a pair of integers
    rel = None                     # least value/(sum of |terms|), as a pair (only with margins)
    where = []

    def judge(vals, rads, tag):
        nonlocal count, bad, ratio
        count += len(vals)
        if not all(map(gt, vals, rads)):
            for q, (a, b) in enumerate(zip(vals, rads)):
                if not a > b:
                    bad += 1
                    if len(where) < 4000:
                        where.append(tag + (q, a > -b))
        # least ratio in the list, compared exactly
        for a, b in zip(vals, rads):
            if ratio is None or a * ratio[1] < ratio[0] * b:
                ratio = (a, b)

    def judge_rel(vals, tot):
        nonlocal rel
        for a, b in zip(vals, tot):
            if rel is None or a * rel[1] < rel[0] * b:
                rel = (a, b)

    # ---- s = 0: r >= k, only i = 0 is present, H depends on k alone
    c0 = e[0][::-1]
    rads = shift_by_one([abs(c) * r for c, r in zip(c0, Rk)])
    for j, u in enumerate(U, 1):
        rev = [c * v for c, v in zip(c0, u)]
        vals = shift_by_one(rev)
        judge(vals, rads, (0, j, 0))
        if margins:
            judge_rel(vals, shift_by_one(list(map(abs, rev))))
        lhs = sum(map(mul, vals, ypow)) % PRIME
        rhs = sum(c * pow(1 + y0, N - m, PRIME) * v for m, (c, v) in enumerate(zip(c0, u))) % PRIME
        if lhs != rhs:
            raise ArithmeticError("identity check n=%d s=0 j=%d" % (n, j))

    # ---- s >= 1
    for s, g, h in cells(n):
        G = cell_forms(n, s, g, h, e, drop if drop is not None and drop <= s else None)
        if tamper and tamper[0] == s:
            G[tamper[1]][tamper[2]] = tamper[3](G[tamper[1]][tamper[2]])
        cols = [list(c)[::-1] for c in zip(*G)]          # cols[l][.] by p descending
        radt = [shift_by_one([abs(c) * r for c, r in zip(col, Rk)]) for col in cols]
        # right side of the identity check, from the definition of G_p and not from G
        lin = [(gi + hi * z0) % PRIME for gi, hi in zip(g, h)]
        chk = []
        for p in range(N, -1, -1):
            t = sum((-1) ** i * comb(n, i) * e[i][p] * pow(lin[i], p, PRIME) for i in range(s + 1))
            chk.append(t * pow(lin[0], N - p, PRIME) * pow(1 + y0, p, PRIME) % PRIME)
        for j, u in enumerate(U, 1):
            lhs = 0
            for l, col in enumerate(cols):
                rev = list(map(mul, col, u))
                vals = shift_by_one(rev)
                judge(vals, radt[l], (s, j, l))
                if margins:
                    judge_rel(vals, shift_by_one(list(map(abs, rev))))
                lhs += zpow[l] * (sum(map(mul, vals, ypow)) % PRIME)
            if (lhs - sum(map(mul, chk, u))) % PRIME:
                raise ArithmeticError("identity check n=%d s=%d j=%d" % (n, s, j))
    if count != expected_count(n):
        raise ArithmeticError("count n=%d" % n)
    return dict(n=n, count=count, failures=bad, ratio=ratio, rel=rel, where=where, bits=bits)


KERNEL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "kernel", "kernel")


def number(sign, mant, ex):
    return struct.pack("<bi", sign, ex) + mant.to_bytes(24, "little")


def coefficient_number(v):
    """v = sign*(mant+t)*2^ex with 0 <= t < 1 and 2^191 <= mant < 2^192 (t = 0 when |v| < 2^192)."""
    if v == 0:
        return ZERO
    a = abs(v)
    sh = a.bit_length() - 192
    return number(1 if v > 0 else -1, a >> sh if sh >= 0 else a << -sh, sh)


ZERO = number(0, 0, 0)


def p_table(n, bits, num, dnm):
    """bytes of the table (-1)^j P_p(T_j) = sign*(mant+t)*2^ex, |t| <= 2; None if bits is too small."""
    V, R = p_values(n, bits, num, dnm)
    out = []
    for j, row in enumerate(V, 1):
        for p, v in enumerate(row):
            a = abs(v)
            sh = a.bit_length() - 192
            if sh < 0 or R[p] > 1 << sh:          # floor: < 1; enclosure: R/2^sh <= 1
                return None
            out.append(number((1 if v > 0 else -1) * (-1) ** j, a >> sh, sh - bits))
    return b"".join(out)


def fast_bits(n):
    return 224 + 3 * n


def certify_fast(n, num=1, dnm=2, k0=None, drop=None, tamper=None, margins=True, check=True):
    """The same inequalities as certify(n), long loop in kernel/kernel.rs (see its header for the bounds).
    Everything that enters the kernel is computed here with exact integers."""
    N = n - 1
    k0 = k0 or n
    bits = fast_bits(n)
    table = p_table(n, bits, num, dnm)
    while table is None:
        bits += 128
        table = p_table(n, bits, num, dnm)
    e = term_polynomials(n, (n - 1) // 2)
    kp = [k0 ** p for p in range(n)]
    rnd = int.from_bytes(os.urandom(16), "big")
    y0, z0 = rnd % PRIME, (rnd >> 61) % PRIME
    zpow = [pow(z0, l, PRIME) for l in range(n)]
    res = dict(n=n, count=0, failures=0, ratio=None, rel=None, where=[], bits=bits)
    k = subprocess.Popen([KERNEL], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    k.stdin.write(struct.pack("<IIQQ", n, 1 if margins else 0, y0, z0) + table)

    def block(s, cols):
        k.stdin.write(struct.pack("<I", len(cols)) + b"".join(coefficient_number(c) for col in cols for c in col))
        k.stdin.flush()
        t = k.stdout.readline().decode().split()
        if len(t) < 4:
            raise ArithmeticError("kernel stopped, n=%d s=%d" % (n, s))
        if int(t[0]) != (n - 2) * n * len(cols):
            raise ArithmeticError("kernel count, n=%d s=%d" % (n, s))
        res["count"] += int(t[0])
        res["failures"] += int(t[1])
        for key, v in (("ratio", float(t[2])), ("rel", float(t[3])))[:2 if margins else 1]:
            if res[key] is None or v < res[key]:
                res[key] = v
        for w in t[4:]:
            j, l, q, u = w.split(":")
            res["where"].append((s, int(j), int(l), int(q), u))

    block(0, [[c * u for c, u in zip(e[0], kp)]])
    for s, g, h in cells(n):
        G = cell_forms(n, s, g, h, e, drop if drop is not None and drop <= s else None)
        if tamper and tamper[0] == s:
            G[tamper[1]][tamper[2]] = tamper[3](G[tamper[1]][tamper[2]])
        # check of G against its definition at the random point (a,b) = (1,z0) modulo PRIME
        lin = [(gi + hi * z0) % PRIME for gi, hi in zip(g, h)]
        for p in range(n):
            t = sum((-1) ** i * comb(n, i) * e[i][p] * pow(lin[i], p, PRIME) for i in range(s + 1))
            if (sum(map(mul, G[p], zpow)) - t * pow(lin[0], N - p, PRIME)) % PRIME and check:
                k.kill()
                k.wait()
                try:
                    k.stdin.close()
                except OSError:
                    pass
                k.stdout.close()
                raise ArithmeticError("form check n=%d s=%d p=%d" % (n, s, p))
        block(s, [[c * u for c, u in zip(col, kp)] for col in zip(*G)])
    k.stdin.write(struct.pack("<I", 0))
    k.stdin.close()
    k.stdout.close()
    if k.wait() != 0:
        raise ArithmeticError("kernel exit code")
    if res["count"] != expected_count(n):
        raise ArithmeticError("count n=%d" % n)
    return res


def pair_dec(pr):
    """a/b to three figures (display only), exact integer rounding down."""
    if pr is None:
        return "-"
    if isinstance(pr, str):
        return pr
    if isinstance(pr, float):
        return "%.2e" % pr
    a, b = pr
    sg, a = ("-", -a) if a < 0 else ("", a)
    if a == 0:
        return "0"
    x = 0
    while a < b:
        a *= 10
        x -= 1
    while a >= 10 * b:
        b *= 10
        x += 1
    return "%s%d.%02de%d" % (sg, a // b, a * 100 // b % 100, x)


def line(res, sec):
    # without the exact sum of |terms| the lower bound value/(2^128 binom(n,q+1)) is given: >=
    if res["rel"] is None:
        res = dict(res, rel=">=" + pair_dec(res["ratio"] / 2.0 ** 127))
    return "n=%d inequalities=%d failures=%d least_value/radius=%s least_value/sum|terms|=%s bits=%d seconds=%.1f" % (
        res["n"], res["count"], res["failures"], pair_dec(res["ratio"]), pair_dec(res["rel"]), res["bits"], sec)


def cpu():
    t = os.times()
    return t.user + t.system + t.children_user + t.children_system


def main(argv):
    exact = "--exact" in argv
    argv = [a for a in argv if a != "--exact"]
    lo = int(argv[0])
    hi = int(argv[1]) if len(argv) > 1 else lo
    log = argv[2] if len(argv) > 2 else None
    done, whole = set(), True
    if log and os.path.exists(log):
        with open(log) as f:
            old = f.read()
        whole = old == "" or old.endswith("\n")        # a line cut by a stop is done again
        done = {int(t.split()[0][2:]) for t in old.split("\n")[:-1] if t.startswith("n=") and "seconds=" in t}
    for n in range(lo, hi + 1):
        if n in done:
            continue
        t = cpu()
        res = certify(n, margins=True) if exact else certify_fast(n, margins=n <= 60)
        s = line(res, cpu() - t)
        print(s, flush=True)
        if log:
            with open(log, "a") as f:
                f.write(("" if whole else "\n") + s + "\n")
            whole = True


if __name__ == "__main__":
    main(sys.argv[1:])
