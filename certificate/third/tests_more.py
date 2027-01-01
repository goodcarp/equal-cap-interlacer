#!/usr/bin/env python3
"""tests_more.py -- tests of what tests.py leaves open: the points, the radii, the lower bound k >= n, the integers
that the kernel really judges, and both comparisons.  Standard library, and rustc for one part.  Not a proof.

    python3 -B tests_more.py                  all parts, n up to 100
    python3 -B tests_more.py --max 12 radii   only the parts named, n up to 12
    python3 -B tests_more.py planted          plants seven faults, one at a time, in copies in a temporary folder;
                                              every one of them must be noticed

Parts:
  points     every enclosure of T_j = 1/(1+x_{n,j}) that enters a run, against x_{n,j} = (sin(j pi/n)/sin((j+1/2) pi/n))^(2n)
             computed here from this definition (pi by the arithmetic-geometric mean, sines by addition of angles)
  radii      |2^bits P_p(T_j) - V| <= R for all j and p, and the 192-bit table of the kernel, against values from Eulerian numbers
  threshold  the kernel as it is built: numbers exactly at 2 binom(n,q+1), one above it, and the same with negative sign, for
             every q; then random mantissas and shifts, where one term is chosen so that a single unit decides
  judge      the same question for the Python route: certify() gets the values of one j as radii, so that it meets
             value = radius, then radii smaller by one unit; its list of failures must be the one found here
  integers   the kernel's integers dhat_q on columns of the run, against D_{q,l} computed here:
             |D_{q,l}/2^tau - dhat_q| < 2 binom(n,q+1), all q from 0 to n-1
  slices     both routes: the judged numbers, put together at a pair (r,k) with y = k/n - 1, give (-1)^j N! H(-x)/(1+x)^n
             with H from direct counts.  This holds only if both use k >= n, and nothing larger
The kernel's integers are read from a copy of kernel.rs with one more line, which prints them.
Decimal numbers carry some 300 digits more than are compared.  Exit code 1 when a part fails."""
import os
import random
import shutil
import struct
import subprocess
import sys
import tempfile
from decimal import Decimal, getcontext
from math import comb, factorial
from types import SimpleNamespace

import certificate3 as c3
from tests import h_direct

HERE = os.path.dirname(os.path.abspath(__file__))
BUILD = ["rustc", "--edition", "2021", "-O", "-C", "target-cpu=native", "-A", "warnings", "-o"]
TOP = 100


# ---------------------------------------------------------------- own values
def own_points(n):
    """x_{n,j} for j = 1..n-2 from the definition."""
    a, b, t, w = Decimal(1), 1 / Decimal(2).sqrt(), Decimal(1) / 4, 1
    for _ in range(14):                                   # Gauss-Legendre, doubles the digits each time
        a, b, t, w = (a + b) / 2, (a * b).sqrt(), t - w * ((a - b) / 2) ** 2, 2 * w
    z = (a + b) ** 2 / (4 * t) / (2 * n)                  # pi/(2n)
    s = c = Decimal(0)
    term, m = Decimal(1), 0
    while abs(term) > Decimal(10) ** (-getcontext().prec - 5):
        if m % 2:
            s += term if m % 4 == 1 else -term
        else:
            c += term if m % 4 == 0 else -term
        m += 1
        term = term * z / m
    sines, u, v = [Decimal(0)], Decimal(0), Decimal(1)
    for _ in range(2 * n - 1):
        u, v = u * c + v * s, v * c - u * s
        sines.append(u)                                   # sin(m pi/(2n))
    return [(sines[2 * j] / sines[2 * j + 1]) ** (2 * n) for j in range(1, n - 1)]


def own_values(n, xs):
    """[j-1][p]: sum_m m^p t^m at t = -x, i.e. t A_p(t)/(1-t)^(p+1) with the Eulerian polynomial A_p."""
    euler, out = [[1]], [[1 / (1 + x)] for x in xs]
    for p in range(1, n):
        old = euler[-1]
        euler.append([(m + 1) * (old[m] if m < len(old) else 0) + (p - m) * (old[m - 1] if m else 0) for m in range(p)])
        coef = [Decimal(v) for v in reversed(euler[-1])]
        for x, row in zip(xs, out):
            acc = Decimal(0)
            for v in coef:
                acc = v - acc * x
            row.append(-x * acc / (1 + x) ** (p + 1))
    return out


def own_cell(n, s):
    """k - i r = g_i a + h_i b, i = 0..s"""
    half = 2 * s == n - 1
    return [(n - 2 * i if half else s + 1 - i, s - i) for i in range(s + 1)]


def own_column(n, s, l):
    """n^p [a^(N-l) b^l] G_p for p = 0..N, from the binomial theorem; for s = 0: n^p e_{0,p}."""
    N, e = n - 1, []
    for i in range(s + 1):
        c = [1]
        for z in range(1 - i, n - i):
            c = [(c[m - 1] if m else 0) + (z * c[m] if m < len(c) else 0) for m in range(len(c) + 1)]
        e.append(c)
    if s == 0:
        return [n ** p * e[0][p] for p in range(n)]
    g0, h0 = own_cell(n, s)[0]
    out = []
    for p in range(n):
        tot = 0
        for i, (g, h) in enumerate(own_cell(n, s)):
            tot += (-1) ** i * comb(n, i) * e[i][p] * sum(
                comb(p, u) * g ** (p - u) * h ** u * comb(N - p, l - u) * g0 ** (N - p - l + u) * h0 ** (l - u)
                for u in range(max(0, l - N + p), min(p, l) + 1))
        out.append(n ** p * tot)
    return out


# ---------------------------------------------------------------- what the program computes and sends
def digits(n):
    getcontext().prec = int((c3.fast_bits(n) + 8 * n) * 0.302) + 300


def recorded(n):
    """What certify_fast(n) sends to the kernel: (header, table, [columns of block s])."""
    got = []

    class Fake:                                           # stands in for the kernel, keeps every byte
        def __init__(self, *a, **k):
            self.stdin = SimpleNamespace(write=got.append, flush=lambda: None, close=lambda: None)
            self.stdout = SimpleNamespace(readline=self.answer, close=lambda: None)

        def answer(self):
            return b"%d 0 1 1\n" % ((n - 2) * n * struct.unpack("<I", got[-1][:4])[0])

        def wait(self):
            return 0

    keep = c3.subprocess
    c3.subprocess = SimpleNamespace(Popen=Fake, PIPE=None)
    try:
        c3.certify_fast(n)
    finally:
        c3.subprocess = keep
    size = 29 * n
    blocks = [[b[4 + size * l:4 + size * (l + 1)] for l in range(struct.unpack("<I", b[:4])[0])] for b in got[1:-1]]
    assert got[-1] == struct.pack("<I", 0) and len(blocks) == 1 + (n - 1) // 2
    return got[0][:24], got[0][24:], blocks


def numbers(b):
    """(sign, mantissa, exponent) of a string of kernel numbers"""
    return [struct.unpack("<bi", b[i:i + 5]) + (int.from_bytes(b[i + 5:i + 29], "little"),) for i in range(0, len(b), 29)]


def run_kernel(binary, head, table, blocks):
    p = subprocess.run([binary], input=head + table + b"".join(struct.pack("<I", len(b)) + b"".join(b) for b in blocks)
                       + struct.pack("<I", 0), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert p.returncode == 0, p.stderr[-300:]
    return p.stdout.decode().splitlines(), p.stderr.decode().splitlines()


class Printing:
    """kernel.rs with one more line that prints l, j, tau and all dhat_q; built once in a temporary folder."""
    binary = None

    @classmethod
    def run(cls, head, table, blocks):
        if cls.binary is None:
            cls.folder = tempfile.TemporaryDirectory()
            with open(os.path.join(HERE, "kernel", "kernel.rs")) as f:
                src = f.read()
            mark = '                assert!(got == want, "shift check");\n'
            assert src.count(mark) == 1
            src = src.replace(mark, mark + '                eprintln!("{} {} {} {}", l, j, tau, d.iter().map(|x| format!("{:016x}{:016x}{:016x}{:016x}", '
                              'x[3], x[2], x[1], x[0])).collect::<Vec<_>>().join(" "));\n')
            with open(os.path.join(cls.folder.name, "k.rs"), "w") as f:
                f.write(src)
            cls.binary = os.path.join(cls.folder.name, "k")
            subprocess.run(BUILD + [cls.binary, os.path.join(cls.folder.name, "k.rs")], check=True)
        lines, printed = run_kernel(cls.binary, head, table, blocks)
        assert lines == run_kernel(c3.KERNEL, head, table, blocks)[0], "the kernel in use answers differently"
        it, out = iter(printed), []
        for b in blocks:                                  # out[block][l, j] = (tau, [dhat_0..dhat_N])
            d = {}
            n = struct.unpack("<I", head[:4])[0]
            for _ in range(len(b) * (n - 2)):
                l, j, tau, *w = next(it).split()
                v = [int(x, 16) for x in w]
                d[int(l), int(j)] = (int(tau), [x - (1 << 256) if x >> 255 else x for x in v])
            out.append(d)
        return lines, out


# ---------------------------------------------------------------- the parts
def watch(name, f):
    """calls f() and returns its result with everything that c3.<name> gave back meanwhile"""
    seen, real = [], getattr(c3, name)

    def g(*a, **k):
        r = real(*a, **k)
        seen.append((a, r))
        return r
    setattr(c3, name, g)
    try:
        return f(), seen
    finally:
        setattr(c3, name, real)


def enclosures(n, bits):
    """what p_values(n, bits) asks of t_enclosure and gets from it; the rest of p_values is not run"""
    class Enough(Exception):
        pass

    real = c3.t_enclosure

    def first(*a):
        raise Enough(a, real(*a))
    c3.t_enclosure = first
    try:
        c3.p_values(n, bits)
    except Enough as x:
        return x.args
    finally:
        c3.t_enclosure = real


def test_points():
    # three values that need no sine: x_{3,1} = 27/64, x_{6,1} = 1/64 and x_{4,1} = 68 - 48 sqrt 2, where (69 - 1/T)^2 = 2*48^2
    for n, num, den in ((3, 64, 91), (6, 64, 65)):
        c, d = c3.t_enclosure(n, 300)[0]
        assert abs((num << 300) - c * den) <= d * den, n
    c, d = c3.t_enclosure(4, 300)[0]
    assert (69 * (c - d) - (1 << 300)) ** 2 <= 4608 * (c - d) ** 2 and (69 * (c + d) - (1 << 300)) ** 2 >= 4608 * (c + d) ** 2
    tot = 0
    for n in range(3, TOP + 1):
        digits(n)
        xs = own_points(n)
        for bits in [c3.fast_bits(n)] + ([c3.default_bits(n)] if n <= 50 else []):
            args, enc = enclosures(n, bits)
            assert len(enc) == n - 2
            for x, (c, d) in zip(xs, enc):
                assert abs((1 << args[1]) / (1 + x) - c) <= d, n
                assert d < 1 << 8                         # an enclosure that is too wide proves nothing here
                tot += 1
    return "%d enclosures of T_j, n=3..%d, hold the value from the definition; x_{3,1}=27/64, x_{6,1}=1/64, x_{4,1}=68-48 sqrt 2 exactly" % (tot, TOP)


def test_radii():
    tot, worst = 0, Decimal(0)
    for n in range(3, TOP + 1):
        digits(n)
        own = own_values(n, own_points(n))
        for bits, fast in [(c3.fast_bits(n), True)] + ([(c3.default_bits(n), False)] if n <= 50 else []):
            if fast:
                table, seen = watch("p_values", lambda: c3.p_table(n, bits, 1, 2))
                V, R = seen[0][1]
            else:
                V, R = c3.p_values(n, bits)
            for row, v in zip(own, V):
                for x, y, r in zip(row, v, R):
                    e = abs(x * (1 << bits) - y)
                    assert e <= r, n
                    worst = max(worst, e / r)
                    tot += 1
            if fast:
                it = iter(numbers(table))
                for j, row in enumerate(own, 1):
                    for x in row:
                        s, ex, m = next(it)
                        assert m >> 191 == 1 and abs((-1) ** j * x / Decimal(2) ** ex - s * m) <= 2, n
    return "%d values P_p(T_j), n=3..%d, inside their radius, at most %.2f of it used; every entry of the kernel's table within 2 units" % (tot, TOP, worst)


def test_threshold():
    one = 1 << 191
    sets = shifts = 0

    def col(v):
        """a kernel number that turns into the integer v after the shift by 256, with one = 2^191 in the table"""
        return c3.number((v > 0) - (v < 0), abs(v) << 65, 0)

    ns = [m for m in (3, 4, 5, 12, 41, 100) if m <= TOP]
    for n in ns:
        head = struct.pack("<IIQQ", n, 0, 12345, 678)
        table = c3.number(1, one, 0) * ((n - 2) * n)
        # c_p = 2 for all p gives dhat_q = 2 binom(n,q+1) for all q: nothing may pass.  One more unit at p = m lifts q <= m only
        blocks, want = [[b"".join(col(2) for _ in range(n))]], [("U", -1)]
        for m in range(n):
            blocks.append([b"".join(col(2 + (p == m)) for p in range(n))])
            want.append(("U", m))
            blocks.append([b"".join(col(-2 - (p == m)) for p in range(n))])
            want.append(("N", m))
        for text, (kind, m) in zip(run_kernel(c3.KERNEL, head, table, blocks)[0], want):
            t = text.split()
            assert int(t[0]) == (n - 2) * n
            exp = [(j, q, "N" if kind == "N" and q <= m else "U") for j in range(1, n - 1) for q in range(n) if kind == "N" or q > m]
            assert int(t[1]) == len(exp), (n, kind, m)
            got = [(int(a), int(c), u) for a, _, c, u in (w.split(":") for w in t[4:])]
            assert got == exp[:200], (n, kind, m)
            sets += 1
    rnd = random.Random(20261229)
    for n in (5, 12):
        head = struct.pack("<IIQQ", n, 0, rnd.getrandbits(60), 678)
        for q in range(n):
            for _ in range(40):
                # random numbers at p != q; at p = q the integer that puts dhat_q at the threshold, or one unit above
                tab = [(rnd.choice((1, -1)), one | rnd.getrandbits(191), -rnd.randrange(40)) if p != q else (1, one, 0) for p in range(n)]
                cf = [(rnd.choice((1, -1)), one | rnd.getrandbits(191), -rnd.randrange(12, 120)) for p in range(n)]
                c = [a[0] * b[0] * (a[1] * b[1] >> 256 - a[2] - b[2]) for a, b in zip(tab, cf)]
                need = 2 * comb(n, q + 1) - sum(comb(p, q) * c[p] for p in range(q + 1, n))
                blocks = []
                for add in (0, 1):
                    v = need + add
                    assert v and abs(v) < 1 << 127
                    blocks.append([b"".join(c3.number(*z) if p != q else col(v) for p, z in enumerate(cf))])
                table = b"".join(c3.number(*z) for z in tab) * (n - 2)
                for add, text in enumerate(run_kernel(c3.KERNEL, head, table, blocks)[0]):
                    here = [w for w in text.split()[4:] if w.split(":")[2] == str(q)]
                    assert len(here) == (0 if add else n - 2), (n, q, add)
                    shifts += 1
    return ("%d columns at the threshold, n in %s, every q: 2 binom(n,q+1) is refused, one unit more is accepted; "
            "%d columns with random shifts, right to the unit" % (sets, ns, shifts))


def test_judge():
    tot, equal, hi = 0, 0, min(TOP, 10)
    for n in range(3, hi + 1):
        res, seen = watch("shift_by_one", lambda: c3.certify(n))
        assert res["failures"] == 0 and res["where"] == []
        lists, cols, at, blocks = [r for _, r in seen], [1] + [n] * ((n - 1) // 2), 0, []
        for m in cols:                                    # first the radii of the m columns, then for each j their values
            blocks.append((at, m, [lists[at + m * j:at + m * (j + 1)] for j in range(1, n - 1)]))
            at += m * (n - 1)
        assert at == len(lists)
        for pick in range(1, n - 1):
            for less in (0, 1):
                new, want = {}, []
                for s, (first, m, vals) in enumerate(blocks):
                    for l in range(m):
                        new[first + l] = [v - less for v in vals[pick - 1][l]]
                    want += [(s, j, l, q) for j in range(1, n - 1) for l in range(m)
                             for q in range(n) if vals[j - 1][l][q] <= new[first + l][q]]
                real, calls = c3.shift_by_one, iter(range(len(lists)))

                def changed(rev):
                    r, i = real(rev), next(calls)
                    return new.get(i, r)
                c3.shift_by_one = changed
                try:
                    res = c3.certify(n)
                finally:
                    c3.shift_by_one = real
                assert res["count"] == c3.expected_count(n) and res["failures"] == len(want), (n, pick, less)
                assert [w[:4] for w in res["where"]] == want, (n, pick, less)
                tot += res["count"]
                equal += 0 if less else sum(m * n for m in cols)
    return ("%d comparisons of certify(), n=3..%d, with radii put close to the values: %d times value = radius, refused; "
            "one unit less, accepted; every failure at its place" % (tot, hi, equal))


def test_integers():
    rnd = random.Random(5)
    tot, worst, ns = 0, Decimal(0), [n for n in (3, 4, 5, 8, 12, 25, 40, 71, 100) if n <= TOP]
    for n in ns:
        digits(n)
        own = own_values(n, own_points(n))
        head, table, blocks = recorded(n)
        last = (n - 1) // 2
        pick = {(0, 0), (1, 0), (1, n - 1), (last, 0), (last, n - 1)}
        while len(pick) < min(16, 1 + last * n):
            pick.add((rnd.randrange(1, last + 1), rnd.randrange(n)))
        pick = sorted(pick)
        _, out = Printing.run(head, table, [[blocks[s][l]] for s, l in pick])
        for (s, l), d in zip(pick, out):
            cf = own_column(n, s, l)
            for v, (sg, ex, m) in zip(cf, numbers(blocks[s][l])):
                w = abs(v)                                 # coefficient = sign (m + t) 2^ex with 0 <= t < 1
                assert sg == (v > 0) - (v < 0) and (m << ex <= w < (m + 1) << ex if ex >= 0 else m == w << -ex), (n, s, l)
            for j in range(1, n - 1):
                tau, dh = d[0, j]
                c = [(-1) ** j * v * x / Decimal(2) ** tau for v, x in zip(cf, own[j - 1])]
                assert len(dh) == n
                for q in range(n):
                    D, thr = sum(comb(p, q) * c[p] for p in range(q, n)), 2 * comb(n, q + 1)
                    assert abs(D - dh[q]) < thr and dh[q] > thr and D > 0, (n, s, l, j, q)
                    worst = max(worst, abs(D - dh[q]) / thr)
                    tot += 1
    return "%d integers of the kernel, n in %s, all q from 0 to n-1, within 2 binom(n,q+1) of the exact value, at most %.2f of it" % (tot, ns, worst)


def test_slices():
    tot, hi = 0, min(TOP, 9)
    for n in range(3, hi + 1):
        digits(n)
        N, xs, last = n - 1, own_points(n), (n - 1) // 2
        # route through the kernel: value and error bound of every judged number, in units of 1
        head, table, blocks = recorded(n)
        _, out = Printing.run(head, table, blocks)
        two = Decimal(2)
        fast = [{(l, j): ([x * two ** tau for x in dh], [2 * comb(n, q + 1) * two ** tau for q in range(n)])
                 for (l, j), (tau, dh) in d.items()} for d in out]
        # route in Python integers: certify() judges what shift_by_one gives back, first the radii, then the values
        res, seen = watch("shift_by_one", lambda: c3.certify(n))
        assert res["failures"] == 0
        it, unit, exact = iter(r for _, r in seen), two ** res["bits"], []
        for s in range(last + 1):
            cols = 1 if s == 0 else n
            rad = [[z / unit for z in next(it)] for _ in range(cols)]
            exact.append({(l, j): ([z / unit for z in next(it)], rad[l]) for j in range(1, n - 1) for l in range(cols)})
        assert next(it, None) is None
        for r in range(1, 3 * n):
            ks = [k for k in range(n, r * n // 2 + 1)]
            ks = sorted(set(ks[:2] + [s * r for s in range(1, last + 1) if s * r in ks] + ks[-1:]))
            H = h_direct(n, r, ks, 0) if ks else {}
            for k in ks:
                y = Decimal(k) / n - 1
                for s in range(last + 1):
                    if s == 0:
                        if r < k:
                            continue
                        al, be = Decimal(1), Decimal(0)
                    else:
                        a = k - s * r
                        b = r * n - 2 * k if 2 * s == n - 1 else r - a
                        if a < 0 or b < 0:
                            continue
                        al, be = Decimal(a) / k, Decimal(b) / k
                    for j, x in enumerate(xs, 1):
                        true = (-1) ** j * factorial(N) * sum(v * (-x) ** m for m, v in enumerate(H[k])) / (1 + x) ** n
                        for route in (fast, exact):
                            val = err = Decimal(0)
                            for l in range(1 if s == 0 else n):
                                w = 1 if s == 0 else (al ** (N - l) if N > l else 1) * (be ** l if l else 1)
                                v, e = route[s][l, j]
                                val += w * sum(z * (y ** q if q else 1) for q, z in enumerate(v))
                                err += w * sum(z * (y ** q if q else 1) for q, z in enumerate(e))
                            assert abs(val - true) <= err, (n, r, k, s, j, "kernel" if route is fast else "Python")
                            assert err < abs(true) / 10 ** 12          # a wide bound would prove nothing here
                            tot += 1
    return "%d values of slices, n=3..%d, both routes: the judged numbers give (-1)^j N! H(-x)/(1+x)^n with y = k/n - 1" % (tot, hi)


# ---------------------------------------------------------------- planted faults
RS, PY = "kernel/kernel.rs", "certificate3.py"
FAULTS = [
    ("no fault", []),
    ("radius of P_p(T_j) set to 0", [(PY, "R[p] = max(R[p], 1 - (-(L[p] * d + n + 1) >> (tb - bits)))", "R[p] = 0", 1)]),
    ("k0 = n+1 in place of n in both routes", [(PY, "k0 = k0 or n\n", "k0 = k0 or n + 1\n", 2)]),
    ("kernel: threshold 0", [(RS, "row[0] = [2, 0, 0, 0];", "row[0] = [0, 0, 0, 0];", 1)]),
    ("kernel: q = n-1 counted but not judged", [(RS, "if !greater(&d[q], &thr[q]) {", "if q + 1 < n && !greater(&d[q], &thr[q]) {", 1)]),
    ("kernel: wrong carry in the right shift", [(RS, "v |= m[i + 1] << (64 - b);", "v |= m[i + 1] << (63 - b);", 1)]),
    ("exponent 2n-1 in place of 2n in x_{n,j}", [(PY, "e = 2 * n\n", "e = 2 * n - 1\n", 1)]),
    ("Python route: value > 0 is enough", [(PY, "if not all(map(gt, vals, rads)):", "if not all(v > 0 for v in vals):", 1),
                                           (PY, "if not a > b:", "if not a > 0:", 1)]),
]


def planted():
    good = True
    for name, edits in FAULTS:
        with tempfile.TemporaryDirectory() as d:
            os.mkdir(os.path.join(d, "kernel"))
            for f in (PY, "tests.py", "tests_more.py", RS):
                shutil.copyfile(os.path.join(HERE, f), os.path.join(d, f))
            for f, a, b, times in edits:
                with open(os.path.join(d, f)) as g:
                    s = g.read()
                assert s.count(a) == times, name
                with open(os.path.join(d, f), "w") as g:
                    g.write(s.replace(a, b))
            subprocess.run(BUILD + [os.path.join(d, "kernel", "kernel"), os.path.join(d, RS)], check=True)
            def go(*a):
                return subprocess.run([sys.executable, "-B"] + list(a), cwd=d, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            p, t = go(PY, "5", "12"), go("tests_more.py", "--max", "12")
            failed = [l.split(":")[0][7:] for l in t.stdout.decode().splitlines() if l.startswith("FAILED ")]
            accepts = p.returncode == 0 and p.stdout.decode().count("failures=0 ") == 8
            ok = (t.returncode == 1 and failed != []) if edits else (t.returncode == 0 and failed == [] and accepts)
            good &= ok
            print("%-42s certificate3.py, n=5..12: %s; tests_more.py: %s%s" % (
                name, "accepts all" if accepts else "does not accept", "noticed by " + ", ".join(failed) if failed else "passes",
                "" if ok else "   NOT AS EXPECTED"), flush=True)
    print("planted faults: " + ("all as expected" if good else "NOT AS EXPECTED"))
    return good


def main(argv):
    global TOP
    if argv == ["planted"]:
        return 0 if planted() else 1
    if argv[:1] == ["--max"]:
        TOP, argv = int(argv[1]), argv[2:]
    bad = 0
    for w in argv or ["points", "radii", "threshold", "judge", "integers", "slices"]:
        try:
            print("ok %s: %s" % (w, globals()["test_" + w]()), flush=True)
        except (AssertionError, ArithmeticError, ValueError) as x:
            bad += 1
            print("FAILED %s: %s %s" % (w, type(x).__name__, x), flush=True)
    print("tests_more: " + ("%d part(s) FAILED" % bad if bad else "all passed"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
