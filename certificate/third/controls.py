#!/usr/bin/env python3
"""controls.py -- wrong variants that must be refused.   python3 -B controls.py [largest n, default 16]

Each control is a changed statement or a changed computation.  For the changed statements it is also
searched whether the statement itself is false, by a direct count on one slice.

Leaving out a term with odd i loses no sign; it is caught by the identity check and by the direct count.
Two of the changes do not make the statement false for every n, and the output says so:
n = 3 has one point x_{3,1} only and tolerates 1/4 and 3/4; k >= n-1 is refused for n = 3, 4, 5 only."""
import random
import sys
from fractions import Fraction

import certificate3 as c3
from tests import Reduction, h_direct, place

TOP = int(sys.argv[1]) if len(sys.argv) > 1 else 16
ok = True


def report(name, rows, must, word="refused for every n"):
    global ok
    good = all(must(r) for r in rows)
    ok &= good
    print("%-62s %s" % (name, word if good else "NOT AS EXPECTED"))
    print("    " + " ".join("%s:%s" % (r[0], r[1]) for r in rows), flush=True)


def false_slice(n, num, dnm, kmin, rmax=12):
    """a pair (r,k) with kmin <= k <= rn/2 and a j where the changed statement fails, proved exactly."""
    enc = c3.t_enclosure(n, 300, num, dnm)
    for r in range(1, rmax + 1):
        ks = [k for k in range(max(kmin, 1), r * n - max(kmin, 1) + 1) if 2 * k <= r * n]
        if not ks:
            continue
        H = h_direct(n, r, ks, 0)
        for k in ks:
            for j, (c, d) in enumerate(enc, 1):
                v = []
                for e in (c - d, c + d):
                    x = Fraction(1 << 300, e) - 1
                    v.append((-1) ** j * sum(z * (-x) ** m for m, z in enumerate(H[k])))
                if max(v) <= 0:
                    return "r=%d,k=%d,j=%d" % (r, k, j)
    return "none found"


def fails(**kw):
    return [(n, c3.certify_fast(n, margins=False, **kw)["failures"]) for n in range(3, TOP + 1)]


pos = lambda r: r[1] > 0
from4 = lambda r: (r[1] > 0) == (r[0] >= 4)
report("right statement (must have 0 failures)", fails(), lambda r: r[1] == 0, "accepted for every n")
report("1/4 in place of 1/2: failing inequalities", fails(num=1, dnm=4), from4, "refused for n>=4, accepted for n=3")
print("    false slices:", "; ".join("n=%d %s" % (n, false_slice(n, 1, 4, n)) for n in range(3, 9)))
report("3/4 in place of 1/2: failing inequalities", fails(num=3, dnm=4), from4, "refused for n>=4, accepted for n=3")
print("    false slices:", "; ".join("n=%d %s" % (n, false_slice(n, 3, 4, n)) for n in range(3, 9)))
report("k from n-1: failing inequalities", [(n, c3.certify_fast(n, k0=n - 1, margins=False)["failures"]) for n in range(3, TOP + 1)],
       lambda r: (r[1] > 0) == (r[0] <= 5), "refused for n=3,4,5; ACCEPTED for n>=6")
print("    false slices:", "; ".join("n=%d %s" % (n, false_slice(n, 1, 2, n - 1)) for n in range(3, 9)))
report("k from ceil(n/2): failing inequalities", [(n, c3.certify_fast(n, k0=(n + 1) // 2, margins=False)["failures"]) for n in range(3, TOP + 1)], pos)
print("    false slices:", "; ".join("n=%d %s" % (n, false_slice(n, 1, 2, (n + 1) // 2)) for n in range(3, 9)))


def largest_refused(n):
    for k0 in range(n - 1, 0, -1):
        if c3.certify_fast(n, k0=k0, margins=False)["failures"]:
            return k0


report("largest lower bound k0 < n for k that is refused (n:k0)", [(n, largest_refused(n)) for n in range(3, TOP + 1)],
       lambda r: r[1] is not None, "exists for every n")


def raised(f):
    try:
        f()
    except (ArithmeticError, AssertionError) as x:
        return "caught(%s)" % (type(x).__name__,)
    return "missed"


caught = lambda r: r[1].startswith("caught")
for i in (0, 1, 2, 3):
    rng = [n for n in range(3, TOP + 1) if (n - 1) // 2 >= i]
    report("term i=%d left out: failing inequalities (checks off)" % i,
           [(n, c3.certify_fast(n, drop=i, margins=False, check=False)["failures"]) for n in rng], (lambda r: r[1] == 0) if i & 1 else (lambda r: (r[1] > 0) == (r[0] >= (3 if i == 0 else 7))),
           "no sign lost: the terms with odd i only help" if i & 1 else
           "refused for every n" if i == 0 else "refused for n>=7, no sign lost for n=5,6")
    report("term i=%d left out: identity check of the program" % i,
           [(n, raised(lambda: c3.certify_fast(n, drop=i))) for n in rng], caught)


def dropped_against_count(n, i):
    red = Reduction(n)
    red.G = {s: c3.cell_forms(n, s, g, h, red.e, i if i <= s else None) for s, g, h in c3.cells(n)}
    r = 4
    k = i * r + 1 if 2 * (i * r + 1) <= r * n else r * n // 2
    H = h_direct(n, r, [k])[k]
    s, a, b = place(n, r, k)[-1]
    return "caught" if red.h_poly(s, a, b) != H[:n] else "missed"


report("each term i>=1 left out, against a direct count",
       [("%d/%d" % (n, i), dropped_against_count(n, i)) for n in range(4, 10) for i in range(1, (n - 1) // 2 + 1)], caught)

random.seed(5)
rows_fast, rows_exact, rows_sign = [], [], []
for n in range(3, TOP + 1):
    s = random.randrange(1, (n - 1) // 2 + 1)
    p, l = random.randrange(1, n), random.randrange(n)
    one = (s, p, l, lambda v: v + 1)
    rows_fast.append((n, raised(lambda: c3.certify_fast(n, tamper=one))))
    rows_exact.append((n, raised(lambda: c3.certify(n, tamper=one))))
    sg = (s, n - 2, l, lambda v: -v)
    rows_sign.append((n, c3.certify_fast(n, tamper=sg, margins=False, check=False)["failures"]))
report("one random entry of the matrix +1: check, kernel route", rows_fast, caught)
report("one random entry of the matrix +1: check, Python route", rows_exact, caught)
report("sign of one entry changed: failing inequalities (checks off)", rows_sign, pos)
print("ALL CONTROLS AS EXPECTED" if ok else "SOME CONTROL DID NOT BEHAVE AS EXPECTED")
sys.exit(0 if ok else 1)
