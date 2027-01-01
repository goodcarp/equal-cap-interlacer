#!/usr/bin/env python3
"""Look at one slice of a cube and test the theorem on it.

    python3 check_slice.py N CAP LEVEL        for example: python3 check_slice.py 8 3 11

The slice is {x in [0,CAP]^N : sum x_i = LEVEL} with N <= LEVEL <= CAP*N - N.
The script counts lattice points with exact integers, builds the numerator H of the Ehrhart series,
and proves the sign of H at each point -x_j of the grid. Python 3.8 or later, nothing to install.

Why the signs are proved: the x_j are enclosed between two rational numbers lo < x_j < hi. The
coefficients of H are not negative (the script checks this), so the even part A and the odd part B of
H(-x) = A(x) - B(x) increase with x, and A(lo) - B(hi) > 0 or A(hi) - B(lo) < 0 settles the sign.
The picture is drawn in floating point and proves nothing.
"""
import math
import sys
from fractions import Fraction as F
from math import comb

BITS = 400
PI_LO = F(314159265358979323846264338327950288419716939937510582097494, 10 ** 59)
PI_HI = PI_LO + F(1, 10 ** 59)


def numerator(n, r, k):
    """Coefficients of H, constant term first, from inclusion-exclusion counts."""
    count = []
    for m in range(n):
        total = 0
        for q in range(n + 1):
            rest = k * m - q * (r * m + 1)
            if rest < 0:
                break
            total += (-1) ** q * comb(n, q) * comb(rest + n - 1, n - 1)
        count.append(total)
    return [sum((-1) ** i * comb(n, i) * count[a - i] for i in range(a + 1)) for a in range(n)]


def down(x):
    return F(math.floor(x * 2 ** BITS), 2 ** BITS)


def up(x):
    return F(math.ceil(x * 2 ** BITS), 2 ** BITS)


def sine(c, n):
    """Rational bounds for sin(c pi / (2n)), 0 < c < 2n."""
    c = min(c, 2 * n - c)
    if c == n:
        return F(1), F(1)

    def taylor(z, terms):
        term, total = z, z
        for i in range(1, terms):
            term = -term * z * z / ((2 * i) * (2 * i + 1))
            total += term
        return total
    # the terms alternate and decrease, so an even number of them is too small, an odd number too large
    return down(taylor(down(PI_LO * c / (2 * n)), 30)), up(taylor(up(PI_HI * c / (2 * n)), 31))


def grid(n, j):
    """Rational bounds lo < x_{n,j} < hi."""
    a, b = sine(2 * j, n), sine(2 * j + 1, n)
    lo, hi = F(1), F(1)
    for _ in range(2 * n):
        lo, hi = down(lo * down(a[0] / b[1])), up(hi * up(a[1] / b[0]))
    return lo, hi


def sign(h, lo, hi):
    """The proved sign of H(-x) for lo <= x <= hi, or 0."""
    def part(x, odd):
        return sum(c * x ** i for i, c in enumerate(h) if i % 2 == odd)
    if part(lo, 0) > part(hi, 1):
        return 1
    if part(hi, 0) < part(lo, 1):
        return -1
    return 0


def picture(n, h, width=72):
    """One line: walls at the grid, zeros between them, on the scale of Figure 1 of the paper."""
    def x_of(p):
        return F(math.exp(max(-600, min(600, -math.pi / math.tan(math.pi * p / n)))))

    def value(p):
        x = x_of(p)
        return sum(c * (-x) ** i for i, c in enumerate(h))
    walls = [0.0]
    for j in range(1, n - 1):
        x = (math.sin(j * math.pi / n) / math.sin((j + .5) * math.pi / n)) ** (2 * n)
        walls.append(n / math.pi * math.atan2(math.pi, -math.log(x)))
    walls.append(float(n))
    line = ["."] * (width + 1)
    for a, b in zip(walls, walls[1:]):
        lo, hi = a + 1e-9 if a else .02, b - 1e-9 if b < n else n - .02
        s = value(lo) > 0
        for _ in range(12):
            mid = (lo + hi) / 2
            if (value(mid) > 0) == s:
                lo = mid
            else:
                hi = mid
        line[round(lo / n * width)] = "o"
    for w in walls[1:-1]:
        at = round(w / n * width)
        line[at] = "*" if line[at] == "o" else "|"
    return "0 " + "".join(line) + " -infinity"


def main():
    try:
        n, r, k = (int(v) for v in sys.argv[1:4])
    except ValueError:
        print(__doc__)
        return 2
    if not (n >= 3 and r >= 1 and n <= k <= r * n - n):
        print(f"The theorem needs N >= 3 and N <= LEVEL <= CAP*N - N. Here that is {n} <= LEVEL <= {r * n - n}.")
        return 2
    h = numerator(n, r, k)
    print(f"{n} coordinates, cap {r}, level {k}")
    print("H =", h)
    assert h[0] == 1 and min(h) >= 0 and h[-1] > 0
    print()
    print(picture(n, h))
    print("  | wall    o zero" + "    * both in one column" * ("*" in picture(n, h)))
    print()
    good = True
    for j in range(1, n - 1):
        lo, hi = grid(n, j)
        s = sign(h, lo, hi)
        good &= s == (-1) ** j
        print(f"  wall {j:2d} at -{float(lo):<12.6g} sign of H: {'+' if s > 0 else '-' if s < 0 else '?'}")
    print()
    print(f"PASS: one zero between neighbouring walls, {n - 1} in all." if good else "FAIL")
    return int(not good)


if __name__ == "__main__":
    sys.exit(main())
