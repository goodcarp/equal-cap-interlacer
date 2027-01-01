# Program V. Controls outside the theorem (k < n). Not part of the proof.
# Part 1 and the terms C_-(m)exp(-am) in part 2 use exact integers and Arb balls.
# The values of log D(3)/D(2) in part 2 and all of part 3 are floating point.
import cmath
from math import atan2, comb, cos, exp, log, pi, sin, tanh
from flint import arb as R, ctx

ctx.prec = 320
n = 101


def need(ok, label):
    """Stop unless the comparison is certain. Works under "python3 -O" too."""
    if ok is not True:
        raise SystemExit("NOT DECIDED: " + label)


def grid(j):
    t = R.pi()/(2*n)
    return ((2*j*t).sin()/((2*j+1)*t).sin())**(2*n)


print("1. wrong signs among j = 1..99, for r = k")
for k in (50, 75, 101):
    H = [
        sum((-1)**i*comb(n, i)*comb(k*(m-i)+n-1, n-1) for i in range(m+1))
        for m in range(n)
    ]
    bad = []
    for j in range(1, n-1):
        x, y = grid(j), R(0)
        for h in reversed(H):
            y = h-x*y
        need(abs(y) > 0, "sign, k = %d, j = %d" % (k, j))
        if (-1)**j*y < 0:
            bad.append(j)
    print("k = %d: %d wrong %s ... %s" % (k, len(bad), bad[:4], bad[-4:]))


def interior(r, k, m):
    """C_-(m): the points of [1, rm-1]^n with sum km."""
    top, total = r*m-1, k*m-n
    return sum((-1)**q*comb(n, q)*comb(total-q*top+n-1, n-1)
               for q in range(total//top+1)) if total >= 0 else 0


print("2. right end, j = 99, so h = 2: the terms C_-(m)exp(-am) "
      "relative to m = 2")
for r, k in ((75, 75), (3, 75), (2, 75), (101, 101), (2, 101)):
    c = [interior(r, k, m)/grid(n-2)**m for m in (1, 2, 3, 4)]
    print("r = %3d, k = %3d: m = 1: %.3g, m = 3: %.4g, m = 4: %.3g"
          % (r, k, *(float(c[i]/c[1]) for i in (0, 2, 3))))


def log_D(b, r, m):
    """log D_-(m) for beta = bm-1 > 0, L = rm-1; r = 0 stands for no cap."""
    beta, top = b*m-1, r*m-1
    if r == 0:
        return (beta+1)*log(beta+1)-beta*log(beta)
    nu = lambda t: 1/(exp(t)-1)
    flip = 2*beta+1 > top                # tilt of the other sign
    target = top-1-beta if flip else beta
    lo, hi = 1e-6, 60.0
    for _ in range(80):
        t = (lo+hi)/2
        if nu(t)-(top*nu(top*t) if top*t < 600 else 0) > target:
            lo = t
        else:
            hi = t
    return target*lo+log((1-exp(-top*lo))/(1-exp(-lo)))


print("   log D(3)/D(2) against 2 log(4/3) = %.4f; for b >= 1 Lemma 2 "
      "gives at most log(27/16) = %.4f" % (2*log(4/3), log(27/16)))
for r, name in ((0, "no cap"), (3, "r = 3"), (2, "r = 2")):
    gap = lambda b: log_D(b, r, 3)-log_D(b, r, 2)
    lo, hi = .68, .9
    for _ in range(40):
        mid = (lo+hi)/2
        if gap(mid) > 2*log(4/3):
            lo = mid
        else:
            hi = mid
    print("   %-6s: %.4f at b = 3/4; the two sides are equal at b = %.4f"
          % (name, gap(.75), lo))


def phase(r, k, j):
    """The shift (rho+alpha tau)/b and Theta+j pi of Lemma 12."""
    b, rho = k/n, k/(r*n)
    al = .5-rho
    A = 2*n*log(sin((2*j+1)*pi/(2*n))/sin(j*pi/n))

    def dJ(v):
        return al-v/12 if abs(v) < 1e-3 else al+1/v-.5/tanh(v/2)

    lo, hi = 0.0, 1-1e-14
    for _ in range(55):                  # equation (11)
        t = (lo+hi)/2
        s1 = sum((i/n-rho)/(rho+(i/n-rho)*t) for i in range(n+1))
        if s1 > A/b*dJ(A*t/k):
            lo = t
        else:
            hi = t
    v = complex(A, pi)*lo/k
    J0 = cmath.log((v/2)/cmath.sinh(v/2))
    shift = (rho+al*lo)/b
    return shift, pi*shift-n*atan2(pi, A)+n*J0.imag+j*pi


print("3. bulk phase of Lemma 12, h > .42 sqrt(n), for r = k")
for k in (50, 75, 101):
    data = [phase(k, k, j) for j in range(1, n-1)
            if min(j, n-j) > .42*n**.5]
    shifts = [s for s, _ in data]
    phases = [p for _, p in data]
    cosines = [cos(p) for p in phases]
    print("k = %3d: %d points, shift %.4f to %.4f, phase %.3f to %.3f, "
          "cosine %.3f to %.3f"
          % (k, len(data), min(shifts), max(shifts), min(phases),
             max(phases), min(cosines), max(cosines)))
