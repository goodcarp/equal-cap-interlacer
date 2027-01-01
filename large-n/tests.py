#!/usr/bin/env python3
"""Numerical tests of the lemmas of Sections 5 to 15 of "One interlacer for every equal-cap slice", in the regime
where each lemma is used, with controls.

These are tests, not proof: they use double precision or mpmath, and compare the inequality of the
text with values computed in another way (exact counts, quadrature, power series).
    /usr/bin/python3 -B tests.py                 everything, one part after the other (some minutes of processor time)
    /usr/bin/python3 -B tests.py envelope local  chosen parts
A test prints PASS or FAIL.  A control prints FAILS-AS-IT-SHOULD, or CONTROL-BROKEN if it does not fail.
Corners always included: r = k (no effective cap), rho = 1/2, k = n, n = 101, and j next to the split.
"""
import sys, math, cmath, random, time
from math import comb, factorial, pi, sqrt, log, exp, sin, cos, ceil
from fractions import Fraction as Fr
import numpy as np

NFAIL = [0]
def test(name, ok, info=""):
    if not ok: NFAIL[0] += 1
    print(("  PASS  " if ok else "  FAIL  ")+name+("   "+info if info else ""), flush=True)
def control(name, violated, info=""):
    if not violated: NFAIL[0] += 1
    print(("  FAILS-AS-IT-SHOULD  " if violated else "  CONTROL-BROKEN  ")+name+("   "+info if info else ""), flush=True)

# ------------------------------------------------------------------ constants of the text
cA, c0, psibar, pbar, lbar, w3, cder, c1, th = 10.2, .426, .8877, .168, .506, .0257, 1.21, .55, .4
lam1 = sqrt(cA/101); t5 = 5*pi/101; KK = 2.902; cL, cU = .2418, .405
R1sq = (cA*101+pi**2)/101**2; R3sq = (cA*101+9*pi**2)/101**2

def corners(n):
    """(r,k): rho = 1/2; r = k; k = n; larger b; values between."""
    L = [(2, n), (3, n), (8, n), (n, n), (n+1, n+1), (5, n+3), (4, 2*n), (9, 2*n+1), (2*n, 2*n), (12, 6*n), (6*n, 6*n), (7, 3*n+2)]
    return [(r, k) for r, k in L if 2*k <= r*n and r <= k and n <= k]

# ------------------------------------------------------------------ counts
def lattice(n, L, N):
    """number of vectors in {0..L-1}^n with sum N (inclusion-exclusion, exact)"""
    s = q = 0
    while q <= n and N-q*L >= 0:
        s += (-1)**q*comb(n, q)*comb(N-q*L+n-1, n-1); q += 1
    return s
def direct(n, L, N):
    """the same by multiplying polynomials (no formula)"""
    p = [1]
    for _ in range(n):
        new = [0]*(len(p)+L-1)
        for i, c in enumerate(p):
            for x in range(L): new[i+x] += c
        p = new
    return p[N] if 0 <= N < len(p) else 0
def lg(x):
    b = x.bit_length()
    return log(x >> (b-60))+(b-60)*log(2) if b > 60 else log(x)

# ------------------------------------------------------------------ tilt and envelope
def qq(t): return 0. if t > 700 else 1/math.expm1(t)
def tilt(beta, L):
    if L-1-2*beta <= 1e-9*(1+beta): return 0.
    lo, hi = 0., 1.
    f = lambda t: ((L-1)/2-(L*L-1)/12*t if t*L < 1e-4 else qq(t)-L*qq(L*t))-beta
    while f(hi) > 0: hi *= 2
    for _ in range(200):
        m = (lo+hi)/2
        if f(m) > 0: lo = m
        else: hi = m
    return (lo+hi)/2
def logD(beta, L):
    if beta == 0: return 0.
    t = tilt(beta, L)
    return log(L) if t == 0 else beta*t+log(-math.expm1(-L*t))-log(-math.expm1(-t))
def xlx(x): return x*log(x) if x > 0 else 0.

def t_signs():
    print("Sections 5 and 6: the reductions and the two alternating sums (direct counts, small n)")
    worst = 0; bad = 0; cnt = 0
    for n, r, k in [(4, 3, 5), (5, 2, 5), (5, 3, 7), (6, 2, 6), (6, 4, 9), (6, 6, 6), (7, 3, 9)]:
        E = [direct(n, r*m+1, k*m) for m in range(n)]
        if [lattice(n, r*m+1, k*m) for m in range(n)] != E: bad += 1
        if [direct(n, r*m+1, (r*n-k)*m) for m in range(n)] != E: bad += 1            # symmetry
        h = [sum((-1)**i*comb(n, i)*E[m-i] for i in range(m+1)) for m in range(n)]
        for j in range(1, n-1):
            x = (sin(j*pi/n)/sin((j+.5)*pi/n))**(2*n); A = -log(x)
            v = (-1)**j*sum(c*(-x)**i for i, c in enumerate(h))/(1+x)**n; cnt += 1
            hh = min(j, n-j)
            if A > .5:
                s = (-1)**j*sum((-1)**m*lattice(n, r*m+1, k*m)*exp(-A*m) for m in range(int(60/A)+40)); worst = max(worst, abs(s/v-1))
            elif A < -.5:
                s = (-1)**(n-j)*sum((-1)**m*lattice(n, r*m-1, k*m-n)*exp(A*m) for m in range(1, int(-60/A)+40)); worst = max(worst, abs(s/v-1))
            if v <= 0: bad += 1
    test("Lemma [reduction], [sums]: symmetry, closed and interior counts", worst < 1e-6 and bad == 0, "%d values, relative difference at most %.1e" % (cnt, worst))
    rng = random.Random(5); low = 9.
    for _ in range(20000):                                 # terms m0..M, monotone outside h-1, h, h+1
        up = sorted(rng.random() for _ in range(rng.randrange(0, 6))); dn = sorted((rng.random() for _ in range(rng.randrange(1, 9))), reverse=True)
        t = up+[2*rng.random()]+dn; h = len(up)
        low = min(low, sum((-1)**(m-h)*v for m, v in enumerate(t))-(t[h]-(up[-1] if up else 0)-dn[0]))
    test("Lemma [criterion]", low > -1e-12, "20000 random sequences, least difference %.1e" % low)
    from flint import arb, ctx, fmpq
    def wrong(n, r, k):
        ctx.prec = 8*n+200; bad = 0; E = [lattice(n, r*m+1, k*m) for m in range(n)]
        hs = [sum((-1)**i*comb(n, i)*E[m-i] for i in range(m+1)) for m in range(n)]
        for j in range(1, n-1):
            x = (arb(fmpq(j, n)).sin_pi()/arb(fmpq(2*j+1, 2*n)).sin_pi())**(2*n); v = arb(0)
            for c in reversed(hs): v = v*(-x)+c
            bad += not v*(-1)**j > 0
        return bad
    L = [(101, 2, 101), (101, 3, 151), (101, 101, 101), (104, 7, 300)]
    test("Theorem at every j, exact counts", sum(wrong(*a) for a in L) == 0, "(n,r,k) = "+", ".join("(%d,%d,%d)" % a for a in L))
    c = wrong(101, 2, 50), wrong(104, 78, 78)
    control("the theorem without k >= n, at (101,2,50) and (104,78,78)", min(c) > 0, "%d of 99 and %d of 102 signs wrong" % c)

def t_envelope():
    print("Section 6: the envelope Delta(m)")
    w = [9.]*4; n = 0
    for eps in (1, -1):
        for b in [1, 1.01, 1.3, 2, 5, 40]:
            for a in [0, 1e-3, .1, 1, 10, 1000]:
                r = 2*b*(1+a)
                for m in [1, 1.2, 1.5, 2, 3, 5, 9, 30]:
                    if eps == -1 and b*m-1 <= 0: continue
                    for m2 in (m+.05, m+1, m+3):
                        g = lambda m: logD(b*m-(1-eps)/2, r*m+eps)
                        v = g(m2)-g(m)
                        if eps == 1: lo, hi = log((m2+.5)/(m+.5)), log(m2/m)
                        else: lo, hi = log(m2/m), (xlx(m2)-xlx(m2-1))-(xlx(m)-xlx(m-1))
                        i = 0 if eps == 1 else 2; n += 1
                        w[i] = min(w[i], (v-lo)/(hi-lo)); w[i+1] = min(w[i+1], (hi-v)/(hi-lo))
    test("Lemma [envelope]: both chains", min(w) > -1e-8, "%d cases; least relative room: closed %.1e, %.3f; interior %.4f, %.1e (0 is attained at b=1, r=2b and at b=1, r=infinity)" % (n, *w))
    u = [exp(logD(2*b, 5)-logD(b, 3)) for b in (.5, .75)]
    control("Lemma [envelope] (c) without b >= 1, at r = 2, m = 1, m' = 2", max(u) < 5/3, "quotient %.4f for b = 1/2 and %.4f for b = 3/4, bound %.4f" % (*u, 5/3))
    # control: r < 2b, so L < 2 beta+1 and the minimiser is negative
    def neg(b, r, m):
        beta, L = b*m, r*m+1
        f = lambda t: beta*t+log(math.expm1(-L*t)/math.expm1(-t))
        lo, hi = -9., -1e-9
        for _ in range(300):
            a, c = lo+(hi-lo)/3, hi-(hi-lo)/3
            if f(a) < f(c): hi = c
            else: lo = a
        return f((lo+hi)/2)
    v = neg(1, 1.3, 3)-neg(1, 1.3, 2)
    control("envelope lower bound without L >= 2 beta+1 (b=1, r=1.3)", v < log(3.5/2.5), "log ratio %.4f, bound %.4f" % (v, log(3.5/2.5)))

def t_local():
    print("Section 6: local probabilities")
    lo, hi, vl, vh, c = 9., 0., 9., 0., 0
    for n in (101, 102, 150, 400):
        for N in sorted({n, n+1, 2*n, 3*n+1, 7*n, 20*n}):
            beta = N/n
            for L in sorted({ceil(2*beta+1), ceil(2*beta+1)+1, ceil(3*beta)+2, ceil(6*beta)+2, 40*ceil(beta)}):
                t = tilt(beta, L); i = np.arange(L); p = np.exp(-t*i); p /= p.sum()
                v = float((p*i*i).sum()-(p*i).sum()**2); M = n*(L-1)+1
                ph = np.fft.fft(p, M); P = float((ph**n*np.exp(2j*np.pi*np.arange(M)*N/M)).sum().real/M)
                s = P*sqrt(v*n); c += 1
                lo, hi = min(lo, s), max(hi, s); vl, vh = min(vl, v/(beta*(beta+1))), max(vh, v/(beta*(beta+1)))
    test("Lemma [local]: .2418 <= P sigma sqrt(n) <= .405", cL <= lo and hi <= cU, "%d cases, values in [%.4f, %.4f]" % (c, lo, hi))
    test("Lemma [local]: 1/3 <= sigma^2/(beta(beta+1)) <= 1", vl > 1/3-1e-9 and vh < 1+1e-9, "values in [%.4f, %.4f]" % (vl, vh))
    w = -9
    for L in (2, 3, 4, 7, 20, 101):
        for t in (0., .01, .1, .5, 1, 3):
            i = np.arange(L); p = np.exp(-t*i); p /= p.sum(); v = (p*i*i).sum()-(p*i).sum()**2
            y = np.linspace(-pi, pi, 4001); ph = np.abs((p[None, :]*np.exp(1j*y[:, None]*i[None, :])).sum(1))**2
            w = max(w, (ph*(1+4*v*np.sin(y/2)**2)).max())
    test("Lemma [local]: |phi|^2 (1+4 sigma^2 sin^2(t/2)) <= 1", w < 1+1e-12, "largest value %.12f" % w)

def ratio_bounds(eps, n, h):
    y = pi/n; K = KK
    if eps == 1:
        ea = (sin(y*(h+.5))/sin(y*h))**2
        up = ((h+1)/h/ea)**n*K*sqrt(h/(h+2))
        dn = (1-1/(4*h*h))**n*K*h/(h-1) if h > 1 else .75**n*sqrt(2*n)/cL
    else:
        ea = (sin(y*h)/sin(y*(h-.5)))**2
        up = (exp(xlx(h+1)-2*xlx(h)+xlx(h-1))/ea)**n*K*h/(h+1)
        dn = (1-1/(4*(h-.5)**2))**n*K*sqrt(h/(h-2)) if h > 2 else max((8/9)**n*K*sqrt(6), (8/9)**n*sqrt(12*n)/cL)
    return up, dn, n*log(ea)

def t_endpoint():
    print("Section 6: neighbouring terms against exact counts (n = 101, 143, 144, 225)")
    cnt = 0; ok = mono = True; worst = (0,)
    for n in (101, 143, 144, 225):
        for r, k in corners(n):
            for eps in (1, -1):
                for h in range(1 if eps == 1 else 2, int(sqrt(n)/3)+1):
                    up, dn, a = ratio_bounds(eps, n, h); t = {}
                    for m in range(0 if eps == 1 else 1, h+4):
                        t[m] = lg(lattice(n, r*m+eps, k*m-(n if eps == -1 else 0)))-a*m
                    ru, rd = exp(t[h+1]-t[h]), exp(t[h-1]-t[h]); cnt += 1
                    ok &= ru <= up and rd <= dn
                    for m in t:
                        if m+1 in t and m+1 <= h-1: mono &= t[m+1] >= t[m]
                        if m+1 in t and m >= h+1: mono &= t[m+1] <= t[m]
                    worst = max(worst, (ru+rd, up+dn, n, k, r, eps, h))
    test("Lemma [ratios]: t_{h+1}/t_h and t_{h-1}/t_h below their bounds", ok, "%d cases; largest true sum %.3f with bound %.3f at n=%d k=%d r=%d eps=%d h=%d" % (cnt, *worst))
    test("Lemma [ratios]: terms monotone outside h-1,h,h+1", mono)
    f = lambda sp: max(sum(ratio_bounds(e, max(101, ceil((sp*h)**2)), h)[:2]) for e in (1, -1) for h in range(1 if e == 1 else 2, 60))
    test("endpoint sum with the split h <= sqrt(n)/3", f(3) < .85, "largest bound %.4f" % f(3))
    control("endpoint sum with the split h <= sqrt(n)/2.75 stays below 1", f(2.75) > 1, "largest bound %.4f" % f(2.75))

# ------------------------------------------------------------------ bulk
def t_exact():
    import mpmath as mp
    print("Section 7: the exact formula (n = 5, 6, 7; 30 digits)")
    mp.mp.dps = 30
    def polymul(a, b):
        c = [Fr(0)]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): c[i+j] += x*y
        return c
    e1 = e2 = mp.mpf(0); ok = True; p0 = 0
    for n, r, k, j, tau in [(5, 3, 7, 2, .3), (6, 2, 6, 1, 0.), (6, 4, 9, 4, .6), (7, 7, 7, 3, .5)]:
        d = n-1; a = mp.mpf(k)/r; rho = a/n; aq = Fr(k, r)
        x = (mp.sin(j*mp.pi/n)/mp.sin((j+mp.mpf(1)/2)*mp.pi/n))**(2*n); A = -mp.log(x)
        P = [Fr(0)]*(d+1); q = 0
        while q < aq:
            t = [Fr(1)]
            for i in range(1, d+1): t = polymul(t, [Fr(i)-aq, Fr(k-r*q)])
            for i, c in enumerate(t): P[i] += (-1)**q*comb(n, q)*c/factorial(d)
            q += 1
        E = [direct(n, r*m+1, k*m) for m in range(n)]
        ok &= all(sum(c*(Fr(m)+Fr(1, r))**i for i, c in enumerate(P)) == E[m] for m in range(n))
        h = [sum((-1)**i*comb(n, i)*E[m-i] for i in range(m+1)) for m in range(n)]
        S = sum(c*(-x)**i for i, c in enumerate(h))/(1+x)**n
        p = [mp.mpf(c.numerator)/c.denominator for c in P]; p0 = max(p0, abs(p[0]))
        wave = lambda om: mp.exp(mp.mpc(A, om)/r)*sum(p[i]*mp.factorial(i)*mp.mpc(A, om)**(-i-1) for i in range(1, n))
        s1 = p[0]/(1+x)+2*mp.nsum(lambda m: mp.re(wave(mp.pi*(2*m+1))), [0, mp.inf])
        e1 = max(e1, abs(s1/S-1))
        # Taylor coefficients of N by power series
        M = n; s = [mp.mpf(0) if i % 2 else 1/(mp.mpf(2)**i*mp.factorial(i+1)) for i in range(M+1)]
        inv = [mp.mpf(1)]+[mp.mpf(0)]*M
        for m in range(1, M+1): inv[m] = -sum(s[i]*inv[m-i] for i in range(1, m+1))
        mul = lambda u, v: [sum(u[i]*v[m-i] for i in range(m+1)) for m in range(M+1)]
        c = [(n*(mp.mpf(1)/2-rho))**i/mp.factorial(i) for i in range(M+1)]
        for _ in range(n): c = mul(c, inv)
        for om in (mp.pi, 3*mp.pi):
            z = mp.mpc(A, om)
            f = lambda y: mp.fprod(1/(1+(i/a-1)*mp.mpc(tau, y)) for i in range(n+1))*sum(c[i]*(mp.mpc(tau, y)*z/k)**i for i in range(n-1))
            v = mp.factorial(n)*mp.mpf(k)**d/a**n*mp.exp(z/r)*z**(-n)*mp.quad(f, [-mp.inf, -3, -1, 0, 1, 3, mp.inf])/(2*mp.pi)
            e2 = max(e2, abs(v/wave(om)-1))
    test("Lemma [shift]: E(m) = p(m+1/r), |p(0)| <= 1", ok and p0 <= 1, "largest |p(0)| %.3f" % float(p0))
    test("Proposition [exact]: sum over the frequencies", e1 < 1e-20, "relative error %.1e" % float(e1))
    test("Proposition [exact]: contour integral with K and T", e2 < 1e-20, "relative error %.1e" % float(e2))

def t_grid():
    print("Section 8: the grid and the function D")
    w = g = 0; bad = 0
    for n in list(range(101, 400))+[575, 576, 900, 1000, 4000, 40000]:
        hs = range(int(sqrt(n)/3)+1, n//2+1) if n < 500 else list(range(int(sqrt(n)/3)+1, int(sqrt(n)/3)+40))+[n//3, n//2]
        for h in hs:
            if 9*h*h <= n: continue
            for j in {h, n-h}:
                A = 2*n*log(sin((j+.5)*pi/n)/sin(j*pi/n)); phi = cmath.phase(complex(A, pi))
                e = abs(n*phi-(j+.25)*pi); bad += e > pi/(48*(h-.5)) or h < 4
                w = max(w, e); g = max(g, A*A/n)
    test("Lemma [grid]: |n phi-(j+1/4)pi| <= pi/(48(h-1/2)) <= pi/168", bad == 0 and w < pi/168, "largest %.5f, pi/168 = %.5f" % (w, pi/168))
    test("Lemma [grid]: A^2 <= 10.2 n", g <= cA, "largest A^2/n = %.5f" % g)
    Dh = lambda x: -log(sin(x/2)/(x/2)); D = lambda w: cmath.log((w/2)/cmath.sinh(w/2))
    random.seed(3); m1 = m2 = 9.; m3 = 0
    for _ in range(20000):
        a, b = random.uniform(-6, 6)*random.random(), random.uniform(.01, 2)
        m1 = min(m1, Dh(b)-D(complex(a, b)).real)
        w_ = cmath.rect(random.uniform(.02, 2), random.uniform(-pi, pi)); m2 = min(m2, Dh(abs(w_))-abs(D(w_)))
        w_ = cmath.rect(random.uniform(.05, .34), random.uniform(-pi, pi)); m3 = max(m3, abs(D(w_)+w_*w_/24)/abs(w_)**4)
    test("Lemma [D]: Re D(w) <= D^(|Im w|), |D(w)| <= D^(|w|), quartic remainder", m1 > -1e-12 and m2 > -1e-12 and m3 < .000348, "largest remainder constant %.7f" % m3)

def Dw(w): return cmath.log((w/2)/cmath.sinh(w/2)) if abs(w) > 1e-3 else -w*w/24
def Dp(w): return 1/w-.5/cmath.tanh(w/2) if abs(w) > 1e-3 else -w/12
def f_(rho, u): return u/(rho+np.sqrt(rho*rho+u*u))
def S_(r): return 1-2*r*r+2*r*sqrt(1+r*r)-2*r*math.asinh(1/r)
def Lam(r, y):
    f1 = sqrt(1+r*r)-r
    return .5*(np.log1p(f1*f1*y*y)-(2*r*y*y/(1+y*y))*(math.asinh(1/r)-2*np.arctan(y*f1)/y))
def Dh(x): return -np.log(np.sin(x/2)/(x/2))
def Dh2(x): return -1/x**2+1/(4*np.sin(x/2)**2)
class Case:
    """parameters of one bulk case; everything as defined in the text"""
    def __init__(s, n, r, k, j):
        s.n, s.r, s.k, s.j = n, r, k, j
        s.a = k/r; s.rho = s.a/n; s.al = .5-s.rho; s.b = k/n
        s.A = 2*n*log(sin((j+.5)*pi/n)/sin(j*pi/n)); s.z0 = complex(s.A, pi); s.u = np.arange(n+1)/n
        F = lambda t: float(s.xi_(t).sum())-(s.z0/s.b*(s.al+Dp(t*s.z0/k))).real
        lo, hi = 0., 1-1e-15; s.start = F(0.)
        if s.start <= 0: t = 0.
        else:
            for _ in range(200):
                m = (lo+hi)/2
                if F(m) > 0: lo = m
                else: hi = m
            t = (lo+hi)/2
        s.tau = t; s.xi = s.xi_(t); s.B = float((s.xi**2).sum()); s.w0 = t*s.z0/k
        s.mu = (s.z0/s.b*(s.al+Dp(s.w0))).real; s.p = (s.z0/s.b*(s.al+Dp(s.w0))).imag
        s.psi = pi*(s.rho+s.al*t)/s.b-(n*cmath.phase(s.z0)-j*pi)+n*Dw(s.w0).imag
    def xi_(s, t): return (s.u-s.rho)/(s.rho*(1-t)+s.u*t)
    def nodes(s, N=800):
        """y >= 0 up to x = 14, with weights: trapezoid rule in arcsinh(sqrt(B) y), so the narrow centre is resolved"""
        y0 = 1/sqrt(s.B); U = math.asinh(14*sqrt(101/s.n)/y0); u = np.linspace(0, U, N+1)
        w = y0*np.cosh(u)*U/N; w[0] /= 2; w[-1] /= 2
        return y0*np.sinh(u), w
    def logP(s, y):
        """log of the product of (1+i y xi_l)^(-1); at -y it is the conjugate"""
        l = np.zeros(len(y), complex)
        for v in s.xi: l -= np.log(1+1j*y*v)
        return l
    def L(s):
        y, w = s.nodes()
        return sqrt(s.B)*float((np.exp(s.logP(y)+1j*y*s.mu).real*w).sum())
def bulk_j(n):
    h = int(sqrt(n)/3)+1
    return sorted({h, h+1, h+3, n//4, n//2, (n+1)//2, 3*n//4, n-h-1, n-h})

def t_saddle():
    print("Sections 9 and 13: saddle point, sum of squares, central integral, phase")
    e = dict(start=9, res=0, B=0, mu=0, psi=0, p=-9, L=9, L2=0, l3=-9, Q=9e9, lQ=9e9, T3=0, q=0); c = 0
    for n in (101, 143, 150, 400):
        for r, k in corners(n):
            for j in bulk_j(n):
                s = Case(n, r, k, j); c += 1
                e['start'] = min(e['start'], s.start); e['res'] = max(e['res'], abs(float(s.xi.sum())-s.mu)/n)
                e['B'] = max(e['B'], sqrt(s.B)/n); e['mu'] = max(e['mu'], abs(s.mu)/n)
                e['psi'] = max(e['psi'], abs(s.psi)); e['p'] = max(e['p'], abs(s.p)-pi*s.al)
                z3 = complex(s.A, 3*pi); l = 1j*(z3/s.b*(s.al+Dp(s.tau*z3/k))-s.mu); e['l3'] = max(e['l3'], abs(l)-3*pi*s.al)
                if n < 200: v = s.L(); e['L'] = min(e['L'], v); e['L2'] = max(e['L2'], v)
                lQ = math.lgamma(n+1)+(n-1)*log(k)-n*log(s.a)+s.A/r-n*log(abs(s.z0))-float(np.log((s.rho*(1-s.tau)+s.u*s.tau)/s.rho).sum()) \
                    + n*(s.al*s.w0+Dw(s.w0)).real-log(pi*sqrt(s.B))
                e['lQ'] = min(e['lQ'], lQ); e['Q'] = min(e['Q'], lQ-(log(2*sqrt(2*pi*n)/(3*pi*n**3))-c0+n*log(1.96)))
                e['T3'] = max(e['T3'], (abs(s.z0)/abs(z3))**n*exp(n*(Dw(s.tau*z3/k)-Dw(s.w0)).real))
                for z, Rsq in ((s.z0, R1sq), (z3, R3sq)):          # q = n (D(w)-D(w_om)-(w-w_om) D'(w_om))
                    for x in (-4, -2, -1, -.3, .3, 1, 2, 4):
                        a, w = s.tau*z/k, complex(s.tau, x*sqrt(101/n))*z/k
                        e['q'] = max(e['q'], n*abs(Dw(w)-Dw(a)-(w-a)*Dp(a))/(50.5*Rsq*x*x*float(Dh2(sqrt(Rsq*(1+x*x))))))
    test("Lemma [saddle]: a saddle tau in [0,1) exists", e['start'] >= -1e-9 and e['res'] < 1e-6, "%d cases" % c)
    test("Lemma [saddle]: sqrt(B) <= 3n and |mu| <= .17 n", e['B'] <= 3 and e['mu'] <= .17, "largest %.3f and %.4f" % (e['B'], e['mu']))
    test("Lemma [phase]: |psi| <= .8877", e['psi'] <= psibar, "largest %.4f" % e['psi'])
    test("Lemma [phase]: |l_pi| <= pi alpha+.168 and |l_3pi| <= 3 pi alpha+.506", e['p'] <= pbar and e['l3'] <= lbar, "largest excess %.4f and %.4f" % (e['p'], e['l3']))
    test("Lemma [phase]: |Theta_3pi| <= .0257 and the remainders q below their bounds", e['T3'] <= w3 and e['q'] <= 1, "largest %.5f; largest ratio true/bound %.3f" % (e['T3'], e['q']))
    test("Lemma [constant]: Q above its lower bound and above 10^6", e['Q'] >= 0 and e['lQ'] > log(1e6), "least log(Q/bound) %.2f, least Q %.1e" % (e['Q'], exp(e['lQ'])))
    test("Lemma [central]: l >= .7601", e['L'] >= .7601, "values in [%.4f, %.4f]" % (e['L'], e['L2']))
    control("the phase stays below .80", e['psi'] > .80, "largest %.4f" % e['psi'])

def t_slopes():
    print("Section 10: ordered slopes and the decay of F")
    rng = np.random.default_rng(1); w = 9.; w2 = 9.; e1 = e2 = e3 = 9.; c = 0
    for n in (101, 102, 150, 401):
        for rho in [1/n, 1.5/n, .02, .1, .25, .37, .49, .5]+list(rng.uniform(1/n, .5, 6)):
            u = np.arange(n+1)/n; f = f_(rho, u)
            for tau in [0, .1, .5, .9, .99, .9999]+list(rng.random(4)):
                xi = (u-rho)/(rho*(1-tau)+u*tau); s = np.sort(np.abs(xi)); c += 1
                w = min(w, float((s-f).min())); w2 = min(w2, float((s-f_(rho/2, u)).min()))
                y = np.exp(rng.uniform(log(1e-3), log(20), 60)); B = (xi**2).sum()
                lF = -.5*np.log1p(np.outer(y*y, xi**2)).sum(1); nL = n*Lam(rho, y); f1 = f_(rho, 1.)
                lhs = .5*log(B)+lF
                e1 = min(e1, float((.5*np.log(y**-2+n*S_(rho))+.5*np.log1p((f1*y)**2)-nL-lhs).min()))
                e2 = min(e2, float((.5*log(n+1)-np.log(y)+.5*np.log1p((f1*y)**2)-nL-lhs).min()))
                e3 = min(e3, float((.5*np.log1p((f1*y)**2)-nL-lF).min()))
    test("Lemma [slopes]: i-th smallest slope >= f_rho(i/n)", w > -1e-12, "%d cases, least difference %.1e" % (c, w))
    control("Lemma [slopes] with f_{rho/2} in place of f_rho", w2 < -1e-3, "least difference %.4f" % w2)
    test("Lemma [decay]: the three bounds for |F|", min(e1, e2, e3) > -1e-9, "least logarithmic room %.4f, %.4f, %.4f" % (e1, e2, e3))
    m = 0; mm = 9.; g = 9.
    t, wt = np.polynomial.legendre.leggauss(400); uu = (t+1)/2; wt = wt/2
    for rho in (.01, .05, .1, .3, .5):
        for y in (.01, .3, 1, 5, 20.):
            m = max(m, abs(Lam(rho, y)-.5*float((wt*np.log1p(f_(rho, uu)**2*y*y)).sum())), abs(S_(rho)-float((wt*f_(rho, uu)**2).sum())))
            G = math.asinh(rho)+rho*math.asinh(1/rho)
            g = min(g, float(Lam(rho, y))-S_(rho)/2*log(1+y*y), G-(.5*log(1+y*y)-float(Lam(rho, y))))
            for n in (101, 150, 1000, 10**5): mm = min(mm, float(n*Lam(rho, y*sqrt(101/n))-101*Lam(rho, y)))
        for X in (.5, 3, 4, 16):
            for x in (1.01*X, 2*X, 7*X, 100*X): g = min(g, float(Lam(rho, x)-Lam(rho, X))-S_(rho)*X*X/(1+X*X)*log(x/X))
    test("Lemma [closed]: closed forms of S and Lambda", m < 1e-4, "largest difference from quadrature %.1e" % m)
    test("Lemma [closed]: scaling to n = 101, the bound with Gamma, the growth beyond X", mm > -1e-9 and g > -1e-12)

def t_exponent():
    print("Section 12: the exponent inequality, with the true n, A, w")
    rng = random.Random(2); w = 9.; ctrl = 9.; c = 0; wt = 9.
    for n in (101, 102, 143, 200, 1000, 10**4, 10**6):
        for _ in range(4000):
            lam = sqrt(cA/n)*rng.choice([0, 1, 1, rng.random()])
            M = int((2*n/pi+1)/2); m = 5+2*rng.choice([0, 0, 1, rng.randrange(0, max(1, M-3)), int(rng.random()**3*max(1, M-3))])
            om = m*pi; t = om/n
            if lam*lam+t*t > 4: continue
            Y = sqrt(4/(lam*lam+t*t)-1); rho = rng.choice([1/n, .5, .08, rng.uniform(1/n, .5)])
            for y in [Y, 0., Y*rng.random(), min(Y, 1.5*t*rng.random()*4), Y*rng.random()**3]:
                if y < 1e-6: L = 0.
                else: L = float(Lam(rho, y))
                W = .5*log((lam*lam*n*n+om*om)/(lam*lam*n*n+pi*pi)); c += 1
                v = (W-(.5-rho)*t*y-float(Dh(t+lam*y))+.6*L)/t
                w = min(w, v)
            # tails of the waves pi and 3 pi
            t = rng.choice([1, 3])*pi/n; Y = sqrt(4/(lam*lam+t*t)-1); y0 = 4*sqrt(101/n)
            y = y0+(Y-y0)*rng.random()**rng.choice([1, 4])
            wt = min(wt, .6*float(Lam(rho, y))-(.5-rho)*t*y-float(Dh(t+lam*y)))
    test("Lemma [exponent]: rate at least .55", w >= .55, "%d points; least rate %.4f" % (c, w))
    control("the rate .65 would also hold", w < .65, "least rate %.4f" % w)
    test("Lemma [exponent], second part: waves pi and 3 pi beyond |x| = 4", wt > 0, "least room %.4f" % wt)

def bulk_integrals(rho, rho2=None):
    """I_s, I_c, I_q, I_3 with the weight for rho' = rho2 (default rho), and J_rho; midpoint rule"""
    if rho2 is None: rho2 = rho
    al = .5-rho; f1 = sqrt(1+rho*rho)-rho; S = S_(rho); f2 = sqrt(1+rho2*rho2)-rho2; S2 = S_(rho2); N = 20000
    x = (np.arange(N)+.5)*4/N; dx = 4/N
    w = np.sqrt(x**-2+101*S2)*np.sqrt(1+(f2*x)**2)*np.exp(-101*Lam(rho2, x)); p, l3 = pi*al+pbar, 3*pi*al+lbar
    q1 = 50.5*R1sq*Dh2(np.sqrt(R1sq*(1+x*x)))*x*x; q3 = 50.5*R3sq*Dh2(np.sqrt(R3sq*(1+x*x)))*x*x
    I = lambda f: float(f.sum())*dx
    X = (np.arange(N)+.5)*30/N
    J = float((np.sqrt(1+101*S*X**2)*np.sqrt(1+(f1*X)**2)*np.exp(-101*th*Lam(rho, X))).sum())*30/N
    return I(w*np.sinh(p*x)), I(w*(np.cosh(p*x)-1)), I(w*np.cosh(p*x)*np.expm1(q1)), I(w*(np.sinh(l3*x)+np.cosh(l3*x)*np.expm1(q3))), J

def right_side(rho, rho2, ps=psibar):
    """the right side of (14.1) with l = .7601; the terms with U_3, U and 10^-6 are below 2e-5 and left out"""
    Is, Ic, Iq, I3, J = bulk_integrals(rho, rho2)
    return cos(ps)*(.7601-Ic)-sin(ps)*Is-Iq-w3*(.7601+I3)-.0003*.7601-.0123*J

def t_final():
    print("Section 14: the right side of (14.1) by ordinary quadrature, rho' = right end of the cell")
    v = []; c = 9.
    for i in range(40):
        for t in (0., .5, 1.):
            rho = max((i+t)/80, 1e-6); v.append((right_side(rho, (i+1)/80), rho)); c = min(c, right_side(rho, (i+1)/80, 1.1))
    m = min(v)
    test("(14.1): at least the certified .1258 in all 40 cells", m[0] >= .1258, "least value %.4f at rho = %.4f" % m)
    control("(14.1) would still be positive with the phase bound 1.1 in place of .8877", c < 0, "least value %.4f" % c)

def t_waves(ns=(101, 143, 150)):
    from flint import arb, acb, ctx, fmpq, fmpq_poly
    print("Sections 13 and 14: the true terms V_w (exact polynomial p, ball arithmetic) against the bounds of the text")
    e = dict(m=9., t=0., h=1e300, f=9., s=9., id=0., c=9.); cnt = 0; bad = 0; quarter = 0
    for n in ns:
        d = n-1; ctx.prec = 8*n+200; fact = [factorial(i) for i in range(n+1)]
        for r, k in corners(n):
            P = fmpq_poly([0]); q = 0
            while q*r < k:
                t = fmpq_poly([1])
                for i in range(1, n): t *= fmpq_poly([fmpq(i)-fmpq(k, r), k-r*q])
                P += t*((-1)**q*comb(n, q)); q += 1
            pc = [c/fact[d] for c in P.coeffs()]; pc += [fmpq(0)]*(n-len(pc))
            E = [lattice(n, r*m+1, k*m) for m in range(n)]
            hs = [sum((-1)**i*comb(n, i)*E[m-i] for i in range(m+1)) for m in range(n)]
            Es, Ec, Eq, E3, J = bulk_integrals(k/r/n)
            for j in bulk_j(n):
                x = (arb(fmpq(j, n)).sin_pi()/arb(fmpq(2*j+1, 2*n)).sin_pi())**(2*n); A = -x.log(); s = Case(n, r, k, j); L = s.L(); cnt += 1
                v = arb(0)
                for c in reversed(hs): v = v*(-x)+c
                v = v*(-1)**j/(1+x)**n; bad += not v > 0
                xq = (arb(fmpq(j, n)).sin_pi()/arb(fmpq(4*j+1, 4*n)).sin_pi())**(2*n); vq = arb(0)
                for c in reversed(hs): vq = vq*(-xq)+c
                quarter += not vq*(-1)**j > 0
                lQ = lg(fact[n])+d*log(k)-n*log(s.a)+s.A/r-n*log(abs(s.z0))-float(np.log((s.rho*(1-s.tau)+s.u*s.tau)/s.rho).sum()) \
                    + n*(s.al*s.w0+Dw(s.w0)).real-log(pi*sqrt(s.B))
                Q = arb(lQ).exp(); wv = []
                for m in (1, 3, 5, 7, 9, 11, 13):
                    z = acb(A, m*arb.pi()); w = 1/z; S = acb(0); wp = w
                    for i in range(1, n): wp = wp*w; S += wp*arb(pc[i])*fact[i]
                    val = S*(z/r).exp()/Q; wv.append((float(val.real)*(-1)**j, float(abs(val))))
                sv = float(v/(2*Q)); part = sum(a for a, b in wv)+(-1)**j*float(arb(pc[0])/(1+x)/(2*Q))
                e['id'] = max(e['id'], abs(sv/part-1))
                e['m'] = min(e['m'], wv[0][0]-(cos(psibar)*(L-Ec)-sin(psibar)*Es-Eq))
                e['t'] = max(e['t'], wv[1][1]/(w3*(L+E3)))
                for i, m in enumerate((5, 7, 9, 11, 13)):
                    e['h'] = min(e['h'], exp(c0-c1*m*pi)*(L+cder*sqrt(1030.2+(m*pi)**2)*J)/wv[i+2][1])
                fin = right_side(k/r/n, k/r/n)
                e['f'] = min(e['f'], fin); e['s'] = min(e['s'], sv); e['c'] = min(e['c'], sv-fin)
    test("Theorem: the signs themselves, exact counts", bad == 0, "%d values (n,r,k,j)" % cnt)
    test("(9.2): S/(2Q) is the sum of the terms Re V_w and the constant term", e['id'] < 1e-6, "relative difference %.1e with seven terms" % e['id'])
    test("Lemma [wave 1]: Re V_pi above its bound (with the true l)", e['m'] >= 0, "least difference %.3f" % e['m'])
    test("Lemma [wave 3]: |V_3pi| below its bound", e['t'] <= 1, "largest ratio true/bound %.3f" % e['t'])
    test("Lemma [wave 5]: |V_w| for w = 5 pi to 13 pi below their bounds", e['h'] >= 1, "least ratio bound/true %.3g" % e['h'])
    test("(14.1): signed value above the final bound", e['c'] > 0 and e['f'] > .12, "final bound at least %.4f, true signed value at least %.4f" % (e['f'], e['s']))
    control("the theorem with the offset 1/4 in place of 1/2 in the grid", quarter > 0, "%d of %d signs wrong" % (quarter, cnt))

def t_large(ns=(101, 1000, 6000)):
    print("Section 13 at larger n: V_w^N by quadrature from its definition (n = %s)" % ", ".join(map(str, ns)))
    vD = lambda w: np.log((w/2)/np.sinh(w/2))
    e = dict(m=9., t=0., h=0., s=9., c=9., q=0.); cnt = 0
    for n in ns:
        h = int(sqrt(n)/3)+1
        for r, k in [(2, n), (n, n), (4, 2*n), (6*n, 6*n)]:
            for j in (h, n//2, n-h):
                s = Case(n, r, k, j); cnt += 1; Is, Ic, Iq, I3, J = bulk_integrals(s.rho); res = []
                for N in (700, 1400):                      # two step sizes, to see the quadrature error
                    y, wt = s.nodes(N); lP = s.logP(y); v = [sqrt(s.B)*float((np.exp(lP+1j*y*s.mu).real*wt).sum())]
                    for m in (1, 3, 5):
                        om = m*pi; z = complex(s.A, om); In = y <= sqrt(4/((s.A**2+om*om)/n**2)-1); g = 0
                        c = -n*(s.al*s.w0+Dw(s.w0)).real+1j*(om/r+pi*j)+n*(log(abs(s.z0))-cmath.log(z))
                        for sg in (1, -1):
                            w = (s.tau+1j*sg*y)*z/k; w = np.where(In & (np.abs(w) > 1e-9), w, 1e-9)
                            g = g+np.where(In, np.exp((lP if sg == 1 else lP.conj())+n*(s.al*w+vD(w))+c), 0)
                        v.append(sqrt(s.B)/2*complex((g*wt).sum()))
                    res.append(v)
                L, v1, v3, v5 = v; e['q'] = max(e['q'], *(abs(a-b) for a, b in zip(*res)))
                e['m'] = min(e['m'], v1.real-(cos(psibar)*(L-Ic)-sin(psibar)*Is-Iq)); e['t'] = max(e['t'], abs(v3)/(w3*(L+I3)))
                e['h'] = max(e['h'], abs(v5)/(exp(c0-c1*5*pi)*(L+cder*sqrt(1030.2+25*pi**2)*J)))
                tot = v1.real-abs(v3)-abs(v5); e['s'] = min(e['s'], tot); e['c'] = min(e['c'], tot-right_side(s.rho, s.rho))
    test("Lemma [wave 1]: Re V_pi^N above its bound", e['m'] >= 0, "%d cases, least difference %.3f; quadrature error about %.0e" % (cnt, e['m'], e['q']))
    test("Lemma [wave 3]: |V_3pi^N| below its bound", e['t'] <= 1, "largest ratio true/bound %.3f" % e['t'])
    test("Lemma [wave 5]: |V_5pi^N| below its bound", e['h'] <= 1, "largest ratio true/bound %.2g" % e['h'])
    test("(14.1): Re V_pi^N-|V_3pi^N|-|V_5pi^N| above the final bound", e['c'] > 0 and e['q'] < 1e-3, "least value %.4f, least difference %.4f" % (e['s'], e['c']))

def t_trunc():
    import mpmath as mp
    print("Section 11: replacing T by N at n = 101 (180 digits)")
    mp.mp.dps = 180; n = 101; M = n+60
    half = [mp.mpf(0) if i % 2 else 1/(mp.mpf(2)**i*mp.factorial(i+1)) for i in range(M+1)]
    # coefficients of (x/2/sinh(x/2))^n by the power recurrence  f = s^{-n}:  s f' = -n s' f
    f = [mp.mpf(1)]+[mp.mpf(0)]*M
    for m in range(1, M+1): f[m] = -sum((n*i+(m-i))*half[i]*f[m-i] for i in range(1, m+1))/m
    rng = random.Random(4); w1 = w2 = mp.mpf(0); tot = mp.mpf(0)
    for r, k in [(2, 101), (5, 104), (101, 101)]:
        rho = mp.mpf(k)/r/n; al = mp.mpf(1)/2-rho; g = [(n*al)**i/mp.factorial(i) for i in range(M+1)]
        c = [sum(f[i]*g[m-i] for i in range(m+1)) for m in range(n-1)]
        N2 = (mp.exp(2*al)/mp.sin(1))**n
        T = lambda w: mp.polyval(c[::-1], w); N = lambda w: mp.exp(n*al*w)*((w/2)/mp.sinh(w/2))**n
        for _ in range(60):
            w = mp.rect(mp.mpf(rng.uniform(.2, 2)), rng.uniform(-3.14, 3.14)); w1 = max(w1, abs(N(w)-T(w))/(N2*(abs(w)/2)**(n-1)))
            w = mp.rect(mp.mpf(rng.uniform(2, 9)), rng.uniform(-3.14, 3.14)); w2 = max(w2, abs(T(w))/(N2*(abs(w)/2)**(n-2)))
        # the integrated error of the wave pi, both parts, at one j on each side
        for j in (4, 97):
            s = Case(n, r, k, j); zz = mp.mpc(s.A, mp.pi)
            y = np.concatenate([np.linspace(0, 6, 121), np.exp(np.linspace(log(6), log(1e4), 80))[1:]]); val = []
            for t in y:
                W = mp.mpc(s.tau, t)*zz/k; vb = sqrt((1+t*t)*(s.A**2+pi**2))/n
                er = abs(N(W)-T(W)) if vb <= 2 else abs(T(W))
                val.append(float(er/abs(N(s.tau*zz/k)))*sqrt(s.B)*float(np.exp(-.5*np.log1p((s.xi*t)**2).sum())))
            I = float(sum((val[i]+val[i+1])/2*(y[i+1]-y[i]) for i in range(len(y)-1))); tot = max(tot, I)
    test("Lemma [truncation]: |N-T| on |w| <= 2 and |T| on |w| > 2", w1 <= 1 and w2 <= 1, "largest ratios true/bound %.2e, %.2e" % (float(w1), float(w2)))
    test("Lemma [truncation]: integrated error of the wave pi below 1e-6", tot < 1e-6, "largest %.1e" % float(tot))

def t_certificate():
    import io, contextlib, verify
    print("Section 15: verify.py must stop when a constant is replaced by a false one")
    def stops(part, name, value):
        old = getattr(verify, name); setattr(verify, name, value); out = io.StringIO()
        try:
            with contextlib.redirect_stdout(out): getattr(verify, part)()
            return False, "it did not stop"
        except SystemExit:
            return True, "stopped at: "+[l for l in out.getvalue().splitlines() if l.startswith("FAILED")][0][7:60]
        finally: setattr(verify, name, old)
    control("verify.py exponent with the rate .62 in place of .55", *stops("exponent", "c1", verify.q(62, 100)))
    control("verify.py integrals with the phase bound 1.1 in place of .8877", *stops("integrals", "psibar", verify.q(11, 10)))
    control("verify.py constants with A^2 <= 10 n in place of 10.2 n", *stops("constants", "cA", verify.q(10)))

PARTS = dict(signs=t_signs, envelope=t_envelope, local=t_local, endpoint=t_endpoint, exact=t_exact, grid=t_grid, saddle=t_saddle,
             slopes=t_slopes, exponent=t_exponent, trunc=t_trunc, final=t_final, waves=t_waves, large=t_large, certificate=t_certificate)
if __name__ == "__main__":
    for nm in sys.argv[1:] or PARTS:
        t = time.process_time(); PARTS[nm](); print("  (%s: %.0f s of processor time)" % (nm, time.process_time()-t), flush=True)
    print("RESULT: %s" % ("all tests pass and all controls fail as they should" if NFAIL[0] == 0 else "%d PROBLEMS" % NFAIL[0]))
