#!/usr/bin/env python3
"""Certified numerical steps of Sections 5 to 15 of "One interlacer for every equal-cap slice" (n >= 101).

Ball arithmetic: Arb through python-flint.  Run with
    /usr/bin/python3 -B verify.py            all parts, less than half a minute
    /usr/bin/python3 -B verify.py constants  one part (constants, endpoint, exponent, integrals)

Every comparison below is a comparison of balls and is True only if it holds for all numbers in
the balls.  A failed comparison stops the program.  Floating-point numbers occur only as exact
dyadic end points of cells, for the choice of cuts, and in the printing.  The label in brackets is
the name of the lemma of the paper that uses the inequality.  Nothing here is a proof by itself: the
monotonicity statements that turn a cell into one evaluation are proved in the text.
"""
import sys, time
from flint import arb, fmpq, ctx
ctx.prec = 128

def q(a, b=1):
    return arb(fmpq(a, b))

one = arb(1)
pi = arb.pi()
e = one.exp()

# ---- the constants of the text ------------------------------------------------------------------
cA = q(102, 10)            # A^2 <= cA * n
lam1 = (cA/101).sqrt()     # |A|/n <= lam1*sqrt(101/n)
R1sq = (cA*101+pi**2)/101**2        # (A^2+pi^2)/n^2 <= R1sq
R3sq = (cA*101+9*pi**2)/101**2      # (A^2+9 pi^2)/n^2 <= R3sq
c0 = q(426, 1000)           # n |Re D(w_0)| <= c0
psibar = q(8877, 10000)     # |psi| <= psibar
pbar = q(168, 1000)        # |l_pi|  <= pi*alpha + pbar
lbar = q(506, 1000)        # |l_3pi| <= 3*pi*alpha + lbar
w3 = q(257, 10000)         # |Theta_3pi| <= w3
cder = q(121, 100)         # |X_w'| <= cder*|z_w|*|X_w|
c1 = q(55, 100)            # the rate in Lemma "exponent"
th = q(4, 10)              # the share of Lambda kept for integration
Lmin = q(7601, 10000)      # lower bound for l
cU, cL, KK = q(405, 1000), q(2418, 10000), q(2902, 1000)
t5 = 5*pi/101

COUNT = [0]
def check(label, ok, value=None, bound=None):
    COUNT[0] += 1
    if ok is not True:
        print("FAILED "+label+("" if value is None else "   [%s vs %s]" % (value.str(8, radius=False), bound.str(8, radius=False))))
        sys.exit(1)
    s = "  ok  " + label
    if value is not None:
        s += "   [%s vs %s]" % (value.str(8, radius=False), bound.str(8, radius=False))
    print(s, flush=True)

def le(label, value, bound):
    check(label, value < bound, value, bound)

# ---- the functions of the text ------------------------------------------------------------------
def Dm(x):                 # D^(x) = -log( sin(x/2)/(x/2) )
    return -((x/2).sin()/(x/2)).log()
def Dm1(x):
    return 1/x-(x/2).cos()/(x/2).sin()/2
def Dm2(x):
    return -1/(x*x)+1/(4*(x/2).sin()**2)
def f1(r):
    return (1+r*r).sqrt()-r
def S(r):                  # r > 0
    return 1-2*r*r+2*r*(1+r*r).sqrt()-2*r*(1/r).asinh()
def Lam(r, y):             # r > 0, y > 0
    y2 = y*y
    F = f1(r)
    return ((1+F*F*y2).log()-(2*r*y2/(1+y2))*((1/r).asinh()-2*(y*F).atan()/y))/2

# =================================================================================================
def constants():
    print("PART 1. Constants")
    n0 = arb(101)
    # local probabilities (Lemma "local"), sigma^2 >= 2/3, n >= 101
    s2 = q(2, 3)
    lo = (2*pi*e).rsqrt()*(1+1/(12*n0*s2)).rsqrt()
    le("[local] lower constant: .2418 < (2 pi e)^(-1/2) (1+1/(12 n s^2))^(-1/2)", cL, lo)
    up = (2*pi).rsqrt()*(n0/(n0-2)).sqrt()*(1+(q(6189, 10000)/(4*s2*(n0-3)))) \
        + q(2, 3)*(s2*n0).sqrt()*(1+s2)**(-n0/2)
    le("[local] (1-v)^(-1/2) <= 1+.6189 v on [0,1/4]: the chord at v = 1/4", 2/arb(3).sqrt(), 1+q(6189, 10000)/4)
    le("[local] upper constant < .405", up, cU)
    le("[local] K = sqrt(3)*.405/.2418 < 2.902", arb(3).sqrt()*cU/cL, KK)
    # the grid
    le("[grid] A^2/n, h = 4, n <= 143", 4*143*(q(8, 7).log())**2, cA)
    le("[grid] A^2/n, h >= 5", 900*(q(10, 9).log())**2, cA)
    # Taylor constants of D on |w| <= .34, which contains R1 and R3
    X = q(34, 100)
    le("[D], [phase] R_1 < R_3 < .34", R3sq.sqrt(), X)
    le("[D] (D^(x)-x^2/24)/x^4 at .34", (Dm(X)-X*X/24)/X**4, q(348, 10**6))
    le("[D] (D^'(x)-x/12)/x^3 at .34", (Dm1(X)-X/12)/X**3, q(1393, 10**6))
    nR4 = 101*R1sq**2           # n (|z|/n)^4 <= nR4,  n (|z_3pi|/n)^4 <= nR34
    nR34 = 101*R3sq**2
    k4, k3 = q(348, 10**6), q(1393, 10**6)
    le("[D] c0: 10.2/24 + remainder < .426", cA/24+k4*nR4, c0)
    le("[phase] pi/4 + pi/168 + pi lam1/12 + remainder < .8877", pi/4+pi/168+pi*lam1/12+k4*nR4, psibar)
    le("[phase] psibar < pi/2", psibar, pi/2)
    le("[phase] coefficient l_pi: pi lam1/6 + remainder < .168", pi*lam1/6+k3*nR4, pbar)
    W3 = (1+8*pi**2/(cA*101+pi**2))**(-n0/2)
    a3 = (pi**2/(3*n0)+k4*(nR34+nR4)).exp()
    le("[phase] |Theta_3pi| < .0257", W3*a3, w3)
    le("[wave 3] (|z|/|z_3pi|)^n e^c0 < .04", W3*c0.exp(), q(4, 100))
    re3 = 3*pi*lam1/6+k3*nR34
    im3 = 8*pi**2/(12*n0)+k3*(nR34+nR4)
    le("[phase] coefficient l_3pi: g1 + g2^2/(2 g1) < .506", re3+im3**2/(2*re3), lbar)
    le("[wave 5] 1 + D^'(2) + D^'(R_1) < 1.21", 1+Dm1(arb(2))+Dm1(R1sq.sqrt()), cder)
    le("[central] .7601 < sqrt(pi/(2e))", Lmin, (pi/(2*e)).sqrt())
    le("[waves] 17 R_3^2 < 4, so |x| <= 4 gives |w| <= 2", 17*R3sq, arb(4))
    le("[wave 5] 1/4 + lam1^2 < 2/5, so Y_w >= 3 for w <= n/2", lam1**2+q(1, 4), q(4, 10))
    # sum of the squares of the slopes
    m = (q(1, 2)+Dm1(R1sq.sqrt()))*R1sq.sqrt()
    le("[saddle] |mu| <= .17 n", m, q(17, 100))
    le("[saddle] tau >= 1/2: 4/n + 2.17^2 < 9", 4/n0+q(217, 100)**2, arb(9))
    le("[saddle] tau < 1/2: (2n+4)/n^2 + (1.17+2/n)^2 < 9", (2*n0+4)/n0**2+(q(117, 100)+2/n0)**2, arb(9))
    # truncation of the Taylor series
    mu = 2+lam1
    base = (1+lam1/2+(1/mu.sinh()).asinh()).exp()/one.sin()*R1sq.sqrt()/2
    le("[truncation] base < .74", base, q(74, 100))
    tr = n0**2/2*c0.exp()*q(74, 100)**101*(q(302, 100)+(n0+1).sqrt()*(2*n0+1).log())
    le("[truncation] total truncation error at n = 101", tr, q(1, 10**6))
    le("[truncation] 3 e^(1/(2n)) < 3.02", 3*(1/(2*n0)).exp(), q(302, 100))
    le("[truncation] log(2n+3)/log(2n+1) at n = 101", arb(205).log()/arb(203).log(), q(101, 100))
    le("[truncation] ratio of consecutive n: (102/101)^3*.74*1.01", q(102, 101)**3*q(74, 100)*q(101, 100), one)
    # the constant term
    g = 2*(-lam1/2).exp()/(e*R1sq.sqrt())
    le("[constant] base > 1.96", q(196, 100), g)
    Qlow = (2*pi*n0).sqrt()*2*(-c0).exp()/(3*pi*n0**3)*q(196, 100)**101
    le("[constant] the lower bound for Q at n = 101 is above 10^6", arb(10**6), Qlow)
    le("[constant] ratio of consecutive n: (102/101)^3/1.96", q(102, 101)**3/q(196, 100), one)
    # the sums over the waves from 5 pi on
    r = (-2*pi*c1).exp()
    G0 = (-5*pi*c1).exp()/(1-r)
    G1 = (-5*pi*c1).exp()*(cA*101+25*pi**2).sqrt()/(1-q(7, 5)*r)
    G2 = 6*17*pi*(-17*pi*c1).exp()/(1-q(19, 17)*r)
    le("[wave 5] e^c0 * sum of e^(-c1 w)", c0.exp()*G0, q(3, 10**4))
    le("[wave 5] 1.21 e^c0 * sum of e^(-c1 w) sqrt(1030.2+w^2)", cder*c0.exp()*G1, q(123, 10**4))
    le("[wave 5] e^c0 * sum over w >= 17 pi of 6 w e^(-c1 w)", c0.exp()*G2, q(1, 10**9))
    le("[wave 5] the first odd multiple of pi above 101/2 is at least 17 pi", 15*pi, q(101, 2))
    le("[final] 1 + e^c0 + .0257 + .04 < 2.6", 1+c0.exp()+w3+q(4, 100), q(26, 10))

# =================================================================================================
def endpoint():
    print("PART 2. Endpoint region: h <= sqrt(n)/3, that is n >= N(h) = max(101, 9 h^2)")
    K = KK
    def xlx(m):
        return m*arb(m).log() if m > 0 else arb(0)
    for eps in (1, -1):
        for h in range(1 if eps == 1 else 2, 10):
            n = max(101, 9*h*h)
            y = pi/n
            H = arb(h)
            if eps == 1:
                ea = ((H+q(1, 2))*y).sin()**2/(H*y).sin()**2       # e^{a/n} at n = N(h)
                b_up = (H+1)/H/ea
                up = b_up**n*K*(H/(H+2)).sqrt()
                dn = (1-1/(4*H*H))**n*K*H/(H-1) if h > 1 else q(3, 4)**n*arb(2*n).sqrt()/cL
                b_out = (H+2)/(H+1)/ea
            else:
                ea = (H*y).sin()**2/((H-q(1, 2))*y).sin()**2
                b_up = (xlx(h+1)-2*xlx(h)+xlx(h-1)).exp()/ea
                up = b_up**n*K*H/(H+1)
                if h > 2:
                    dn = (1-1/(4*(H-q(1, 2))**2))**n*K*(H/(H-2)).sqrt()
                else:
                    x1, x2 = q(8, 9)**n*K*arb(6).sqrt(), q(8, 9)**n*arb(12*n).sqrt()/cL
                    dn = x1+x2                       # an upper bound for the maximum
                b_out = ((H+2)/H).sqrt()/ea
            check("[ratios] eps=%+d h=%d n=%d: brackets < 1" % (eps, h, n), b_up < 1 and b_out < 1)
            le("[ratios] eps=%+d h=%d: t_{m+1}/t_m for m >= h+1" % (eps, h), b_out**n*K, one)
            le("[ratios] eps=%+d h=%d: (t_{h+1}+t_{h-1})/t_h" % (eps, h), up+dn, q(85, 100))
    # h >= 10
    H = arb(10)
    x2 = q(21, 2)*pi/900
    g = (1/x2-x2.cos()/x2.sin())/x2
    corr = (H+q(1, 4))*pi**2*g/(9*H*H)
    le("[ratios] sine correction for h >= 10", corr, q(375, 10000))
    corr = q(375, 10000)
    up = (-q(9, 4)*(H/(H+q(1, 2)))**2+corr).exp()*K
    dn = (-q(9, 4)).exp()*K*H/(H-1)
    le("[ratios] eps=+1, all h >= 10", up+dn, q(85, 100))
    up = (-q(9, 4)+3/(4*H)+q(6, 10)/H**3/(1-1/H**2)+corr).exp()*K
    dn = (-q(9, 4)).exp()*K*(H/(H-2)).sqrt()
    le("[ratios] eps=-1, all h >= 10", up+dn, q(85, 100))
    le("[ratios] eps=+1, h >= 10, m >= h+1", (-q(9, 4)*H*H*(5*H+1)/((H+1)*(H+q(1, 2))**2)+corr).exp()*K, one)
    le("[ratios] eps=-1, h >= 10, m >= h+1", (-q(45, 4)*(1-1/H)+corr).exp()*K, one)
    le("[ratios] m <= h-1, m >= 2 or 3", (-q(45, 4)).exp()*2*K, one)
    n = 101
    le("[ratios] eps=+1, m = 1: t_0/t_1", (q(25, 16)/3)**n*arb(2*n).sqrt()/cL, one)
    le("[ratios] eps=-1, m = 2: t_1/t_2, b >= 2", q(18, 25)**n*K*arb(6).sqrt(), one)
    le("[ratios] eps=-1, m = 2: t_1/t_2, b < 2", q(18, 25)**n*arb(12*n).sqrt()/cL, one)

# =================================================================================================
def exponent():
    print("PART 3. Lemma \"exponent\": the inequalities (12.1), (12.2), (12.3)")
    c6 = 1-th
    D2v = Dm(arb(2))
    def cap(v):
        return Dm(v) if v < 2 else D2v
    cache = {}
    def La(r, y):
        if y == 0:
            return arb(0)
        if (r, y) not in cache:
            cache[(r, y)] = Lam(arb(r), arb(y))
        return cache[(r, y)]
    def Omega(t):
        return (1+((101*arb(t))**2-pi**2)/(cA*101+pi**2)).log()/2
    # (12.1) boxes [t1,t2] x [y1,y2] x [r1,r2]
    def ub(b):
        t1, t2, y1, y2, r1, r2 = b
        T, Y = arb(t2), arb(y2)
        return (q(1, 2)-arb(r1))*T*Y+cap(T+lam1*Y)+c1*T-c6*La(r2, y1)-Omega(t1)
    T0 = 0.1555
    check("(12.1) .1555 < t_5 and 12.9 > sqrt(4/.1555^2-1)", arb(T0) < t5 and (1+arb(12.9)**2)*arb(T0)**2 > 4)
    stack = [(T0, 2.0, 0.0, 12.9, 0.0, 0.5)]
    done = out = 0
    while stack:
        b = stack.pop()
        t1, t2, y1, y2, r1, r2 = b
        if (1+arb(y1)**2)*arb(t1)**2 > 4:
            out += 1
            continue
        if ub(b) < 0:
            done += 1
            continue
        if done > 400000 or t2-t1+y2-y1+r2-r1 < 1e-7:
            check("(12.1) at t = %.4f, y = %.4f, rho = %.4f" % (t1, y1, r1), False)
        best = None
        for i in range(3):
            lo, hi = b[2*i], b[2*i+1]
            m = (lo+hi)/2
            B1, B2 = list(b), list(b)
            B1[2*i+1] = m
            B2[2*i] = m
            v = max(float(ub(B1).mid()), float(ub(B2).mid()))      # only chooses the direction of the cut
            if best is None or v < best[0]:
                best = (v, tuple(B1), tuple(B2))
        stack += [best[1], best[2]]
    print("  ok  (12.1) %d boxes certified, %d boxes outside y^2 <= 4/t^2-1" % (done, out))
    COUNT[0] += done
    # (12.2) 1 <= y <= 12.9, t = t_5
    stack = [(1.0, 12.9, 0.0, 0.5)]
    done = 0
    while stack:
        y1, y2, r1, r2 = b = stack.pop()
        v = (q(1, 2)-arb(r1))*t5*arb(y2)+cap(t5+lam1*arb(y2))-c6*La(r2, y1)
        if v < 0:
            done += 1
            continue
        if y2-y1+r2-r1 < 1e-7:
            check("(12.2) at y = %.4f, rho = %.4f" % (y1, r1), False)
        ym, rm = (y1+y2)/2, (r1+r2)/2
        stack += [(y1, ym, r1, r2), (ym, y2, r1, r2)] if (y2-y1) > 8*(r2-r1) else [(y1, y2, r1, rm), (y1, y2, rm, r2)]
    print("  ok  (12.2) alpha t_5 y + D^(min(2,t_5+lam_1 y)) <= .6 Lambda for 1 <= y <= 12.9: %d boxes" % done)
    COUNT[0] += done
    # (12.3) y >= 12.9; Lambda is nondecreasing in y, so one y is enough.  12.89 is used, so that the cells of (12.2),
    # which end at the binary number next to 12.9, overlap with it
    cells = 64
    for i in range(cells):
        r1, r2 = arb(i)/(2*cells), arb(i+1)/(2*cells)
        if not (2*(q(1, 2)-r1)+D2v-c6*Lam(r2, q(1289, 100)) < 0):
            check("(12.3) cell %d" % i, False)
    COUNT[0] += cells
    print("  ok  (12.3) 2 alpha + D^(2) <= .6 Lambda(12.89): %d cells" % cells)
    # the slope of the chord of Omega_0 at t_5
    le("[exponent] .55 t_5 <= Omega(t_5)", c1*t5, Omega(t5))

# =================================================================================================
def integrals(M=40, N=1600):
    print("PART 4. Integrals over cells of rho, %d cells, %d steps on [0,4]" % (M, N))
    # rho lies in the cell [r1, r2] and rho' = r2: the weight W is taken with rho' = r2
    X0 = 4
    cps, sps = psibar.cos(), psibar.sin()
    H0, H1 = q(3, 10**4), q(123, 10**4)
    small = q(2, 10**6)          # truncation and constant term
    worst = None
    mx = [None]*7
    print("  cell of rho            I_s     I_c     I_q     I_3     J       U_3     U        right side of (14.1)")
    for i in range(M):
        r1, r2 = arb(i)/(2*M), arb(i+1)/(2*M)
        al = q(1, 2)-r1
        F2, S2 = f1(r2), S(r2)                         # f and S at rho' = r2, for the weight W
        F1, S1 = (f1(r1), S(r1)) if i else (one, one)   # upper values for J, U_3 and U
        ash = (1/r2).asinh()
        def La(x):
            x2 = x*x
            return ((1+F2*F2*x2).log()-(2*r2*x2/(1+x2))*(ash-2*(x*F2).atan()/x))/2
        p, l3 = pi*al+pbar, 3*pi*al+lbar
        h = arb(X0)/N
        Is = Ic = Iq = I3 = J = arb(0)
        a1, a2 = 101*S1, 101*S2
        for m in range(N):
            x2 = h*(m+1)
            L = La(h*m) if m else arb(0)
            ex = (-101*L).exp()
            G = ((1+a2*x2*x2)*(1+F2*F2*x2*x2)).sqrt()*ex/x2
            q1 = q(101, 2)*R1sq*Dm2(((1+x2*x2)*R1sq).sqrt())*x2*x2
            q3 = q(101, 2)*R3sq*Dm2(((1+x2*x2)*R3sq).sqrt())*x2*x2
            ch, sh = (p*x2).cosh(), (p*x2).sinh()
            Is += G*sh
            Ic += G*(ch-1)
            Iq += G*ch*q1.expm1()
            I3 += G*((l3*x2).sinh()+(l3*x2).cosh()*q3.expm1())
            J += ((1+a1*x2*x2)*(1+F1*F1*x2*x2)).sqrt()*(-101*th*L).exp()
        Is, Ic, Iq, I3, J = [v*h for v in (Is, Ic, Iq, I3, J)]
        # beyond X0: steps of 1/50 up to 16, then the closed bound
        U3 = U = arb(0)
        def step(x1, x2, t):
            return (1/(x1*x1)+a1).sqrt()*(1+F1*F1*x2*x2).sqrt()*(-101*t*La(x1)).exp()*(x2-x1)
        for m in range(150, 800):
            x1, x2 = arb(m)/50, arb(m+1)/50
            U3 += step(x1, x2, one)
            if m >= 200:
                U += step(x1, x2, th)
                J += ((1+a1*x2*x2)*(1+F1*F1*x2*x2)).sqrt()*(-101*th*La(x1)).exp()*(x2-x1)
        X = arb(16)
        kap = S2*X*X/(1+X*X)
        ends = (1/(X*X)+a1).sqrt()*(1+F1*F1*X*X).sqrt()
        if not 101*th*kap > 3:
            check("tail exponent", False)
        U3 += ends*(-101*La(X)).exp()*X/(101*kap-2)
        U += ends*(-101*th*La(X)).exp()*X/(101*th*kap-2)
        J += ends*X*(-101*th*La(X)).exp()*X/(101*th*kap-3)
        coef = cps-w3-H0
        if not coef > 0:
            check("coefficient of L", False)
        if not Ic < Lmin:
            check("[wave 1], [final] I_c < .7601", False)
        marg = coef*Lmin-cps*Ic-sps*Is-Iq-w3*I3-(H1+q(1, 10**9))*J-H0*U3-q(26, 10)*U-small
        if not marg > q(12, 100):
            check("margin in cell %d" % i, False, marg, q(12, 100))
        COUNT[0] += 1
        lo = marg.lower()
        if worst is None or lo < worst[0]:
            worst = (lo, i)
        vals = (Is, Ic, Iq, I3, J, U3, U)
        mx = [v.upper() if (u is None or v.upper() > u) else u for u, v in zip(mx, vals)]
        if i % 4 == 0 or i == M-1:
            print("  [%.4f,%.4f]  " % (i/(2*M), (i+1)/(2*M))+" ".join("%.5f" % float(v.mid()) for v in vals)+"  %.5f" % float(lo), flush=True)
    print("  largest upper bounds   "+" ".join("%.5f" % float(v) for v in mx))
    print("  ok  [final] I_c < .7601 in every cell, and the coefficient of l is positive")
    COUNT[0] += M+1
    print("  ok  [final] right side of (14.1) > .12 in every cell; least certified value %.5f in [%.4f,%.4f]" % (float(worst[0]), worst[1]/(2*M), (worst[1]+1)/(2*M)))

if __name__ == "__main__":
    parts = dict(constants=constants, endpoint=endpoint, exponent=exponent, integrals=integrals)
    names = sys.argv[1:] or list(parts)
    for nm in names:
        t = time.process_time()
        parts[nm]()
        print("  (%s: %.1f s of processor time)\n" % (nm, time.process_time()-t), flush=True)
    print("ALL CHECKS PASSED: %d certified inequalities in the parts: %s" % (COUNT[0], ", ".join(names)))
