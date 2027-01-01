# Program IV. Every numerical comparison of Sections 2 to 9 that is not in
# Programs I to III. Part of the proof.
# lt(place, what, value, cap) proves value < cap for the whole Arb balls.
# eq(place, what, a, b) is an exact equality of rational numbers.
from fractions import Fraction as Q
from flint import arb as R, ctx
ctx.prec = 90
P = R.pi()
n = R(101)
U = R(".226")
done = 0


def E(x):
    return R(x).exp()


def L(x):
    return R(x).log()


def report(ok, place, what, left, sign, right):
    """Stop unless ok is certain. Works under "python3 -O" too."""
    global done
    if ok is not True:
        raise SystemExit("NOT PROVED: %s: %s" % (place, what))
    done += 1
    print("%-10s %-46s %s %s %s" % (place, what, left, sign, right))


def lt(place, what, value, cap):
    value, cap = R(value), R(cap)
    report(value < cap, place, what,
           value.str(9, radius=False), "<", cap.str(9, radius=False))


def eq(place, what, a, b):
    report(Q(a) == Q(b), place, what, Q(a), "=", Q(b))


# ---- Lemma 3
u = R("6.25")/202
lt("Lemma 3", "second range starts beyond 8", 8, (2*n/3).sqrt())
eq("Lemma 3", "9+1/(2/3), fourth moment", 9+1/Q(2, 3), "10.5")
lt("Lemma 3", "exponent .511", (1+u/(2*(1-u)))/2, ".511")
lt("Lemma 3", "cosine term .0021", R("10.5")/(72*n*(1-u)**2), ".0021")
lt("Lemma 3", "1-.0021y^6 > 0 at 2.5", R(".0021")*R("2.5")**6, 1)

# ---- Lemma 5, neighbours
t = R(".42")
u = t/n.sqrt()+1/(2*n)
lt("Lemma 5", "slope .34", 1/(3*(1-u*u)), ".34")
lt("Lemma 5", "a_0-a", R(".34")*P**2*u, ".16")
lt("Lemma 5", "lambda_-1", E(-1/(4*t*t)), ".243")
eq("Lemma 5", "1/(6(1-1/4))-1/12", 1/(6*(1-Q(1, 4)))-Q(1, 12), Q(5, 36))
eq("Lemma 5", "(1+1/8)/(4(1+1/4)^2)", (1+Q(1, 8))/(4*(1+Q(1, 4))**2), ".18")
lt("Lemma 5", "5/36", R(5)/36, ".18")
lt("Lemma 5", "h = 4 uses n >= 101", (4/t)**2, n)
lt("Lemma 5", "h = 5 uses n >= (h/.42)^2", n, (5/t)**2)
for h in range(1, 6):                 # h >= 5 is covered by monotonicity
    H = R(h)
    N = n if h < 5 else (H/t)**2
    lt("Lemma 5", "lambda_1, h = %d" % h, E(R(".16")-N/(2*H+1)**2), ".39")
    lt("Lemma 5", "lambda_-1 lambda_1, h = %d" % h, E(-4*N/(2*H+1)**2), ".012")
    lt("Lemma 5", "second forward ratio, h = %d" % h,
       E(-4*N/(2*H+3)**2), ".05")
    lt("Lemma 5", "second backward ratio, h = %d" % h, E(-N/H**2), ".0035")
    if h <= 3:
        lt("Lemma 5", "lambda_1 again, h = %d" % h,
           E(R(".16")-N/(2*H+1)**2), ".15")
        lt("Lemma 5", "lambda_-1 again, h = %d" % h,
           E(-N/(4*H**2)), ".061")
a, b, c = map(R, [".39", ".243", ".012"])
d = R(2).sqrt()
lt("Lemma 5", "probability factor", R(".423")*R(3).sqrt()/R(".35"), "2.1")
lt("Lemma 5", "the arc has both ends in the box", c, a*b)
lt("Lemma 5", "neighbours, end lambda_1 = .39", R("2.1")*(a+d*c/a), ".911")
lt("Lemma 5", "neighbours, end lambda_-1 = .243", R("2.1")*(d*b+c/b), ".911")
lt("Lemma 5", "neighbours, h <= 3, root sqrt 6",
   R("2.1")*(R(".15")+R(6).sqrt()*R(".061")), ".63")
lt("Lemma 5", "h <= 3 below h >= 4", ".63", ".911")
lt("Lemma 5", "neighbours, h <= 3, root 2 sqrt 2",
   R("2.1")*(R(".15")+2*d*R(".061")), ".678")

# ---- Lemma 5, tails and exceptional counts
x, y = a*R(".05"), b*R(".0035")
lt("Lemma 5", "tails", R("2.1")*(a*x/(1-x)+d*b*y*(3-2*y)/(1-y)**2), ".019")
lt("Lemma 5", "m = 0, h = 1", ".28", L(3)-2*L("1.5"))
lt("Lemma 5", "m = 0, h >= 2", ".28", L(5)-1)
lt("Lemma 5", "m = 0, prefactor", 2*(2*t*n.sqrt()+1)*n.sqrt()/R(".35"), 6*n)
lt("Lemma 5", "m = 0", 6*n*E(-R(".28")*n), ".000001")
lt("Lemma 5", "m = 1, h = 2", R(1)/9, L(R(9)/8))
lt("Lemma 5", "m = 1, h = 3", R(1)/9, L(3)+4*L(R(5)/6))
lt("Lemma 5", "m = 1, h >= 4", R(1)/9, L(4)-1)
lt("Lemma 5", "m = 1, prefactor/n", 2*t/R(".35"), 3)
lt("Lemma 5", "m = 1", 3*n*E(-n/9), ".005")
eq("Lemma 5", "all competitors",
   Q(".911")+Q(".019")+Q(".005")+Q(".000001"), ".935001")
lt("Lemma 5", "all competitors below 1", ".935001", 1)

# ---- Section 3
lt("Section 3", "h >= 5 in the bulk", 4, t*n.sqrt())
eq("Lemma 7", "(1/2)(1+10/9)", Q(1, 2)*(1+Q(10, 9)), Q(19, 18))
lt("Lemma 7", "R_0/n", ((R(19)/90)**2+(P/n)**2).sqrt(), ".2134")
lt("Lemma 7", "R_0/n below U", ".2134", U)
lt("Lemma 7", "R_0^2/n", (R(19)/18/t)**2+P**2/n, "6.5")
lt("Lemma 7", "angle", P**2/(96*R("4.5"))*(R(10)/9)**2, ".03")

# ---- Section 4
def u_at(r):
    return r*r/(4*P**2)


def second(r):
    return (1+u_at(r))/(12*(1-u_at(r))**2)


r = R("2.1")
lt("Lemma 8", "|J_0|/|v|^2, radius 2.1",
   R(1)/24+r*r/(2880*(1-u_at(r))), ".046")
lt("Lemma 8", "|J_0''|, radius 2.1", second(r), ".12")
lt("Lemma 8", "|J_0''|, radius .5", second(R(".5")), ".086")
lt("Lemma 8", "Re J_0'' < 0, radius .5", second(R(".5"))-R(1)/12, R(1)/12)
lt("Lemma 8", "rest of the series, radius 3",
   R(81)/(2880*(1-u_at(R(3)))), ".037")
lt("Lemma 8", "Re J-3 alpha^2, radius 3", R(3)/8+R(".037"), ".43")
lt("Lemma 9", "residual at tau = 0", U*n, 2*(n+1))
lt("Lemma 9", "sum of the negative slopes",
   2*(n+1)+U*n*(R(".5")+R(".086")*U), 3*n)
lt("Lemma 9", "B, tau <= 1/2", (n+1)*n**2, n**4)
lt("Lemma 9", "B, tau > 1/2", 4*(n+1)+9*n**2, n**4)
lt("Lemma 9", "density constant", ".760", (P/(2*E(1))).sqrt())
lt("Lemma 11", "constant 1/4", R(1)/4, 2*E(-2)*(n-1).sqrt()*E(-1))
lt("Lemma 11", "I_0/n^2", 2*P*E(1), 20)

# ---- Section 5
lt("Lemma 12", "imaginary part", P*R(".086")*U, ".062")
eq("Lemma 12", ".03+.062", Q(".03")+Q(".062"), ".092")
lt("Lemma 12", "phase", P/4+R(".092"), ".878")
lt("Lemma 12", "cosine", ".638", R(".878").cos())
eq("(14)", ".086/2", Q(".086")/2, ".043")

# ---- Section 6
lt("Lemma 13", "|z|/n", (U*U+8*P**2/n**2).sqrt(), ".243")
lt("Lemma 13", "slope", 2*R(".086")*R(".243"), ".045")
lt("Lemma 13", "radius", R(".243")*R(17).sqrt(), "2.1")
lt("Lemma 13", "quadratic term", R(".06")*(R("6.5")+8*P**2/n), ".44")
lt("Lemma 14", "removed part 1/n", 1/n, ".01")
lt("Lemma 14", "N > 1", 1, 101*R(".18"))


def minus_log(w, n):                  # minus the logarithm of (22)
    return n/2*L(1+(w*w-P**2)/(R("6.5")*n))


for j, cap in [(1, "1.005"), (3, ".0035")]:
    w = j*P
    lt("Lemma 15", "WM at %d pi" % j,
       E(-minus_log(w, n)+R(".043")*w*w/n), cap)

# ---- Section 7
for j in [5, 7, 9, 11, 13, 15]:
    w = j*P
    lt("Lemma 16", "(23) at %d pi" % j,
       w*R(".94" if j < 9 else "1.28"), minus_log(w, n))
lt("Lemma 16", "worst n is 101 up to 15 pi", 30*P, n)
lt("Lemma 16", "worst n is 2 omega from 17 pi", n, 34*P)
w = 17*P
lt("Lemma 16", "(23) from 17 pi on", "1.28", L(1+(w-P**2/w)/13))
w = 5*P
eq("Lemma 17", "slope .5+2(.086)(.5)", Q(".5")+2*Q(".086")*Q(".5"), ".586")
lt("Lemma 17", "R^2/(n omega)", R("6.5")/w+R(".5"), ".92")
lt("Lemma 17", "logarithm, |y| <= .5",
   R(".586")+R(".06")*R(".92")*R(".5"), ".62")
eq("Lemma 17", ".62(.5)", Q(".62")*Q(".5"), ".31")
eq("Lemma 17", ".043(.5)", Q(".043")*Q(".5"), ".0215")
lt("Lemma 17", "exponent, |y| <= .5", R(".31")+R(".0215"), ".34")
lt("Lemma 17", "radius, |y| <= .5", R("1.25").sqrt()/2, "2.1")
lt("Lemma 17", "radius, |y| <= 4", R(17).sqrt()/2, "2.1")
lt("Lemma 17", "6.5/omega", R("6.5")/w, ".42")
for j in [5, 7]:
    lt("Lemma 17", "gamma_2 at %d pi" % j, R("6.5")/(j*P)+j*P/n, ".65")
lt("Lemma 17", "gamma_2 from 9 pi on", R("6.5")/(9*P)+R(".5"), ".74")
lt("Lemma 17", "gamma_1 at 7 pi", 2*7*P, n/2)
lt("Lemma 17", "decrease in n", 1/(2*(4+n)), R(".09")*L("1.25"))
lt("Lemma 17", "constant approximation", ".0215", ".22")
lt("Lemma 17", "4+101 at 5 pi", 4+n, w*w)
lt("Lemma 17", "4+2 omega at 5 pi", 4+2*w, w*w)
eq("Lemma 17", ".34-.94", Q(".34")-Q(".94"), "-.60")
eq("Lemma 17", ".22-.94", Q(".22")-Q(".94"), "-.72")
eq("Lemma 17", ".34-1.28", Q(".34")-Q("1.28"), "-.94")
eq("Lemma 17", ".86-1.28", Q(".86")-Q("1.28"), "-.42")
lt("Lemma 17", ".31+7", R(".31")+7, 8)


def total(j, a):                      # 8 sum of i pi exp(-a i pi), i = j, j+2, ...
    q = E(-2*P*R(a))
    return 8*P*E(-j*P*R(a))*(j/(1-q)+2*q/(1-q)**2)


lt("Lemma 17", "(27)", total(5, ".60")+total(9, ".42"), ".015")
lt("Lemma 17", ".94-.0215", ".918", R(".94")-R(".0215"))
lt("Lemma 17", "constant weights",
   E(-R(".918")*5*P)/(1-E(-R(".918")*2*P)), ".000001")

# ---- Section 8
lt("Lemma 18", "the mesh covers [1, sqrt 17]", R(17).sqrt(), "4.13")
lt("Lemma 18", "convexity, 17c^2 > 1", 1, 17*E(-2))
eta = R(".43")+3*R(".25")+U/2+R(".046")*U*U      # alpha = 1/2
c = 2*E(-1)                                      # largest value of c
lt("Lemma 19", "eta", eta, "1.30")
lt("Lemma 19", "multiplicity", 1+n/(2*P), n)
lt("Lemma 19", "(i), geometric factor", 1/(1-R(17).sqrt()/6), 4)
lt("Lemma 19", "(i), 64 e^eta", 64*E("1.30"), 256)
lt("Lemma 19", "(ii), Delta_4", (1+16*c*c).sqrt(), 5)
lt("Lemma 19", "(iii), U sqrt 17", U*R(17).sqrt(), "2.1")
lt("Lemma 19", "(iii), Delta_y/y for y >= 4", (R(1)/16+c*c).sqrt(), 2)
lt("Lemma 19", "(iii), length", R("2.1")/P, 1)
eq("Lemma 19", "(iv), .41(3/2.1)", Q(".41")*3/Q("2.1"), Q(".41")/Q(".7"))
lt("Lemma 19", "(iv), integral", (R("2.1")/P)**2/4, 1)
s = 256*n**2*R(".41")**100+80*n**2*E(-R(".32")*n)
s += 8*(n+1).sqrt()*(n*E(-R(".29")*n)+n**3*(R(".41")/R(".7"))**101)
lt("Lemma 19", "n times the sum of (31)-(35)", n*s, ".0001")
lt("Lemma 19", "decrease in n", 5/n, ".29")
lt("Lemma 19", "rate of (31)", ".89", -L(".41"))
lt("Lemma 19", "rate of (35)", ".53", -L(R(".41")/R(".7")))
lt("Lemma 20", "exponent .16", ".16", R(".09")*32/17)
lt("Lemma 20", ".16n > 1", 1, R(".16")*n)
lt("Lemma 20", "contour extension",
   4*(4+n).sqrt()*17**(-R(".09")*n)/(R(".16")*n-1), "1e-9")
lt("Lemma 20", "it decreases in n", 1/(2*(4+n)), R(".09")*L(17))
lt("Lemma 20", "constant weights", R("1.005")+R(".0035")+R("1e-6"), 2)
lt("Lemma 20", ".5U+.046U^2", U/2+R(".046")*U*U, ".116")
lt("Lemma 20", "P(0) term", 20*n**4*(U*E("1.116")/2)**101, "1e-9")
lt("Lemma 20", "it decreases in n", 4/n, -L(U*E("1.116")/2))

# ---- Section 9
eq("Theorem 21", "final value",
   (Q(".638")-Q(".0035")-Q(".000001"))*Q(".760")-Q("1.005")*Q(".36")
   - Q(".0035")*Q("1.3")-Q(".015")-Q(".001"), ".09986924")
lt("Theorem 21", "final value above .099", ".099", ".09986924")
lt("Theorem 21", "allowance", R(".0001")+R("3e-9"), ".001")

print("Program IV: %d comparisons proved" % done)
