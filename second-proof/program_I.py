# Program I. Local probability integrals (Lemma 4). Part of the proof.
from flint import arb as R, ctx
ctx.prec = 90
pi = R.pi()


def need(ok, label):
    """Stop unless the comparison is certain. Works under "python3 -O" too."""
    if ok is not True:
        raise SystemExit("NOT PROVED: " + label)


def tail(chi, y0):
    return 101/(99*chi*y0)*(1+chi*y0*y0/101)**(-R(99)/2)


chi1 = (R(23)/24)**2
chi2 = 4/pi**2
rest = tail(chi1, R("2.5")) + tail(chi2, 8)
upper = rest
lower = -rest
for i in range(2500):
    x = R(i)/1000
    y = R(i+1)/1000
    lower += (-R(".511")*y*y).exp() * (1-R(".0021")*y**6)/1000
    upper += (1+chi1*x*x/101)**(-R(101)/2)/1000

print(lower/pi, upper/pi)
need(lower/pi > R(".35"), "lower bound .35")
need(upper/pi < R(".423"), "upper bound .423")
print("Program I: 2 comparisons proved")
