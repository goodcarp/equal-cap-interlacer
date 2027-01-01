# Program III. Exterior mesh (28) of Lemma 18. Part of the proof.
from flint import arb as R, ctx
ctx.prec = 90
U = R(".226")
done = 0
top = [-9.0, -9.0, -9.0]                 # largest left sides, for the log only


def need(ok, label):
    """Stop unless the comparison is certain. Works under "python3 -O" too."""
    global done
    if ok is not True:
        raise SystemExit("NOT PROVED: " + label)
    done += 1


def below(line, left, cap, label):
    need(left < cap, "(28), line %d, %s" % (line, label))
    top[line-1] = max(top[line-1], float(left))


for i in range(100):
    a = R(100-i)/200        # largest alpha in the cell
    r = R(i+1)/200          # largest rho, hence smallest c
    c = 2*(-1+r*r.log()+(1-r)*(1-r).log()).exp()

    def g(s, w):
        return (
            a*(U+w)+R(".046")*(U*U+w*w)
            -(1+c*c*(s*s-1)).log()/2
        )

    for j in range(100, 413):
        below(1, (2*U).log()+g(R(j)/100, R(j+1)/200), -R(".32"),
              "cell %d, s = %d/100" % (i, j))

    for s in [R(17).sqrt(), R("2.1")/U]:
        below(2, g(s, U*s), -R(".29"), "cell %d" % i)

    below(3, U/(3*c)*(R(".43")+3*a*a+a*U+R(".046")*U*U).exp(), R(".41"),
          "cell %d" % i)

print("largest left sides of (28): %.5f, %.5f, %.5f" % tuple(top))
print("Program III: %d comparisons proved" % done)
