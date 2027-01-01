# Program II. Local variation (19) and the frequency mesh (26). Part of the proof.
# Letters of the text: r = rho_+, a = alpha_+, S and N as in Lemma 14,
# p = p_+, Np = N', and (g1, g2, g3) = (gamma_1, gamma_2, gamma_3) of (25).
from flint import arb as R, ctx
ctx.prec = 90
pi = R.pi()
done = 0


def need(ok, label):
    """Stop unless the comparison is certain. Works under "python3 -O" too."""
    global done
    if ok is not True:
        raise SystemExit("NOT PROVED: " + label)
    done += 1


def f(u, r):
    x = 3*u/4
    y = u/(r+(r*r+u*u).sqrt())
    return (x+y+abs(x-y))/2


top = {1: 0.0, 3: 0.0}                   # largest sums, for the log only
mesh = {2: -9.0, 1: -9.0}                # largest left sides of (26)
least = 1.0
for i in range(50):
    r = R(i+1)/100
    a = R(50-i)/100
    S = sum(f(R(h)/1000, r)**2
            for h in range(1, 1000))/1000-R(".01")
    need(S > R(".18"), "S > .18, cell %d" % i)
    need(S < 1, "S < 1, cell %d" % i)
    least = min(least, float(S))
    N = 101*S

    for l, cap in [(1, ".36"), (3, "1.3")]:
        p = l*pi*(a+R(".045"))
        q = R(".44")
        E = 0
        for h in range(2000):
            x = R(h)/500
            y = x+R(".002")
            E += (
                (1+N*x*x).sqrt()*(1+x*x)**(-N/2)
                *((p*y).sinh()
                  +(p*y).cosh()*(q*y*y).expm1())
                /y/500
            )
        Np = N*R(17).log()/32-q
        need(8*Np > p, "8N' > p_+, cell %d, frequency %d pi" % (i, l))
        E += (1+N).sqrt()*(4*p-16*Np).exp()/(8*Np-p)
        need(E < R(cap), "(19), cell %d, frequency %d pi" % (i, l))
        top[l] = max(top[l], float(E))

    for g1, g2, g3 in [(2, ".65", ".22"), (1, ".74", ".86")]:
        for h in range(50, 400):
            x = R(h)/100
            y = x+R(".01")
            left = (a*y+R(".046")*(R(g2)*(1+y*y)+R(".42"))
                    -g1*S*(1+x*x).log())
            need(left < R(g3),
                 "(26), cell %d, y = %d/100, gamma_1 = %d" % (i, h, g1))
            mesh[g1] = max(mesh[g1], float(left))

print("least S %.5f; largest upper sums for (19) %.5f and %.5f"
      % (least, top[1], top[3]))
print("largest left sides of (26): %.5f and %.5f" % (mesh[2], mesh[1]))
print("Program II: %d comparisons proved" % done)
