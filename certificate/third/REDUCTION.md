# Reduction of C(n) to finitely many inequalities

Notation: n >= 3, N = n-1, x_j = x_{n,j} > 0 for 1 <= j <= n-2, T_j = 1/(1+x_j), so 0 < T_j < 1.

## 1. The count, all cases

For integers r >= 1 and 1 <= k < rn put, for m >= 0,

    E(m) = #{x in {0,...,rm}^n : sum x_c = km}.

Inclusion-exclusion over the set of coordinates with x_c >= rm+1 (i of them) gives

    E(m) = sum_{i >= 0, km - i(rm+1) >= 0} (-1)^i C(n,i) C(km - i(rm+1) + N, N).

Put F_i(X) = prod_{c=1}^{N} (X + c - i). As a polynomial, C(X - i + N, N) = F_i(X)/N!.
With X = (k - ir)m the binomial above is F_i((k-ir)m)/N!.

**Lemma 1.** For every m >= 0: E(m) = (1/N!) sum_{i >= 0, ir < k} (-1)^i C(n,i) F_i((k-ir)m).

Proof. Because k < rn, ir < k forces i <= n-1 = N. Compare the two sums term by term, A = (k-ir)m - i.

- ir < k and A >= 0: the same term.
- ir < k and A < 0: absent on the left. On the right, A >= -i >= -N, so A + N lies in {0,...,N-1} and
  F_i((k-ir)m) = (A+N)(A+N-1)...(A+1) contains the factor 0. The term is 0.
- ir = k: then A = -i. For i >= 1 (k >= 1) A < 0, the term is absent on the left; it is also absent on the
  right. (If one wants to include it: F_i(0) = prod_{c=1}^N (c-i) = 0 for 1 <= i <= N. It is zero. So at
  k = sr the term i = s may be kept or left out.)
- ir > k: A < 0, absent on both sides.
- m = 0: included in the above (E(0) = 1 comes from i = 0; all other terms vanish).  []

So for each s = 0,...,N one and the same formula, with i = 0,...,s, holds for all k with sr <= k <= (s+1)r and
1 <= k < rn, both ends included where they lie in this range: for s >= 1, at k = sr the term i = s is 0 by the
third case, and at k = (s+1)r the term i = s+1, which the lemma does not ask for, is not there. (The two ends that
fall away are k = 0 for s = 0 and k = rn for s = N. Neither is needed, because C(n) has n <= k <= rn-n.)

## 2. Another normalisation of H

Let F_i(X) = sum_{p=0}^{N} e_{i,p} X^p (integers). As rational functions of t, with T = 1/(1-t),

    sum_{m>=0} m^p t^m = P_p(T),   P_0 = T,   P_{p+1}(T) = (T^2 - T) P_p'(T),

because t d/dt multiplies the m-th term by m and t dT/dt = t/(1-t)^2 = T^2 - T. (0^0 = 1.) P_p has integer
coefficients and degree p+1 <= n and no constant term. So, as an identity of rational functions, and H being
a polynomial,

    N! H_{r,k}(t) / (1-t)^n = sum_p P_p(T) sum_{ir<k} (-1)^i C(n,i) e_{i,p} (k-ir)^p.

At t = -x, x > 0, there is no pole, T = 1/(1+x), and (1+x)^n N! > 0. Therefore

    (-1)^j H_{r,k}(-x_j) > 0   <=>   (-1)^j S(k,r;T_j) > 0,
    S(k,r;T) = sum_p P_p(T) sum_{i: ir<k} (-1)^i C(n,i) e_{i,p} (k-ir)^p.                       (1)

The certificate works with S: numbers P_p(T_j) of the derivative polynomials, no Eulerian numbers, no
powers of 1+x.

## 3. Reflection

x_c -> rm - x_c maps the slice km to (rn-k)m, so H_{r,k} = H_{r,rn-k}. The condition n <= k <= rn-n is
invariant. So it is enough to treat n <= k <= rn/2 (the point k = rn/2 included, it is its own mirror image).
Such a pair exists only for r >= 2; for r = 1 the statement C(n) is empty.

From here on k and r are REAL numbers with k >= n, r > 0, 2k <= rn; the inequality is proved for all of them,
with S given by (1) with i = 0,...,s on the cell s. Integer pairs are a special case.

## 4. The cells

Every (k,r) with k >= n, 2k <= rn lies in one of these closed cells.

- s = 0: r >= k. Only i = 0. S does not depend on r (the cap has no effect).
- s = 1,...,ceil(n/2)-1: sr <= k <= (s+1)r and 2k <= rn.
  - n even: the last s is n/2 - 1, whose upper end (s+1)r = rn/2 is exactly k = rn/2.
    All these cells are whole: 2k <= rn is implied.
  - n odd: for s <= (n-3)/2 the cell is whole. The last s is (n-1)/2; here 2k <= rn cuts the cell to
    sr <= k <= (s+1/2)r, a half cell.
  So the number of cells with s >= 1 is floor((n-1)/2) in both parities.

Coordinates a, b >= 0 on the cell:

- whole cell: a = k - sr, b = (s+1)r - k. Then r = a+b, k - ir = (s+1-i)a + (s-i)b.
- half cell (n odd, s = (n-1)/2): a = k - sr, b = (2s+1)r - 2k = rn - 2k. Then r = 2a+b,
  k = na + sb and k - ir = (n-2i)a + (s-i)b.

In both cases k - ir = g_i a + h_i b with integers g_i > 0, h_i >= 0 for 0 <= i <= s, and h_i = 0 only for
i = s. The cell is exactly {a >= 0, b >= 0}. Ends: a = 0 is k = sr (r = k for s = 1), b = 0 is k = (s+1)r,
or k = rn/2 in the last cell. a = b = 0 would be k = 0, excluded by k >= n.

## 5. Two variables that separate: size of k and direction in the cell

For s >= 1 write k = g_0 a + h_0 b =: L(a,b) (g_0, h_0 > 0). Put

    kappa = k/n = 1 + y, y >= 0,        a = k alpha, b = k beta,  so alpha, beta >= 0, L(alpha,beta) = 1.

Then (k-ir)^p = k^p (g_i alpha + h_i beta)^p, and since L(alpha,beta) = 1 every p can be raised to the same
degree N in (alpha,beta) at no cost:

    G_p(a,b) = L(a,b)^(N-p) sum_{i=0}^{s} (-1)^i C(n,i) e_{i,p} (g_i a + h_i b)^p     (form of degree N)
    S = sum_p P_p(T) n^p (1+y)^p G_p(alpha,beta)
      = sum_{q=0}^{N} sum_{l=0}^{N} D_{q,l}(T)  y^q alpha^(N-l) beta^l,
    D_{q,l}(T) = sum_{p=q}^{N} C(p,q) n^p [a^(N-l) b^l]G_p  P_p(T).                                (2)

(These are, up to positive factors, the Bernstein coefficients of S in the variable r/k on the cell, taken
with respect to y as coefficients of powers. The interval of r/k is [1/(s+1),1/s], respectively [2/n,2/(n-1)].)

**Lemma 2.** If (-1)^j D_{q,l}(T_j) > 0 for all 0 <= q,l <= N, then (-1)^j S(k,r;T_j) > 0 on the whole cell
for all real k >= n.
Proof. All monomials in (2) are >= 0, and (alpha,beta) is not (0,0), so with q = 0 at least one of
alpha^N (l = 0), beta^N (l = N) is > 0. This covers the ends alpha = 0, beta = 0 and y = 0. []

For s = 0: S = sum_p P_p(T) e_{0,p} n^p (1+y)^p = sum_q D_q(T) y^q with D_q = sum_{p>=q} C(p,q) n^p e_{0,p} P_p(T);
if (-1)^j D_q(T_j) > 0 for q = 0,...,N the claim holds for all real k >= n, r >= k. (For q = 0: k = n.)

**Theorem.** C(n) follows from the inequalities (-1)^j D_{q,l}(T_j) > 0, (-1)^j D_q(T_j) > 0. Their number is

    (n-2) ( n + floor((n-1)/2) n^2 ).

n = 100: 48 029 800. All n = 3..100 together: 981 248 716 (computed by `expected_count`).

What is proved is slightly more than C(n): real k and r.

The bound k >= n enters only through n^p in (2). With another lower bound k0 >= 1, k0^p takes its place; this
is used only in controls.py.

## 6. Enclosures of T_j

pi: 16 atan(1/5) - 4 atan(1/239) in integers with g = bits+32 binary places. In the series of atan(1/m) each
summand is a floor of a floor: error in [0,2); the alternating tail is smaller than the first omitted term,
which is < 2 units when the loop stops. Error of the sum of K terms: < 2K+2 units. Together the middle value is off
by at most err = 16(2K+2) + 4(2K'+2) units of 2^-g, K and K' the numbers of terms for 1/5 and 1/239. Going back to
bits places (32 fewer), the upper bound of pi exceeds pi by less than 2 err/2^32 + 1 units. This is less than 2
because 2 err < 2^32. For n <= 100 the largest values are bits = 1182 and err = 9008 (n = 100), so 2 err = 18016.

sine: sin(z), z = c pi/(2n), first z -> pi - z if z > pi/2. Lower and upper rational bounds of z, Taylor
series, terms alternating and decreasing (z < 2). Rounding: if the kept term is off by err, the next one is
off by less than err z^2/6 + 1 < (2/3)err + 1 (the two nested floors equal one floor), so always by < 3. Sum of K terms: < 3K, plus 3 for the tail. sin is increasing on [0,pi/2], where the upper
bound of z may pass pi/2 by less than 2 units (half the excess of the bound of pi, and less than 1 for rounding up);
widening by 4 units covers this.

T_j = v^(2n)/(u^(2n)+v^(2n)), u = sin(j pi/n), v = sin((j+1/2) pi/n): increasing in v, decreasing in u.
Bounds from integer powers, division rounded outward. Result: middle c and radius d with |2^b T_j - c| <= d.
tests.py proves all sine enclosures used for n = 3..100 a second time, algebraically: cos(c pi/(2n)) are the
roots of the Chebyshev polynomials T_n (c odd) and U_(n-1) (c even); disjoint intervals, in the right
order, each with an exact change of sign, as many as there are positive roots.

P_p(T_j): Horner with integers in b binary places; as 0 <= c/2^b <= 1 the floors add up to less than n+1
units; the mean value theorem gives |P_p(T_j) - P_p(c/2^b)| <= Lambda_p d/2^b, Lambda_p = sum_q q |coefficient of T^q in P_p|
(T_j and c/2^b lie in [0,1], asserted). b exceeds the working precision by the length of max Lambda_p.
Result: integers V_{j,p}, R_p with |2^bits P_p(T_j) - V_{j,p}| <= R_p.

## 7. The evaluation, and what is exact in it

(2) is not evaluated as a product with a matrix of size n^2/2 * n^2 but, for each (s,l,j), in two steps:
c_p = n^p [a^(N-l)b^l]G_p * (-1)^j P_p(T_j), and then c(1+y) by repeated partial sums (synthetic division by
kappa - 1), n(n-1)/2 additions and no multiplication.

Route A (`--exact`, `certify`), Python integers only: c_p are formed from the exact integer coefficients and
the middles V, the radii are carried through the same additions with |coefficients| R_p. The test is
"exact integer combination of the middles > sum of |coefficients| times radii".

Route B (`certify_fast`, used for the long run): the integers n^p [..]G_p are computed exactly in Python, then
coefficient and P-value are cut to 192-bit mantissas and the products to a common unit 2^tau:

- coefficient = +-(mA+t) 2^eA, 0 <= t < 1; P-value = +-(mP+t') 2^eP, |t'| <= 2 (one unit from the cut, and
  R_p/2^shift <= 1 is asserted; if it fails the precision is raised);
- the product of the mantissas is computed exactly (384 bits); true product minus it: at most
  2 mA + mP + 2 < 2^194;
- tau = 256 + max_p(eA+eP): the integers chat_p are < 2^128 in absolute value and differ from c_p/2^tau by
  less than 1 + 2^194/2^256 < 2;
- the additions are exact: |dhat_q| <= sum_p C(p,q) 2^128 = 2^128 C(n,q+1) < 2^253 (n <= 128), arithmetic is
  modulo 2^256 in two's complement, so intermediate overflow would not matter;
- D_q/2^tau - dhat_q is less than 2 sum_{p>=q} C(p,q) = 2 C(n,q+1) in absolute value.
  The test is dhat_q > 2 C(n,q+1). It implies D_q > 0.

So route B is again "exact integer combination of middles minus sum of (coefficient times radius) > 0", with the
uniform radius 2. No floating point decides anything; f64 is used only to print the two margins.

Checks inside every run (they stop the program): (a) the coefficients of every G_p at a random point
(a,b) = (1,z) modulo 2^61-1 against the definition of G_p; (b) every product of mantissas modulo 2^61-1;
(c) for every (s,l,j) sum_q dhat_q w^q = sum_p chat_p (1+w)^p modulo 2^61-1 at a random w; (d) the number of
inequalities against the formula of section 5.
