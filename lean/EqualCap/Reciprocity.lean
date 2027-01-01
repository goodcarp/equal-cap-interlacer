import Mathlib

/-!
# Numerators of polynomial sequences, and reciprocity

For a rational polynomial `P` of degree at most `d`, `numPoly d P` is the polynomial
`(1 - X)^(d+1) * Σ_t P(t) X^t`. Its leading coefficient is read from the values `P(-t)`.
Taken from the repository `hypersimplex-real-rootedness`.
-/

namespace EqualCap.Reciprocity

open PowerSeries Finset

/-! ## Alternating binomial sums -/

/-- Binomial expansion of `(1 - X)^N` as a power series. -/
theorem one_sub_X_pow (N : ℕ) :
    ((1 : PowerSeries ℚ) - X) ^ N =
      ∑ p ∈ range (N + 1), C ((-1 : ℚ) ^ p * (N.choose p : ℚ)) * X ^ p := by
  rw [sub_eq_neg_add, add_pow]
  refine sum_congr rfl fun p _ => ?_
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, one_pow, mul_one]
  ring

/-- The coefficient at `i` of `(1 - X)^N * Σ_t f(t) X^t` is
`Σ_{p ≤ N} (-1)^p binom(N,p) f(i-p)`, where terms with `p > i` are `0`. -/
theorem coeff_one_sub_X_pow_mul (N : ℕ) (f : ℕ → ℚ) (i : ℕ) :
    coeff i (((1 : PowerSeries ℚ) - X) ^ N * PowerSeries.mk f) =
      ∑ p ∈ range (N + 1), (-1 : ℚ) ^ p * (N.choose p : ℚ) * (if p ≤ i then f (i - p) else 0) := by
  rw [one_sub_X_pow, sum_mul, map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp only [coeff_mk]

theorem neg_one_pow_sub {N p : ℕ} (h : p ≤ N) :
    (-1 : ℚ) ^ (N - p) = (-1) ^ N * (-1) ^ p := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  have hsq : ((-1 : ℚ) ^ p) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [Nat.add_sub_cancel_left, pow_add]
  linear_combination (-(-1 : ℚ) ^ q) * hsq

/-- The (d+1)-st finite difference of a polynomial of degree at most `d` vanishes:
`Σ_{p=0}^{d+1} (-1)^p binom(d+1,p) P(y + p) = 0` for every rational `y`. -/
theorem alt_sum_eval_add (d : ℕ) (P : Polynomial ℚ) (hP : P.natDegree ≤ d) (y : ℚ) :
    ∑ p ∈ range (d + 2), (-1 : ℚ) ^ p * ((d + 1).choose p : ℚ) * P.eval (y + p) = 0 := by
  have h0 := congr_fun
    (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (n := d + 1) (by omega : P.natDegree < d + 1)) y
  rw [fwdDiff_iter_eq_sum_shift] at h0
  have key : ∑ p ∈ range (d + 2), (-1 : ℚ) ^ p * ((d + 1).choose p : ℚ) * P.eval (y + p) =
      (-1) ^ (d + 1) * ∑ k ∈ range (d + 1 + 1),
        ((-1 : ℤ) ^ (d + 1 - k) * ((d + 1).choose k : ℤ)) • P.eval (y + k • (1 : ℚ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hp' : p ≤ d + 1 := by simp at hp; omega
    rw [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [neg_one_pow_sub hp']
    have hsq : ((-1 : ℚ) ^ (d + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination (-(-1 : ℚ) ^ p * ((d + 1).choose p : ℚ) * P.eval (y + p)) * hsq
  rw [key, h0]; simp

/-! ## The objects of the lemma -/

/-- `a t = P(t)` for natural `t`. -/
def seqA (P : Polynomial ℚ) (t : ℕ) : ℚ := P.eval (t : ℚ)

/-- `b t = P(-t)` for `t ≥ 1`, and `b 0 = 0`. -/
def seqB (P : Polynomial ℚ) (t : ℕ) : ℚ := if t = 0 then 0 else P.eval (-(t : ℚ))

/-- `Num = (1 - X)^(d+1) * Σ_t a(t) X^t`, a power series over `ℚ`. -/
noncomputable def Num (d : ℕ) (P : Polynomial ℚ) : PowerSeries ℚ :=
  (1 - X) ^ (d + 1) * PowerSeries.mk (seqA P)

/-- `h i`, the coefficient of `X^i` in `Num`. -/
noncomputable def hcoef (d : ℕ) (P : Polynomial ℚ) (i : ℕ) : ℚ := coeff i (Num d P)

/-! ## (1) `Num` is a polynomial of degree at most `d` -/

/-- **(1)** `h i = 0` for every `i > d`. -/
theorem hcoef_eq_zero (d : ℕ) (P : Polynomial ℚ) (hP : P.natDegree ≤ d) (i : ℕ) (hi : d < i) :
    hcoef d P i = 0 := by
  unfold hcoef Num
  rw [coeff_one_sub_X_pow_mul]
  have hQ : (P.comp (-Polynomial.X)).natDegree ≤ d := by
    rw [Polynomial.natDegree_comp]; simpa using hP
  rw [← alt_sum_eval_add d (P.comp (-Polynomial.X)) hQ (-(i : ℚ))]
  refine sum_congr rfl fun p hp => ?_
  have hp' : p ≤ i := by simp at hp; omega
  rw [if_pos hp', seqA, Polynomial.eval_comp, Nat.cast_sub hp']
  simp only [Polynomial.eval_neg, Polynomial.eval_X]
  congr 2; ring

/-- The constant term: `h 0 = P(0)` (no degree hypothesis needed). -/
theorem hcoef_zero (d : ℕ) (P : Polynomial ℚ) : hcoef d P 0 = P.eval 0 := by
  unfold hcoef Num
  rw [coeff_one_sub_X_pow_mul, sum_eq_single 0]
  · simp [seqA]
  · intro p _ hp0
    rw [if_neg (by omega), mul_zero]
  · intro h; simp at h

/-- `Num` as a polynomial: its truncation below degree `d + 1`. -/
noncomputable def numPoly (d : ℕ) (P : Polynomial ℚ) : Polynomial ℚ := trunc (d + 1) (Num d P)

theorem numPoly_coeff (d : ℕ) (P : Polynomial ℚ) (hP : P.natDegree ≤ d) (i : ℕ) :
    (numPoly d P).coeff i = hcoef d P i := by
  rw [numPoly, coeff_trunc]
  split_ifs with h
  · rfl
  · exact (hcoef_eq_zero d P hP i (by omega)).symm

/-- **(1), polynomial form.** `Num` equals the polynomial `numPoly d P` as a power series. -/
theorem coe_numPoly (d : ℕ) (P : Polynomial ℚ) (hP : P.natDegree ≤ d) :
    (numPoly d P : PowerSeries ℚ) = Num d P := by
  ext i
  rw [Polynomial.coeff_coe, numPoly_coeff d P hP]
  rfl

theorem numPoly_natDegree_le (d : ℕ) (P : Polynomial ℚ) : (numPoly d P).natDegree ≤ d := by
  have := natDegree_trunc_lt (Num d P) d
  unfold numPoly
  omega

/-! ## (2) Reciprocity -/

/-- **(2), coefficient form.** The coefficient at `j` of `(1 - X)^(d+1) * Σ_t b(t) X^t` is
`(-1)^d * h (d+1-j)` for `1 ≤ j ≤ d+1`, and `0` for `j = 0` and for `j > d+1`. -/
theorem coeff_lhs (d : ℕ) (P : Polynomial ℚ) (hP : P.natDegree ≤ d) (j : ℕ) :
    coeff j ((1 - X) ^ (d + 1) * PowerSeries.mk (seqB P)) =
      if 1 ≤ j ∧ j ≤ d + 1 then (-1) ^ d * hcoef d P (d + 1 - j) else 0 := by
  rw [coeff_one_sub_X_pow_mul]
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_neg (by omega)]
    refine sum_eq_zero fun p _ => ?_
    split_ifs with hp
    · simp [seqB]
    · simp
  by_cases hjd : d + 1 < j
  · rw [if_neg (by omega), ← alt_sum_eval_add d P hP (-(j : ℚ))]
    refine sum_congr rfl fun p hp => ?_
    have hp' : p ≤ d + 1 := by simp at hp; omega
    rw [if_pos (by omega), seqB, if_neg (by omega)]
    push_cast [Nat.cast_sub (show p ≤ j by omega)]
    ring_nf
  rw [if_pos (by omega)]
  have hfull := alt_sum_eval_add d P hP (-(j : ℚ))
  have hsplit : ∀ p, (-1 : ℚ) ^ p * ((d + 1).choose p : ℚ) * P.eval (-(j : ℚ) + p) =
      (-1 : ℚ) ^ p * ((d + 1).choose p : ℚ) * (if p < j then P.eval (-(j : ℚ) + p) else 0) +
      (-1 : ℚ) ^ p * ((d + 1).choose p : ℚ) * (if j ≤ p then P.eval (-(j : ℚ) + p) else 0) := by
    intro p
    by_cases hpj : p < j
    · rw [if_pos hpj, if_neg (by omega)]; ring
    · rw [if_neg hpj, if_pos (by omega)]; ring
  rw [sum_congr rfl (fun p _ => hsplit p), sum_add_distrib] at hfull
  have e1 : ∑ p ∈ range (d + 1 + 1), (-1 : ℚ) ^ p * ((d + 1).choose p : ℚ) *
        (if p ≤ j then seqB P (j - p) else 0) =
      ∑ p ∈ range (d + 2), (-1 : ℚ) ^ p * ((d + 1).choose p : ℚ) *
        (if p < j then P.eval (-(j : ℚ) + p) else 0) := by
    refine sum_congr rfl fun p _ => ?_
    by_cases hpj : p < j
    · rw [if_pos hpj.le, if_pos hpj, seqB, if_neg (by omega)]
      push_cast [Nat.cast_sub hpj.le]
      ring_nf
    · by_cases hpj' : p = j
      · subst hpj'; simp [seqB]
      · rw [if_neg (by omega), if_neg hpj]
  have e2 : hcoef d P (d + 1 - j) = (-1) ^ (d + 1) * ∑ p ∈ range (d + 2),
      (-1 : ℚ) ^ p * ((d + 1).choose p : ℚ) * (if j ≤ p then P.eval (-(j : ℚ) + p) else 0) := by
    unfold hcoef Num
    rw [coeff_one_sub_X_pow_mul, ← sum_range_reflect, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hp' : p ≤ d + 1 := by simp at hp; omega
    rw [show d + 1 + 1 - 1 - p = d + 1 - p by omega, Nat.choose_symm hp', neg_one_pow_sub hp']
    by_cases hjp : j ≤ p
    · rw [if_pos (by omega), if_pos hjp, seqA,
        show d + 1 - j - (d + 1 - p) = p - j by omega]
      push_cast [Nat.cast_sub hjp]
      ring_nf
    · rw [if_neg (by omega), if_neg hjp]; ring
  have hs : (-1 : ℚ) ^ d * (-1) ^ (d + 1) = -1 := by
    rw [← pow_add, show d + (d + 1) = 2 * d + 1 by ring, pow_succ, pow_mul]; norm_num
  rw [e1, e2, ← mul_assoc, hs]
  linarith

/-- **(2) Reciprocity.** As power series over `ℚ`,
`(1 - X)^(d+1) * Σ_t b(t) X^t = (-1)^d * Σ_{i=0}^{d} h(i) X^(d+1-i)`. -/
theorem reciprocity (d : ℕ) (P : Polynomial ℚ) (hP : P.natDegree ≤ d) :
    (1 - X) ^ (d + 1) * PowerSeries.mk (seqB P) =
      (-1) ^ d * ∑ i ∈ range (d + 1), C (hcoef d P i) * X ^ (d + 1 - i) := by
  ext j
  rw [coeff_lhs d P hP j, show ((-1 : PowerSeries ℚ)) ^ d = C ((-1 : ℚ) ^ d) by simp,
    coeff_C_mul, map_sum]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hj : 1 ≤ j ∧ j ≤ d + 1
  · rw [if_pos hj, sum_eq_single (d + 1 - j)]
    · rw [if_pos (by omega)]
    · intro i hi hne
      simp at hi
      rw [if_neg (by omega)]
    · intro h; simp at h; omega
  · rw [if_neg hj, sum_eq_zero, mul_zero]
    intro i hi
    simp at hi
    rw [if_neg (by omega)]

/-! ## (3) Degree and leading coefficient from the first nonzero value of `b` -/

theorem coeff_lhs_below (d m : ℕ) (P : Polynomial ℚ)
    (hvan : ∀ t, 1 ≤ t → t < m → seqB P t = 0) (j : ℕ) (hj : j < m) :
    coeff j ((1 - X) ^ (d + 1) * PowerSeries.mk (seqB P)) = 0 := by
  rw [coeff_one_sub_X_pow_mul]
  refine sum_eq_zero fun p _ => ?_
  split_ifs with hp
  · by_cases h0 : j - p = 0
    · simp [h0, seqB]
    · rw [hvan (j - p) (by omega) (by omega), mul_zero]
  · rw [mul_zero]

theorem coeff_lhs_at (d m : ℕ) (P : Polynomial ℚ)
    (hvan : ∀ t, 1 ≤ t → t < m → seqB P t = 0) :
    coeff m ((1 - X) ^ (d + 1) * PowerSeries.mk (seqB P)) = seqB P m := by
  rw [coeff_one_sub_X_pow_mul, sum_eq_single 0]
  · simp
  · intro p _ hp0
    split_ifs with hpm
    · by_cases h0 : m - p = 0
      · simp [h0, seqB]
      · rw [hvan (m - p) (by omega) (by omega), mul_zero]
    · rw [mul_zero]
  · intro h; simp at h

/-- **(3), without the hypothesis `b m ≠ 0`.** If `1 ≤ m ≤ d+1` and `b t = 0` for `1 ≤ t < m`,
then `h i = 0` for every `i > d+1-m` and `h (d+1-m) = (-1)^d * b m`. -/
theorem leading_of_vanishing (d m : ℕ) (P : Polynomial ℚ) (hP : P.natDegree ≤ d)
    (hm1 : 1 ≤ m) (hmd : m ≤ d + 1)
    (hvan : ∀ t, 1 ≤ t → t < m → seqB P t = 0) :
    (∀ i, d + 1 - m < i → hcoef d P i = 0) ∧ hcoef d P (d + 1 - m) = (-1) ^ d * seqB P m := by
  have hsq : ((-1 : ℚ) ^ d) * (-1) ^ d = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  constructor
  · intro i hi
    by_cases hid : d < i
    · exact hcoef_eq_zero d P hP i hid
    · have h1 := coeff_lhs d P hP (d + 1 - i)
      rw [coeff_lhs_below d m P hvan (d + 1 - i) (by omega), if_pos (by omega),
        show d + 1 - (d + 1 - i) = i by omega] at h1
      have h2 := congrArg (fun x => (-1 : ℚ) ^ d * x) h1
      simp only [mul_zero, ← mul_assoc, hsq, one_mul] at h2
      exact h2.symm
  · have h1 := coeff_lhs d P hP m
    rw [coeff_lhs_at d m P hvan, if_pos ⟨hm1, hmd⟩] at h1
    rw [h1, ← mul_assoc, hsq, one_mul]

/-- **(3) Corollary, as stated in the unit.** Let `1 ≤ m ≤ d+1`. If `b t = 0` for every
`1 ≤ t < m` and `b m ≠ 0`, then `h i = 0` for every `i > d+1-m`, `h (d+1-m) = (-1)^d * b m`,
and this coefficient is nonzero: the numerator has degree exactly `d+1-m`. -/
theorem numerator_degree_exact (d m : ℕ) (P : Polynomial ℚ) (hP : P.natDegree ≤ d)
    (hm1 : 1 ≤ m) (hmd : m ≤ d + 1)
    (hvan : ∀ t, 1 ≤ t → t < m → seqB P t = 0) (hbm : seqB P m ≠ 0) :
    (∀ i, d + 1 - m < i → hcoef d P i = 0) ∧ hcoef d P (d + 1 - m) = (-1) ^ d * seqB P m ∧
      hcoef d P (d + 1 - m) ≠ 0 := by
  obtain ⟨hz, hlead⟩ := leading_of_vanishing d m P hP hm1 hmd hvan
  refine ⟨hz, hlead, ?_⟩
  rw [hlead]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hbm

/-- **(3), polynomial form.** Under the hypotheses of `numerator_degree_exact`, the numerator
polynomial has `natDegree = d+1-m` and leading coefficient `(-1)^d * b m`. -/
theorem numPoly_degree_eq (d m : ℕ) (P : Polynomial ℚ) (hP : P.natDegree ≤ d)
    (hm1 : 1 ≤ m) (hmd : m ≤ d + 1)
    (hvan : ∀ t, 1 ≤ t → t < m → seqB P t = 0) (hbm : seqB P m ≠ 0) :
    (numPoly d P).natDegree = d + 1 - m ∧
      (numPoly d P).leadingCoeff = (-1) ^ d * seqB P m := by
  obtain ⟨hz, hlead, hne'⟩ := numerator_degree_exact d m P hP hm1 hmd hvan hbm
  have hne : (numPoly d P).coeff (d + 1 - m) ≠ 0 := by
    rw [numPoly_coeff d P hP]; exact hne'
  have hle : (numPoly d P).natDegree ≤ d + 1 - m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [numPoly_coeff d P hP]
    exact hz N hN
  have hdeg := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hne
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, numPoly_coeff d P hP, hlead]

end EqualCap.Reciprocity
