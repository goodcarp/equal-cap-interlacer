import Mathlib

/-!
# Counting lattice points under a cap

`capped n c s` is the set of `a : Fin n → ℕ` with every `a i ≤ c` and `∑ a i = s`.
`card_capped_eq_sum` is inclusion-exclusion for its size. `interior n t s` asks for
`1 ≤ a i ≤ t - 1`. Most of this is taken from the repository `hypersimplex-real-rootedness`.
-/

namespace EqualCap

open Polynomial Finset

/-- The capped vectors: `a : Fin n → ℕ` with `a i ≤ t` for every `i` and `∑ i, a i = s`. -/
def capped (n t s : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => range (t + 1)).filter (fun a => ∑ i, a i = s)

theorem mem_capped {n t s : ℕ} {a : Fin n → ℕ} :
    a ∈ capped n t s ↔ (∀ i, a i ≤ t) ∧ ∑ i, a i = s := by
  simp [capped, Fintype.mem_piFinset]

/-- (1) Counting by a generating polynomial: the number of `a : Fin n → ℕ` with `a i ≤ t` and
`∑ a i = s` is the coefficient of `X ^ s` in `(1 + X + ... + X ^ t) ^ n`, over any commutative
semiring. -/
theorem card_capped_eq_coeff {R : Type*} [CommSemiring R] (n t s : ℕ) :
    ((capped n t s).card : R) = ((∑ a ∈ range (t + 1), (X : R[X]) ^ a) ^ n).coeff s := by
  have h : (∑ a ∈ range (t + 1), (X : R[X]) ^ a) ^ n
      = ∑ a ∈ Fintype.piFinset (fun _ : Fin n => range (t + 1)), (X : R[X]) ^ (∑ i, a i) := by
    rw [← Fin.prod_const, prod_univ_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [prod_pow_eq_pow_sum]
  rw [h, finsetSum_coeff]
  simp_rw [coeff_X_pow]
  rw [sum_boole, capped]
  congr 2
  ext a
  simp [eq_comm]

/-- The interior vectors: `a : Fin n → ℕ` with `1 ≤ a i ≤ t - 1` and `∑ i, a i = s`
(used for `t ≥ 2`). -/
def interior (n t s : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Icc 1 (t - 1)).filter (fun a => ∑ i, a i = s)

theorem mem_interior {n t s : ℕ} {a : Fin n → ℕ} :
    a ∈ interior n t s ↔ (∀ i, 1 ≤ a i ∧ a i ≤ t - 1) ∧ ∑ i, a i = s := by
  simp [interior, Fintype.mem_piFinset]

theorem sum_pred_of_pos {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 1 ≤ a i) :
    ∑ i, (a i - 1) + n = ∑ i, a i := by
  have : ∑ i, (a i - 1) + ∑ _i : Fin n, 1 = ∑ i, a i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)
  simpa using this

/-- The shift `a_i ↦ a_i - 1`: interior vectors with sum `s` correspond
to capped vectors with cap `t - 2` and sum `s - n`. -/
theorem card_interior_eq_card_capped {n t s : ℕ} (ht : 2 ≤ t) (hs : n ≤ s) :
    (interior n t s).card = (capped n (t - 2) (s - n)).card := by
  refine card_nbij' (fun a i => a i - 1) (fun a i => a i + 1) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_coe, mem_interior] at ha
    rw [mem_coe, mem_capped]
    have := sum_pred_of_pos (fun i => (ha.1 i).1)
    refine ⟨fun i => ?_, ?_⟩
    · have := ha.1 i
      dsimp only
      omega
    · dsimp only
      omega
  · intro a ha
    rw [mem_coe, mem_capped] at ha
    rw [mem_coe, mem_interior]
    refine ⟨fun i => ?_, ?_⟩
    · have := ha.1 i
      dsimp only
      omega
    · dsimp only
      rw [sum_add_distrib, ha.2]
      simp
      omega
  · intro a ha
    rw [mem_coe, mem_interior] at ha
    funext i
    have := ha.1 i
    dsimp only
    omega
  · intro a ha
    funext i
    dsimp only
    omega

/-- One binomial term of `(1 - X^(t+1))^n (1 - X)^(-n)`, read at degree `N`. -/
theorem coeff_term (n t N m : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff N ((-(PowerSeries.X : PowerSeries ℤ) ^ (t + 1)) ^ m * 1 ^ (n - m) *
      ((n.choose m : ℕ) : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ n).val) =
      (-1 : ℤ) ^ m * (n.choose m : ℤ) *
        (if (t + 1) * m ≤ N then ((n - 1 + (N - (t + 1) * m)).choose (n - 1) : ℤ) else 0) := by
  have h1 : (-(PowerSeries.X : PowerSeries ℤ) ^ (t + 1)) ^ m * 1 ^ (n - m) *
      ((n.choose m : ℕ) : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ n).val =
      PowerSeries.C ((-1 : ℤ) ^ m * (n.choose m : ℤ)) *
        (PowerSeries.X ^ ((t + 1) * m) * (PowerSeries.invOneSubPow ℤ n).val) := by
    rw [neg_pow, ← pow_mul, one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [h1, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hn]
  split_ifs
  · rw [PowerSeries.coeff_mk]
  · rfl

/-- **(L1)** For `n ≥ 1`: the number of `a : Fin n → ℕ` with `a i ≤ c` and `Σ a i = s` is
`Σ_{i ≤ n, i (c+1) ≤ s} (-1)^i C(n,i) C(s - i (c+1) + n - 1, n - 1)`. The proof reads the
coefficient of `X^s` in `(1 + ... + X^c)^n = (1 - X^(c+1))^n (1 - X)^(-n)`, as in
`RootFilter.E_eq_coeff`, and uses `RootFilter.coeff_term` for one binomial term. -/
theorem card_capped_eq_sum {n : ℕ} (hn : 1 ≤ n) (c s : ℕ) :
    ((capped n c s).card : ℤ) =
      ∑ i ∈ (range (n + 1)).filter (fun i => i * (c + 1) ≤ s),
        (-1 : ℤ) ^ i * (n.choose i : ℤ) * ((s - i * (c + 1) + n - 1).choose (n - 1) : ℤ) := by
  rw [card_capped_eq_coeff, ← Polynomial.coeff_coe]
  have hcoe : (((∑ a ∈ range (c + 1), (Polynomial.X : Polynomial ℤ) ^ a) ^ n : Polynomial ℤ) :
      PowerSeries ℤ) = (∑ a ∈ range (c + 1), (PowerSeries.X : PowerSeries ℤ) ^ a) ^ n := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_pow, map_sum]
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hcoe]
  have hG : (1 - PowerSeries.X : PowerSeries ℤ) ^ n * (PowerSeries.invOneSubPow ℤ n).val = 1 := by
    have := (PowerSeries.invOneSubPow ℤ n).inv_val
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at this
  have hP := geom_sum_mul_neg (PowerSeries.X : PowerSeries ℤ) (c + 1)
  have key : (∑ a ∈ range (c + 1), (PowerSeries.X : PowerSeries ℤ) ^ a) ^ n =
      (-(PowerSeries.X : PowerSeries ℤ) ^ (c + 1) + 1) ^ n *
        (PowerSeries.invOneSubPow ℤ n).val := by
    rw [neg_add_eq_sub, ← hP, mul_pow, mul_assoc, hG, mul_one]
  rw [key, add_pow, sum_mul, map_sum]
  simp only [coeff_term n c s _ hn]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rw [mul_comm (c + 1) i]
  split_ifs with h
  · rw [show n - 1 + (s - i * (c + 1)) = s - i * (c + 1) + n - 1 by omega]
  · simp

/-- The polynomial `(1/m!) ∏_{i<m} (a X + b - i)`; at a natural `t` its value is `C(a t + b, m)`. -/
noncomputable def binomPoly (a b m : ℕ) : ℚ[X] :=
  C ((m.factorial : ℚ)⁻¹) * (descPochhammer ℚ m).comp (C (a : ℚ) * X + C (b : ℚ))

theorem binomPoly_eval (a b m t : ℕ) :
    (binomPoly a b m).eval (t : ℚ) = ((a * t + b).choose m : ℚ) := by
  unfold binomPoly
  rw [eval_mul, eval_C, eval_comp]
  have h : (C (a : ℚ) * X + C (b : ℚ)).eval (t : ℚ) = ((a * t + b : ℕ) : ℚ) := by
    simp
  rw [h, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

theorem binomPoly_natDegree_le (a b m : ℕ) : (binomPoly a b m).natDegree ≤ m := by
  unfold binomPoly
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_comp_le.trans ?_
  rw [descPochhammer_natDegree]
  calc m * natDegree (C (a : ℚ) * X + C (b : ℚ)) ≤ m * 1 :=
        Nat.mul_le_mul_left _ natDegree_linear_le
    _ = m := mul_one m

/-- Upper negation for the polynomial binomial `binomPoly a b m` (value `C(a t + b, m)` at a
natural `t`): at `-t` its value is `(-1)^m C(N, m)` whenever `N = a t - b + m - 1` as rationals. -/
theorem binomPoly_eval_neg (a b m t N : ℕ) (hN : (N : ℚ) = a * t - b + m - 1) :
    (binomPoly a b m).eval (-(t : ℚ)) = (-1) ^ m * (N.choose m : ℚ) := by
  unfold binomPoly
  rw [eval_mul, eval_C, eval_comp]
  have h1 : (C (a : ℚ) * X + C (b : ℚ)).eval (-(t : ℚ)) = -((a : ℚ) * t - b) := by
    simp; ring
  rw [h1, descPochhammer_eval_eq_ascPochhammer,
    show -((a : ℚ) * t - b) - m + 1 = -(N : ℚ) by rw [hN]; ring,
    ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have : (m.factorial : ℚ) ≠ 0 := by positivity
  field_simp

end EqualCap
