import EqualCap.Counting
import EqualCap.Reciprocity

/-!
# The numerator of an equal-cap slice

`count n r k m` is the number of lattice points of the `m`-th dilate of
`{x ∈ [0,r]^n : ∑ x_i = k}`, and `H n r k` is the numerator of its Ehrhart series.
For `n ≤ k ≤ r n - n` this file proves that `H` has degree exactly `n - 1`, value `1` at `0`,
and the number of interior lattice points, which is positive, as leading coefficient.
-/

namespace EqualCap

open Polynomial Finset

/-- Lattice points of the `m`-th dilate: `a : Fin n → ℕ` with `a i ≤ r m` and `∑ a i = k m`. -/
def count (n r k m : ℕ) : ℕ := (capped n (r * m) (k * m)).card

/-- The numerator of the Ehrhart series, `(1 - X)^n * Σ_m count n r k m X^m`, cut off below
degree `n`. `H_series` shows that the cut loses nothing. -/
noncomputable def H (n r k : ℕ) : ℝ[X] :=
  PowerSeries.trunc n ((1 - PowerSeries.X) ^ n * PowerSeries.mk fun m => (count n r k m : ℝ))

/-- The Ehrhart polynomial, by inclusion-exclusion over the coordinates above the cap. -/
noncomputable def EPoly (n r k : ℕ) : ℚ[X] :=
  ∑ q ∈ (range n).filter (fun q => q * r < k),
    C ((-1 : ℚ) ^ q * (n.choose q : ℚ)) * binomPoly (k - q * r) (n - 1 - q) (n - 1)

theorem EPoly_natDegree_le (n r k : ℕ) : (EPoly n r k).natDegree ≤ n - 1 := by
  unfold EPoly
  apply natDegree_sum_le_of_forall_le
  intro q _
  exact (natDegree_C_mul_le _ _).trans (binomPoly_natDegree_le _ _ _)

/-- `EPoly` takes the value `count n r k m` at every natural `m`. -/
theorem EPoly_eval {n r k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkr : k < r * n) (m : ℕ) :
    (EPoly n r k).eval (m : ℚ) = (count n r k m : ℚ) := by
  have h := card_capped_eq_sum hn (r * m) (k * m)
  have h' : (count n r k m : ℚ) = ∑ i ∈ (range (n + 1)).filter (fun i => i * (r * m + 1) ≤ k * m),
      (-1 : ℚ) ^ i * (n.choose i : ℚ) *
        ((k * m - i * (r * m + 1) + n - 1).choose (n - 1) : ℚ) := by
    unfold count; exact_mod_cast h
  rw [h', EPoly, eval_finsetSum]
  have hterm : ∀ q ∈ (range n).filter (fun q => q * r < k),
      (C ((-1 : ℚ) ^ q * (n.choose q : ℚ)) *
        binomPoly (k - q * r) (n - 1 - q) (n - 1)).eval (m : ℚ) =
      if q * (r * m + 1) ≤ k * m then (-1 : ℚ) ^ q * (n.choose q : ℚ) *
        ((k * m - q * (r * m + 1) + n - 1).choose (n - 1) : ℚ) else 0 := by
    intro q hq
    rw [mem_filter, mem_range] at hq
    rw [eval_mul, eval_C, binomPoly_eval]
    have e1 : (k - q * r) * m = k * m - q * (r * m) := by rw [Nat.sub_mul, mul_assoc]
    have e2 : q * (r * m + 1) = q * (r * m) + q := by ring
    have e3 : q * (r * m) ≤ k * m := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right m hq.2.le
    split_ifs with hc
    · rw [e1, show k * m - q * (r * m) + (n - 1 - q) = k * m - q * (r * m + 1) + n - 1 by omega]
    · have hz : ((k - q * r) * m + (n - 1 - q)).choose (n - 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by rw [e1]; omega)
      rw [hz]; simp
  rw [sum_congr rfl hterm, ← sum_filter]
  apply sum_subset_zero_on_sdiff
  · intro q hq
    simp only [mem_filter, mem_range] at hq ⊢
    exact ⟨by omega, hq.2⟩
  · intro q hq
    simp only [mem_sdiff, mem_filter, mem_range, not_and] at hq
    obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
    have hq0 : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      subst this
      exact absurd hq2 (hq3 ⟨by omega, by omega⟩)
    have hbig : k ≤ q * r := by
      by_cases hqn : q < n
      · by_contra hlt
        exact hq3 ⟨hqn, by omega⟩ hq2
      · have : q = n := by omega
        subst this; rw [mul_comm]; exact hkr.le
    have e2 : q * (r * m + 1) = q * r * m + q := by ring
    have := Nat.mul_le_mul_right m hbig
    omega
  · intro q _; rfl

/-- The real numerator is the numerator of the Ehrhart polynomial. -/
theorem H_eq {n r k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkr : k < r * n) :
    H n r k = (Reciprocity.numPoly (n - 1) (EPoly n r k)).map (algebraMap ℚ ℝ) := by
  have hn' : n - 1 + 1 = n := by omega
  ext i
  rw [Polynomial.coeff_map, H, PowerSeries.coeff_trunc, Reciprocity.numPoly,
    PowerSeries.coeff_trunc, hn']
  split_ifs with h
  · unfold Reciprocity.Num
    rw [hn', ← PowerSeries.coeff_map]
    congr 1
    rw [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X]
    congr 1
    ext t
    simp [Reciprocity.seqA, EPoly_eval hn hk hkr]
  · simp

/-- As power series, `H = (1 - X)^n * Σ_m count n r k m X^m`: this is the Ehrhart numerator. -/
theorem H_series {n r k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkr : k < r * n) :
    (H n r k : PowerSeries ℝ) =
      (1 - PowerSeries.X) ^ n * PowerSeries.mk fun m => (count n r k m : ℝ) := by
  have hn' : n - 1 + 1 = n := by omega
  have h := Reciprocity.coe_numPoly (n - 1) (EPoly n r k) (EPoly_natDegree_le n r k)
  ext i
  rw [Polynomial.coeff_coe, H_eq hn hk hkr, Polynomial.coeff_map, ← Polynomial.coeff_coe, h,
    Reciprocity.Num, hn', ← PowerSeries.coeff_map]
  congr 1
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X]
  congr 1
  ext t
  simp [Reciprocity.seqA, EPoly_eval hn hk hkr]

theorem H_natDegree_le (n r k : ℕ) (hn : 1 ≤ n) : (H n r k).natDegree ≤ n - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [H, PowerSeries.coeff_trunc, if_neg (by omega)]

/-- There are capped vectors of every sum `s ≤ n c`. -/
theorem capped_nonempty : ∀ (n c s : ℕ), s ≤ n * c → (capped n c s).Nonempty := by
  intro n
  induction n with
  | zero =>
    intro c s hs
    refine ⟨Fin.elim0, ?_⟩
    rw [mem_capped]
    refine ⟨fun i => i.elim0, ?_⟩
    simp; omega
  | succ n ih =>
    intro c s hs
    obtain ⟨a, ha⟩ := ih c (s - min c s) (by
      rw [Nat.succ_mul] at hs; omega)
    rw [mem_capped] at ha
    refine ⟨Fin.cons (min c s) a, ?_⟩
    rw [mem_capped]
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simpa using ha.1 i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ha.2]
      omega

/-- The slice has an interior lattice point when `n ≤ k ≤ r n - n`. -/
theorem interior_card_pos {n r k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) (hk' : k + n ≤ r * n) :
    0 < (interior n r k).card := by
  have hr : 2 ≤ r := by
    by_contra h
    have : r * n ≤ 1 * n := Nat.mul_le_mul_right n (by omega)
    omega
  rw [card_interior_eq_card_capped hr hk, card_pos]
  apply capped_nonempty
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have : (s + 2) * n = n * s + 2 * n := by ring
  simp only [Nat.add_sub_cancel]
  omega

/-- Reciprocity at `-1`: the value there is, up to sign, the number of interior points. -/
theorem EPoly_eval_neg_one {n r k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) (hk' : k + n ≤ r * n) :
    (-1 : ℚ) ^ (n - 1) * (EPoly n r k).eval (-((1 : ℕ) : ℚ)) = ((interior n r k).card : ℚ) := by
  have hr : 2 ≤ r := by
    by_contra h
    have : r * n ≤ 1 * n := Nat.mul_le_mul_right n (by omega)
    omega
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have h := card_capped_eq_sum hn s (k - n)
  have h' : ((interior n (s + 2) k).card : ℚ) =
      ∑ i ∈ (range (n + 1)).filter (fun i => i * (s + 1) ≤ k - n),
      (-1 : ℚ) ^ i * (n.choose i : ℚ) *
        ((k - n - i * (s + 1) + n - 1).choose (n - 1) : ℚ) := by
    rw [card_interior_eq_card_capped hr hk]; simp only [Nat.add_sub_cancel]; exact_mod_cast h
  have hsq : ((-1 : ℚ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [h', EPoly, eval_finsetSum, mul_sum]
  have hterm : ∀ q ∈ (range n).filter (fun q => q * (s + 2) < k),
      (-1 : ℚ) ^ (n - 1) * (C ((-1 : ℚ) ^ q * (n.choose q : ℚ)) *
        binomPoly (k - q * (s + 2)) (n - 1 - q) (n - 1)).eval (-((1 : ℕ) : ℚ)) =
      if q * (s + 1) ≤ k - n then (-1 : ℚ) ^ q * (n.choose q : ℚ) *
        ((k - n - q * (s + 1) + n - 1).choose (n - 1) : ℚ) else 0 := by
    intro q hq
    rw [mem_filter, mem_range] at hq
    have e2 : q * (s + 2) = q * (s + 1) + q := by ring
    have hN : ((k - q * (s + 1) - 1 : ℕ) : ℚ) =
        ((k - q * (s + 2) : ℕ) : ℚ) * ((1 : ℕ) : ℚ) - ((n - 1 - q : ℕ) : ℚ)
          + ((n - 1 : ℕ) : ℚ) - 1 := by
      have : k - q * (s + 1) - 1 + (n - 1 - q) + 1 = k - q * (s + 2) + (n - 1) := by omega
      have h2 : ((k - q * (s + 1) - 1 : ℕ) : ℚ) + ((n - 1 - q : ℕ) : ℚ) + 1 =
          ((k - q * (s + 2) : ℕ) : ℚ) + ((n - 1 : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at h2 ⊢
      linarith
    rw [eval_mul, eval_C, binomPoly_eval_neg _ _ _ _ _ hN]
    have hre : (-1 : ℚ) ^ (n - 1) * ((-1 : ℚ) ^ q * (n.choose q : ℚ) *
        ((-1) ^ (n - 1) * ((k - q * (s + 1) - 1).choose (n - 1) : ℚ))) =
        (-1 : ℚ) ^ q * (n.choose q : ℚ) * ((k - q * (s + 1) - 1).choose (n - 1) : ℚ) := by
      linear_combination ((-1 : ℚ) ^ q * (n.choose q : ℚ) *
        ((k - q * (s + 1) - 1).choose (n - 1) : ℚ)) * hsq
    rw [hre]
    split_ifs with hc
    · rw [show k - q * (s + 1) - 1 = k - n - q * (s + 1) + n - 1 by omega]
    · have hz : (k - q * (s + 1) - 1).choose (n - 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hz]; simp
  rw [sum_congr rfl hterm, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext q
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩
    have hqn : q ≠ n := by
      rintro rfl
      have : (s + 2) * q = q * (s + 1) + q := by ring
      omega
    have e2 : q * (s + 2) = q * (s + 1) + q := by ring
    exact ⟨⟨by omega, by omega⟩, h3⟩

/-- **The shape of `H`.** Degree `n - 1`, positive leading coefficient, `H(0) = 1`. -/
theorem H_shape {n r k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) (hk' : k + n ≤ r * n) :
    (H n r k).natDegree = n - 1 ∧
      (H n r k).leadingCoeff = ((interior n r k).card : ℝ) ∧
      0 < (H n r k).leadingCoeff ∧ (H n r k).eval 0 = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hkr : k < r * n := by omega
  have hpos := interior_card_pos hn hk hk'
  have hrec := EPoly_eval_neg_one hn hk hk'
  have hb : (-1 : ℚ) ^ (n - 1) * Reciprocity.seqB (EPoly n r k) 1 =
      ((interior n r k).card : ℚ) := by
    rw [Reciprocity.seqB, if_neg one_ne_zero]; exact hrec
  have hb0 : Reciprocity.seqB (EPoly n r k) 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hb
    have : ((interior n r k).card : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact this hb.symm
  obtain ⟨hdeg, hlc⟩ := Reciprocity.numPoly_degree_eq (n - 1) 1 (EPoly n r k)
    (EPoly_natDegree_le n r k) le_rfl (by omega) (fun t h1 h2 => by omega) hb0
  have hinj : Function.Injective (algebraMap ℚ ℝ) := (algebraMap ℚ ℝ).injective
  have hlcR : (H n r k).leadingCoeff = ((interior n r k).card : ℝ) := by
    rw [H_eq hn hk1 hkr, leadingCoeff_map_of_injective hinj, hlc, hb]; simp
  refine ⟨?_, hlcR, ?_, ?_⟩
  · rw [H_eq hn hk1 hkr, natDegree_map_eq_of_injective hinj, hdeg]; omega
  · rw [hlcR]; exact_mod_cast hpos
  · rw [← coeff_zero_eq_eval_zero, H, PowerSeries.coeff_trunc, if_pos (by omega),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_sub, map_one,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_mk]
    have : count n r k 0 = 1 := by
      have h := EPoly_eval hn hk1 hkr 0
      have hz : (capped n 0 0).card = 1 := by
        rw [card_eq_one]
        refine ⟨0, ?_⟩
        ext a
        rw [mem_capped, mem_singleton]
        constructor
        · rintro ⟨h1, -⟩; funext i; exact Nat.le_zero.mp (h1 i)
        · rintro rfl; simp
      simpa [count] using hz
    rw [this]; simp

end EqualCap
