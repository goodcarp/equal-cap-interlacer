import Mathlib

/-!
# From alternating signs to roots

If a real polynomial of degree `D` with positive leading coefficient alternates in sign on an
ordered grid that starts at zero, it has `D` simple negative zeros, one in each gap of the grid.
Nothing about slices is used here. Taken from the repository `hypersimplex-real-rootedness`.
-/

open Polynomial Filter

namespace EqualCap

namespace Criterion

/-- Intermediate value theorem for a real polynomial: opposite signs at `a < b` give a root in the
open interval `(a, b)`. -/
lemma exists_root_of_mul_neg (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (h : p.eval a * p.eval b < 0) : ∃ c ∈ Set.Ioo a b, p.eval c = 0 := by
  have hc : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  rcases lt_trichotomy (p.eval a) 0 with ha | ha | ha
  · have hb : 0 < p.eval b := by nlinarith
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo hab.le hc ⟨ha, hb⟩
    exact ⟨c, hc, hc0⟩
  · rw [ha, zero_mul] at h; exact absurd h (lt_irrefl 0)
  · have hb : p.eval b < 0 := by nlinarith
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Ioo' hab.le hc ⟨hb, ha⟩
    exact ⟨c, hc, hc0⟩

/-- The sign at minus infinity: a real polynomial of degree `D ≥ 1` with positive leading
coefficient has sign `(-1)^D` at all sufficiently negative arguments; in particular below any
given bound `b`. -/
lemma exists_sign_atBot (p : ℝ[X]) (hD : 1 ≤ p.natDegree) (hlc : 0 < p.leadingCoeff) (b : ℝ) :
    ∃ w < b, 0 < (-1) ^ p.natDegree * p.eval w := by
  have hne : ((-1 : ℝ) ^ p.natDegree) ≠ 0 := pow_ne_zero _ (by norm_num)
  -- `r(x) = (-1)^D p(-x)` has the same degree and the same leading coefficient as `p`.
  set r : ℝ[X] := C ((-1 : ℝ) ^ p.natDegree) * p.comp (-X) with hr
  have hnat : (p.comp (-X)).natDegree = p.natDegree := by
    rw [natDegree_comp]; simp
  have hlcq : (p.comp (-X)).leadingCoeff = p.leadingCoeff * (-1) ^ p.natDegree := by
    rw [leadingCoeff_comp (by simp)]; simp
  have hdeg : 0 < r.degree := by
    rw [← natDegree_pos_iff_degree_pos, hr, natDegree_C_mul hne, hnat]; omega
  have hlcr : 0 ≤ r.leadingCoeff := by
    rw [hr, leadingCoeff_mul, leadingCoeff_C, hlcq]
    rcases neg_one_pow_eq_or ℝ p.natDegree with h | h <;> rw [h] <;> linarith
  have ht := r.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlcr
  obtain ⟨x, hx1, hx2⟩ := ((ht.eventually_gt_atTop 0).and (eventually_gt_atTop (-b))).exists
  refine ⟨-x, by linarith, ?_⟩
  simpa [r, eval_comp] using hx1

end Criterion

open Criterion

/-- **From alternating signs to roots.** A real polynomial `p` of degree `D ≥ 1` with positive
leading coefficient, and nodes `0 = y 0 > y 1 > ... > y (D-1)` with `(-1)^j p(y j) > 0` for all
`j < D`. Then there are roots `z 1 > ... > z D` of `p` with `z j ∈ (y j, y (j-1))` for
`1 ≤ j ≤ D-1` and `z D < y (D-1)`; these are all the roots of `p`; `p` has exactly `D` roots,
distinct, negative and simple; and `p` splits over `ℝ`. -/
theorem roots_of_alternating_signs (p : ℝ[X]) (D : ℕ) (hdeg : p.natDegree = D) (hD : 1 ≤ D)
    (hlc : 0 < p.leadingCoeff) (y : ℕ → ℝ) (hy : StrictAntiOn y (Set.Iio D)) (hy0 : y 0 = 0)
    (hsign : ∀ j < D, 0 < (-1) ^ j * p.eval (y j)) :
    ∃ z : ℕ → ℝ,
      StrictAntiOn z (Set.Icc 1 D) ∧
      (∀ j, 1 ≤ j → j < D → y j < z j ∧ z j < y (j - 1)) ∧
      z D < y (D - 1) ∧
      (∀ j ∈ Set.Icc 1 D, p.IsRoot (z j)) ∧
      p.roots.toFinset = (Finset.Icc 1 D).image z ∧
      Multiset.card p.roots = D ∧
      p.roots.Nodup ∧
      (∀ r ∈ p.roots, r < 0) ∧
      (∀ r ∈ p.roots, p.rootMultiplicity r = 1) ∧
      p.Splits := by
  -- consecutive nodes carry opposite signs
  have hcons : ∀ i, i + 1 < D → p.eval (y (i + 1)) * p.eval (y i) < 0 := by
    intro i hi
    have h1 := hsign i (by omega)
    have h2 := hsign (i + 1) hi
    rw [pow_succ] at h2
    rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] at h1 h2 <;> nlinarith
  -- a root in each open interval `(y j, y (j-1))`, `1 ≤ j ≤ D-1`
  have hint : ∀ j, 1 ≤ j → j < D → ∃ c ∈ Set.Ioo (y j) (y (j - 1)), p.eval c = 0 := by
    intro j hj1 hjD
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact exists_root_of_mul_neg p
      (hy (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) (by omega)) (hcons i hjD)
  -- a root below the last node, from the sign at minus infinity
  have hlast : ∃ c < y (D - 1), p.eval c = 0 := by
    obtain ⟨w, hw, hw0⟩ := exists_sign_atBot p (hdeg ▸ hD) hlc (y (D - 1))
    rw [hdeg] at hw0
    have h1 := hsign (D - 1) (by omega)
    have hpw : p.eval w * p.eval (y (D - 1)) < 0 := by
      obtain ⟨i, rfl⟩ : ∃ i, D = i + 1 := ⟨D - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h1 ⊢
      rw [pow_succ] at hw0
      rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] at h1 hw0 <;> nlinarith
    obtain ⟨c, hc, hc0⟩ := exists_root_of_mul_neg p hw hpw
    exact ⟨c, hc.2, hc0⟩
  have hchoice : ∀ j : ℕ, ∃ c : ℝ, p.eval c = 0 ∧ (1 ≤ j → j < D → y j < c ∧ c < y (j - 1)) ∧
      (D ≤ j → c < y (D - 1)) := by
    intro j
    by_cases hj : 1 ≤ j ∧ j < D
    · obtain ⟨c, hc, hc0⟩ := hint j hj.1 hj.2
      exact ⟨c, hc0, fun _ _ => hc, fun h => absurd h (by omega)⟩
    · obtain ⟨c, hc, hc0⟩ := hlast
      exact ⟨c, hc0, fun a b => absurd ⟨a, b⟩ hj, fun _ => hc⟩
  choose z hz0 hzI hzD using hchoice
  have hp0 : p ≠ 0 := by
    intro h; rw [h, leadingCoeff_zero] at hlc; exact lt_irrefl 0 hlc
  have hzup : ∀ j, 1 ≤ j → j ≤ D → z j < y (j - 1) := by
    intro j hj1 hjD
    rcases lt_or_eq_of_le hjD with h | h
    · exact (hzI j hj1 h).2
    · subst h; exact hzD _ le_rfl
  -- the roots are strictly decreasing, hence distinct
  have hzanti : StrictAntiOn z (Set.Icc 1 D) := by
    intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    have h1 : z b < y (b - 1) := hzup b hb.1 hb.2
    have h2 : y (b - 1) ≤ y a := by
      rcases lt_or_eq_of_le (show a ≤ b - 1 by omega) with h | h
      · exact (hy (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h).le
      · rw [h]
    have h3 : y a < z a := (hzI a ha.1 (by omega)).1
    linarith
  have hroot : ∀ j ∈ Set.Icc 1 D, p.IsRoot (z j) := fun j _ => hz0 j
  -- counting: `D` distinct roots against at most `D` roots
  set Z := (Finset.Icc 1 D).image z with hZ
  have hZcard : Z.card = D := by
    rw [hZ, Finset.card_image_of_injOn (by simpa using hzanti.injOn)]; simp
  have hZsub : Z ⊆ p.roots.toFinset := by
    intro r hr
    rw [hZ, Finset.mem_image] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    rw [Multiset.mem_toFinset, mem_roots hp0]
    exact hz0 j
  have hle1 : Z.card ≤ p.roots.toFinset.card := Finset.card_le_card hZsub
  have hle2 : p.roots.toFinset.card ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
  have hle3 : Multiset.card p.roots ≤ p.natDegree := card_roots' p
  have hcard : Multiset.card p.roots = D := by omega
  have hnodup : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have hZeq : p.roots.toFinset = Z := (Finset.eq_of_subset_of_card_le hZsub (by omega)).symm
  have hneg : ∀ r ∈ p.roots, r < 0 := by
    intro r hr
    have : r ∈ Z := by rw [← hZeq]; exact Multiset.mem_toFinset.mpr hr
    rw [hZ, Finset.mem_image] at this
    obtain ⟨j, hj, rfl⟩ := this
    rw [Finset.mem_Icc] at hj
    have h1 := hzup j hj.1 hj.2
    have h2 : y (j - 1) ≤ y 0 := by
      rcases Nat.eq_zero_or_pos (j - 1) with h | h
      · rw [h]
      · exact (hy (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h).le
    linarith
  refine ⟨z, hzanti, hzI, hzD D le_rfl, hroot, hZeq, hcard, hnodup, hneg, ?_, ?_⟩
  · intro r hr
    classical
    rw [← count_roots]; exact Multiset.count_eq_one_of_mem hnodup hr
  · rw [splits_iff_card_roots, hcard, hdeg]

end EqualCap
