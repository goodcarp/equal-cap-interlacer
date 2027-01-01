import EqualCap.Main

/-!
# The theorem for `n = 3`, with no hypothesis left

In three coordinates the grid is the single point `27/64`. The numerator of the slice is
`1 + (E - 3) t + I t^2`, where `E` and `I` count the lattice points of the polygon and of its
interior. The sign at `-27/64` follows from `E ≥ I + 6`, which holds for every cap and level.
-/

namespace EqualCap

open Polynomial Finset

theorem grid_three : grid 3 1 = 27 / 64 := by
  have a1 : ((1 : ℕ) : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 3 := by push_cast; ring
  have a2 : (((1 : ℕ) : ℝ) + 1 / 2) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast; ring
  rw [grid, a1, a2, Real.sin_pi_div_three, Real.sin_pi_div_two, div_one, div_pow, pow_mul,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- `count` at the first dilate, in three coordinates. -/
theorem count_three (r k : ℕ) : ((capped 3 r k).card : ℤ) =
    ((k + 2).choose 2 : ℤ) - (if r + 1 ≤ k then 3 * ((k - (r + 1) + 2).choose 2 : ℤ) else 0)
      + (if 2 * (r + 1) ≤ k then 3 * ((k - 2 * (r + 1) + 2).choose 2 : ℤ) else 0)
      - (if 3 * (r + 1) ≤ k then ((k - 3 * (r + 1) + 2).choose 2 : ℤ) else 0) := by
  have h := card_capped_eq_sum (n := 3) (by norm_num) r k
  have e : ∀ a : ℕ, a + 3 - 1 = a + 2 := fun _ => rfl
  have c1 : Nat.choose 3 1 = 3 := rfl
  have c2 : Nat.choose 3 2 = 3 := rfl
  rw [h, sum_filter]
  simp only [e, sum_range_succ, sum_range_zero, c1, c2, Nat.choose_zero_right,
    Nat.choose_self, zero_mul, one_mul, Nat.zero_le, if_true, Nat.sub_zero]
  split_ifs <;> push_cast <;> ring

theorem two_choose (a : ℕ) : 2 * ((a + 2).choose 2 : ℤ) = (a + 2) * (a + 1) := by
  have h := Nat.choose_two_right (a + 2)
  have h2 : 2 ∣ (a + 2) * (a + 2 - 1) := (Nat.even_mul_pred_self (a + 2)).two_dvd
  have : 2 * (a + 2).choose 2 = (a + 2) * (a + 1) := by
    rw [h, Nat.mul_div_cancel' h2]; rfl
  exact_mod_cast this

/-- The polygon has at least six more lattice points than its interior. -/
theorem boundary_three {r k : ℕ} (hk : 3 ≤ k) (hk' : k + 3 ≤ r * 3) :
    (interior 3 r k).card + 6 ≤ (capped 3 r k).card := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 3 := ⟨k - 3, by omega⟩
  rw [card_interior_eq_card_capped (by omega) (by omega)]
  simp only [Nat.add_sub_cancel]
  have hE := count_three (s + 2) (l + 3)
  have hI := count_three s l
  zify
  have t := two_choose
  have n3 : ¬ 3 * (s + 2 + 1) ≤ l + 3 := by omega
  have n3' : ¬ 3 * (s + 1) ≤ l := by omega
  rw [if_neg n3] at hE
  rw [if_neg n3'] at hI
  have a0 := t (l + 3)
  have b0 := t l
  rcases Nat.lt_or_ge l s with h1 | h1
  · have g1 : ¬ s + 2 + 1 ≤ l + 3 := by omega
    have g2 : ¬ 2 * (s + 2 + 1) ≤ l + 3 := by omega
    have g3 : ¬ s + 1 ≤ l := by omega
    have g4 : ¬ 2 * (s + 1) ≤ l := by omega
    rw [if_neg g1, if_neg g2] at hE
    rw [if_neg g3, if_neg g4] at hI
    push_cast at a0 b0
    linarith
  · obtain ⟨u, rfl⟩ : ∃ u, l = s + u := ⟨l - s, by omega⟩
    have a1 : (if s + 2 + 1 ≤ s + u + 3 then
        3 * ((s + u + 3 - (s + 2 + 1) + 2).choose 2 : ℤ) else 0) * 2 = 3 * ((u + 2) * (u + 1)) := by
      split_ifs with h
      · rw [show s + u + 3 - (s + 2 + 1) = u by omega]; linarith [t u]
      · omega
    have b1 : (if s + 1 ≤ s + u then 3 * ((s + u - (s + 1) + 2).choose 2 : ℤ) else 0) * 2 =
        3 * ((u + 1) * u) := by
      split_ifs with h
      · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
        rw [show s + (v + 1) - (s + 1) = v by omega]
        have := t v; push_cast; linarith
      · obtain rfl : u = 0 := by omega
        simp
    rcases Nat.lt_or_ge u (s + 1) with h2 | h2
    · have g2 : ¬ 2 * (s + 2 + 1) ≤ s + u + 3 := by omega
      have g4 : ¬ 2 * (s + 1) ≤ s + u := by omega
      rw [if_neg g2] at hE
      rw [if_neg g4] at hI
      push_cast at a0 b0
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, u = s + 1 + v := ⟨u - (s + 1), by omega⟩
      have b2 : (if 2 * (s + 1) ≤ s + (s + 1 + v) then
          3 * ((s + (s + 1 + v) - 2 * (s + 1) + 2).choose 2 : ℤ) else 0) * 2 =
          3 * ((v + 1) * v) := by
        split_ifs with h
        · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
          rw [show s + (s + 1 + (w + 1)) - 2 * (s + 1) = w by omega]
          have := t w; push_cast; linarith
        · obtain rfl : v = 0 := by omega
          simp
      have a2 : (if 2 * (s + 2 + 1) ≤ s + (s + 1 + v) + 3 then
          3 * ((s + (s + 1 + v) + 3 - 2 * (s + 2 + 1) + 2).choose 2 : ℤ) else 0) * 2 =
          3 * (v * (v - 1)) := by
        split_ifs with h
        · obtain ⟨w, rfl⟩ : ∃ w, v = w + 2 := ⟨v - 2, by omega⟩
          rw [show s + (s + 1 + (w + 2)) + 3 - 2 * (s + 2 + 1) = w by omega]
          have := t w; push_cast; linarith
        · have hv : v < 2 := by omega
          interval_cases v <;> simp
      have hv : (v : ℤ) + 1 ≤ s := by omega
      have cu : ((s + 1 + v : ℕ) : ℤ) = s + 1 + v := by push_cast; ring
      rw [cu] at a1 b1
      push_cast at a0 b0
      linarith

/-- **Theorem 1 for `n = 3`**, for every cap `r` and every level `3 ≤ k ≤ 3r - 3`. -/
theorem signTheorem_three {r k : ℕ} (hk : 3 ≤ k) (hk' : k + 3 ≤ r * 3) : SignTheorem 3 r k := by
  intro j h1 h2
  obtain rfl : j = 1 := by omega
  obtain ⟨hdeg, hlc, -, h0⟩ := H_shape (n := 3) (by norm_num) hk hk'
  have c0 : (H 3 r k).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, h0]
  have c2 : (H 3 r k).coeff 2 = ((interior 3 r k).card : ℝ) := by
    rw [← hlc, leadingCoeff, hdeg]
  have c1 : (H 3 r k).coeff 1 = ((capped 3 r k).card : ℝ) - 3 := by
    have hz : count 3 r k 0 = 1 := by
      have h := c0
      rw [H, PowerSeries.coeff_trunc, if_pos (by norm_num),
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_sub, map_one,
        PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_mk] at h
      have h' : (count 3 r k 0 : ℝ) = 1 := by simpa using h
      exact_mod_cast h'
    have ho : count 3 r k 1 = (capped 3 r k).card := by simp [count]
    rw [H, PowerSeries.coeff_trunc, if_pos (by norm_num),
      show ((1 : PowerSeries ℝ) - PowerSeries.X) ^ 3 * (PowerSeries.mk fun m => (count 3 r k m : ℝ))
        = PowerSeries.mk (fun m => (count 3 r k m : ℝ)) -
          PowerSeries.X * ((3 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
            PowerSeries.mk fun m => (count 3 r k m : ℝ)) by ring,
      map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, ho,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h3 : PowerSeries.constantCoeff (3 : PowerSeries ℝ) = 3 := map_ofNat _ 3
    simp [hz, h3]
  rw [grid_three, eval_eq_sum_range, hdeg]
  simp only [sum_range_succ, sum_range_zero, c0, c1, c2]
  have hb : ((interior 3 r k).card : ℝ) + 6 ≤ ((capped 3 r k).card : ℝ) := by
    exact_mod_cast boundary_three hk hk'
  have hi : (0 : ℝ) ≤ ((interior 3 r k).card : ℝ) := by positivity
  norm_num
  linarith

/-- **The whole statement for `n = 3`, with no hypothesis left.** -/
theorem oneZeroPerGap_three {r k : ℕ} (hk : 3 ≤ k) (hk' : k + 3 ≤ r * 3) :
    OneZeroPerGap 3 (H 3 r k) :=
  zeros_of_signs le_rfl hk hk' (signTheorem_three hk hk')

end EqualCap
