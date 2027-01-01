import EqualCap.Criterion
import EqualCap.Slice

/-!
# One interlacer: from the signs to the zeros

`grid n j = (sin(jπ/n) / sin((j+1/2)π/n))^(2n)` is the grid of the paper, formula (1.1).
`SignTheorem n r k` is the statement of Theorem 1 for one slice. It is a *hypothesis* here.

* `zeros_of_signs`: Theorem 1 for a slice gives Corollary 2 (a) and (b) for that slice.
* `zeros_of_signs_combination`: the same for every nonzero combination with nonnegative
  coefficients, Corollary 2 (c).

The case `n = 3` of the hypothesis is proved in `Three.lean`.
-/

namespace EqualCap

open Polynomial Finset

/-- The grid of the paper: `x_{n,j} = (sin(jπ/n) / sin((j+1/2)π/n))^(2n)`. -/
noncomputable def grid (n j : ℕ) : ℝ :=
  (Real.sin (j * Real.pi / n) / Real.sin ((j + 1 / 2) * Real.pi / n)) ^ (2 * n)

/-- The ends of the gaps: `0` and the points `-x_{n,j}`. -/
noncomputable def node (n j : ℕ) : ℝ := if j = 0 then 0 else -grid n j

/-- The signs of `p` alternate along the grid: `(-1)^j p(-x_{n,j}) > 0` for `1 ≤ j ≤ n - 2`. -/
def Signs (n : ℕ) (p : ℝ[X]) : Prop :=
  ∀ j, 1 ≤ j → j ≤ n - 2 → 0 < (-1) ^ j * p.eval (-grid n j)

/-- The statement of Theorem 1 of the paper for one slice. -/
def SignTheorem (n r k : ℕ) : Prop := Signs n (H n r k)

/-- `p` has exactly `n - 1` zeros, all real, simple and negative: one in each gap
`(-x_{n,j}, -x_{n,j-1})`, where `x_{n,0} = 0`, and one below `-x_{n,n-2}`. -/
def OneZeroPerGap (n : ℕ) (p : ℝ[X]) : Prop :=
  ∃ z : ℕ → ℝ,
    (∀ j, 1 ≤ j → j ≤ n - 2 → node n j < z j ∧ z j < node n (j - 1)) ∧
    z (n - 1) < node n (n - 2) ∧
    p.roots.toFinset = (Finset.Icc 1 (n - 1)).image z ∧
    Multiset.card p.roots = n - 1 ∧ p.roots.Nodup ∧ (∀ x ∈ p.roots, x < 0) ∧ p.Splits

theorem sin_pos_of_lt {n : ℕ} {x : ℝ} (hn : 0 < n) (h0 : 0 < x) (h1 : x < n) :
    0 < Real.sin (x * Real.pi / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hn']; nlinarith [Real.pi_pos]

theorem grid_pos {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n - 2) : 0 < grid n j := by
  have hn : 0 < n := by omega
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjn' : (j : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : j + 2 ≤ n)
  exact pow_pos (div_pos (sin_pos_of_lt hn (by linarith) (by linarith))
    (sin_pos_of_lt hn (by linarith) (by linarith))) _

/-- The grid increases. -/
theorem grid_lt {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n - 2) :
    grid n i < grid n j := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hjn' : (j : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : j + 2 ≤ n)
  have a1 := sin_pos_of_lt hn (x := i) (by linarith) (by linarith)
  have a2 := sin_pos_of_lt hn (x := i + 1 / 2) (by linarith) (by linarith)
  have b2 := sin_pos_of_lt hn (x := j + 1 / 2) (by linarith) (by linarith)
  have hd := sin_pos_of_lt hn (x := 1 / 2) (by norm_num) (by linarith)
  have hg := sin_pos_of_lt hn (x := (j : ℝ) - i) (by linarith) (by linarith)
  unfold grid
  apply pow_lt_pow_left₀ _ (div_pos a1 a2).le (by omega)
  rw [div_lt_div_iff₀ a2 b2]
  set u := (i : ℝ) * Real.pi / n with hu
  set v := (j : ℝ) * Real.pi / n with hv
  set e := (1 / 2 : ℝ) * Real.pi / n with he
  have e1 : ((i : ℝ) + 1 / 2) * Real.pi / n = u + e := by rw [hu, he]; ring
  have e2 : ((j : ℝ) + 1 / 2) * Real.pi / n = v + e := by rw [hv, he]; ring
  have e3 : ((j : ℝ) - i) * Real.pi / n = v - u := by rw [hu, hv]; ring
  rw [e3, Real.sin_sub] at hg
  rw [e1, e2, Real.sin_add, Real.sin_add]
  nlinarith [mul_pos hd hg]

theorem node_strictAntiOn (n : ℕ) : StrictAntiOn (node n) (Set.Iio (n - 1)) := by
  intro a ha b hb hab
  simp only [Set.mem_Iio] at ha hb
  have hb0 : b ≠ 0 := by omega
  simp only [node, if_neg hb0]
  by_cases ha0 : a = 0
  · simp only [ha0, if_true]; linarith [grid_pos (n := n) (j := b) (by omega) (by omega)]
  · simp only [if_neg ha0]
    linarith [grid_lt (n := n) (i := a) (j := b) (by omega) hab (by omega)]

/-- Signs along the grid, with the right degree and ends, give one zero in each gap. -/
theorem oneZeroPerGap_of_signs {n : ℕ} (hn : 3 ≤ n) (p : ℝ[X]) (hdeg : p.natDegree = n - 1)
    (hlc : 0 < p.leadingCoeff) (h0 : 0 < p.eval 0) (hs : Signs n p) : OneZeroPerGap n p := by
  have hsign : ∀ j < n - 1, 0 < (-1) ^ j * p.eval (node n j) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simpa [node] using h0
    · simpa [node, hj0] using hs j (by omega) (by omega)
  obtain ⟨z, -, hz, hlast, -, hroots, hcard, hnodup, hneg, -, hsplit⟩ :=
    roots_of_alternating_signs p (n - 1) hdeg (by omega) hlc (node n) (node_strictAntiOn n)
      (by simp [node]) hsign
  exact ⟨z, fun j h1 h2 => hz j h1 (by omega), by simpa [Nat.sub_sub] using hlast,
    hroots, hcard, hnodup, hneg, hsplit⟩

/-- **Corollary 2 (a), (b).** If the signs of Theorem 1 hold for the slice `(n, r, k)` with
`n ≤ k ≤ r n - n`, its numerator has one zero in each gap of the grid and no others. -/
theorem zeros_of_signs {n r k : ℕ} (hn : 3 ≤ n) (hk : n ≤ k) (hk' : k + n ≤ r * n)
    (hs : SignTheorem n r k) : OneZeroPerGap n (H n r k) := by
  obtain ⟨hdeg, -, hlc, h0⟩ := H_shape (by omega) hk hk'
  exact oneZeroPerGap_of_signs hn _ hdeg hlc (by rw [h0]; norm_num) hs

/-- **Corollary 2 (c).** The same for every combination with nonnegative coefficients, not all
zero, of numerators in the same dimension `n`. The caps and levels may all be different. -/
theorem zeros_of_signs_combination {n : ℕ} (hn : 3 ≤ n) {ι : Type*} (s : Finset ι)
    (r k : ι → ℕ) (w : ι → ℝ) (hk : ∀ i ∈ s, n ≤ k i) (hk' : ∀ i ∈ s, k i + n ≤ r i * n)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∃ i ∈ s, 0 < w i)
    (hs : ∀ i ∈ s, SignTheorem n (r i) (k i)) :
    OneZeroPerGap n (∑ i ∈ s, C (w i) * H n (r i) (k i)) := by
  have shape := fun i (hi : i ∈ s) => H_shape (n := n) (by omega) (hk i hi) (hk' i hi)
  have pos : ∀ f : ι → ℝ, (∀ i ∈ s, 0 < f i) → 0 < ∑ i ∈ s, w i * f i := by
    intro f hf
    obtain ⟨i, hi, hwi⟩ := hw'
    exact sum_pos' (fun i hi => mul_nonneg (hw i hi) (hf i hi).le) ⟨i, hi, mul_pos hwi (hf i hi)⟩
  have hcoeff : 0 < (∑ i ∈ s, C (w i) * H n (r i) (k i)).coeff (n - 1) := by
    rw [finsetSum_coeff]
    simp only [coeff_C_mul]
    apply pos
    intro i hi
    have h := (shape i hi).2.2.1
    rwa [leadingCoeff, (shape i hi).1] at h
  have hle : (∑ i ∈ s, C (w i) * H n (r i) (k i)).natDegree ≤ n - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (H_natDegree_le n (r i) (k i) (by omega))
  have hdeg := natDegree_eq_of_le_of_coeff_ne_zero hle hcoeff.ne'
  apply oneZeroPerGap_of_signs hn _ hdeg
  · rw [leadingCoeff, hdeg]; exact hcoeff
  · rw [eval_finsetSum]
    simp only [eval_mul, eval_C]
    exact pos _ fun i hi => by rw [(shape i hi).2.2.2]; norm_num
  · intro j h1 h2
    rw [eval_finsetSum, mul_sum]
    simp only [eval_mul, eval_C]
    have := pos (fun i => (-1) ^ j * (H n (r i) (k i)).eval (-grid n j))
      fun i hi => hs i hi j h1 h2
    refine this.trans_eq (sum_congr rfl fun i _ => by ring)

end EqualCap
