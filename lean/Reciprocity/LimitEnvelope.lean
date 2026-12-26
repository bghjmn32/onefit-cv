import Reciprocity.LimitPoints
/-! # For large folds the envelope lies below the limit curve, up to a small uniform error

For every `ε > 0` and all large `b`, every point of the envelope lies below the limit curve plus `ε`. -/

open Finset Filter Topology

namespace Reciprocity

lemma gPt_mem {K : ℕ} (b r : ℕ) (hr : r ≤ (K - 1) * b) : 0 ≤ gPt K b r ∧ gPt K b r ≤ 1 := by
  have h : ((K - 2) * b).choose r ≤ ((K - 1) * b).choose r := Nat.choose_le_choose r (Nat.mul_le_mul_right b (by omega))
  have h0 : (0 : ℝ) < (((K - 1) * b).choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  exact ⟨div_nonneg (Nat.cast_nonneg _) h0.le, (div_le_one h0).2 (by exact_mod_cast h)⟩

lemma tail_small {q ε : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (hε : 0 < ε) : ∃ N : ℕ, ∀ r ≥ N, (r : ℝ) * q ^ (r - 1) ≤ ε := by
  have t1 : Tendsto (fun n : ℕ => (n : ℝ) * q ^ n) atTop (𝓝 0) := tendsto_self_mul_const_pow_of_lt_one h0 h1
  have t2 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have t := t1.add t2
  rw [add_zero] at t
  obtain ⟨N, hN⟩ := eventually_atTop.1 (t.eventually (ge_mem_nhds hε))
  refine ⟨N + 1, fun r hr => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have := hN s (by omega)
  rw [Nat.add_sub_cancel]
  push_cast
  linarith

/-- The limit curve written with logarithms. -/
lemma limitCurve_eq {K : ℕ} (hK : 3 ≤ K) {q : ℝ} (hq : q = ((K : ℝ) - 2) / ((K : ℝ) - 1)) (x : ℝ) :
    x * Real.log x / (q * Real.log q) = limitCurve K x := by
  have hqq : q = ((K - 2 : ℕ) : ℝ) / ((K - 1 : ℕ) : ℝ) := by
    rw [hq, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  unfold limitCurve Real.negMulLog
  rw [← hqq, neg_mul, neg_mul, neg_div_neg_eq]

lemma limitCurve_add_concave {K : ℕ} (hK : 3 ≤ K) (ε : ℝ) : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) fun x => limitCurve K x + ε :=
  (limitCurve_concave hK).add (concaveOn_const ε (convex_Icc 0 1))

/-- For large folds every point of the envelope is below the limit curve plus `ε`. -/
theorem points_le_limit {K : ℕ} (hK : 3 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ r ≤ (K - 1) * b, aPt K b r ≤ limitCurve K (gPt K b r) + ε := by
  have p1 : (0 : ℝ) < ((2 * K - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * K - 3 by omega)
  have q0 : (0 : ℝ) ≤ ((2 * K - 4 : ℕ) : ℝ) / ((2 * K - 3 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) p1.le
  have q1 : ((2 * K - 4 : ℕ) : ℝ) / ((2 * K - 3 : ℕ) : ℝ) < 1 := (div_lt_one p1).2 (by exact_mod_cast (show 2 * K - 4 < 2 * K - 3 by omega))
  obtain ⟨N, hN⟩ := tail_small q0 q1 hε
  have h : ∀ r ∈ range N, ∀ᶠ b in atTop, aPt K b r ≤ limitCurve K (gPt K b r) + ε := fun r _ => by
    have t := (tendsto_aPt hK r).sub (((limitCurve_continuous K).tendsto _).comp (tendsto_gPt hK r))
    rw [limitCurve_pow hK, sub_self] at t
    filter_upwards [t.eventually (ge_mem_nhds hε)] with b hb
    have : aPt K b r - limitCurve K (gPt K b r) ≤ ε := hb
    linarith
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.1 ((eventually_all_finset (range N)).2 h)
  refine ⟨max b₁ 2, fun b hb r hr => ?_⟩
  rcases lt_or_ge r N with h1 | h1
  · exact hb₁ b (le_trans (le_max_left _ _) hb) r (Finset.mem_range.2 h1)
  · have g := gPt_mem b r hr
    have a := (aPt_le hK (le_trans (le_max_right _ _) hb) r).trans (hN r h1)
    have := limitCurve_nonneg hK g.1 g.2
    linarith

end Reciprocity
