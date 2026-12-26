import BlindFit.CCore
/-! # Block C, part 6: the two parts of the variance for most tables

Each part of the variance is a sum of averages. The mean square error of every average is at most `4 (2 (n + 2))² / N`. The
sums give the bounds `256 n² / N` and `1024 n⁴ / N`. -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit.BlkC
variable {N K b : ℕ}

theorem dBar_eq (K : ℕ) : Real.exp (-share K) * Real.sinh (share K) = dBar K := by
  have e1 : Real.exp (-(2 * share K)) = Real.exp (-share K) * Real.exp (-share K) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-share K) * Real.exp (share K) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [dBar, Real.sinh_eq, e1]
  linear_combination e2 / 2

theorem half_le_share (hK : 2 ≤ K) : 1 / 2 ≤ share K := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  rw [share, div_le_div_iff₀ two_pos (by linarith)]
  linarith

/-- The bound on the mean square error of one average. -/
noncomputable def err (N K b : ℕ) : ℝ := 4 * ((2 * ((K : ℝ) * b + 2)) ^ 2 / N)

section
variable [NeZero N] {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (hK : 2 ≤ K) (hb : 1 ≤ b)
include h0 h1 hK hb

/-- The average of the squared loss at a further point. -/
theorem avg_same (k : Fin K) : ∫ G, (avg b G k k (.inr 0) (.inr 0) - dBar K) ^ 2 ∂tabLaw N ρ ≤ err N K b := by
  have hv := half_le_share hK
  have hr : ∀ p : CVNet.Pt K b, p.1 ≠ k → (Sum.inr 0 : Ix K b) ≠ .inl p := fun p _ => Sum.inr_ne_inl
  have h := avg_sq_le (N := N) h0 (h1.trans (by norm_num)) (one_le_two.trans hK) hb hr hr (c := share K)
    (by linarith) le_rfl fun y hy => ip_row_self h0 (h1.trans (by norm_num)) (one_le_two.trans hK) hb
      (hy.comp Sum.inl_injective) fun p _ e => Sum.inr_ne_inl (hy e)
  rw [dBar_eq] at h
  exact h

/-- An average of a product with uncorrelated scores. -/
theorem avg_zero {k l : Fin K} {u w : Ix K b} (hu : ∀ p : CVNet.Pt K b, p.1 ≠ k → u ≠ .inl p)
    (hw : ∀ p : CVNet.Pt K b, p.1 ≠ l → w ≠ .inl p) (huw : u ≠ w)
    (hs : ∀ p q : CVNet.Pt K b, ¬(u = .inl q ∧ w = .inl p)) :
    ∫ G, avg b G k l u w ^ 2 ∂tabLaw N ρ ≤ err N K b := by
  have hv := half_le_share hK
  have h := avg_sq_le (N := N) h0 (h1.trans (by norm_num)) (one_le_two.trans hK) hb hu hw (c := 0) le_rfl
    (by linarith) fun y hy => ip_row_zero h0 (h1.trans (by norm_num)) (fun e => huw (hy e))
      fun p q _ _ e => hs p q ⟨hy e.1, (hy e.2).symm⟩
  simp only [Real.sinh_zero, mul_zero, sub_zero] at h
  exact h

/-- The average of the product of the losses of two sample points of different folds. -/
theorem avg_cross {p q : CVNet.Pt K b} (hpq : p.1 ≠ q.1) :
    ∫ G, (avg b G p.1 q.1 (.inl p) (.inl q) - Real.exp (-share K) * Real.sinh (ρ / ((K : ℝ) * b))) ^ 2 ∂tabLaw N ρ
      ≤ err N K b := by
  have hv := half_le_share hK
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : (1 : ℝ) ≤ (K : ℝ) * b := by nlinarith
  refine avg_sq_le (N := N) h0 (h1.trans (by norm_num)) (one_le_two.trans hK) hb ?_ ?_ (by positivity)
    ((div_le_self h0 hn).trans (h1.trans hv)) fun y hy =>
      ip_row_cross h0 (h1.trans (by norm_num)) (hy.comp Sum.inl_injective) hpq
  · rintro r hr e; exact hr (congrArg Prod.fst (Sum.inl_injective e)).symm
  · rintro r hr e; exact hr (congrArg Prod.fst (Sum.inl_injective e)).symm

/-- The first part of the variance is close to `dBar`. -/
theorem Dn_sq_le : ∫ G, ((look K b G).Dn (unifPt N) - dBar K) ^ 2 ∂tabLaw N ρ ≤ 4 * err N K b := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have ba : ∀ k : Fin K, CVNet.BM fun G : Tab N => avg b G k k (.inr 0) (.inr 0) - dBar K := fun k =>
    (bm_avg k k _ _).sub (CVNet.BM.const _)
  have bc : ∀ k : Fin K, CVNet.BM fun G : Tab N => avg b G k k (.inr 0) (.inr 1) := fun k => bm_avg k k _ _
  have e : ∀ G : Tab N, ((look K b G).Dn (unifPt N) - dBar K) ^ 2
      = (∑ k : Fin K, ((avg b G k k (.inr 0) (.inr 0) - dBar K) - avg b G k k (.inr 0) (.inr 1))) ^ 2 / (K : ℝ) ^ 2 := by
    intro G
    rw [← div_pow, Dn_eq]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  simp only [e]
  rw [integral_div]
  have h2 := CVNet.integral_sq_sum_le (μ := tabLaw N ρ) (univ : Finset (Fin K))
    (f := fun k G => (avg b G k k (.inr 0) (.inr 0) - dBar K) - avg b G k k (.inr 0) (.inr 1))
    fun k _ => (ba k).sub (bc k)
  have h3 : ∀ k : Fin K, ∫ G, ((avg b G k k (.inr 0) (.inr 0) - dBar K) - avg b G k k (.inr 0) (.inr 1)) ^ 2 ∂tabLaw N ρ
      ≤ 4 * err N K b := by
    intro k
    have hr : ∀ (i : Fin 2) (p : CVNet.Pt K b), p.1 ≠ k → (Sum.inr i : Ix K b) ≠ .inl p := fun i p _ => Sum.inr_ne_inl
    have a1 := avg_same (N := N) h0 h1 hK hb k
    have a2 := avg_zero (N := N) h0 h1 hK hb (hr 0) (hr 1) (fun e => zero_ne_one (Sum.inr_injective e))
      fun p q e => Sum.inr_ne_inl e.1
    have b1 := ((ba k).pow 2).const_mul 2
    have b2 := ((bc k).pow 2).const_mul 2
    refine (integral_mono (((ba k).sub (bc k)).pow 2).integrable (b1.add b2).integrable fun G => ?_).trans ?_
    · dsimp only
      nlinarith [sq_nonneg ((avg b G k k (.inr 0) (.inr 0) - dBar K) + avg b G k k (.inr 0) (.inr 1))]
    · rw [integral_add b1.integrable b2.integrable, integral_const_mul, integral_const_mul]
      linarith
  rw [div_le_iff₀ (by positivity)]
  refine h2.trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  calc (K : ℝ) * ∑ k : Fin K, _ ≤ (K : ℝ) * ∑ _k : Fin K, 4 * err N K b :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h3 k) hKr.le
    _ = 4 * err N K b * (K : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end

#print axioms Dn_sq_le

end BlindFit.BlkC
