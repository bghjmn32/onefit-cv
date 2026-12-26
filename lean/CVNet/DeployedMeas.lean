import CVNet.DeployedGap
/-! # Measurability of the deployed model and of its risk

These facts make the integrals in `deployed_gap` genuine means (the integral of a function that is not measurable is zero by
convention in the library). -/

open MeasureTheory Finset

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

theorem measurable_adj_comp {X : Type*} [MeasurableSpace X] {f : X → Z} (hf : Measurable f) {G : X → E} (hG : Measurable G) :
    Measurable fun q => (ContinuousLinearMap.adjoint (S.read (f q))) (G q) := by
  have e : (fun q => (ContinuousLinearMap.adjoint (S.read (f q))) (G q)) = fun q => ∑ i,
      (inner ℝ (S.read (f q) (stdOrthonormalBasis ℝ Θ i)) (G q)) • stdOrthonormalBasis ℝ Θ i := by
    funext q
    conv_lhs => rw [← (stdOrthonormalBasis ℝ Θ).sum_repr ((ContinuousLinearMap.adjoint (S.read (f q))) (G q))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [e]
  exact Finset.measurable_fun_sum _ fun i _ => (((S.meas_read _).comp hf).inner hG).smul_const _

theorem measurable_psi_uncurry : Measurable fun q : Z × Θ => S.psi q.1 q.2 := by
  have h := S.meas_grad.comp (measurable_fst.prodMk S.measurable_read_uncurry)
  exact S.measurable_adj_comp measurable_fst h

/-- A weighted run is a measurable function of the sample. -/
theorem measurable_wrun (w : ℕ → Pt K b → ℝ) (θ₀ : Θ) (t : ℕ) : Measurable fun x : Pt K b → Z => S.wrun w θ₀ x t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h1 : ∀ s : Pt K b, Measurable fun x : Pt K b → Z => w t s • S.psi (x s) (S.wrun w θ₀ x t).1 := fun s => by
      have h := S.measurable_psi_uncurry.comp ((measurable_pi_apply s).prodMk ih.fst)
      exact Measurable.const_smul h (w t s)
    have h2 : Measurable fun x : Pt K b → Z => ∑ s, w t s • S.psi (x s) (S.wrun w θ₀ x t).1 :=
      Finset.measurable_fun_sum _ fun s _ => h1 s
    have h3 := (S.continuous_stp t).measurable.comp (ih.prodMk h2)
    exact h3

end GDSpec
end

namespace Inst
variable {κ : Const} (I : Inst.{u} κ)

theorem measurable_parAll : Measurable I.parAll := (I.S.measurable_wrun _ _ κ.T).fst

theorem measurable_lossAll : Measurable fun q : I.Ω × I.Z => I.lossAll q.1 q.2 := by
  have h1 := I.S.measurable_read_uncurry.comp (measurable_snd.prodMk (I.measurable_parAll.comp measurable_fst))
  have h2 := I.S.meas_score.comp (measurable_snd.prodMk h1)
  exact h2

/-- **The risk of the deployed model is a measurable function of the sample.** -/
theorem measurable_riskAll : Measurable I.riskAll :=
  (I.measurable_lossAll.stronglyMeasurable.integral_prod_right').measurable

theorem measurable_Rbar : Measurable (I.cv.Rbar I.P) := by
  have h1 : ∀ k, Measurable fun x : I.Ω => I.cv.risk I.P x k ∅ := fun k =>
    ((I.cv.meas k ∅).stronglyMeasurable.integral_prod_right').measurable
  exact (Finset.measurable_fun_sum _ fun k _ => h1 k).div_const _

theorem riskAll_bdd (x : I.Ω) : |I.riskAll x| ≤ κ.M := by
  refine (abs_integral_le_integral_abs).trans ((integral_mono (lossAll_int x).abs (integrable_const κ.M)
    fun ζ => I.hyp.score_bdd _ _).trans ?_)
  simp

theorem Rbar_bdd (x : I.Ω) : |I.cv.Rbar I.P x| ≤ κ.M := by
  have hK := K_pos' κ
  unfold CVArray.Rbar
  rw [abs_div, abs_of_pos hK, div_le_iff₀ hK]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans (le_of_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm])))
  refine (abs_integral_le_integral_abs).trans ((integral_mono (phi_int x k).abs (integrable_const κ.M)
    fun ζ => I.hyp.score_bdd _ _).trans ?_)
  simp

theorem gap_integrable : Integrable (fun x => I.riskAll x - I.cv.Rbar I.P x) I.law := by
  refine (integrable_const (κ.M + κ.M)).mono' (I.measurable_riskAll.sub I.measurable_Rbar).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  exact (abs_sub _ _).trans (add_le_add (I.riskAll_bdd x) (I.Rbar_bdd x))

theorem gap_sq_integrable : Integrable (fun x => (I.riskAll x - I.cv.Rbar I.P x) ^ 2) I.law := by
  refine (integrable_const ((κ.M + κ.M) ^ 2)).mono' ((I.measurable_riskAll.sub I.measurable_Rbar).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (I.riskAll_bdd x) (I.Rbar_bdd x))) 2

end Inst

/-- The first moment is at most the square root of the second. -/
theorem abs_mean_le_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ}
    (h1 : Integrable f μ) (h2 : Integrable (fun x => f x ^ 2) μ) : ∫ x, |f x| ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, |f x| ∂μ := ⟨_, rfl⟩
  have h3 : 0 ≤ ∫ x, (|f x| - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : ∀ x, (|f x| - m) ^ 2 = f x ^ 2 - 2 * m * |f x| + m ^ 2 := fun x => by rw [sub_sq, sq_abs]; ring
  simp only [e] at h3
  have i1 : Integrable (fun x => f x ^ 2 - 2 * m * |f x|) μ := h2.sub (h1.abs.const_mul _)
  rw [integral_add i1 (integrable_const _), integral_sub h2 (h1.abs.const_mul _), integral_const_mul, ← hm] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  rw [← hm]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith

/-- **First-moment form of the gap**, on the scale of the interval. -/
theorem deployed_gap_L1 (κ : Const) (Rp : ℕ → ℝ) : ∃ Cgap : ℝ, 0 ≤ Cgap ∧ ∀ I : Inst.{u} κ, I.Balanced → RowHyp I.S I.P Rp →
    √(I.n) * ∫ x, |I.riskAll x - I.cv.Rbar I.P x| ∂I.law ≤ √(Cgap / I.b) := by
  obtain ⟨C, hC, h⟩ := deployed_gap.{u} κ Rp
  refine ⟨C, hC, fun I hB hR => ?_⟩
  refine (mul_le_mul_of_nonneg_left (abs_mean_le_sqrt I.gap_integrable I.gap_sq_integrable) (Real.sqrt_nonneg _)).trans ?_
  rw [← Real.sqrt_mul I.n_pos.le]
  exact Real.sqrt_le_sqrt (h I hB hR)

end CVNet
