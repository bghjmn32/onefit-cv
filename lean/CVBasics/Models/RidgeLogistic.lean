import CVBasics.Models.MomentRule

/-! # Ridge logistic regression without intercept -/

open MeasureTheory ProbabilityTheory Finset Real

namespace CVBasics.RidgeLogistic

open Linear MomentRule

/-- The logistic loss `ℓ(t) = log(1 + e^{−t})`. -/
noncomputable def logLoss (u : ℝ) : ℝ := Real.log (1 + Real.exp (-u))

lemma one_add_exp_pos (u : ℝ) : 0 < 1 + Real.exp u := by positivity

lemma hasDerivAt_logLoss (u : ℝ) : HasDerivAt logLoss (-(1 + Real.exp u)⁻¹) u := by
  have h1 : HasDerivAt (fun u => 1 + Real.exp (-u)) (Real.exp (-u) * (-1)) u :=
    ((hasDerivAt_neg u).exp).const_add 1
  have h2 := h1.log (one_add_exp_pos (-u)).ne'
  have heq : -(1 + Real.exp u)⁻¹ = Real.exp (-u) * (-1) / (1 + Real.exp (-u)) := by
    rw [Real.exp_neg]
    have he : 0 < Real.exp u := Real.exp_pos u
    field_simp
    ring
  rw [heq]
  exact h2

lemma deriv_logLoss : deriv logLoss = fun u => -(1 + Real.exp u)⁻¹ :=
  funext fun u => (hasDerivAt_logLoss u).deriv

lemma differentiable_logLoss : Differentiable ℝ logLoss :=
  fun u => (hasDerivAt_logLoss u).differentiableAt

lemma convexOn_logLoss : ConvexOn ℝ Set.univ logLoss := by
  refine Monotone.convexOn_univ_of_deriv differentiable_logLoss ?_
  rw [deriv_logLoss]
  intro u v huv
  simp only [neg_le_neg_iff]
  exact inv_anti₀ (one_add_exp_pos u) (by linarith [Real.exp_le_exp.mpr huv])

lemma lipschitz_logLoss (u v : ℝ) : |logLoss u - logLoss v| ≤ 1 * |u - v| := by
  have hb : ∀ x ∈ Set.univ, ‖deriv logLoss x‖ ≤ 1 := by
    intro x _
    rw [deriv_logLoss, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (one_add_exp_pos x))]
    exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos x])
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => differentiable_logLoss x) hb (Set.mem_univ v) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using this

/-- Ridge logistic regression: rows `N_d(0, I_d)`, loss `ℓ = logLoss`, penalty `λ`. -/
noncomputable def model (d : ℕ) (lam : ℝ) : LinModel d where
  mean := 0
  cov := 1
  ℓ := logLoss
  lam := lam

/-- The derivative of `u ↦ (1 + e^u)⁻¹`. -/
lemma hasDerivAt_inv_one_add_exp (u : ℝ) :
    HasDerivAt (fun u : ℝ => (1 + Real.exp u)⁻¹)
      (-((1 + Real.exp u)⁻¹ - (1 + Real.exp u)⁻¹ ^ 2)) u := by
  have h := ((Real.hasDerivAt_exp u).const_add 1).inv (one_add_exp_pos u).ne'
  have hne := (one_add_exp_pos u).ne'
  have e : -((1 + Real.exp u)⁻¹ - (1 + Real.exp u)⁻¹ ^ 2) = -Real.exp u / (1 + Real.exp u) ^ 2 := by
    field_simp
    ring
  rw [e]
  exact h

lemma iteratedDeriv_two_logLoss :
    iteratedDeriv 2 logLoss = fun u => (1 + Real.exp u)⁻¹ - (1 + Real.exp u)⁻¹ ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_logLoss]
  funext u
  have h := (hasDerivAt_inv_one_add_exp u).fun_neg.deriv
  rw [h, neg_neg]

lemma iteratedDeriv_three_logLoss :
    iteratedDeriv 3 logLoss = fun u =>
      -((1 + Real.exp u)⁻¹ - (1 + Real.exp u)⁻¹ ^ 2) * (1 - 2 * (1 + Real.exp u)⁻¹) := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_logLoss]
  funext u
  have h := hasDerivAt_inv_one_add_exp u
  have h2 := (h.fun_sub (h.fun_pow 2)).deriv
  rw [h2]
  push_cast
  ring

/-- Condition A3 for the logistic loss: `λ > 0`, convex, `C³`, with first three derivatives bounded by
`1`, `1/4` and `1/10`, and `b₀ = |ℓ'(0)| = 1/2`. -/
lemma A3_logLoss (lam : ℝ) (hlam : 0 < lam) : A3 logLoss lam 1 (1 / 4) (1 / 10) (1 / 2) := by
  have hs : ∀ u : ℝ, 0 < (1 + Real.exp u)⁻¹ ∧ (1 + Real.exp u)⁻¹ < 1 := fun u =>
    ⟨inv_pos.mpr (one_add_exp_pos u), inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos u])⟩
  have key : ∀ y : ℝ, -1 ≤ y → y - y ^ 3 ≤ 2 / 5 := fun y hy => by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y + 29 / 25) (sq_nonneg (y - 29 / 50))]
  refine ⟨hlam, convexOn_logLoss, ?_, fun u => ?_, fun u => ?_, fun u => ?_, ?_, by norm_num⟩
  · exact ContDiff.log (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg))
      fun x => (one_add_exp_pos (-x)).ne'
  · rw [deriv_logLoss]
    simp only [abs_neg]
    rw [abs_of_pos (hs u).1]
    exact (hs u).2.le
  · rw [iteratedDeriv_two_logLoss]
    obtain ⟨h0, h1⟩ := hs u
    simp only
    generalize (1 + Real.exp u)⁻¹ = s at h0 h1 ⊢
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s - 1 / 2)]
  · rw [iteratedDeriv_three_logLoss]
    obtain ⟨h0, h1⟩ := hs u
    simp only
    generalize (1 + Real.exp u)⁻¹ = s at h0 h1 ⊢
    have e : -(s - s ^ 2) * (1 - 2 * s) = -((1 - 2 * s) - (1 - 2 * s) ^ 3) / 4 := by ring
    have e' : (2 * s - 1) - (2 * s - 1) ^ 3 = -((1 - 2 * s) - (1 - 2 * s) ^ 3) := by ring
    have a := key (1 - 2 * s) (by linarith)
    have a' := key (2 * s - 1) (by linarith)
    rw [e'] at a'
    rw [e, abs_le]
    constructor <;> linarith
  · rw [deriv_logLoss]
    norm_num

variable {K b d : ℕ}

/-- The normalised direction of a fold, `U_{−t} = ŵ_t/‖ŵ_t‖` (and `e0` for a zero vector). -/
noncomputable def dirFold (hd : 0 < d) (lam : ℝ) (t : Fin K) (z : Slot K b → Row d) : Row d :=
  normalizeOr (e0 hd) (wFold (model d lam) t z)

/-- The learner (trivial seed): the direction of the full fit of fold `t`; after a deletion the
direction of the minimiser on `S_t \ {j}` (the denominator is still `L`). -/
noncomputable def learner (hd : 0 < d) (lam : ℝ) : FoldSeedLearner K b (Row d) Unit (Row d) where
  fit t z _ := dirFold hd lam t z
  fitDel t j z _ := normalizeOr (e0 hd) (wFoldDel (model d lam) t j z)
  fit_reads t _ z z' h :=
    congrArg (normalizeOr (e0 hd)) (ridgeFit_reads logLoss lam (trainSet t) z z' h)
  fitDel_reads t j _ z z' h :=
    congrArg (normalizeOr (e0 hd)) (ridgeFit_reads logLoss lam (trainSet t \ {j}) z z' h)
  fitDel_of_not_mem t j z _ hj := by
    show normalizeOr (e0 hd) (ridgeFit logLoss lam (trainSet t \ {j}) z) =
      normalizeOr (e0 hd) (ridgeFit logLoss lam (trainSet t) z)
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hj]

/-- The problem with one seed per fold: row law `N_d(0, I_d)`, trivial seeds, loss `1{zᵀU < 0}`. -/
noncomputable def toFS (hd : 0 < d) (lam : ℝ) (hlam : 0 < lam) :
    FoldSeedProblem K b (Row d) Unit (Row d) where
  μ := multivariateGaussian 0 1
  isProb_μ := inferInstance
  ν₀ := fun _ => Measure.dirac ()
  learner := learner hd lam
  loss w z := chi (inner ℝ z w)
  measurable_fit t := measurable_chi.comp (Measurable.inner measurable_snd
      (((measurable_normalizeOr (e0 hd)).comp (measurable_ridgeFit (T := trainSet t) hlam
        convexOn_logLoss lipschitz_logLoss zero_le_one)).comp (measurable_fst.comp measurable_fst)))
  measurable_fitDel t j := measurable_chi.comp (Measurable.inner measurable_snd
      (((measurable_normalizeOr (e0 hd)).comp (measurable_ridgeFit (T := trainSet t \ {j}) hlam
        convexOn_logLoss lipschitz_logLoss zero_le_one)).comp (measurable_fst.comp measurable_fst)))

/-- The cross-validation problem of ridge logistic regression (`ofFoldSeeds`, seed space `Fin K →
Unit`). -/
noncomputable def cv (K b : ℕ) (hd : 0 < d) (lam : ℝ) (hlam : 0 < lam) :
    CVProblem K b (Row d) (Fin K → Unit) (Row d) :=
  CVProblem.ofFoldSeeds (toFS hd lam hlam)

lemma cv_e (hd : 0 < d) (lam : ℝ) (hlam : 0 < lam) (i : Slot K b)
    (ω : Sample K b (Row d) (Fin K → Unit)) :
    (cv K b hd lam hlam).e i ω = chi (inner ℝ (ω.1 i) (dirFold hd lam i.1 ω.1)) := rfl

lemma cv_e_eq_toCV (hd : 0 < d) (lam : ℝ) (hlam : 0 < lam) {B1 B2 B3 b0 : ℝ}
    (hA3 : A3 (model d lam).ℓ (model d lam).lam B1 B2 B3 b0) (i : Slot K b)
    (ω : Sample K b (Row d) (Fin K → Unit)) (hw : wFold (model d lam) i.1 ω.1 ≠ 0) :
    (cv K b hd lam hlam).e i ω = (toCV (K := K) (b := b) (model d lam) hA3).e i ω :=
  chi_inner_normalizeOr (e0 hd) hw (ω.1 i)

end CVBasics.RidgeLogistic
