import Stein.Projection

/-! # Stein's method for the normal distribution: the approximation theorem -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Chatterjee
variable {n : ℕ} {E : Type*} [MeasurableSpace E]
variable {μ : I n → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
variable {f g : (I n → E) → ℝ}
open Filter Topology

lemma taylor2 {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ)
    {M : ℝ} (hm : ∀ x, |iteratedDeriv 2 φ x| ≤ M) (x y : ℝ) :
    |φ x - φ y - deriv φ x * (x-y)| ≤ M / 2 * (x-y)^2 := by
  by_cases h : x = y
  · subst y; simp
  obtain ⟨z,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h hc.contDiffOn
  have hw : derivWithin φ (Set.uIcc x y) x = deriv φ x :=
    ((hc.differentiable (by norm_num)) x).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc h x Set.left_mem_uIcc)
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hw] at he
  norm_num [Nat.factorial] at he
  rw [show φ x - φ y - deriv φ x * (x-y) = -(iteratedDeriv 2 φ z * (y-x)^2 / 2)
    by linarith only [he], abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (y-x)),
    abs_of_pos (by norm_num : (0:ℝ) < 2), sub_sq_comm y x]
  linarith only [mul_le_mul_of_nonneg_right (hm z) (sq_nonneg (x-y))]

lemma density_deriv (x : ℝ) : HasDerivAt (gaussianPDFReal 0 1)
    (gaussianPDFReal 0 1 x * (-x)) x := by
  have he : HasDerivAt (fun t : ℝ => -t^2 / 2) (-x) x := by
    convert (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
    norm_num; ring
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_assoc]
  exact he.exp.const_mul _

lemma density_vanish : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => x^2) atTop atTop := by
    simpa [sq] using (tendsto_mul_self_atTop (α := ℝ))
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hs.atTop_div_const (by norm_num : (0:ℝ) < 2)))
  simpa [gaussianPDFReal_def, Function.comp_def, neg_div] using
    ht.const_mul (Real.sqrt (2 * Real.pi))⁻¹

def test (φ : ℝ → ℝ) (x : ℝ) := deriv φ x - φ x * x

theorem gaussian_stein {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ)
    {C L : ℝ} (hb : ∀ x, |φ x| ≤ C) (hl : ∀ x, |deriv φ x| ≤ L) :
    (∫ x, test φ x ∂gaussianReal 0 1) = 0 := by
  have hφ := hc.continuous.measurable
  have hd := (hc.continuous_deriv (by norm_num)).measurable
  have hi : Integrable (test φ) (gaussianReal 0 1) := by
    have hg : Integrable id (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable (by simp)
    exact ((MemLp.of_bound (p := 1) hd.aestronglyMeasurable L
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hl x))).integrable le_rfl).sub
      (hg.bdd_mul hφ.aestronglyMeasurable
        (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x)))
  have hi' : Integrable (fun x => gaussianPDFReal 0 1 x • test φ x) := by
    rw [gaussianReal, ite_eq_right one_ne_zero] at hi
    simpa only [toReal_gaussianPDF] using (integrable_withDensity_iff_integrable_smul₀'
      (measurable_gaussianPDF 0 1).aemeasurable (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hi
  have ht : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
    simpa [Function.comp_def, gaussianPDFReal_def] using
      density_vanish.comp (tendsto_neg_atBot_atTop (G := ℝ))
  have hb' (l : Filter ℝ) : IsBoundedUnder (· ≤ ·) l ((fun x => ‖x‖) ∘ φ) :=
    ⟨C, eventually_map.mpr (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))⟩
  have he (x : ℝ) : HasDerivAt (fun t => gaussianPDFReal 0 1 t * φ t)
      (gaussianPDFReal 0 1 x • test φ x) x := by
    convert (density_deriv x).mul ((hc.differentiable (by norm_num)) x).hasDerivAt using 1
    simp [test]; ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_of_hasDerivAt_of_tendsto he hi' (ht.zero_mul_isBoundedUnder_le (hb' _))
      (density_vanish.zero_mul_isBoundedUnder_le (hb' _)), sub_zero]

theorem normal_approx_L3 (hf : MemLp f 3 (Measure.pi μ))
    (hproj : MemLp (projected μ f) 2 (P μ)) (hfm : Measurable f)
    (h0 : (∫ x, f x ∂Measure.pi μ) = 0) (h1 : variance f (Measure.pi μ) = 1)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ) {C L M : ℝ}
    (hb : ∀ x, |φ x| ≤ C) (hl : ∀ x, |deriv φ x| ≤ L)
    (hm : ∀ x, |iteratedDeriv 2 φ x| ≤ M) :
    |(∫ x, test φ (f x) ∂Measure.pi μ) - ∫ x, test φ x ∂gaussianReal 0 1| ≤
      L * Real.sqrt (variance (projected μ f) (P μ)) + M / 4 * third μ f := by
  have hd := (hc.continuous_deriv (by norm_num)).measurable
  have hg : MemLp (φ ∘ f) 2 (Measure.pi μ) :=
    MemLp.of_bound (hc.continuous.measurable.comp hfm).aestronglyMeasurable C
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb _))
  have hψ : MemLp (deriv φ ∘ f) 2 (Measure.pi μ) :=
    MemLp.of_bound (hd.comp hfm).aestronglyMeasurable L
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hl _))
  have hL := (abs_nonneg _).trans (hl 0)
  have hM := (abs_nonneg _).trans (hm 0)
  have hr := replacement hf h0 hg hψ hl
    (by positivity : 0 ≤ M/2) (taylor2 hc hm)
  have hp := conditional_term_projected (hf.mono_exponent (by norm_num)) hproj hfm h0 h1 hd hL hl
  have hh : Integrable (fun x => φ (f x) * f x) (Measure.pi μ) :=
    hg.integrable_mul (hf.mono_exponent (show (2:ENNReal) ≤ 3 by norm_num))
  rw [gaussian_stein hc hb hl, sub_zero]
  unfold test
  erw [integral_sub (hψ.integrable (by norm_num)) hh]
  rw [show M / 4 = M / 2 / 2 by ring]
  exact (abs_sub_le _ (∫ z, deriv φ (W f z) * T f z ∂P μ) _).trans
    (add_le_add hp (by rw [abs_sub_comm]; exact hr))

theorem normal_approx (hf : MemLp f 4 (Measure.pi μ)) (hfm : Measurable f)
    (h0 : (∫ x, f x ∂Measure.pi μ) = 0) (h1 : variance f (Measure.pi μ) = 1)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ) {C L M : ℝ}
    (hb : ∀ x, |φ x| ≤ C) (hl : ∀ x, |deriv φ x| ≤ L)
    (hm : ∀ x, |iteratedDeriv 2 φ x| ≤ M) :
    |(∫ x, test φ (f x) ∂Measure.pi μ) - ∫ x, test φ x ∂gaussianReal 0 1| ≤
      L * Real.sqrt (variance (projected μ f) (P μ)) + M / 4 * third μ f := by
  exact normal_approx_L3 (hf.mono_exponent (by norm_num)) ((T_lp hf).condExp (by norm_num))
    hfm h0 h1 hc hb hl hm

end Chatterjee
