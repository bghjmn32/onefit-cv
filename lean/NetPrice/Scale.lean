import NetPrice.Gs
/-! # Total variation under coordinatewise rescaling of a Gaussian vector -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable

/-- Density ratio of `N(0, s²)` with respect to `N(0,1)`. -/
noncomputable def ratio (s x : ℝ) : ℝ := s⁻¹ * Real.exp ((1 - (s ^ 2)⁻¹) / 2 * x ^ 2)

lemma ratio_nonneg {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 ≤ ratio s x := by unfold ratio; positivity

@[fun_prop] lemma measurable_ratio (s : ℝ) : Measurable (ratio s) := by unfold ratio; fun_prop

lemma gauss_withDensity {s : ℝ} (hs : 0 < s) :
    (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (ratio s x)) = gaussianReal 0 (Real.toNNReal (s ^ 2)) := by
  have hv : Real.toNNReal (s ^ 2) ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), Real.coe_toNNReal _ (by positivity)]
  congr 1
  have h1 : √(2 * Real.pi * s ^ 2) = √(2 * Real.pi) * s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  rw [h1, ratio, mul_inv]
  have h2 : -x ^ 2 / (2 * s ^ 2) = -x ^ 2 / 2 + (1 - (s ^ 2)⁻¹) / 2 * x ^ 2 := by field_simp; ring
  rw [h2, Real.exp_add]; ring

lemma integral_ratio_sq {s : ℝ} (hs : 0 < s) (hu : (s ^ 2 - 1) ^ 2 < 1) :
    Integrable (fun x => ratio s x ^ 2) (gaussianReal 0 1) ∧
      ∫ x, ratio s x ^ 2 ∂gaussianReal 0 1 = (√(1 - (s ^ 2 - 1) ^ 2))⁻¹ := by
  have hs2 : 0 < s ^ 2 := by positivity
  have h2 : s ^ 2 < 2 := by nlinarith
  set c : ℝ := (s ^ 2)⁻¹ - 1 / 2 with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos, lt_inv_comm₀ (by norm_num) hs2]; norm_num; exact h2
  have hpt : ∀ x : ℝ, gaussianPDFReal 0 1 x * ratio s x ^ 2 = ((√(2 * Real.pi))⁻¹ * (s ^ 2)⁻¹) * Real.exp (-c * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, ratio]
    have h3 : Real.exp ((1 - (s ^ 2)⁻¹) / 2 * x ^ 2) ^ 2 = Real.exp ((1 - (s ^ 2)⁻¹) * x ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have : Real.exp (-c * x ^ 2) = Real.exp (-x ^ 2 / 2) * Real.exp ((1 - (s ^ 2)⁻¹) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; rw [hc]; ring
    rw [mul_pow, h3, inv_pow, this]; ring
  have hi : Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) := integrable_exp_neg_mul_sq hc0
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    have h := (hi.const_mul ((√(2 * Real.pi))⁻¹ * (s ^ 2)⁻¹))
    rw [gaussianPDF_def, integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDFReal 0 1).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), hpt]
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, hpt]
    rw [integral_const_mul, integral_gaussian]
    have e1 : 1 - (s ^ 2 - 1) ^ 2 = 2 * s ^ 4 * c := by rw [hc]; field_simp; ring
    rw [e1, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity) (s ^ 4), show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq hs2.le]
    have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have h2' : 0 < √(2 : ℝ) := by positivity
    have hcs : 0 < √c := Real.sqrt_pos.2 hc0
    field_simp

section
variable {ι : Type*} [Fintype ι]

/-- Product density ratio. -/
noncomputable def ratioP (s : ι → ℝ) (x : ι → ℝ) : ℝ := ∏ i, ratio (s i) (x i)

lemma measurable_ratioP (s : ι → ℝ) : Measurable (ratioP s) := by
  unfold ratioP
  exact Finset.measurable_fun_prod _ fun i _ => (measurable_ratio _).comp (measurable_pi_apply i)

lemma ratioP_nonneg {s : ι → ℝ} (hs : ∀ i, 0 < s i) (x : ι → ℝ) : 0 ≤ ratioP s x :=
  Finset.prod_nonneg fun i _ => ratio_nonneg (hs i) _

lemma map_scale_eq {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    (gs ι).map (fun x i => s i * x i) = (gs ι).withDensity (fun x => ENNReal.ofReal (ratioP s x)) := by
  have h1 : (gs ι).map (fun x i => s i * x i) = Measure.pi fun i => gaussianReal 0 (Real.toNNReal (s i ^ 2)) := by
    unfold gs
    have hm : ∀ i, AEMeasurable (fun y : ℝ => s i * y) (gaussianReal 0 1) := fun i => by fun_prop
    have e : ∀ i, (gaussianReal 0 1).map (fun y : ℝ => s i * y) = gaussianReal 0 (Real.toNNReal (s i ^ 2)) := by
      intro i
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext; simp [sq_nonneg]
    have : ∀ i, SigmaFinite ((gaussianReal 0 1).map (fun y : ℝ => s i * y)) := fun i => by rw [e i]; infer_instance
    rw [Measure.pi_map_pi hm]
    simp only [e]
  rw [h1]
  refine Measure.pi_eq fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (MeasurableSet.univ_pi hS)]
  have e2 : ∀ x : ι → ℝ, (Set.univ.pi S).indicator (fun x => ENNReal.ofReal (ratioP s x)) x
      = ∏ i, (S i).indicator (fun y => ENNReal.ofReal (ratio (s i) y)) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx, ratioP, ENNReal.ofReal_prod_of_nonneg fun i _ => ratio_nonneg (hs i) _]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) (fun y => ENNReal.ofReal (ratio (s i) y))).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp only [e2]
  have mg : ∀ i, Measurable ((S i).indicator fun y => ENNReal.ofReal (ratio (s i) y)) := fun i =>
    ((measurable_ratio _).ennreal_ofReal).indicator (hS i)
  have hind : iIndepFun (fun i (x : ι → ℝ) => (S i).indicator (fun y => ENNReal.ofReal (ratio (s i) y)) (x i)) (gs ι) :=
    iIndepFun_pi (X := fun i => (S i).indicator fun y => ENNReal.ofReal (ratio (s i) y)) fun i => (mg i).aemeasurable
  have h3 := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    fun i => (mg i).comp (measurable_pi_apply i)
  rw [h3]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h4 := (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).lintegral_comp (mg i)
  have h5 : ∫⁻ x : ι → ℝ, (S i).indicator (fun y => ENNReal.ofReal (ratio (s i) y)) (x i) ∂gs ι
      = ∫⁻ y, (S i).indicator (fun y => ENNReal.ofReal (ratio (s i) y)) y ∂gaussianReal 0 1 := h4
  rw [h5, lintegral_indicator (hS i), ← withDensity_apply _ (hS i), gauss_withDensity (hs i)]

lemma one_sub_sum_le (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    1 - ∑ i, a i ≤ ∏ i, (1 - a i) ∧ ∏ i, (1 - a i) ≤ 1 := by
  classical
  have : ∀ s : Finset ι, 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) ∧ ∏ i ∈ s, (1 - a i) ≤ 1 ∧ 0 ≤ ∏ i ∈ s, (1 - a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      obtain ⟨i1, i2, i3⟩ := ih
      have := h0 i; have := h1 i
      refine ⟨by nlinarith, by nlinarith, mul_nonneg (by linarith) i3⟩
  exact ⟨(this _).1, (this _).2.1⟩

theorem tvLe_scale (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    TVLe ((gs ι).map (fun x i => s i * x i)) (gs ι) (√(2 * ∑ i, (s i ^ 2 - 1) ^ 2)) := by
  have mS : Measurable (fun x : ι → ℝ => fun i => s i * x i) := by fun_prop
  have iP : IsProbabilityMeasure ((gs ι).map (fun x i => s i * x i)) :=
    (Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  set σ : ℝ := ∑ i, (s i ^ 2 - 1) ^ 2 with hσ
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases lt_or_ge (1 / 2) σ with hbig | hsm
  · refine (tvLe_one _ _).mono ?_
    rw [Real.one_le_sqrt]; linarith
  have hle : ∀ i, (s i ^ 2 - 1) ^ 2 ≤ σ := fun i =>
    Finset.single_le_sum (f := fun i => (s i ^ 2 - 1) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have hlt : ∀ i, (s i ^ 2 - 1) ^ 2 < 1 := fun i => (hle i).trans_lt (by linarith)
  have hpos : ∀ i, 0 < s i := by
    intro i
    rcases (hs i).lt_or_eq with h | h
    · exact h
    · exfalso; have := hlt i; rw [← h] at this; norm_num at this
  have hmem2 : Integrable (fun x : ι → ℝ => ratioP s x ^ 2) (gs ι) := by
    have h := Integrable.fintype_prod (f := fun i y => ratio (s i) y ^ 2) (μ := fun _ : ι => gaussianReal 0 1)
      fun i => (integral_ratio_sq (hpos i) (hlt i)).1
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [ratioP, Finset.prod_pow]
  have hint2 : ∫ x, ratioP s x ^ 2 ∂gs ι = ∏ i, (√(1 - (s i ^ 2 - 1) ^ 2))⁻¹ := by
    have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i y => ratio (s i) y ^ 2) (μ := fun _ : ι => gaussianReal 0 1)
    simp only [ratioP, ← Finset.prod_pow]
    refine h.trans (Finset.prod_congr rfl fun i _ => (integral_ratio_sq (hpos i) (hlt i)).2)
  have hL2 : MemLp (ratioP s) 2 (gs ι) :=
    (memLp_two_iff_integrable_sq (measurable_ratioP s).aestronglyMeasurable).2 hmem2
  have hI : Integrable (ratioP s) (gs ι) := hL2.integrable (by norm_num)
  have hq := map_scale_eq hpos
  have hint1 : ∫ x, ratioP s x ∂gs ι = 1 := by
    have h1 : ((gs ι).map (fun x i => s i * x i)) Set.univ = 1 := measure_univ
    rw [hq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (ratioP_nonneg hpos))] at h1
    exact ENNReal.ofReal_eq_one.1 h1
  have hbound : ∫ x, ratioP s x ^ 2 ∂gs ι ≤ 1 + 2 * σ := by
    rw [hint2, Finset.prod_inv_distrib, ← Real.sqrt_prod _ fun i _ => by linarith [hlt i]]
    obtain ⟨h1, h2⟩ := one_sub_sum_le (fun i => (s i ^ 2 - 1) ^ 2) (fun i => sq_nonneg _) fun i => (hlt i).le
    rw [← hσ] at h1
    set p := ∏ i, (1 - (s i ^ 2 - 1) ^ 2) with hp
    have hp0 : 0 < p := by linarith
    have h3 : p ≤ √p := by
      refine Real.le_sqrt_of_sq_le ?_; nlinarith
    calc (√p)⁻¹ ≤ p⁻¹ := inv_anti₀ hp0 h3
      _ ≤ (1 - σ)⁻¹ := inv_anti₀ (by linarith) h1
      _ ≤ 1 + 2 * σ := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have hD : MemLp (fun x => ratioP s x - 1) 2 (gs ι) := hL2.sub (memLp_const 1)
  have hsq : ∫ x, (ratioP s x - 1) ^ 2 ∂gs ι ≤ 2 * σ := by
    have e : ∀ x, (ratioP s x - 1) ^ 2 = ratioP s x ^ 2 - (2 * ratioP s x - 1) := fun x => by ring
    simp only [e]
    have hI2 : Integrable (fun x => 2 * ratioP s x - 1) (gs ι) := (hI.const_mul 2).sub (integrable_const 1)
    rw [integral_sub hmem2 hI2, integral_sub (hI.const_mul 2) (integrable_const 1), integral_const_mul, hint1]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    linarith
  have habs : ∫ x, |ratioP s x - 1| ∂gs ι ≤ √(2 * σ) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hsq)
    have h1 : MemLp (fun x => |ratioP s x - 1|) 2 (gs ι) := hD.abs
    have h2 := variance_nonneg (fun x => |ratioP s x - 1|) (gs ι)
    rw [variance_eq_sub h1] at h2
    simp only [Pi.pow_apply, sq_abs] at h2
    linarith
  intro S hS
  refine le_trans ?_ habs
  have h1 : ((gs ι).map (fun x i => s i * x i)).real S = ∫ x in S, ratioP s x ∂gs ι := by
    rw [measureReal_def, hq, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ (ratioP_nonneg hpos)),
      ENNReal.toReal_ofReal (integral_nonneg (ratioP_nonneg hpos))]
  have h2 : (gs ι).real S = ∫ x in S, (1 : ℝ) ∂gs ι := by simp
  rw [h1, h2, ← integral_sub hI.integrableOn (integrable_const 1).integrableOn]
  refine (abs_integral_le_integral_abs).trans ?_
  exact setIntegral_le_integral (hD.integrable (by norm_num)).abs (ae_of_all _ fun x => abs_nonneg _)

end
end NetPrice
