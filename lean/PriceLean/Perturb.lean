import PriceLean.RidgePop
import Mathlib.MeasureTheory.Function.Jacobian
/-! # Small perturbations of the identity in total variation -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PriceOfTable

section Perturb
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma exists_ball (μ : Measure E) [IsProbabilityMeasure μ] {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, μ.real (Metric.closedBall (0 : E) R)ᶜ ≤ η := by
  have mono : Monotone fun n : ℕ => Metric.closedBall (0 : E) n := fun a b h =>
    Metric.closedBall_subset_closedBall (by exact_mod_cast h)
  have h := tendsto_measure_iUnion_atTop (μ := μ) mono
  have u : ⋃ n : ℕ, Metric.closedBall (0 : E) n = univ := Metric.iUnion_closedBall_nat 0
  rw [u, measure_univ] at h
  have h' : Tendsto (fun n : ℕ => μ.real (Metric.closedBall (0 : E) n)) atTop (𝓝 1) := by
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
    rw [ENNReal.toReal_one] at this
    exact this
  obtain ⟨n, hn⟩ := (h'.eventually (lt_mem_nhds (show 1 - η < 1 by linarith))).exists
  refine ⟨n, ?_⟩
  rw [probReal_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet]
  linarith

theorem perturb (m : Measure E) [m.IsAddHaarMeasure] {f : E → ℝ} (hf : Continuous f) (f0 : ∀ x, 0 ≤ f x)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ = m.withDensity fun x => ENNReal.ofReal (f x))
    {T : ℝ → E → E} (hT : ContDiff ℝ 1 fun q : ℝ × E => T q.1 q.2) (h0 : ∀ x, T 0 x = x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), TVLe (μ.map (T ε)) μ η := by
  obtain ⟨R, hR⟩ := exists_ball μ (η := η / 2) (by linarith)
  set B := Metric.closedBall (0 : E) R with hB
  have cB : IsCompact B := isCompact_closedBall _ _
  have mB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have fB : m B ≠ ∞ := cB.measure_lt_top.ne
  set A : ℝ × E → E →L[ℝ] E := fun q => (fderiv ℝ (fun q : ℝ × E => T q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ ℝ E)
    with hA
  have cA : Continuous A := by
    have h := hT.continuous_fderiv one_ne_zero
    exact (h.clm_comp continuous_const)
  have hd : ∀ ε x, HasFDerivAt (T ε) (A (ε, x)) x := by
    intro ε x
    have h1 : HasFDerivAt (fun q : ℝ × E => T q.1 q.2) (fderiv ℝ (fun q : ℝ × E => T q.1 q.2) (ε, x)) (ε, x) :=
      (hT.differentiable one_ne_zero (ε, x)).hasFDerivAt
    exact h1.comp x (hasFDerivAt_prodMk_right ε x)
  have A0 : ∀ x, A (0, x) = ContinuousLinearMap.id ℝ E := by
    intro x
    have h1 := hd 0 x
    have h2 : T 0 = id := funext h0
    rw [h2] at h1
    exact h1.unique (hasFDerivAt_id x)
  have cT : ∀ ε, Continuous (T ε) := fun ε => hT.continuous.comp (by fun_prop : Continuous fun x : E => (ε, x))
  set c := η / (2 * (m.real B + 1)) with hc
  have mB0 : 0 ≤ m.real B := measureReal_nonneg
  have c0 : 0 < c := by positivity
  have cc : c * m.real B ≤ η / 2 := by
    rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ B, ‖A (ε, x) - ContinuousLinearMap.id ℝ E‖ < 1 / 2 ∧
      f x - |(A (ε, x)).det| * f (T ε x) < c := by
    refine cB.eventually_forall_of_forall_eventually fun x _ => ?_
    have k1 : Continuous fun q : ℝ × E => ‖A q - ContinuousLinearMap.id ℝ E‖ := (cA.sub continuous_const).norm
    have k2 : Continuous fun q : ℝ × E => f q.2 - |(A q).det| * f (T q.1 q.2) :=
      (hf.comp continuous_snd).sub (((ContinuousLinearMap.continuous_det.comp cA).abs).mul (hf.comp hT.continuous))
    have e1 := (k1.continuousAt (x := ((0 : ℝ), x))).eventually_lt (continuousAt_const (y := (1 / 2 : ℝ))) (by
      simp [A0])
    have e2 := (k2.continuousAt (x := ((0 : ℝ), x))).eventually_lt (continuousAt_const (y := c)) (by
      simp only [A0, h0]
      have : (ContinuousLinearMap.id ℝ E).det = 1 := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
      rw [this]; simpa using c0)
    exact e1.and e2
  filter_upwards [ev] with ε hε
  have pP : IsProbabilityMeasure (μ.map (T ε)) :=
    (Measure.isProbabilityMeasure_map_iff (cT ε).measurable.aemeasurable).2 inferInstance
  have inj : InjOn (T ε) B := by
    intro x hx y hy hxy
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun z => T ε z - z)
      (f' := fun z => A (ε, z) - ContinuousLinearMap.id ℝ E) (s := B) (C := 1 / 2)
      (fun z _ => ((hd ε z).sub (hasFDerivAt_id z)).hasFDerivWithinAt) (fun z hz => (hε z hz).1.le)
      (convex_closedBall _ _) hx hy
    have e : T ε y - y - (T ε x - x) = x - y := by rw [hxy]; abel
    rw [e, norm_sub_rev x y] at h
    have : ‖y - x‖ ≤ 0 := by linarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm
  refine tvLe_of_one_sided fun S hS => ?_
  set V := T ε ⁻¹' S ∩ B with hV
  have mV : MeasurableSet V := ((cT ε).measurable hS).inter mB
  have key : μ V ≤ μ S + ENNReal.ofReal c * m B := by
    calc μ V = ∫⁻ x in V, ENNReal.ofReal (f x) ∂m := by rw [hμ, withDensity_apply _ mV]
      _ ≤ ∫⁻ x in V, (ENNReal.ofReal |(A (ε, x)).det| * ENNReal.ofReal (f (T ε x)) + ENNReal.ofReal c) ∂m := by
          refine setLIntegral_mono' mV fun x hx => ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (f0 _)) c0.le]
          exact ENNReal.ofReal_le_ofReal (by linarith [(hε x hx.2).2])
      _ = ∫⁻ x in V, ENNReal.ofReal |(A (ε, x)).det| * ENNReal.ofReal (f (T ε x)) ∂m + ENNReal.ofReal c * m V := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ = ∫⁻ y in T ε '' V, ENNReal.ofReal (f y) ∂m + ENNReal.ofReal c * m V := by
          rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul m mV (fun x _ => (hd ε x).hasFDerivWithinAt)
            (inj.mono inter_subset_right) fun y => ENNReal.ofReal (f y)]
      _ ≤ μ S + ENNReal.ofReal c * m B := by
          refine add_le_add ?_ (mul_le_mul_right (measure_mono inter_subset_right) _)
          rw [← withDensity_apply' _ (T ε '' V), ← hμ]
          exact measure_mono (image_subset_iff.2 inter_subset_left)
  have key' : μ.real V ≤ μ.real S + c * m.real B := by
    have h := ENNReal.toReal_mono (by finiteness) key
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal c0.le] at h
  rw [map_measureReal_apply (cT ε).measurable hS]
  have sub : T ε ⁻¹' S ⊆ V ∪ Bᶜ := fun x hx => by
    by_cases h : x ∈ B
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
  linarith

end Perturb

lemma pi_dens {ι α : Type*} [Fintype ι] [MeasurableSpace α] (m : Measure α) [SigmaFinite m] {f : α → ℝ}
    (hf : Integrable f m) (f0 : ∀ x, 0 ≤ f x) (_hp : IsProbabilityMeasure (m.withDensity fun x => ENNReal.ofReal (f x))) :
    Measure.pi (fun _ : ι => m.withDensity fun x => ENNReal.ofReal (f x))
      = (Measure.pi fun _ : ι => m).withDensity fun x => ENNReal.ofReal (∏ i, f (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have e : (Set.univ.pi s).indicator (fun x : ι → α => ENNReal.ofReal (∏ i, f (x i)))
      = fun x => ENNReal.ofReal (∏ i, (s i).indicator f (x i)) := by
    funext x
    by_cases h : x ∈ Set.univ.pi s
    · rw [indicator_of_mem h]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i (mem_univ i)) f).symm
    · rw [indicator_of_notMem h]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
        by_contra hh; push Not at hh; exact h fun i _ => hh i
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi f), ENNReal.ofReal_zero]
  have i1 : ∀ i, Integrable ((s i).indicator f) m := fun i => hf.indicator (hs i)
  have n1 : ∀ i x, 0 ≤ (s i).indicator f x := fun i x => indicator_nonneg (fun x _ => f0 x) x
  rw [e, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep i1)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => n1 i _), integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (n1 i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (i1 i) (ae_of_all _ (n1 i)), withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ s i
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.ofReal_zero]

lemma continuous_pdf : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal; fun_prop

lemma stdG_dens (κ : Type*) [Fintype κ] :
    stdG κ = (volume : Measure (κ → ℝ)).withDensity fun x => ENNReal.ofReal (∏ c, gaussianPDFReal 0 1 (x c)) := by
  have e : gaussianReal 0 1 = (volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have p : IsProbabilityMeasure ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    rw [← e]; infer_instance
  unfold stdG
  rw [volume_pi, ← pi_dens (ι := κ) volume (integrable_gaussianPDFReal 0 1) (fun x => gaussianPDFReal_nonneg 0 1 x) p]
  simp only [← e]

/-- Density of independent standard normal coordinates. -/
noncomputable def gdens {ι κ : Type*} [Fintype ι] [Fintype κ] (ω : ι → κ → ℝ) : ℝ :=
  ∏ i, ∏ c, gaussianPDFReal 0 1 (ω i c)

lemma continuous_gdens {ι κ : Type*} [Fintype ι] [Fintype κ] : Continuous (gdens : (ι → κ → ℝ) → ℝ) := by
  unfold gdens
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun c _ => continuous_pdf.comp ?_
  fun_prop

lemma gdens_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (ω : ι → κ → ℝ) : 0 ≤ gdens ω :=
  Finset.prod_nonneg fun _i _ => Finset.prod_nonneg fun _c _ => gaussianPDFReal_nonneg 0 1 _

lemma gaussCoord_dens (ι κ : Type*) [Fintype ι] [Fintype κ] :
    gaussCoord ι κ = (volume : Measure (ι → κ → ℝ)).withDensity fun ω => ENNReal.ofReal (gdens ω) := by
  unfold gdens
  have e := stdG_dens κ
  have p : IsProbabilityMeasure ((volume : Measure (κ → ℝ)).withDensity
      fun x => ENNReal.ofReal (∏ c, gaussianPDFReal 0 1 (x c))) := by
    rw [← e]; infer_instance
  have i : Integrable (fun x : κ → ℝ => ∏ c, gaussianPDFReal 0 1 (x c)) volume := by
    rw [volume_pi]; exact Integrable.fintype_prod_dep fun _ => integrable_gaussianPDFReal 0 1
  rw [volume_pi, ← pi_dens (ι := ι) volume i (fun x => Finset.prod_nonneg fun c _ => gaussianPDFReal_nonneg 0 1 _) p]
  show Measure.pi (fun _ : ι => stdG κ) = _
  simp only [← e]

theorem perturb_gauss {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℝ → (ι → κ → ℝ) → ι → κ → ℝ}
    (hT : ContDiff ℝ 1 fun q : ℝ × (ι → κ → ℝ) => T q.1 q.2) (h0 : ∀ x, T 0 x = x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), TVLe ((gaussCoord ι κ).map (T ε)) (gaussCoord ι κ) η := by
  exact perturb (E := ι → κ → ℝ) volume (f := gdens) continuous_gdens gdens_nonneg (gaussCoord ι κ)
    (gaussCoord_dens ι κ) (T := T) hT h0 hη

end PriceOfTable
