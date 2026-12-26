import OpenPrice.UniformPerturb
/-! # Small perturbations of the identity in total variation: only local smoothness is needed

The maps `T q` are the identity (or an invertible affine map) for `q = q₀`, and `(q, x) ↦ T q x` is `C¹` near every point
`(q₀, x)`. Nothing is asked away from `{q₀} × E`, except that the maps one uses are measurable. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable OpenPrice

section Perturb
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `OpenPrice.perturb_at` with smoothness only near the points `(q₀, x)`. -/
theorem perturb_at_loc (m : Measure E) [m.IsAddHaarMeasure] {f : E → ℝ} (hf : Continuous f) (f0 : ∀ x, 0 ≤ f x)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ = m.withDensity fun x => ENNReal.ofReal (f x))
    {T : V → E → E} {q₀ : V} (h0 : ∀ x, T q₀ x = x) (hT : ∀ x, ContDiffAt ℝ 1 (fun q : V × E => T q.1 q.2) (q₀, x))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ ε in 𝓝 q₀, AEMeasurable (T ε) μ → TVLe (μ.map (T ε)) μ η := by
  obtain ⟨R, hR⟩ := exists_ball μ (η := η / 2) (by linarith)
  set B := Metric.closedBall (0 : E) R with hB
  have cB : IsCompact B := isCompact_closedBall _ _
  have mB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have fB : m B ≠ ∞ := cB.measure_lt_top.ne
  set A : V × E → E →L[ℝ] E := fun q => (fderiv ℝ (fun q : V × E => T q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ V E)
    with hA
  have cA : ∀ x, ContinuousAt A (q₀, x) := fun x => by
    have h : ContinuousAt (fderiv ℝ (fun q : V × E => T q.1 q.2)) (q₀, x) :=
      ((hT x).fderiv_right (m := 0) (by norm_num)).continuousAt
    exact h.clm_comp continuousAt_const
  have hd : ∀ ε x, DifferentiableAt ℝ (fun q : V × E => T q.1 q.2) (ε, x) → HasFDerivAt (T ε) (A (ε, x)) x := by
    intro ε x hx
    have h1 : HasFDerivAt (fun q : V × E => T q.1 q.2) (fderiv ℝ (fun q : V × E => T q.1 q.2) (ε, x)) (ε, x) :=
      hx.hasFDerivAt
    exact h1.comp x (hasFDerivAt_prodMk_right ε x)
  have A0 : ∀ x, A (q₀, x) = ContinuousLinearMap.id ℝ E := by
    intro x
    have h1 := hd q₀ x ((hT x).differentiableAt one_ne_zero)
    have h2 : T q₀ = id := funext h0
    rw [h2] at h1
    exact h1.unique (hasFDerivAt_id x)
  set c := η / (2 * (m.real B + 1)) with hc
  have mB0 : 0 ≤ m.real B := measureReal_nonneg
  have c0 : 0 < c := by positivity
  have cc : c * m.real B ≤ η / 2 := by
    rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have ev : ∀ᶠ ε in 𝓝 q₀, ∀ x ∈ B, DifferentiableAt ℝ (fun q : V × E => T q.1 q.2) (ε, x) ∧
      ‖A (ε, x) - ContinuousLinearMap.id ℝ E‖ < 1 / 2 ∧ f x - |(A (ε, x)).det| * f (T ε x) < c := by
    refine cB.eventually_forall_of_forall_eventually fun x _ => ?_
    have e0 : ∀ᶠ q in 𝓝 (q₀, x), DifferentiableAt ℝ (fun q : V × E => T q.1 q.2) q :=
      ((hT x).eventually (by simp)).mono fun q hq => hq.differentiableAt one_ne_zero
    have k1 : ContinuousAt (fun q : V × E => ‖A q - ContinuousLinearMap.id ℝ E‖) (q₀, x) :=
      ((cA x).sub continuousAt_const).norm
    have k2 : ContinuousAt (fun q : V × E => f q.2 - |(A q).det| * f (T q.1 q.2)) (q₀, x) :=
      (hf.continuousAt.comp continuousAt_snd).sub
        (((ContinuousLinearMap.continuous_det.continuousAt.comp (cA x)).abs).mul
          (ContinuousAt.comp (f := fun q : V × E => T q.1 q.2) hf.continuousAt (hT x).continuousAt))
    have e1 := k1.eventually_lt (continuousAt_const (y := (1 / 2 : ℝ))) (by simp [A0])
    have e2 := k2.eventually_lt (continuousAt_const (y := c)) (by
      simp only [A0, h0]
      have : (ContinuousLinearMap.id ℝ E).det = 1 := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
      rw [this]; simpa using c0)
    exact e0.and (e1.and e2)
  filter_upwards [ev] with ε hε mT
  have hdB : ∀ x ∈ B, HasFDerivAt (T ε) (A (ε, x)) x := fun x hx => hd ε x (hε x hx).1
  have pP : IsProbabilityMeasure (μ.map (T ε)) := (Measure.isProbabilityMeasure_map_iff mT).2 inferInstance
  have inj : InjOn (T ε) B := by
    intro x hx y hy hxy
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun z => T ε z - z)
      (f' := fun z => A (ε, z) - ContinuousLinearMap.id ℝ E) (s := B) (C := 1 / 2)
      (fun z hz => ((hdB z hz).sub (hasFDerivAt_id z)).hasFDerivWithinAt) (fun z hz => (hε z hz).2.1.le)
      (convex_closedBall _ _) hx hy
    have e : T ε y - y - (T ε x - x) = x - y := by rw [hxy]; abel
    rw [e, norm_sub_rev x y] at h
    have : ‖y - x‖ ≤ 0 := by linarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm
  refine tvLe_of_one_sided fun S hS => ?_
  set W := T ε ⁻¹' S ∩ B with hW
  have mW : MeasurableSet W := by
    have cT : ContinuousOn (T ε) B := fun x hx => (hdB x hx).continuousAt.continuousWithinAt
    have h := mB.subtype_image (cT.domRestrict.measurable hS)
    have e : Subtype.val '' (B.domRestrict (T ε) ⁻¹' S) = W := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
    rwa [e] at h
  have key : μ W ≤ μ S + ENNReal.ofReal c * m B := by
    calc μ W = ∫⁻ x in W, ENNReal.ofReal (f x) ∂m := by rw [hμ, withDensity_apply _ mW]
      _ ≤ ∫⁻ x in W, (ENNReal.ofReal |(A (ε, x)).det| * ENNReal.ofReal (f (T ε x)) + ENNReal.ofReal c) ∂m := by
          refine setLIntegral_mono' mW fun x hx => ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (f0 _)) c0.le]
          exact ENNReal.ofReal_le_ofReal (by linarith [(hε x hx.2).2.2])
      _ = ∫⁻ x in W, ENNReal.ofReal |(A (ε, x)).det| * ENNReal.ofReal (f (T ε x)) ∂m + ENNReal.ofReal c * m W := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ = ∫⁻ y in T ε '' W, ENNReal.ofReal (f y) ∂m + ENNReal.ofReal c * m W := by
          rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul m mW (fun x hx => (hdB x hx.2).hasFDerivWithinAt)
            (inj.mono inter_subset_right) fun y => ENNReal.ofReal (f y)]
      _ ≤ μ S + ENNReal.ofReal c * m B := by
          refine add_le_add ?_ (mul_le_mul_right (measure_mono inter_subset_right) _)
          rw [← withDensity_apply' _ (T ε '' W), ← hμ]
          exact measure_mono (image_subset_iff.2 inter_subset_left)
  have key' : μ.real W ≤ μ.real S + c * m.real B := by
    have h := ENNReal.toReal_mono (by finiteness) key
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal c0.le] at h
  rw [map_measureReal_apply_of_aemeasurable mT hS]
  have sub : T ε ⁻¹' S ⊆ W ∪ Bᶜ := fun x hx => by
    by_cases h : x ∈ B
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
  linarith

end Perturb

section Std
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Standard normal vectors under maps that are the identity at `q₀` and `C¹` near `{q₀} × ℝ^ι`; measurability is only needed
for the parameter at which the conclusion is used. -/
theorem perturb_loc_imp {T : V → (ι → ℝ) → ι → ℝ} {q₀ : V} (h0 : ∀ x, T q₀ x = x)
    (hT : ∀ x, ContDiffAt ℝ 1 (fun q : V × (ι → ℝ) => T q.1 q.2) (q₀, x)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in 𝓝 q₀, AEMeasurable (T q) (stdG ι) → TVLe ((stdG ι).map (T q)) (stdG ι) η :=
  perturb_at_loc (volume : Measure (ι → ℝ)) (f := fun x => ∏ c, gaussianPDFReal 0 1 (x c))
    (continuous_finsetProd _ fun c _ => continuous_pdf.comp (continuous_apply c))
    (fun _ => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg 0 1 _) (stdG ι) (stdG_dens ι) h0 hT hη

/-- **Local perturbation lemma.** -/
theorem perturb_loc {T : V → (ι → ℝ) → ι → ℝ} {q₀ : V} (h0 : ∀ x, T q₀ x = x)
    (hT : ∀ x, ContDiffAt ℝ 1 (fun q : V × (ι → ℝ) => T q.1 q.2) (q₀, x))
    (hm : ∀ᶠ q in 𝓝 q₀, AEMeasurable (T q) (stdG ι)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in 𝓝 q₀, TVLe ((stdG ι).map (T q)) (stdG ι) η := by
  filter_upwards [perturb_loc_imp h0 hT hη, hm] with q h1 h2 using h1 h2

/-- The local perturbation lemma, uniformly over a compact set `B` of further parameters. -/
theorem perturb_loc_unif {T : ℝ → V → (ι → ℝ) → ι → ℝ} {B : Set V} (hB : IsCompact B) (h0 : ∀ v ∈ B, ∀ x, T 0 v x = x)
    (hT : ∀ v ∈ B, ∀ x, ContDiffAt ℝ 1 (fun q : (ℝ × V) × (ι → ℝ) => T q.1.1 q.1.2 q.2) (((0 : ℝ), v), x))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ B, AEMeasurable (T ε v) (stdG ι) → TVLe ((stdG ι).map (T ε v)) (stdG ι) η := by
  refine hB.eventually_forall_of_forall_eventually
    (P := fun ε v => AEMeasurable (T ε v) (stdG ι) → TVLe ((stdG ι).map (T ε v)) (stdG ι) η) fun v hv => ?_
  exact perturb_loc_imp (T := fun q : ℝ × V => T q.1 q.2) (q₀ := ((0 : ℝ), v)) (fun x => h0 v hv x) (hT v hv) hη

/-- Maps that are invertible affine maps `M x + ℓ v` for `ε = 0`: they may be replaced by these affine maps at a small cost in
total variation, uniformly over a compact set of parameters `v`. -/
theorem perturb_loc_aff {T : ℝ → V → (ι → ℝ) → κ → ℝ} {B : Set V} (hB : IsCompact B) (M : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    {ℓ : V → κ → ℝ} (hℓ : ∀ v ∈ B, ContDiffAt ℝ 1 ℓ v) (h0 : ∀ v ∈ B, ∀ x t, T 0 v x t = M x t + ℓ v t)
    (hT : ∀ v ∈ B, ∀ x, ContDiffAt ℝ 1 (fun q : (ℝ × V) × (ι → ℝ) => T q.1.1 q.1.2 q.2) (((0 : ℝ), v), x))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ B, AEMeasurable (T ε v) (stdG ι) →
      TVLe ((stdG ι).map (T ε v)) ((stdG ι).map fun x t => M x t + ℓ v t) η := by
  have cM : Continuous (M : (ι → ℝ) → κ → ℝ) :=
    (LinearMap.toContinuousLinearMap (M : (ι → ℝ) →ₗ[ℝ] (κ → ℝ))).continuous
  have cS : ContDiff ℝ 1 (M.symm : (κ → ℝ) → ι → ℝ) :=
    (LinearMap.toContinuousLinearMap (M.symm : (κ → ℝ) →ₗ[ℝ] (ι → ℝ))).contDiff
  let T' : ℝ → V → (ι → ℝ) → ι → ℝ := fun ε v x => M.symm (T ε v x - ℓ v)
  have h0' : ∀ v ∈ B, ∀ x, T' 0 v x = x := fun v hv x => by
    show M.symm (T 0 v x - ℓ v) = x
    rw [LinearEquiv.symm_apply_eq]
    funext t
    rw [Pi.sub_apply, h0 v hv]; ring
  have hT' : ∀ v ∈ B, ∀ x, ContDiffAt ℝ 1 (fun q : (ℝ × V) × (ι → ℝ) => T' q.1.1 q.1.2 q.2) (((0 : ℝ), v), x) :=
    fun v hv x => by
      have h1 : ContDiffAt ℝ 1 (fun q : (ℝ × V) × (ι → ℝ) => ℓ q.1.2) (((0 : ℝ), v), x) :=
        ContDiffAt.comp (g := ℓ) (f := fun q : (ℝ × V) × (ι → ℝ) => q.1.2) (((0 : ℝ), v), x) (hℓ v hv) (by fun_prop)
      exact cS.contDiffAt.comp (((0 : ℝ), v), x) ((hT v hv x).sub h1)
  filter_upwards [perturb_loc_unif hB h0' hT' hη] with ε hε v hv mT
  have mT' : AEMeasurable (T' ε v) (stdG ι) := cS.continuous.measurable.comp_aemeasurable (mT.sub_const (ℓ v))
  have mS : Measurable fun (x : ι → ℝ) t => M x t + ℓ v t := by
    have := cM.measurable
    fun_prop
  have h := (hε v hv mT').map mS
  rw [AEMeasurable.map_map_of_aemeasurable mS.aemeasurable mT'] at h
  have e1 : (fun (x : ι → ℝ) t => M x t + ℓ v t) ∘ T' ε v = T ε v := by
    funext x t
    show M (M.symm (T ε v x - ℓ v)) t + ℓ v t = _
    rw [LinearEquiv.apply_symm_apply, Pi.sub_apply]; ring
  rwa [e1] at h

end Std

end OpenInterp
