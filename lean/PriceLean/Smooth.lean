import PriceLean.Shift
/-! # Weak convergence plus independent Gaussian noise gives convergence in total variation -/
open MeasureTheory ProbabilityTheory Set Filter Topology BoundedContinuousFunction Metric
open scoped ENNReal NNReal

namespace PriceOfTable

lemma integral_le_of_lp {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (h : levyProkhorovEDist μ ν < ENNReal.ofReal ε) {f : E → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hL : ∀ x y, |f x - f y| ≤ C * dist x y) : ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν + (C + 1) * ε := by
  have cf : Continuous f := by
    have : LipschitzWith (Real.toNNReal C) f := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.coe_toNNReal _ hC]; exact hL x y
    exact this.continuous
  let F : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f cf 1 fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x
  let G : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f x + C * ε)
    (cf.add continuous_const) (1 + C * ε) fun x => by
      have : 0 ≤ C * ε := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h0 x])]; linarith [h1 x]
  have F1 : ‖F‖ ≤ 1 := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
  have FG : ‖F‖ ≤ ‖G‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg G)).2 fun x => ?_
    refine le_trans ?_ (G.norm_coe_le_norm x)
    have : 0 ≤ C * ε := by positivity
    show ‖f x‖ ≤ ‖f x + C * ε‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 x), abs_of_nonneg (by linarith [h0 x])]
    linarith
  have a := BoundedContinuousFunction.integral_le_of_levyProkhorovEDist_lt μ ν hε h F
    (ae_of_all _ fun x => h0 x)
  have b := BoundedContinuousFunction.integral_eq_integral_meas_le G ν (ae_of_all _ fun x => by
    have : 0 ≤ C * ε := by positivity
    show 0 ≤ f x + C * ε
    linarith [h0 x])
  have g1 : ∫ x, G x ∂ν = ∫ x, f x ∂ν + C * ε := by
    have i : Integrable f ν := F.integrable ν
    show ∫ x, (f x + C * ε) ∂ν = _
    rw [integral_add i (integrable_const _)]; simp
  have bdd : ∀ (M : ℝ) (B : ℝ → Set E), (∀ s t, s ≤ t → B t ⊆ B s) →
      IntegrableOn (fun t => ν.real (B t)) (Ioc 0 M) := by
    intro M B hB
    apply Measure.integrableOn_of_bounded (M := ν.real univ) measure_Ioc_lt_top.ne
    · apply (Measurable.ennreal_toReal (Antitone.measurable ?_)).aestronglyMeasurable
      exact fun s t hst => measure_mono (hB s t hst)
    · refine ae_of_all _ fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
  have c : ∫ t in Ioc 0 ‖F‖, ν.real (thickening ε {a | t ≤ F a}) ≤ ∫ t in Ioc 0 ‖G‖, ν.real {a | t ≤ G a} := by
    have i1 := bdd ‖F‖ (fun t => thickening ε {a | t ≤ F a})
      fun s t hst => thickening_subset_of_subset ε fun _ hh => hst.trans hh
    have i2 := bdd ‖G‖ (fun t => {a | t ≤ G a}) fun s t hst _ hh => hst.trans hh
    refine (setIntegral_mono_on i1 (i2.mono_set (Ioc_subset_Ioc_right FG)) measurableSet_Ioc
      fun t _ => ?_).trans (setIntegral_mono_set i2 (ae_of_all _ fun t => measureReal_nonneg)
        (ae_of_all _ (Ioc_subset_Ioc_right FG)))
    refine measureReal_mono fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx
    have hy' : t ≤ f y := hy
    show t ≤ f x + C * ε
    have l := (abs_le.1 (hL x y)).1
    have : C * dist x y ≤ C * ε := mul_le_mul_of_nonneg_left hxy.le hC
    linarith
  have a' : ∫ x, f x ∂μ ≤ (∫ t in Ioc 0 ‖F‖, ν.real (thickening ε {a | t ≤ F a})) + ε * ‖F‖ := a
  have : ε * ‖F‖ ≤ ε := by nlinarith
  rw [← b, g1] at c
  linarith

variable {ι : Type*} [Fintype ι]

/-- Law after adding `r` times an independent standard normal vector. -/
noncomputable def smear (r : ℝ) (μ : Measure (ι → ℝ)) : Measure (ι → ℝ) :=
  (μ.prod (stdG ι)).map fun q i => q.1 i + r * q.2 i

omit [Fintype ι] in
lemma measurable_smear (r : ℝ) : Measurable fun (q : (ι → ℝ) × (ι → ℝ)) i => q.1 i + r * q.2 i := by fun_prop

instance (r : ℝ) (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (smear r μ) := by
  unfold smear
  exact (Measure.isProbabilityMeasure_map_iff (measurable_smear r).aemeasurable).2 inferInstance

/-- Probability of falling into `B` after translating to `x`. -/
noncomputable def hitP (r : ℝ) (B : Set (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  ((stdG ι).map fun g i => x i + r * g i).real B

lemma hitP_nonneg (r : ℝ) (B : Set (ι → ℝ)) (x : ι → ℝ) : 0 ≤ hitP r B x := measureReal_nonneg

instance (r : ℝ) (x : ι → ℝ) : IsProbabilityMeasure ((stdG ι).map fun g i => x i + r * g i) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).2 inferInstance

lemma hitP_le_one (r : ℝ) (B : Set (ι → ℝ)) (x : ι → ℝ) : hitP r B x ≤ 1 := measureReal_le_one

lemma hitP_lip {r : ℝ} (hr : 0 < r) {B : Set (ι → ℝ)} (hB : MeasurableSet B) (x y : ι → ℝ) :
    |hitP r B x - hitP r B y| ≤ (Fintype.card ι / r) * dist x y := by
  refine (shift_scaled hr x y B hB).trans ?_
  calc ∑ i, |x i - y i| / r ≤ ∑ _i : ι, dist x y / r :=
        Finset.sum_le_sum fun i _ => by
          have : |x i - y i| ≤ dist x y := by rw [← Real.dist_eq]; exact dist_le_pi_dist x y i
          gcongr
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma smear_real {r : ℝ} (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {B : Set (ι → ℝ)}
    (hB : MeasurableSet B) : (smear r μ).real B = ∫ x, hitP r B x ∂μ := by
  have mS := measurable_smear (ι := ι) r hB
  have e : ∀ x : ι → ℝ, stdG ι (Prod.mk x ⁻¹' ((fun (q : (ι → ℝ) × (ι → ℝ)) i => q.1 i + r * q.2 i) ⁻¹' B))
      = ENNReal.ofReal (hitP r B x) := by
    intro x
    unfold hitP
    rw [ofReal_measureReal, Measure.map_apply (by fun_prop) hB]
    rfl
  rw [smear, map_measureReal_apply (measurable_smear r) hB, measureReal_def, Measure.prod_apply mS]
  simp only [e]
  have m : Measurable fun x => ENNReal.ofReal (hitP r B x) := by
    have := measurable_measure_prodMk_left (ν := stdG ι) mS
    simpa only [e] using this
  have m' : Measurable fun x => hitP r B x := by
    have := m.ennreal_toReal
    simpa only [ENNReal.toReal_ofReal (hitP_nonneg r B _)] using this
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => hitP_nonneg r B x) m'.aestronglyMeasurable]

theorem smear_tendsto {r : ℝ} (hr : 0 < r) {μ : ℕ → ProbabilityMeasure (ι → ℝ)}
    {ν : ProbabilityMeasure (ι → ℝ)} (h : Tendsto μ atTop (𝓝 ν)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, TVLe (smear r (μ m : Measure (ι → ℝ))) (smear r (ν : Measure (ι → ℝ))) ε := by
  set C : ℝ := Fintype.card ι / r with hC
  have C0 : 0 ≤ C := by positivity
  have hε' : 0 < ε / (C + 1) := by positivity
  have h2 := ((LevyProkhorov.continuous_ofMeasure_probabilityMeasure (Ω := ι → ℝ)).tendsto ν).comp h
  have h3 := (EMetric.tendsto_nhds.1 h2) (ENNReal.ofReal (ε / (C + 1))) (by simpa using hε')
  filter_upwards [h3] with m hm
  refine tvLe_of_one_sided fun B hB => ?_
  have hm' : levyProkhorovEDist (μ m : Measure (ι → ℝ)) (ν : Measure (ι → ℝ)) < ENNReal.ofReal (ε / (C + 1)) := hm
  rw [smear_real _ hB, smear_real _ hB]
  have := integral_le_of_lp hε' C0 hm' (hitP_nonneg r B) (hitP_le_one r B) (hitP_lip hr hB)
  rwa [mul_div_cancel₀ _ (by positivity : C + 1 ≠ 0)] at this

end PriceOfTable
