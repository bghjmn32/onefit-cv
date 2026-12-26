import OpenPrice.Choice
/-! # Averaging over the location, and the theorem for a fixed number of data points -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

variable {p h K b : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- Conditioning a probability measure on a set of large probability moves it by little. -/
lemma tv_cond {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {I : Set X} (hI : MeasurableSet I)
    {η : ℝ} (h : μ.real Iᶜ ≤ η) (h1 : η < 1) : TVLe μ μ[|I] η ∧ IsProbabilityMeasure μ[|I] := by
  have hc : μ.real Iᶜ = 1 - μ.real I := probReal_compl_eq_one_sub hI
  have pos : 0 < μ.real I := by linarith
  have ne : μ I ≠ 0 := fun e => by rw [measureReal_def, e] at pos; simp at pos
  have hp : IsProbabilityMeasure μ[|I] := cond_isProbabilityMeasure ne
  refine ⟨tvLe_of_one_sided fun S hS => ?_, hp⟩
  have e : μ[|I].real S = (μ.real I)⁻¹ * μ.real (I ∩ S) := by
    rw [measureReal_def, cond_apply hI, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
  have le1 : μ.real I ≤ 1 := measureReal_le_one
  have e2 : μ.real (I ∩ S) ≤ μ[|I].real S := by
    rw [e]
    have h2 : 1 ≤ (μ.real I)⁻¹ := (one_le_inv₀ pos).2 le1
    have h3 : 0 ≤ μ.real (I ∩ S) := measureReal_nonneg
    nlinarith
  have e3 : μ.real S ≤ μ.real (I ∩ S) + μ.real Iᶜ := by
    refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
    by_cases hxI : x ∈ I
    · exact Or.inl ⟨hxI, hx⟩
    · exact Or.inr hxI
  linarith

lemma lintegral_assoc {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D] (μa : Measure A)
    (μb : Measure B) (μd : Measure D) [SFinite μa] [SFinite μb] [SFinite μd] {f : (A × B) × D → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂((μa.prod μb).prod μd) = ∫⁻ a, ∫⁻ z, f ((a, z.1), z.2) ∂(μb.prod μd) ∂μa := by
  have h := ((measurePreserving_prodAssoc μa μb μd).symm _).lintegral_comp hf
  rw [← h]
  have m : Measurable fun z : A × B × D => f (MeasurableEquiv.prodAssoc.symm z) :=
    hf.comp MeasurableEquiv.prodAssoc.symm.measurable
  rw [lintegral_prod _ m.aemeasurable]
  rfl

/-- Coverage averaged over the location, for the normal prior of the limit theorem. -/
theorem avg_coverage (hb : 1 ≤ b) {π : Prm h} {η ν' : ℝ} {ω : Fin h → ℝ} (hω : ∀ l, ω l ≠ 0)
    (hc : cst η ν' ω = π.cst K b p) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) {I : Set ℝ} (hI : MeasurableSet I) {a : ℝ}
    (hcov : ∀ ϑ ∈ I, a ≤ lpCoverage η ω (hardPop π p ν' ϑ) ν C) :
    ENNReal.ofReal a * gaussianReal 0 (Real.toNNReal (π.τH ^ 2)) I
      ≤ ((hardLaw K b π p).prod ((labelLaw K b).prod ν)) {q | ((q.1.1, q.2), q.1.2) ∈ resSet C} := by
  have mM := measurable_hardFun (K := K) (b := b) π p
  have mC := measurableSet_resSet hC
  have mS : MeasurableSet {q : ((Pt K b → ℝ) × ℝ) × (Pt K b → ℝ) × 𝒰 | ((q.1.1, q.2), q.1.2) ∈ resSet C} := by
    have : Measurable fun q : ((Pt K b → ℝ) × ℝ) × (Pt K b → ℝ) × 𝒰 => ((q.1.1, q.2), q.1.2) := by fun_prop
    exact this mC
  have e1 : (hardLaw K b π p).prod ((labelLaw K b).prod ν)
      = ((drawLaw K b p π.τH).prod ((labelLaw K b).prod ν)).map (Prod.map (hardMap π p) id) := by
    unfold hardLaw
    have hD : IsProbabilityMeasure (drawLaw K b p π.τH) := by unfold drawLaw; infer_instance
    have := Measure.map_prod_map (drawLaw K b p π.τH) ((labelLaw K b).prod ν) mM measurable_id
    rwa [Measure.map_id] at this
  let Ind : ((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ → ℝ≥0∞ := (resSet C).indicator 1
  have mI : Measurable fun q : (ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) × (Pt K b → ℝ) × 𝒰 =>
      Ind (((hardMap π p q.1).1, q.2), (hardMap π p q.1).2) :=
    (measurable_one.indicator mC).comp (((measurable_fst.comp (mM.comp measurable_fst)).prodMk measurable_snd).prodMk
      (measurable_snd.comp (mM.comp measurable_fst)))
  rw [e1, Measure.map_apply (mM.prodMap measurable_id) mS, ← lintegral_indicator_one ((mM.prodMap measurable_id) mS)]
  let Ind2 : (ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) × (Pt K b → ℝ) × 𝒰 → ℝ≥0∞ :=
    ((Prod.map (hardMap π p) id) ⁻¹' {q : ((Pt K b → ℝ) × ℝ) × (Pt K b → ℝ) × 𝒰 | ((q.1.1, q.2), q.1.2) ∈ resSet C}).indicator 1
  change _ ≤ ∫⁻ q, Ind2 q ∂_
  have e2 : ∫⁻ q, Ind2 q ∂((drawLaw K b p π.τH).prod ((labelLaw K b).prod ν))
      = ∫⁻ ϑ, ENNReal.ofReal (lpCoverage η ω (hardPop π p ν' ϑ) ν C) ∂gaussianReal 0 (Real.toNNReal (π.τH ^ 2)) := by
    have h1 := lintegral_assoc (gaussianReal 0 (Real.toNNReal (π.τH ^ 2))) ((stdTable K b).prod (signLaw p K b))
      ((labelLaw K b).prod ν) mI
    refine Eq.trans ?_ (h1.trans (lintegral_congr fun ϑ => (coverage_hard hb hω hc ϑ ν hC).symm))
    rfl
  rw [e2]
  calc ENNReal.ofReal a * gaussianReal 0 (Real.toNNReal (π.τH ^ 2)) I
      = ∫⁻ _ in I, ENNReal.ofReal a ∂gaussianReal 0 (Real.toNNReal (π.τH ^ 2)) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ ϑ in I, ENNReal.ofReal (lpCoverage η ω (hardPop π p ν' ϑ) ν C) ∂gaussianReal 0 (Real.toNNReal (π.τH ^ 2)) :=
        setLIntegral_mono' hI fun ϑ hϑ => ENNReal.ofReal_le_ofReal (hcov ϑ hϑ)
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The table of the easy family as a function of the location and the normal numbers. -/
noncomputable def easyMap (K b : ℕ) (π : Prm h) (p : ℕ) (q : ℝ × (Pt K b → ℝ)) : Pt K b → ℝ :=
  fun i => π.lam0 - eps p * (q.1 + √(π.D K b) * q.2 i)

lemma measurable_easyMap (π : Prm h) (p : ℕ) : Measurable (easyMap K b π p) := by unfold easyMap; fun_prop

/-- Expected width averaged over the location, for any prior. -/
theorem avg_width {π : Prm h} {η : ℝ} {ω : Fin h → ℝ} (hω : ∀ l, ω l ≠ 0) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    ∫⁻ o, volume {r : ℝ | (o, r) ∈ resSet C} ∂(((ρ.prod (stdTable K b)).map (easyMap K b π p)).prod ((labelLaw K b).prod ν))
      = ∫⁻ ϑ, lpWidth η ω (easyPop K b π p ϑ) ν C ∂ρ := by
  have mE := measurable_easyMap (K := K) (b := b) π p
  have mW : Measurable fun o : (Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰 => volume {r : ℝ | (o, r) ∈ resSet C} :=
    measurable_measure_prodMk_left (measurableSet_resSet hC)
  have e1 : ((ρ.prod (stdTable K b)).map (easyMap K b π p)).prod ((labelLaw K b).prod ν)
      = ((ρ.prod (stdTable K b)).prod ((labelLaw K b).prod ν)).map (Prod.map (easyMap K b π p) id) := by
    have := Measure.map_prod_map (ρ.prod (stdTable K b)) ((labelLaw K b).prod ν) mE measurable_id
    rwa [Measure.map_id] at this
  rw [e1, lintegral_map mW (mE.prodMap measurable_id)]
  refine (lintegral_assoc ρ (stdTable K b) ((labelLaw K b).prod ν) (mW.comp (mE.prodMap measurable_id))).trans ?_
  exact lintegral_congr fun ϑ => (width_easy hω ϑ ν hC).symm

/-- **The lower bound at one number of features.** Validity on the hard family for all `|ϑ| ≤ Λ` forces some member of the
easy family with `|ϑ| ≤ Λ` to have a large expected width. -/
theorem open_price_at (hb : 1 ≤ b) {π : Prm h} {η ν' : ℝ} {ω : Fin h → ℝ} (hω : ∀ l, ω l ≠ 0)
    (hc : cst η ν' ω = π.cst K b p) {δ Λ α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hδ : δ < 1) {G : (Pt K b → ℝ) → ℝ}
    (hG : Measurable G) {v : ℝ≥0} (hv : v ≠ 0)
    (hJ : TVLe (hardLaw K b π p) (gaussTarget (easyLaw K b π p) G v) δ)
    (h1 : (gaussianReal 0 (Real.toNNReal (π.τH ^ 2))).real (Set.Icc (-Λ) Λ)ᶜ ≤ δ)
    (h2 : (gaussianReal 0 (Real.toNNReal (π.β K b))).real (Set.Icc (-Λ) Λ)ᶜ ≤ δ)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hcov : ∀ ϑ : ℝ, |ϑ| ≤ Λ → 1 - α ≤ lpCoverage η ω (hardPop π p ν' ϑ) ν C) :
    ∃ ϑ : ℝ, |ϑ| ≤ Λ ∧ ENNReal.ofReal (2 * √v * zq ((α + 3 * δ) / 2)) ≤ lpWidth η ω (easyPop K b π p ϑ) ν C := by
  set I := Set.Icc (-Λ) Λ with hI
  have mI : MeasurableSet I := measurableSet_Icc
  have memI : ∀ ϑ, ϑ ∈ I ↔ |ϑ| ≤ Λ := fun ϑ => by rw [hI, Set.mem_Icc, abs_le]
  have δ0 : 0 ≤ δ := hJ.nonneg
  have mE := measurable_easyMap (K := K) (b := b) π p
  -- the prior of the easy family, cut to `[-Λ, Λ]`
  set N := gaussianReal 0 (Real.toNNReal (π.β K b)) with hN
  obtain ⟨tv, pc⟩ := tv_cond mI h2 hδ
  have eQ : easyLaw K b π p = (N.prod (stdTable K b)).map (easyMap K b π p) := rfl
  have pQ : IsProbabilityMeasure (easyLaw K b π p) := by
    rw [eQ]; exact (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance
  have pP : IsProbabilityMeasure ((N[|I].prod (stdTable K b)).map (easyMap K b π p)) :=
    (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance
  have hT : TVLe (easyLaw K b π p) ((N[|I].prod (stdTable K b)).map (easyMap K b π p)) δ := by
    rw [eQ]; exact (tv.prod_right (stdTable K b)).map mE
  have mM := measurable_hardFun (K := K) (b := b) π p
  have pD : IsProbabilityMeasure (drawLaw K b p π.τH) := by unfold drawLaw; infer_instance
  have pJ : IsProbabilityMeasure (hardLaw K b π p) := by
    unfold hardLaw; exact (Measure.isProbabilityMeasure_map_iff mM.aemeasurable).2 inferInstance
  -- averaged coverage
  have cov := avg_coverage hb hω hc ν hC mI fun ϑ hϑ => hcov ϑ ((memI ϑ).1 hϑ)
  have cov' : 1 - (α + δ) ≤ ((hardLaw K b π p).prod ((labelLaw K b).prod ν)).real
      {q | ((q.1.1, q.2), q.1.2) ∈ resSet C} := by
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) cov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h3
    have h4 : (gaussianReal 0 (Real.toNNReal (π.τH ^ 2))).real I = 1
        - (gaussianReal 0 (Real.toNNReal (π.τH ^ 2))).real Iᶜ := by
      rw [probReal_compl_eq_one_sub mI]; ring
    have h5 : (1 - α) * (1 - δ) ≤ (1 - α) * (gaussianReal 0 (Real.toNNReal (π.τH ^ 2))).real I :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : 0 ≤ α * δ := mul_nonneg hα δ0
    have h7 : (1 - α) * (gaussianReal 0 (Real.toNNReal (π.τH ^ 2))).real I
        ≤ ((hardLaw K b π p).prod ((labelLaw K b).prod ν)).real {q | ((q.1.1, q.2), q.1.2) ∈ resSet C} := h3
    nlinarith
  have main := width_lower_bound ((N[|I].prod (stdTable K b)).map (easyMap K b π p)) (easyLaw K b π p) (hardLaw K b π p)
    ((labelLaw K b).prod ν) hG hv (α := α + δ) hT hJ (measurableSet_resSet hC) cov'
  rw [avg_width (η := η) hω ν hC N[|I], show (α + δ + δ + δ) / 2 = (α + 3 * δ) / 2 by ring] at main
  -- a member with at least the average width
  by_contra hcon
  push Not at hcon
  have small : ∀ᵐ ϑ ∂N[|I], lpWidth η ω (easyPop K b π p ϑ) ν C < ENNReal.ofReal (2 * √v * zq ((α + 3 * δ) / 2)) := by
    filter_upwards [ae_cond_mem mI] with ϑ hϑ
    exact hcon ϑ ((memI ϑ).1 hϑ)
  have fin : ∫⁻ ϑ, lpWidth η ω (easyPop K b π p ϑ) ν C ∂N[|I] ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((lintegral_mono_ae (small.mono fun ϑ h => h.le)).trans_eq (?_ : _ = ENNReal.ofReal (2 * √v * zq ((α + 3 * δ) / 2))))
    simp
  obtain ⟨ϑ, h8, h9⟩ := exists_notMem_null_lintegral_le fin (ae_iff.1 small)
  have h10 : lpWidth η ω (easyPop K b π p ϑ) ν C < ENNReal.ofReal (2 * √v * zq ((α + 3 * δ) / 2)) := by
    by_contra h11
    exact h8 h11
  exact absurd (main.trans h9) (not_le.2 h10)

/-! ## The theorem for a fixed number of data points -/

/-- One interval `[-Λ, Λ]` that carries almost all of two normal laws. -/
lemma exists_Lam (v w : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : ∃ Λ : ℝ, 0 < Λ ∧
    (gaussianReal 0 v).real (Set.Icc (-Λ) Λ)ᶜ ≤ δ ∧ (gaussianReal 0 w).real (Set.Icc (-Λ) Λ)ᶜ ≤ δ := by
  obtain ⟨R₁, h1⟩ := exists_ball (gaussianReal 0 v) hδ
  obtain ⟨R₂, h2⟩ := exists_ball (gaussianReal 0 w) hδ
  have key : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (R Λ : ℝ), R ≤ Λ → μ.real (Metric.closedBall (0 : ℝ) R)ᶜ ≤ δ →
      μ.real (Set.Icc (-Λ) Λ)ᶜ ≤ δ := fun μ _ R Λ hR h => by
    refine (measureReal_mono (Set.compl_subset_compl.2 ?_)).trans h
    rw [Real.closedBall_eq_Icc]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨max (max R₁ R₂) 1, lt_max_of_lt_right one_pos, key _ R₁ _ ((le_max_left _ _).trans (le_max_left _ _)) h1,
    key _ R₂ _ ((le_max_right _ _).trans (le_max_left _ _)) h2⟩

lemma ratio_pos (hK : 3 ≤ K) (hb : 1 ≤ b) (hq : 2 * h + 1 ≤ K - 1) : 0 < ratio K b h := by
  have hKL : K - 1 ≤ (K - 1) * b := Nat.le_mul_of_pos_right _ hb
  have hKm : K - 2 ≤ (K - 2) * b := Nat.le_mul_of_pos_right _ hb
  have h1 : (0 : ℝ) < Lr K b := by unfold Lr; exact_mod_cast (by omega : 0 < (K - 1) * b)
  have h2 : (0 : ℝ) < (((K - 2) * b).choose (2 * h) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * h ≤ (K - 2) * b)
  have h3 : (0 : ℝ) < (((K - 1) * b).choose (2 * h + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * h + 1 ≤ (K - 1) * b)
  unfold ratio; positivity

/-- The slack: the factor and the quantile move by little. -/
lemma exists_slack {r α c ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hc : c < √(1 + r)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ < 1 ∧ α + δ < 1 ∧ c * zq (α / 2) < √(1 + r - δ) * zq ((α + δ + 3 * δ) / 2) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hc1 : ContinuousAt (fun δ : ℝ => √(1 + r - δ) * zq ((α + δ + 3 * δ) / 2)) 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => zq ((α + δ + 3 * δ) / 2)) 0 := by
      have hz' : ContinuousAt zq ((α + 0 + 3 * (0 : ℝ)) / 2) := by
        simpa using zq_continuousAt (q := α / 2) (by linarith) (by linarith)
      exact ContinuousAt.comp (f := fun δ : ℝ => (α + δ + 3 * δ) / 2) hz' (by fun_prop)
    exact (by fun_prop : ContinuousAt (fun δ : ℝ => √(1 + r - δ)) 0).mul h1
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c * zq (α / 2) < √(1 + r - δ) * zq ((α + δ + 3 * δ) / 2) := by
    refine (hc1.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds ?_)
    simp only [sub_zero, mul_zero, add_zero]
    exact mul_lt_mul_of_pos_right hc hz
  obtain ⟨δ, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT (show (0 : ℝ) < min ε (min 1 (1 - α)) from lt_min hε (lt_min one_pos (by linarith))))).exists
  have h5 := h4.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h6 := h4.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨δ, h4.1, h4.2.le.trans (min_le_left _ _), h5, by linarith, h3⟩

/-- Comparison of the bound of `open_price_at` with the textbook width of a member of the easy family. -/
lemma width_compare {lam e D n s2 z z' c c' Λ ϑ f : ℝ} (hl : 0 < lam) (he : 0 < e) (hD : 0 < D) (hn : 0 < n) (hz : 0 < z)
    (hc : c ≤ c') (hc' : 0 ≤ c') (hϑ : |ϑ| ≤ Λ) (heΛ : e * Λ ≤ lam) (hz' : 0 ≤ z') (hf : 0 ≤ f) (hs : f * (D / n) ≤ s2)
    (H : c' * z * √((lam + e * Λ) ^ 2 + e ^ 2 * D / 2) ≤ √f * z' * lam) :
    c * (2 * z * √((4 * (lam - e * ϑ) ^ 2 * (e * √D) ^ 2 + 2 * (e * √D) ^ 4) / n))
      ≤ 2 * √((2 * lam * e) ^ 2 * s2) * z' := by
  have a1 := abs_le.1 hϑ
  have hDn : 0 ≤ D / n := by positivity
  have e1 : (4 * (lam - e * ϑ) ^ 2 * (e * √D) ^ 2 + 2 * (e * √D) ^ 4) / n
      = (2 * e) ^ 2 * (D / n) * ((lam - e * ϑ) ^ 2 + e ^ 2 * D / 2) := by
    have h1 : √D ^ 2 = D := Real.sq_sqrt hD.le
    have h2 : (e * √D) ^ 4 = e ^ 4 * D ^ 2 := by
      calc (e * √D) ^ 4 = e ^ 4 * (√D ^ 2) ^ 2 := by ring
        _ = _ := by rw [h1]
    rw [h2, mul_pow, h1]; field_simp; ring
  have h3 : √((2 * e) ^ 2 * (D / n) * ((lam - e * ϑ) ^ 2 + e ^ 2 * D / 2))
      ≤ 2 * e * √(D / n) * √((lam + e * Λ) ^ 2 + e ^ 2 * D / 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have h4 : 0 ≤ lam - e * ϑ := by nlinarith
    have h5 : lam - e * ϑ ≤ lam + e * Λ := by nlinarith
    nlinarith
  have h6 : √((2 * lam * e) ^ 2 * s2) = 2 * lam * e * √s2 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h7 : √f * √(D / n) ≤ √s2 := by rw [← Real.sqrt_mul hf]; exact Real.sqrt_le_sqrt hs
  rw [e1, h6]
  calc c * (2 * z * √((2 * e) ^ 2 * (D / n) * ((lam - e * ϑ) ^ 2 + e ^ 2 * D / 2)))
      ≤ c' * (2 * z * √((2 * e) ^ 2 * (D / n) * ((lam - e * ϑ) ^ 2 + e ^ 2 * D / 2))) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ c' * (2 * z * (2 * e * √(D / n) * √((lam + e * Λ) ^ 2 + e ^ 2 * D / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hc'
    _ = 4 * e * √(D / n) * (c' * z * √((lam + e * Λ) ^ 2 + e ^ 2 * D / 2)) := by ring
    _ ≤ 4 * e * √(D / n) * (√f * z' * lam) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = 4 * lam * e * z' * (√f * √(D / n)) := by ring
    _ ≤ 4 * lam * e * z' * √s2 := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := by ring

/-- The ratio `C/D` of the limiting hard family is close to the factor. -/
lemma CD_near (hK : 2 ≤ K) (hb : 1 ≤ b) (hq : 2 * h + 1 ≤ K - 1) {π : Prm h} (hπ : π.Valid K b) {δ : ℝ}
    (hs : (1 + ratio K b h - δ) * (π.D K b / (K * b)) ≤ π.s2 K b) : |π.C K b / π.D K b - ratio K b h| ≤ δ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hD : 0 < π.D K b := Prm.D_pos hπ
  have hQ := Prm.Q_pos hπ hK hb
  have hKL : K - 1 ≤ (K - 1) * b := Nat.le_mul_of_pos_right _ hb
  have h3 : (0 : ℝ) < (((K - 1) * b).choose (2 * h + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * h + 1 ≤ (K - 1) * b)
  have r0 : 0 ≤ ratio K b h := by unfold ratio Lr; positivity
  have up : π.C K b ≤ ratio K b h * π.D K b := by
    have e : π.C K b = ratio K b h * (π.aw ^ 2 * (((K - 1) * b).choose (2 * h + 1) : ℝ)) := by
      unfold Prm.C ratio; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ r0
    unfold Prm.D; linarith [sq_nonneg π.σ₀]
  have lo : (1 + ratio K b h - δ) * π.D K b ≤ π.D K b + π.C K b := by
    have h1 : π.s2 K b ≤ (π.D K b + π.C K b) / (K * b) := by
      have : 0 ≤ π.ϖ K b ^ 2 / (π.D K b / (K * b) + π.β K b) := by positivity
      unfold Prm.s2; linarith
    have h2 := hs.trans h1
    rwa [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at h2
  rw [abs_le]
  constructor
  · have : ratio K b h - δ ≤ π.C K b / π.D K b := by rw [le_div_iff₀ hD]; linarith
    linarith
  · have h4 : π.C K b / π.D K b ≤ ratio K b h := by rwa [div_le_iff₀ hD]
    have h5 : 0 ≤ δ := by
      by_contra h6
      push Not at h6
      have : 0 < -δ * π.D K b := by apply mul_pos (by linarith) hD
      nlinarith
    linarith

/-- **The price for the open rule at a fixed number of data points, with the constants displayed.** `π` fixes the two
families; `Λ` bounds the location; both do not depend on `p`. Every choice of the step size `η`, of `ν'` and of the layer
scales `ω` that gives the constants `π.cst K b p` will do. A small loss `δ` of coverage is allowed. -/
theorem open_price_core.{w} (hK : 3 ≤ K) (hb : 1 ≤ b) (hq : 2 * h + 1 ≤ K - 1)
    (hh : 1 ≤ h) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ (π : Prm h) (Λ δ : ℝ), π.Valid K b ∧ 0 < π.lam0 ∧ π.lam0 < 1 ∧ 0 < π.D K b ∧ 0 < Λ ∧ 0 < δ ∧
      |π.C K b / π.D K b - ratio K b h| ≤ ε ∧
      ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p → ∀ (η ν' : ℝ) (ω : Fin h → ℝ), (∀ l, ω l ≠ 0) → cst η ν' ω = π.cst K b p →
        (∀ ϑ : ℝ, |ϑ| ≤ Λ → 0 < Dn K b (openRule p η ω) (hardPop π p ν' ϑ) ∧
          |Cn K b (openRule p η ω) (hardPop π p ν' ϑ) / Dn K b (openRule p η ω) (hardPop π p ν' ϑ) - ratio K b h| ≤ ε) ∧
        ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
          (C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)), MeasurableSet C →
          (∀ ϑ : ℝ, |ϑ| ≤ Λ → 1 - α - δ ≤ lpCoverage η ω (hardPop π p ν' ϑ) ν C) →
          ∃ ϑ : ℝ, |ϑ| ≤ Λ ∧
            ENNReal.ofReal ((√(1 + ratio K b h) - ε)
                * plainWidth ((K : ℝ) * b) α (Dn K b (openRule p η ω) (easyPop K b π p ϑ)))
              ≤ lpWidth η ω (easyPop K b π p ϑ) ν C := by
  have K3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have n0 : (0 : ℝ) < (K : ℝ) * b := by positivity
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have r0 := ratio_pos (K := K) (b := b) (h := h) hK hb hq
  set r := ratio K b h with hr
  set c' := max (√(1 + r) - ε) 0 with hc'
  have c'0 : 0 ≤ c' := le_max_right _ _
  have c'1 : c' < √(1 + r) := max_lt (by linarith) (Real.sqrt_pos.2 (by linarith))
  obtain ⟨δ, δ0, δε, δ1, δ2, hδ⟩ := exists_slack hα hα1 (half_pos hε) c'1
  obtain ⟨π, hπ, l0, l1, D0, hs⟩ := exists_prm (h := h) hK hb hq δ0
  obtain ⟨Λ, Λ0, t1, t2⟩ := exists_Lam (Real.toNNReal (π.τH ^ 2)) (Real.toNNReal (π.β K b)) δ0
  have near := (CD_near (by omega) hb hq hπ hs).trans δε
  refine ⟨π, Λ, δ, hπ, l0, l1, D0, Λ0, δ0, near.trans (by linarith), ?_⟩
  have z'0 : 0 < zq ((α + δ + 3 * δ) / 2) := by
    by_contra hcon
    have h1 : √(1 + r - δ) * zq ((α + δ + 3 * δ) / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (not_lt.1 hcon)
    have h2 : 0 ≤ c' * zq (α / 2) := by positivity
    linarith
  obtain ⟨p₁, hp₁⟩ := limit_tv (by omega) hb hh hπ δ δ0
  -- for many features the textbook width of the easy family is close to its limit
  have ev1 : ∀ᶠ e in 𝓝 (0 : ℝ), c' * zq (α / 2) * √((π.lam0 + e * Λ) ^ 2 + e ^ 2 * π.D K b / 2)
      < √(1 + r - δ) * zq ((α + δ + 3 * δ) / 2) * π.lam0 := by
    have hcont : Continuous fun e : ℝ => c' * zq (α / 2) * √((π.lam0 + e * Λ) ^ 2 + e ^ 2 * π.D K b / 2) := by fun_prop
    refine hcont.continuousAt.eventually_lt continuousAt_const ?_
    have : (π.lam0 + 0 * Λ) ^ 2 + 0 ^ 2 * π.D K b / 2 = π.lam0 ^ 2 := by ring
    rw [this, Real.sqrt_sq l0.le]
    exact mul_lt_mul_of_pos_right hδ l0
  have ev2 : ∀ᶠ e in 𝓝 (0 : ℝ), e * Λ < π.lam0 := by
    have hcont : Continuous fun e : ℝ => e * Λ := by fun_prop
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simpa using l0)
  obtain ⟨p₂, hp₂⟩ := eventually_atTop.1 ((eps_tendsto.eventually (ev1.and ev2)))
  obtain ⟨p₃, hp₃⟩ := hard_ratio hπ (by omega) hb Λ (half_pos hε)
  refine ⟨p₁ + p₂ + p₃ + 1, by omega, fun p hp η ν' ω hω hc => ⟨fun ϑ hϑ => ?_, fun 𝒰 _ ν _ C hC hcov => ?_⟩⟩
  · obtain ⟨g1, g2⟩ := hp₃ p (by omega) η ν' ω hω hc ϑ hϑ
    refine ⟨g1, (abs_sub_le _ (π.C K b / π.D K b) _).trans ?_⟩
    linarith
  obtain ⟨h1, h2⟩ := hp₂ p (by omega)
  have e0 := eps_pos (show 1 ≤ p by omega)
  have hJ := (hp₁ p (by omega)).2
  have f0 : 0 < 1 + r - δ := by linarith
  have s20 : 0 < π.s2 K b := lt_of_lt_of_le (by positivity) hs
  have v0 : 0 < (2 * π.lam0 * eps p) ^ 2 * π.s2 K b := by positivity
  have mG : Measurable (centre K b π) := by unfold centre; fun_prop
  obtain ⟨ϑ, h3, h4⟩ := open_price_at (δ := δ) (α := α + δ) hb hω hc (by linarith) δ2 δ1 mG (by simpa using v0) hJ t1 t2 ν hC
    fun ϑ hϑ => by have := hcov ϑ hϑ; linarith
  refine ⟨ϑ, h3, le_trans (ENNReal.ofReal_le_ofReal ?_) h4⟩
  rw [Real.coe_toNNReal _ v0.le]
  unfold easyPop plainWidth
  rw [Dn_easy η hω _ _ (by omega) hb]
  exact width_compare l0 e0 D0 n0 hz (le_max_left _ _) c'0 h3 h2.le z'0.le f0.le hs h1.le

/-- **All fold classifiers are accurate** on both families for many features. -/
theorem accuracy_near {π : Prm h} (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (hl : π.lam0 < 1) (Λ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p → ∀ (η ν' : ℝ) (ω : Fin h → ℝ), (∀ l, ω l ≠ 0) → cst η ν' ω = π.cst K b p →
      ∀ ϑ : ℝ, |ϑ| ≤ Λ →
        1 - ε ≤ (sampleLaw K b (easyPop K b π p ϑ)).real {x | ∀ k, 1 - ε ≤ foldAcc η ω (easyPop K b π p ϑ) x k} ∧
        1 - ε ≤ (sampleLaw K b (hardPop π p ν' ϑ)).real {x | ∀ k, 1 - ε ≤ foldAcc η ω (hardPop π p ν' ϑ) x k} := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hδ : 0 < ε ^ 2 / K := by positivity
  obtain ⟨p₁, h1, H1⟩ := margin_easy (K := K) (b := b) hl Λ hδ
  obtain ⟨p₂, h2, H2⟩ := margin_hard hπ hK hb hl Λ hδ
  exact ⟨p₁ + p₂, by omega, fun p hp η ν' ω hω hc ϑ hϑ =>
    ⟨acc_of_heldOut (by omega) hb η ω _ hε (H1 p (by omega) η ω hω ϑ hϑ),
      acc_of_heldOut (by omega) hb η ω _ hε (H2 p (by omega) η ν' ω hω hc ϑ hϑ)⟩⟩

/-! ## The final form -/

/-- A step size, a scale `ν'` and layer scales with the prescribed constants. -/
lemma exists_start_prm (hK : 2 ≤ K) (hb : 1 ≤ b) {π : Prm h} (hπ : π.Valid K b) {p : ℕ} (hp : 1 ≤ p) :
    ∃ (η ν' : ℝ) (ω : Fin h → ℝ), 0 < η ∧ 0 < ν' ∧ (∀ l, 0 < ω l) ∧ cst η ν' ω = π.cst K b p := by
  have hL : (0 : ℝ) < Lr K b := by unfold Lr; exact_mod_cast Nat.mul_pos (by omega) hb
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  exact exists_start hπ.A_pos (div_pos (mul_pos hπ.κ₁_pos hL) p0) fun l => by
    have h1 := hπ.r₀_pos
    have h2 := hπ.u_pos l
    have h3 : 0 < π.κ - 1 := by linarith [hπ.κ_gt]
    unfold Prm.tl; positivity

/-- On the easy family the textbook covariance is `0` and the within-fold variance is positive. -/
lemma easyPop_moments (hK : 1 ≤ K) (hb : 1 ≤ b) {π : Prm h} (hD : 0 < π.D K b) {p : ℕ} (hp : 1 ≤ p) (η : ℝ) {ω : Fin h → ℝ}
    (hω : ∀ l, ω l ≠ 0) (ϑ : ℝ) :
    Cn K b (openRule p η ω) (easyPop K b π p ϑ) = 0 ∧ 0 < Dn K b (openRule p η ω) (easyPop K b π p ϑ) := by
  have h1 : 0 < eps p * √(π.D K b) := mul_pos (eps_pos hp) (Real.sqrt_pos.2 hD)
  unfold easyPop
  refine ⟨Cn_easy η hω _ _ hb, ?_⟩
  rw [Dn_easy η hω _ _ hK hb]
  positivity

/-- **The price for the open rule at a fixed number of data points.** `K` folds of size `b ≥ 1`, `q` odd, `3 ≤ q ≤ K - 1`,
`L = (K-1) b`, `m = (K-2) b`. The rule is public and has no random seed: a fixed base score, one trainable weight and a
diagonal linear adapter with `(q+1)/2` layers on `p` features, trained by two full-batch gradient steps on the average
squared loss from one public deterministic starting point, scored by the same squared loss. For all large `p` there are a
step size, a starting point and two families of populations, `PE ϑ` and `PH ϑ`, `|ϑ| ≤ Λ`, all with fair-coin labels, such
that on the easy family `C = 0 < D`; on the hard family `C / D` is within `ε` of `L C(m, q-1) / C(L, q)`; on both families
all `K` classifiers `sign f_k` have accuracy at least `1 - ε` with probability at least `1 - ε`; and every measurable
confidence set that uses all labels, all held-out predictions and any independent seed and that covers the target with
probability at least `1 - α - δ` on the whole hard family has, on some member of the easy family, an expected width of at
least `√(1 + L C(m, q-1) / C(L, q)) - ε` times the textbook width `2 z_{α/2} √(D/n)`. -/
theorem open_price.{w} {q : ℕ} (hb : 1 ≤ b) (hq : Odd q) (hq3 : 3 ≤ q) (hqK : q ≤ K - 1) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ (Λ δ : ℝ) (p₀ : ℕ), 0 < Λ ∧ 0 < δ ∧ ∀ p : ℕ, p₀ ≤ p →
      ∃ (η : ℝ) (ω : Fin ((q - 1) / 2) → ℝ) (PE PH : ℝ → Measure (Feat p × ℝ)), 0 < η ∧ (∀ l, 0 < ω l) ∧
        (∀ ϑ, IsProbabilityMeasure (PE ϑ) ∧ IsProbabilityMeasure (PH ϑ) ∧
          (PE ϑ).map Prod.snd = signCoin ∧ (PH ϑ).map Prod.snd = signCoin) ∧
        (∀ ϑ, Cn K b (openRule p η ω) (PE ϑ) = 0 ∧ 0 < Dn K b (openRule p η ω) (PE ϑ)) ∧
        (∀ ϑ : ℝ, |ϑ| ≤ Λ → 0 < Dn K b (openRule p η ω) (PH ϑ) ∧
          |Cn K b (openRule p η ω) (PH ϑ) / Dn K b (openRule p η ω) (PH ϑ) - (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1)
            / ((K - 1) * b).choose q| ≤ ε) ∧
        (∀ ϑ : ℝ, |ϑ| ≤ Λ → 1 - ε ≤ (sampleLaw K b (PE ϑ)).real {x | ∀ k, 1 - ε ≤ foldAcc η ω (PE ϑ) x k} ∧
          1 - ε ≤ (sampleLaw K b (PH ϑ)).real {x | ∀ k, 1 - ε ≤ foldAcc η ω (PH ϑ) x k}) ∧
        ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
          (C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)), MeasurableSet C →
          (∀ ϑ : ℝ, |ϑ| ≤ Λ → 1 - α - δ ≤ lpCoverage η ω (PH ϑ) ν C) →
          ∃ ϑ : ℝ, |ϑ| ≤ Λ ∧
            ENNReal.ofReal ((√(1 + (((K - 1) * b : ℕ) : ℝ) * ((K - 2) * b).choose (q - 1) / ((K - 1) * b).choose q) - ε)
                * plainWidth ((K : ℝ) * b) α (Dn K b (openRule p η ω) (PE ϑ)))
              ≤ lpWidth η ω (PE ϑ) ν C := by
  have hh : 1 ≤ (q - 1) / 2 := by obtain ⟨j, hj⟩ := hq; omega
  have hq' : 2 * ((q - 1) / 2) + 1 ≤ K - 1 := by obtain ⟨j, hj⟩ := hq; omega
  obtain ⟨π, Λ, δ, hπ, -, hl, hD, hΛ, hδ, -, p₁, hp₁, H⟩ :=
    open_price_core.{w} (h := (q - 1) / 2) (by omega) hb hq' hh hα hα1 hε
  obtain ⟨p₂, -, H2⟩ := accuracy_near hπ (by omega) hb hl Λ hε
  refine ⟨Λ, δ, p₁ + p₂, hΛ, hδ, fun p hp => ?_⟩
  obtain ⟨η, ν', ω, hη, -, hω, hc⟩ := exists_start_prm (p := p) (by omega) hb hπ (by omega)
  have hω' : ∀ l, ω l ≠ 0 := fun l => (hω l).ne'
  refine ⟨η, ω, easyPop K b π p, hardPop π p ν', hη, hω,
    fun ϑ => ⟨inferInstance, inferInstance, pop_label _ _ _ _, pop_label _ _ _ _⟩,
    easyPop_moments (by omega) hb hD (by omega) η hω', ?_⟩
  obtain ⟨h1, h2⟩ := H p (by omega) η ν' ω hω' hc
  rw [ratio_eq hq] at h1 h2
  exact ⟨h1, H2 p (by omega) η ν' ω hω' hc, h2⟩

/-- **The case of an even number of folds.** The factor is `√(1 + μ_{K,b})`, the constant of the upper bound, for every fold
size `b ≥ 1`. -/
theorem open_price_even.{w} (hK : 4 ≤ K) (hE : Even K) (hb : 1 ≤ b) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ (Λ δ : ℝ) (p₀ : ℕ), 0 < Λ ∧ 0 < δ ∧ ∀ p : ℕ, p₀ ≤ p →
      ∃ (η : ℝ) (ω : Fin ((K - 1 - 1) / 2) → ℝ) (PE PH : ℝ → Measure (Feat p × ℝ)), 0 < η ∧ (∀ l, 0 < ω l) ∧
        (∀ ϑ, IsProbabilityMeasure (PE ϑ) ∧ IsProbabilityMeasure (PH ϑ) ∧
          (PE ϑ).map Prod.snd = signCoin ∧ (PH ϑ).map Prod.snd = signCoin) ∧
        (∀ ϑ, Cn K b (openRule p η ω) (PE ϑ) = 0 ∧ 0 < Dn K b (openRule p η ω) (PE ϑ)) ∧
        (∀ ϑ : ℝ, |ϑ| ≤ Λ → 0 < Dn K b (openRule p η ω) (PH ϑ) ∧
          |Cn K b (openRule p η ω) (PH ϑ) / Dn K b (openRule p η ω) (PH ϑ) - mu K b| ≤ ε) ∧
        (∀ ϑ : ℝ, |ϑ| ≤ Λ → 1 - ε ≤ (sampleLaw K b (PE ϑ)).real {x | ∀ k, 1 - ε ≤ foldAcc η ω (PE ϑ) x k} ∧
          1 - ε ≤ (sampleLaw K b (PH ϑ)).real {x | ∀ k, 1 - ε ≤ foldAcc η ω (PH ϑ) x k}) ∧
        ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
          (C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)), MeasurableSet C →
          (∀ ϑ : ℝ, |ϑ| ≤ Λ → 1 - α - δ ≤ lpCoverage η ω (PH ϑ) ν C) →
          ∃ ϑ : ℝ, |ϑ| ≤ Λ ∧
            ENNReal.ofReal ((√(1 + mu K b) - ε) * plainWidth ((K : ℝ) * b) α (Dn K b (openRule p η ω) (PE ϑ)))
              ≤ lpWidth η ω (PE ϑ) ν C := by
  have hq : Odd (K - 1) := by obtain ⟨i, hi⟩ := hE; exact ⟨i - 1, by omega⟩
  have e := (two_steps_network (K := K) (b := b) (q := K - 1) (by omega) hb hq (Or.inr rfl)).2 hE
  have H := open_price.{w} (q := K - 1) hb hq (by omega) le_rfl hα hα1 hε
  rwa [e] at H

end OpenPrice
