import Mathlib

/-! # Re-drawing one coordinate under a product measure -/

open MeasureTheory Set

set_option linter.unusedSectionVars false

namespace CVBasics.Lib

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

/-- Replaces coordinate `i` of `x` by `y`. -/
def resampleMap (i : ι) : (∀ j, α j) × α i → (∀ j, α j) := fun p => Function.update p.1 i p.2

lemma measurable_resampleMap (i : ι) : Measurable (resampleMap (α := α) i) := by
  unfold resampleMap
  exact measurable_update' (a := i)

theorem measurePreserving_resampleMap (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) :
    MeasurePreserving (resampleMap (α := α) i) ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_resampleMap i, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_resampleMap i) (MeasurableSet.univ_pi hs)]
  have hpre : resampleMap (α := α) i ⁻¹' (univ.pi s) =
      (univ.pi (Function.update s i univ)) ×ˢ s i := by
    ext ⟨x, y⟩
    simp only [resampleMap, mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; simp
        · have := h j
          rw [Function.update_of_ne hj] at this
          rw [Function.update_of_ne hj]; exact this
      · have := h i
        simpa using this
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · rw [Function.update_of_ne hj]
        have := h1 j
        rwa [Function.update_of_ne hj] at this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => μ j (s j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μ j (Function.update s i univ j))
      (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem integral_pi_resample (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) (f : (∀ j, α j) → ℝ) (hf : Integrable f (Measure.pi μ)) :
    ∫ x, f x ∂Measure.pi μ = ∫ x, ∫ y, f (Function.update x i y) ∂μ i ∂Measure.pi μ := by
  have hmp := measurePreserving_resampleMap μ i
  have hf' : AEStronglyMeasurable f (Measure.map (resampleMap i) ((Measure.pi μ).prod (μ i))) := by
    rw [hmp.map_eq]; exact hf.aestronglyMeasurable
  conv_lhs => rw [← hmp.map_eq, integral_map (measurable_resampleMap i).aemeasurable hf']
  rw [integral_prod]
  · rfl
  · exact hmp.integrable_comp_of_integrable hf

theorem measurePreserving_resample_prod (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] (i : ι) :
    MeasurePreserving (fun q : ((∀ j, α j) × β) × α i => (Function.update q.1.1 i q.2, q.1.2))
      (((Measure.pi μ).prod ν).prod (μ i)) ((Measure.pi μ).prod ν) := by
  have hmp := measurePreserving_resampleMap μ i
  have hΦm : Measurable (fun q : ((∀ j, α j) × β) × α i => (Function.update q.1.1 i q.2, q.1.2)) :=
    ((measurable_resampleMap i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  refine ⟨hΦm, ?_⟩
  have e : MeasurePreserving (fun q : ((∀ j, α j) × β) × α i => ((q.1.1, q.2), q.1.2))
      (((Measure.pi μ).prod ν).prod (μ i)) (((Measure.pi μ).prod (μ i)).prod ν) := by
    have h1 := (measurePreserving_prodAssoc (Measure.pi μ) ν (μ i))
    have h2 := (Measure.measurePreserving_swap (μ := ν) (ν := μ i))
    have h3 := (MeasurePreserving.id (Measure.pi μ)).prod h2
    have h4 := (measurePreserving_prodAssoc (Measure.pi μ) (μ i) ν).symm
    exact h4.comp (h3.comp h1)
  have := (hmp.prod (MeasurePreserving.id ν)).comp e
  exact this.map_eq

theorem integral_pi_prod_resample (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (i : ι) (f : (∀ j, α j) × β → ℝ) (hf : Integrable f ((Measure.pi μ).prod ν)) :
    ∫ p, f p ∂(Measure.pi μ).prod ν =
      ∫ p, ∫ y, f (Function.update p.1 i y, p.2) ∂μ i ∂(Measure.pi μ).prod ν := by
  have hΦmp := measurePreserving_resample_prod μ ν i
  have hf' : AEStronglyMeasurable f (Measure.map
      (fun q : ((∀ j, α j) × β) × α i => (Function.update q.1.1 i q.2, q.1.2))
      (((Measure.pi μ).prod ν).prod (μ i))) := by
    rw [hΦmp.map_eq]; exact hf.aestronglyMeasurable
  conv_lhs => rw [← hΦmp.map_eq, integral_map hΦmp.measurable.aemeasurable hf']
  rw [integral_prod]
  exact hΦmp.integrable_comp_of_integrable hf

theorem integral_mul_of_not_read {𝒵 : Type*} [MeasurableSpace 𝒵] (μ : Measure 𝒵)
    [IsProbabilityMeasure μ] {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (i : ι) (F : (ι → 𝒵) × β → 𝒵 → ℝ) (G : (ι → 𝒵) × β → ℝ)
    (hF : Measurable (Function.uncurry F)) (hG : Measurable G)
    {cF cG : ℝ} (hFb : ∀ ω x, |F ω x| ≤ cF) (hGb : ∀ ω, |G ω| ≤ cG)
    (hFi : ∀ z u y x, F (Function.update z i y, u) x = F (z, u) x)
    (hGi : ∀ z u y, G (Function.update z i y, u) = G (z, u)) :
    ∫ ω, F ω (ω.1 i) * G ω ∂(Measure.pi (fun _ : ι => μ)).prod ν =
      ∫ ω, (∫ x, F ω x ∂μ) * G ω ∂(Measure.pi (fun _ : ι => μ)).prod ν := by
  have hmeas : Measurable (fun ω : (ι → 𝒵) × β => F ω (ω.1 i) * G ω) :=
    (hF.comp (measurable_id.prodMk ((measurable_pi_apply i).comp measurable_fst))).mul hG
  have hint : Integrable (fun ω : (ι → 𝒵) × β => F ω (ω.1 i) * G ω)
      ((Measure.pi (fun _ : ι => μ)).prod ν) := by
    refine Integrable.of_bound (C := cF * cG) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hFb _ _) (hGb _) (abs_nonneg _) ((abs_nonneg _).trans (hFb ω (ω.1 i)))
  rw [integral_pi_prod_resample (fun _ : ι => μ) ν i _ hint]
  congr 1
  ext ω
  simp only [Function.update_self]
  have h1 : ∀ y, F (Function.update ω.1 i y, ω.2) y * G (Function.update ω.1 i y, ω.2)
      = F ω y * G ω := by
    intro y
    rw [hFi, hGi]
  simp_rw [h1]
  rw [integral_mul_const]

theorem integral_mul_of_not_read' {𝒵 : Type*} [MeasurableSpace 𝒵] (μ : Measure 𝒵)
    [IsProbabilityMeasure μ] {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (i : ι) (F : (ι → 𝒵) × β → 𝒵 → ℝ) (G : (ι → 𝒵) × β → ℝ)
    (hint : Integrable (fun ω : (ι → 𝒵) × β => F ω (ω.1 i) * G ω)
      ((Measure.pi (fun _ : ι => μ)).prod ν))
    (hFi : ∀ z u y x, F (Function.update z i y, u) x = F (z, u) x)
    (hGi : ∀ z u y, G (Function.update z i y, u) = G (z, u)) :
    ∫ ω, F ω (ω.1 i) * G ω ∂(Measure.pi (fun _ : ι => μ)).prod ν =
      ∫ ω, (∫ x, F ω x ∂μ) * G ω ∂(Measure.pi (fun _ : ι => μ)).prod ν := by
  rw [integral_pi_prod_resample (fun _ : ι => μ) ν i _ hint]
  congr 1
  ext ω
  simp only [Function.update_self]
  have h1 : ∀ y, F (Function.update ω.1 i y, ω.2) y * G (Function.update ω.1 i y, ω.2)
      = F ω y * G ω := by
    intro y
    rw [hFi, hGi]
  simp_rw [h1]
  rw [integral_mul_const]

theorem integral_sub_integral_self {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] (f : β → ℝ) : ∫ x, (f x - ∫ y, f y ∂μ) ∂μ = 0 := by
  by_cases hf : Integrable f μ
  · rw [integral_sub hf (integrable_const _)]; simp
  · rw [integral_undef]
    intro h
    apply hf
    refine (h.add (integrable_const (∫ y, f y ∂μ))).congr (Filter.Eventually.of_forall fun x => ?_)
    simp

theorem memLp_two_integral_right {α' β : Type*} [MeasurableSpace α'] [MeasurableSpace β]
    {m : Measure α'} [SFinite m] {μ : Measure β} [IsProbabilityMeasure μ] {f : α' × β → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (m.prod μ)) :
    MemLp (fun a => ∫ y, f (a, y) ∂μ) 2 m := by
  have hIm : Measurable (fun a => ∫ y, f (a, y) ∂μ) :=
    hfm.stronglyMeasurable.integral_prod_right'.measurable
  have hf2 : Integrable (fun q => f q ^ 2) (m.prod μ) := hf.integrable_sq
  have hInt : Integrable (fun a => ∫ y, f (a, y) ^ 2 ∂μ) m := hf2.integral_prod_left
  have hae : ∀ᵐ a ∂m, Integrable (fun y => f (a, y) ^ 2) μ := hf2.prod_right_ae
  refine (memLp_two_iff_integrable_sq hIm.aestronglyMeasurable).2 ?_
  refine hInt.mono' (hIm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hae] with a ha
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hma : AEStronglyMeasurable (fun y => f (a, y)) μ :=
    (hfm.comp measurable_prodMk_left).aestronglyMeasurable
  have hm : MemLp (fun y => f (a, y)) 2 μ := (memLp_two_iff_integrable_sq hma).2 ha
  have h0 := ProbabilityTheory.variance_nonneg (fun y => f (a, y)) μ
  rw [ProbabilityTheory.variance_eq_sub hm] at h0
  simp only [Pi.pow_apply] at h0
  linarith

theorem integrable_integral_sq_sub {α' β : Type*} [MeasurableSpace α'] [MeasurableSpace β]
    {m : Measure α'} [IsProbabilityMeasure m] {μ : Measure β} [IsProbabilityMeasure μ] {f : α' × β → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 (m.prod μ)) :
    Integrable (fun a => ∫ y, (f (a, y) - ∫ y', f (a, y') ∂μ) ^ 2 ∂μ) m := by
  have hR := memLp_two_integral_right hfm hf
  have hR' : MemLp (fun q : α' × β => ∫ y', f (q.1, y') ∂μ) 2 (m.prod μ) :=
    hR.comp_measurePreserving (measurePreserving_fst (μ := m) (ν := μ))
  have := ((hf.sub hR').integrable_sq).integral_prod_left
  simpa using this

end CVBasics.Lib
