import Secret.Iface
/-! # Width lower bound on likely subsets of a prior -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable NetPrice
open scoped ENNReal NNReal

namespace Secret

section
variable {A B C' : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C']

/-- Conditioning on a likely set changes a law by at most the probability of the complement. -/
theorem tvLe_cond (π : Measure A) [IsProbabilityMeasure π] {G : Set A} (hG : MeasurableSet G) {s : ℝ}
    (hs : π.real Gᶜ ≤ s) (hs1 : s < 1) : TVLe π (ProbabilityTheory.cond π G) s := by
  intro S hS
  have hg : π.real G = 1 - π.real Gᶜ := by rw [probReal_compl_eq_one_sub hG]; ring
  have hg0 : 0 < π.real G := by rw [hg]; linarith
  have e1 : π.real S = π.real (G ∩ S) + π.real (S \ G) := by
    rw [Set.inter_comm]; exact (measureReal_inter_add_sdiff hG).symm
  have h1 : π.real (S \ G) ≤ π.real Gᶜ := measureReal_mono fun a ha => ha.2
  have h2 : π.real (G ∩ S) ≤ π.real G := measureReal_mono Set.inter_subset_left
  have h3 : 0 ≤ π.real (G ∩ S) := measureReal_nonneg
  have h4 : 0 ≤ π.real (S \ G) := measureReal_nonneg
  have e2 : (ProbabilityTheory.cond π G).real S = (π.real G)⁻¹ * π.real (G ∩ S) := by
    rw [measureReal_def, cond_apply hG, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  rw [e2, e1, abs_le]
  have h5 : (π.real G)⁻¹ * π.real (G ∩ S) - π.real (G ∩ S) ≤ 1 - π.real G := by
    have h6 : (π.real G)⁻¹ * π.real (G ∩ S) - π.real (G ∩ S) = (π.real (G ∩ S) / π.real G) * (1 - π.real G) := by
      field_simp
    rw [h6]
    have h7 : π.real (G ∩ S) / π.real G ≤ 1 := (div_le_one hg0).2 h2
    have h8 : 0 ≤ 1 - π.real G := by rw [hg]; linarith [measureReal_nonneg (μ := π) (s := Gᶜ)]
    nlinarith
  have h9 : π.real (G ∩ S) ≤ (π.real G)⁻¹ * π.real (G ∩ S) := by
    have h10 : 1 ≤ (π.real G)⁻¹ := (one_le_inv₀ hg0).2 measureReal_le_one
    nlinarith
  constructor <;> linarith

theorem prod_map_left (J : Measure A) [SFinite J] (ν : Measure C') [SFinite ν] {f : A → B} (hf : Measurable f) {S : Set (B × C')}
    (hS : MeasurableSet S) : ((J.map f).prod ν) S = (J.prod ν) {q | (f q.1, q.2) ∈ S} := by
  have h1 : (J.map f).prod ν = (J.prod ν).map (Prod.map f id) := by
    have := Measure.map_prod_map J ν hf measurable_id
    rwa [Measure.map_id] at this
  rw [h1, Measure.map_apply (hf.prodMap measurable_id) hS]
  rfl

end

section
variable {𝒯 ℋ 𝒳 Ω : Type*} [MeasurableSpace 𝒯] [MeasurableSpace ℋ] [MeasurableSpace 𝒳] [MeasurableSpace Ω]

theorem measurable_spreadMap {τ : 𝒯 → ℝ} (hτ : Measurable τ) :
    Measurable (fun q : 𝒯 × (ℝ × ℝ) => (q.1, q.2.1 + τ q.1 * q.2.2)) := by fun_prop

theorem isProb_spread {τ : 𝒯 → ℝ} (hτ : Measurable τ) (v : ℝ≥0) (Q : Measure 𝒯) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (spread τ v Q) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_spreadMap hτ).aemeasurable).2 inferInstance

/-- The reference law is a projection of a Gaussian target whose table also contains the extra
normal variable. -/
theorem spread_eq {τ : 𝒯 → ℝ} (hτ : Measurable τ) (v : ℝ≥0) (Q : Measure 𝒯) [IsProbabilityMeasure Q] :
    spread τ v Q = (gaussTarget (Q.prod (gaussianReal 0 1)) (fun t => τ t.1 * t.2) v).map fun q => (q.1.1, q.2) := by
  have mg : Measurable fun t : 𝒯 × ℝ => τ t.1 * t.2 := by fun_prop
  have h1 : ((Q.prod (gaussianReal 0 1)).prod (gaussianReal 0 v)).map MeasurableEquiv.prodAssoc
      = Q.prod ((gaussianReal 0 1).prod (gaussianReal 0 v)) := (measurePreserving_prodAssoc _ _ _).map_eq
  have h2 : (Q.prod ((gaussianReal 0 1).prod (gaussianReal 0 v))).map (Prod.map id Prod.swap)
      = Q.prod ((gaussianReal 0 v).prod (gaussianReal 0 1)) := by
    rw [← Measure.map_prod_map Q _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
  unfold spread gaussTarget
  rw [← h2, ← h1, Measure.map_map (measurable_id.prodMap measurable_swap) MeasurableEquiv.prodAssoc.measurable,
    Measure.map_map (measurable_spreadMap hτ) ((measurable_id.prodMap measurable_swap).comp MeasurableEquiv.prodAssoc.measurable),
    Measure.map_map (by fun_prop) (measurable_gaussShift mg)]
  congr 1
  funext q
  simp only [Function.comp, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply, Prod.map, id, Prod.swap]
  rw [add_comm]

/-- Width lower bound. `t₁, F` are the table and the scaled error on the hard family, `t₀` the
table on the easy family; `h ∈ G₁` and `h ∈ G₀` are the good hidden constants. A set that covers
on every good hard member is long on some good easy member. -/
theorem price_core (π : Measure ℋ) [IsProbabilityMeasure π] (N : Measure 𝒳) [IsProbabilityMeasure N] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {t₁ t₀ : ℋ × 𝒳 → 𝒯} (ht₁ : Measurable t₁) (ht₀ : Measurable t₀) {F : ℋ × 𝒳 → ℝ} (hF : Measurable F)
    {τ : 𝒯 → ℝ} (hτ : Measurable τ) {v : ℝ≥0} (hv : v ≠ 0) {s : ℝ}
    (hlaw : TVLe ((π.prod N).map fun q => (t₁ q, F q)) (spread τ v ((π.prod N).map t₀)) s)
    {G₁ G₀ : Set ℋ} (mG₁ : MeasurableSet G₁) (mG₀ : MeasurableSet G₀) (h₁ : π.real G₁ᶜ ≤ 2 * s) (h₀ : π.real G₀ᶜ ≤ 2 * s)
    (hs1 : 2 * s < 1) {C : Set ((𝒯 × Ω) × ℝ)} (hC : MeasurableSet C) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hcov : ∀ h ∈ G₁, 1 - β ≤ (N.prod ν).real {q | ((t₁ (h, q.1), q.2), F (h, q.1)) ∈ C}) :
    ∃ h ∈ G₀, ENNReal.ofReal (2 * √v * zq ((β + 5 * s) / 2)) ≤ ∫⁻ q, volume {r : ℝ | ((t₀ (h, q.1), q.2), r) ∈ C} ∂(N.prod ν) := by
  have hs0 : 0 ≤ s := hlaw.nonneg
  have hg0 : 0 < π.real G₀ := by
    have := probReal_compl_eq_one_sub (μ := π) mG₀
    linarith
  have hπG : π G₀ ≠ 0 := fun h => by simp [measureReal_def, h] at hg0
  have hc : IsProbabilityMeasure (ProbabilityTheory.cond π G₀) := cond_isProbabilityMeasure hπG
  set Q := (π.prod N).map t₀ with hQ
  set P₀ := ((ProbabilityTheory.cond π G₀).prod N).map t₀ with hP₀
  have iQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff ht₀.aemeasurable).2 inferInstance
  have iP : IsProbabilityMeasure P₀ := (Measure.isProbabilityMeasure_map_iff ht₀.aemeasurable).2 inferInstance
  set g : 𝒯 × ℝ → ℝ := fun t => τ t.1 * t.2 with hg
  have mg : Measurable g := by fun_prop
  set J := gaussTarget (Q.prod (gaussianReal 0 1)) g v with hJ
  have iJ : IsProbabilityMeasure J := isProbabilityMeasure_gaussTarget _ mg v
  set C₁ : Set (((𝒯 × ℝ) × Ω) × ℝ) := {q | ((q.1.1.1, q.1.2), q.2) ∈ C} with hC₁
  have mC₁ : MeasurableSet C₁ := by
    have : Measurable fun q : ((𝒯 × ℝ) × Ω) × ℝ => ((q.1.1.1, q.1.2), q.2) := by fun_prop
    exact this hC
  have hT : TVLe (Q.prod (gaussianReal 0 1)) (P₀.prod (gaussianReal 0 1)) (2 * s) :=
    (((tvLe_cond π mG₀ h₀ hs1).prod_right N).map ht₀).prod_right _
  -- coverage under the reference law
  set S : Set ((𝒯 × ℝ) × Ω) := {q | ((q.1.1, q.2), q.1.2) ∈ C} with hS
  have mS : MeasurableSet S := by
    have : Measurable fun q : (𝒯 × ℝ) × Ω => ((q.1.1, q.2), q.1.2) := by fun_prop
    exact this hC
  have mt : Measurable fun q : ℋ × 𝒳 => (t₁ q, F q) := ht₁.prodMk hF
  have i1 : IsProbabilityMeasure ((π.prod N).map fun q => (t₁ q, F q)) :=
    (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).2 inferInstance
  have i2 := isProb_spread hτ v Q
  have a1 : 1 - β - 2 * s ≤ ((((π.prod N).map fun q => (t₁ q, F q)).prod ν)).real S := by
    have e1 : (((π.prod N).map fun q => (t₁ q, F q)).prod ν) S
        = ∫⁻ h, (N.prod ν) {q | ((t₁ (h, q.1), q.2), F (h, q.1)) ∈ C} ∂π := by
      rw [prod_map_left _ _ mt mS]
      have h3 : ((π.prod N).prod ν).map MeasurableEquiv.prodAssoc = π.prod (N.prod ν) := (measurePreserving_prodAssoc _ _ _).map_eq
      have m3 : Measurable fun q : ℋ × (𝒳 × Ω) => ((t₁ (q.1, q.2.1), q.2.2), F (q.1, q.2.1)) := by fun_prop
      have h4 := Measure.map_apply (μ := (π.prod N).prod ν) MeasurableEquiv.prodAssoc.measurable (m3 hC)
      rw [h3, Measure.prod_apply (m3 hC)] at h4
      exact h4.symm
    have e2 : ENNReal.ofReal (1 - β) * π G₁ ≤ (((π.prod N).map fun q => (t₁ q, F q)).prod ν) S := by
      rw [e1, ← setLIntegral_const]
      refine (setLIntegral_mono' mG₁ fun h hh => ?_).trans (setLIntegral_le_lintegral _ _)
      have := hcov h hh
      rw [← ofReal_measureReal (μ := N.prod ν)]
      exact ENNReal.ofReal_le_ofReal this
    have e3 : (1 - β) * π.real G₁ ≤ (((π.prod N).map fun q => (t₁ q, F q)).prod ν).real S := by
      have := ENNReal.toReal_mono (measure_ne_top _ _) e2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
    have e4 := probReal_compl_eq_one_sub (μ := π) mG₁
    have e5 : π.real G₁ ≤ 1 := measureReal_le_one
    nlinarith
  have a2 : 1 - (β + 3 * s) ≤ ((spread τ v Q).prod ν).real S := by
    have := (abs_le.1 ((hlaw.prod_right ν) S mS)).2
    linarith
  have a3 : ((spread τ v Q).prod ν).real S = (J.prod ν).real {q | ((q.1.1, q.2), q.1.2) ∈ C₁} := by
    rw [measureReal_def, measureReal_def, spread_eq hτ v Q, prod_map_left _ _ (by fun_prop) mS]
    rfl
  rw [a3] at a2
  have key := width_lower_bound (P₀.prod (gaussianReal 0 1)) (Q.prod (gaussianReal 0 1)) J ν mg hv hT (TVLe.refl _ le_rfl) mC₁ a2
  rw [show (β + 3 * s + 2 * s + 0) / 2 = (β + 5 * s) / 2 by ring] at key
  -- integrate out the extra normal variable and split the prior
  set f : 𝒯 × Ω → ℝ≥0∞ := fun p => volume {r : ℝ | (p, r) ∈ C} with hf
  have mf : Measurable f := measurable_measure_prodMk_left hC
  set w : ℋ → ℝ≥0∞ := fun h => ∫⁻ q, f (t₀ (h, q.1), q.2) ∂(N.prod ν) with hw
  have k1 : ∫⁻ p, volume {r : ℝ | (p, r) ∈ C₁} ∂((P₀.prod (gaussianReal 0 1)).prod ν) = ∫⁻ h, w h ∂(ProbabilityTheory.cond π G₀) := by
    have b1 : ∫⁻ p, volume {r : ℝ | (p, r) ∈ C₁} ∂((P₀.prod (gaussianReal 0 1)).prod ν) = ∫⁻ p, f p ∂(P₀.prod ν) := by
      have c1 : ((P₀.prod (gaussianReal 0 1)).prod ν).map (Prod.map Prod.fst id) = P₀.prod ν := by
        rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]
        congr 1
        exact Measure.fst_prod
      rw [← c1, lintegral_map mf (measurable_fst.prodMap measurable_id)]
      rfl
    have b2 : P₀.prod ν = (((ProbabilityTheory.cond π G₀).prod N).prod ν).map (Prod.map t₀ id) := by
      rw [← Measure.map_prod_map _ _ ht₀ measurable_id, Measure.map_id]
    have b3 : (((ProbabilityTheory.cond π G₀).prod N).prod ν).map MeasurableEquiv.prodAssoc
        = (ProbabilityTheory.cond π G₀).prod (N.prod ν) := (measurePreserving_prodAssoc _ _ _).map_eq
    have m4 : Measurable fun q : ℋ × (𝒳 × Ω) => f (t₀ (q.1, q.2.1), q.2.2) := by fun_prop
    have b4 : ∫⁻ p, f p ∂(P₀.prod ν) = ∫⁻ q, f (t₀ (q.1, q.2.1), q.2.2) ∂((ProbabilityTheory.cond π G₀).prod (N.prod ν)) := by
      rw [b2, lintegral_map mf (ht₀.prodMap measurable_id), ← b3, lintegral_map m4 MeasurableEquiv.prodAssoc.measurable]
      rfl
    rw [b1, b4, lintegral_prod _ m4.aemeasurable]
  rw [k1] at key
  by_contra hcon
  push Not at hcon
  have h5 : ∀ h ∈ G₀, w h < ENNReal.ofReal (2 * √v * zq ((β + 5 * s) / 2)) := hcon
  have hN : (ProbabilityTheory.cond π G₀) G₀ᶜ = 0 := by
    rw [cond_apply mG₀, Set.inter_compl_self, measure_empty, mul_zero]
  have hfin : ∫⁻ h, w h ∂(ProbabilityTheory.cond π G₀) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (2 * √v * zq ((β + 5 * s) / 2))) ENNReal.ofReal_ne_top ?_
    have h6 : ∀ᵐ h ∂(ProbabilityTheory.cond π G₀), w h ≤ ENNReal.ofReal (2 * √v * zq ((β + 5 * s) / 2)) := by
      rw [ae_iff]
      refine measure_mono_null (fun h hh => ?_) hN
      intro hG
      exact hh (h5 h hG).le
    refine (lintegral_mono_ae h6).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  obtain ⟨h, hh, hle⟩ := exists_notMem_null_lintegral_le hfin hN
  exact absurd (key.trans hle) (not_le.2 (h5 h (not_not.1 hh)))

end

end Secret
