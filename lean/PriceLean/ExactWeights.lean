import Mathlib
/-! # A seed that makes two mixtures equal

Finite weights that tend to zero are combinations, with small coefficients, of finitely many weights of the same sequence (`small_comb`). A seed
that draws the index and, rarely, exchanges the two sides makes two mixtures equal (`exact_weights`). -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PriceOfTable

section Weights

/-- A sequence that tends to zero in a finite dimensional space has a member that is a combination, with small coefficients, of members. -/
theorem small_comb {Q : Type} [Finite Q] {u : ℕ → Q → ℝ} (hu : Tendsto u atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (n₀ : ℕ) (n : ι → ℕ) (a : ι → ℝ), u n₀ = ∑ i, a i • u (n i) ∧ ∑ i, |a i| ≤ δ := by
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) (Set.range u)).1 (IsNoetherian.noetherian _)
  choose n hn using fun x : s => hs x.2
  let Φ : (s → ℝ) →ₗ[ℝ] (Q → ℝ) := Fintype.linearCombination ℝ fun x : s => (x : Q → ℝ)
  have hr : ∀ k, u k ∈ LinearMap.range Φ := fun k => by
    rw [Fintype.range_linearCombination, Subtype.range_coe_subtype]
    exact hspan ▸ Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨g, hg⟩ := Φ.rangeRestrict.exists_rightInverse_of_surjective Φ.range_rangeRestrict
  have h1 : Tendsto (fun k => (⟨u k, hr k⟩ : LinearMap.range Φ)) atTop (𝓝 0) := tendsto_subtype_rng.2 hu
  have h2 : Tendsto (fun k => g ⟨u k, hr k⟩) atTop (𝓝 0) := by
    have := (g.continuous_of_finiteDimensional.tendsto 0).comp h1
    rwa [map_zero] at this
  have h3 : Tendsto (fun k => ∑ x, |g ⟨u k, hr k⟩ x|) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun x _ => ((tendsto_pi_nhds.1 h2) x).abs
    simpa using this
  obtain ⟨n₀, h4⟩ := (h3.eventually (gt_mem_nhds hδ)).exists
  refine ⟨s, inferInstance, n₀, n, g ⟨u n₀, hr n₀⟩, ?_, h4.le⟩
  have h5 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨u n₀, hr n₀⟩)
  refine (h5.symm.trans ?_)
  show ∑ x, g ⟨u n₀, hr n₀⟩ x • (x : Q → ℝ) = _
  exact Finset.sum_congr rfl fun x _ => by rw [hn]

/-- **Weights that make two mixtures equal.** `w n` are weights on a finite set, and all of them outside `G` tend to zero. A seed `j` draws a
number `n j` and tells which of two families to use; the two assignments `side 0` and `side 1` are opposite to each other. For any two
families that agree on `G` the two mixtures are equal, and `side m` is `m` up to a probability `θ ≤ δ`. -/
theorem exact_weights {Q : Type} [Fintype Q] (G : Q → Prop) {w : ℕ → Q → ℝ} (hw : ∀ q, ¬G q → Tendsto (fun n => w n q) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (𝒥 : Type) (_ : Fintype 𝒥) (r : 𝒥 → ℝ) (n : 𝒥 → ℕ) (side : Fin 2 → 𝒥 → Fin 2) (θ : ℝ),
      (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1 ∧ 0 ≤ θ ∧ θ ≤ δ ∧
      (∀ (c : Fin 2 → ℝ) (m : Fin 2), ∑ j, r j * c (side m j) = (1 - θ) * c m + θ * c (1 - m)) ∧
      ∀ g : Fin 2 → Q → ℝ, (∀ q, G q → g 0 q = g 1 q) →
        ∑ j, r j * ∑ q, w (n j) q * g (side 0 j) q = ∑ j, r j * ∑ q, w (n j) q * g (side 1 j) q := by
  classical
  let u : ℕ → Q → ℝ := fun n q => if G q then 0 else w n q
  have hu : Tendsto u atTop (𝓝 0) := tendsto_pi_nhds.2 fun q => by
    by_cases h : G q
    · simp [u, h]
    · simpa [u, h] using hw q h
  obtain ⟨ι, _, n₀, n, a, h1, h2⟩ := small_comb hu hδ
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + ∑ i, |a i| := ⟨_, rfl⟩
  have ha : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have tot : 1 / s + ∑ i, |a i| / s = 1 := by rw [← Finset.sum_div, ← add_div, ← hs, div_self hs0.ne']
  refine ⟨Option ι, inferInstance, fun j => j.elim (1 / s) fun i => |a i| / s, fun j => j.elim n₀ n,
    fun m j => j.elim m fun i => if 0 ≤ a i then 1 - m else m, ∑ i, if 0 ≤ a i then |a i| / s else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact (one_div_pos.2 hs0).le
    · exact div_nonneg (abs_nonneg _) hs0.le
  · rw [Fintype.sum_option]; exact tot
  · exact Finset.sum_nonneg fun i _ => by split_ifs; exacts [div_nonneg (abs_nonneg _) hs0.le, le_rfl]
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) h2
    split_ifs
    · exact div_le_self (abs_nonneg _) hs1
    · exact abs_nonneg _
  · intro c m
    rw [Fintype.sum_option]
    have e : ∀ i, |a i| / s * c (if 0 ≤ a i then 1 - m else m)
        = |a i| / s * c m + (if 0 ≤ a i then |a i| / s else 0) * (c (1 - m) - c m) := fun i => by split_ifs <;> ring
    show 1 / s * c m + ∑ i, |a i| / s * c (if 0 ≤ a i then 1 - m else m) = _
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul]
    linear_combination c m * tot
  · intro g hg
    let W : ℕ → Fin 2 → ℝ := fun n m => ∑ q, w n q * g m q
    let d : ℕ → ℝ := fun n => ∑ q, u n q * (g 0 q - g 1 q)
    have hd : ∀ n, W n 0 - W n 1 = d n := fun n => by
      simp only [W, d, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : G q
      · rw [hg q h]; ring
      · simp only [u, h, ite_false]; ring
    have hd0 : d n₀ = ∑ i, a i * d (n i) := by
      simp only [d, h1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by ring
    rw [Fintype.sum_option, Fintype.sum_option]
    show 1 / s * W n₀ 0 + ∑ i, |a i| / s * W (n i) (if 0 ≤ a i then 1 - 0 else 0)
      = 1 / s * W n₀ 1 + ∑ i, |a i| / s * W (n i) (if 0 ≤ a i then 1 - 1 else 1)
    have e : ∀ i, |a i| / s * W (n i) (if 0 ≤ a i then 1 - 0 else 0) = |a i| / s * W (n i) (if 0 ≤ a i then 1 - 1 else 1) - a i * d (n i) / s :=
      fun i => by
        rw [← hd]
        split_ifs with h
        · rw [abs_of_nonneg h, show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl]; ring
        · rw [abs_of_neg (not_le.1 h)]; ring
    simp only [e, Finset.sum_sub_distrib]
    rw [← Finset.sum_div, ← hd0, ← hd]
    ring

end Weights

section Seed
variable {𝒥 : Type} [Fintype 𝒥] [MeasurableSpace 𝒥] [MeasurableSingletonClass 𝒥]

lemma exists_seedLaw {r : 𝒥 → ℝ} (h0 : ∀ j, 0 ≤ r j) (h1 : ∑ j, r j = 1) :
    ∃ ρ : Measure 𝒥, IsProbabilityMeasure ρ ∧ ∀ f : 𝒥 → ℝ, ∫ j, f j ∂ρ = ∑ j, r j * f j := by
  have h : ∑ j, ENNReal.ofReal (r j) = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j, h1, ENNReal.ofReal_one]
  refine ⟨(PMF.ofFintype _ h).toMeasure, inferInstance, fun f => ?_⟩
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (h0 j), smul_eq_mul]

/-- Integration over a finite seed that tells which image of the data is used. -/
theorem seed_integral {ρ : Measure 𝒥} [IsProbabilityMeasure ρ] {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Y : 𝒥 → Type*} [∀ j, MeasurableSpace (Y j)] {Q : ∀ j, Measure (Y j)} {φ : ∀ j, X → Y j} (hφ : ∀ j, MeasurePreserving (φ j) μ (Q j))
    {F : ∀ j, Y j → ℝ} (hm : ∀ j, Measurable (F j)) (hF : ∀ j, Integrable (F j) (Q j)) :
    Integrable (fun ω : X × 𝒥 => F ω.2 (φ ω.2 ω.1)) (μ.prod ρ) ∧
      ∫ ω, F ω.2 (φ ω.2 ω.1) ∂μ.prod ρ = ∫ j, ∫ y, F j y ∂Q j ∂ρ := by
  have m : Measurable fun ω : X × 𝒥 => F ω.2 (φ ω.2 ω.1) :=
    measurable_from_prod_countable_left fun j => (hm j).comp (hφ j).measurable
  have hi : Integrable (fun ω : X × 𝒥 => F ω.2 (φ ω.2 ω.1)) (μ.prod ρ) :=
    (integrable_prod_iff' m.aestronglyMeasurable).2 ⟨ae_of_all _ fun j => (hφ j).integrable_comp_of_integrable (hF j), .of_finite⟩
  refine ⟨hi, (integral_prod_symm _ hi).trans (integral_congr_ae (ae_of_all _ fun j => ?_))⟩
  show ∫ x, F j (φ j x) ∂μ = ∫ y, F j y ∂Q j
  rw [← (hφ j).map_eq, integral_map (hφ j).measurable.aemeasurable (hm j).aestronglyMeasurable]

lemma seed_memLp {ρ : Measure 𝒥} [IsProbabilityMeasure ρ] {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Y : 𝒥 → Type*} [∀ j, MeasurableSpace (Y j)] {Q : ∀ j, Measure (Y j)} {φ : ∀ j, X → Y j} (hφ : ∀ j, MeasurePreserving (φ j) μ (Q j))
    {F : ∀ j, Y j → ℝ} (hm : ∀ j, Measurable (F j)) (hF : ∀ j, MemLp (F j) 2 (Q j)) :
    MemLp (fun ω : X × 𝒥 => F ω.2 (φ ω.2 ω.1)) 2 (μ.prod ρ) := by
  have m : Measurable fun ω : X × 𝒥 => F ω.2 (φ ω.2 ω.1) :=
    measurable_from_prod_countable_left fun j => (hm j).comp (hφ j).measurable
  exact (memLp_two_iff_integrable_sq m.aestronglyMeasurable).2
    (seed_integral hφ (F := fun j y => F j y ^ 2) (fun j => (hm j).pow_const 2) fun j => (hF j).integrable_sq).1

end Seed

end PriceOfTable
