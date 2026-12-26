import BW.LiftLow
/-! # Lifting the lower bound: general version -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

section
variable {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}
variable {𝒰 : Type} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]

lemma prob_lint (P : Measure 𝒵) [IsProbabilityMeasure P] {B : Set (Fin M → 𝒵)} (mB : MeasurableSet B) {ρ : ℝ}
    (hB : (Measure.pi fun _ : Fin M => P).real B ≤ ρ) :
    ∫⁻ ω : Om M H 𝒵, B.indicator (1 : (Fin M → 𝒵) → ℝ≥0∞) ω.1 ∂LamO M H P ≤ ENNReal.ofReal ρ := by
  have mp : MeasurePreserving (Prod.fst : Om M H 𝒵 → Fin M → 𝒵) (LamO M H P) (Measure.pi fun _ : Fin M => P) := measurePreserving_fst
  rw [mp.lintegral_comp (measurable_one.indicator mB), lintegral_indicator_one mB, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hB

lemma gen_cover (P₁ : Measure 𝒵) [IsProbabilityMeasure P₁] (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr₁ : Measurable (foldRisk (ellB β) P₁ : (Pt K b → 𝒵) → Fin K → ℝ)) {α α₁ t ρ : ℝ} (t0 : 0 < t) (ρ0 : 0 ≤ ρ)
    (hα : 0 ≤ α) {B₁ : Set (Fin M → 𝒵)} (mB₁ : MeasurableSet B₁) (hB₁ : (Measure.pi fun _ : Fin M => P₁).real B₁ ≤ ρ)
    (c1 : α + ρ + (4 * K ^ 3 * b / M / t ^ 2 + epsH K M H + ((K * b : ℕ) : ℝ) ^ 2 / M) ≤ α₁)
    {lo hi : OS K b M H × 𝒰 → ℝ} (hl : Measurable lo) (hh : Measurable hi)
    (hcov : ∀ ω : Om M H 𝒵, ω.1 ∉ B₁ → ENNReal.ofReal (1 - α) ≤ bbCover (bbR β ω) ev01 (popB ω) ν (Reg lo hi)) :
    1 - α₁ ≤ coverage K b (ellB β) P₁ (sdLaw' K b M H ν)
      (Reg (fun x => max (lo (fake x)) 0 - t) (fun x => min (hi (fake x)) 1 + t)) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hl' : Measurable fun x => max (lo x) 0 := hl.max measurable_const
  have hh' : Measurable fun x => min (hi x) 1 := hh.min measurable_const
  have e0 := epsH_nonneg K M H
  have d0 : 0 ≤ 4 * (K : ℝ) ^ 3 * b / M / t ^ 2 := by positivity
  have n0 : 0 ≤ ((K * b : ℕ) : ℝ) ^ 2 / M := by positivity
  have s1 : ENNReal.ofReal (1 - α) ≤ ∫⁻ ω, bbCover (bbR β ω) ev01 (popB ω) ν
      (Reg (fun x => max (lo x) 0) (fun x => min (hi x) 1)) ∂LamO M H P₁ + ENNReal.ofReal ρ := by
    calc ENNReal.ofReal (1 - α) = ∫⁻ _ω, ENNReal.ofReal (1 - α) ∂LamO M H P₁ := by simp
      _ ≤ ∫⁻ ω, (bbCover (bbR β ω) ev01 (popB ω) ν (Reg (fun x => max (lo x) 0) (fun x => min (hi x) 1))
            + B₁.indicator (1 : (Fin M → 𝒵) → ℝ≥0∞) ω.1) ∂LamO M H P₁ := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω.1 ∈ B₁
          · refine le_trans ?_ le_add_self
            rw [indicator_of_mem hω]
            exact ENNReal.ofReal_le_one.2 (by linarith)
          · exact ((hcov ω hω).trans (cover_trunc ν hK ω lo hi)).trans le_self_add
      _ = _ := lintegral_add_right _ ((measurable_one.indicator mB₁).comp measurable_fst)
      _ ≤ _ := add_le_add le_rfl (prob_lint P₁ mB₁ hB₁)
  have s2 := cover_avg ν P₁ hb hβ mr₁ hl' hh' (t := t) fun j hj => dev_prob P₁ hb hK hβ mr₁ hj t0
  have s3 := s1.trans (add_le_add s2 le_rfl)
  set c := coverage K b (ellB β) P₁ (sdLaw' K b M H ν)
    (Reg (fun x => max (lo (fake x)) 0 - t) (fun x => min (hi (fake x)) 1 + t)) with hc
  have c0 : 0 ≤ c := measureReal_nonneg
  rw [← ENNReal.ofReal_add d0 e0, ← ENNReal.ofReal_add (by positivity) n0, ← ENNReal.ofReal_add c0 (by positivity),
    ← ENNReal.ofReal_add (by positivity) ρ0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at s3
  linarith

theorem lift_gen (P₀ P₁ : Measure 𝒵) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hb : 0 < b) (hK : 0 < K)
    (hβ : MeasB K b β) (mr₀ : Measurable (foldRisk (ellB β) P₀ : (Pt K b → 𝒵) → Fin K → ℝ))
    (mr₁ : Measurable (foldRisk (ellB β) P₁ : (Pt K b → 𝒵) → Fin K → ℝ)) {α α₁ W W' t ρ : ℝ} (t0 : 0 < t) (ρ0 : 0 ≤ ρ)
    (hα : 0 ≤ α) (W0 : 0 ≤ W') {B₀ B₁ : Set (Fin M → 𝒵)} (mB₀ : MeasurableSet B₀) (mB₁ : MeasurableSet B₁)
    (hB₀ : (Measure.pi fun _ : Fin M => P₀).real B₀ ≤ ρ) (hB₁ : (Measure.pi fun _ : Fin M => P₁).real B₁ ≤ ρ)
    (hlow : ∀ (𝒱 : Type) [MeasurableSpace 𝒱] (ν' : Measure 𝒱) [IsProbabilityMeasure ν'] (A B : (Pt K b → ℝ) × 𝒱 → ℝ),
      Measurable A → Measurable B → 1 - α₁ ≤ coverage K b (ellB β) P₁ ν' (Reg A B) →
      ENNReal.ofReal W ≤ meanWidth K b (ellB β) P₀ ν' (Reg A B))
    (c1 : α + ρ + (4 * K ^ 3 * b / M / t ^ 2 + epsH K M H + ((K * b : ℕ) : ℝ) ^ 2 / M) ≤ α₁)
    (c2 : W' + ρ + (epsH K M H + ((K * b : ℕ) : ℝ) ^ 2 / M) + 2 * t < W)
    {lo hi : OS K b M H × 𝒰 → ℝ} (hl : Measurable lo) (hh : Measurable hi)
    (hcov : ∀ ω : Om M H 𝒵, ω.1 ∉ B₁ → ENNReal.ofReal (1 - α) ≤ bbCover (bbR β ω) ev01 (popB ω) ν (Reg lo hi)) :
    ∃ ω : Om M H 𝒵, ω.1 ∉ B₀ ∧ ENNReal.ofReal W' ≤ bbWidth (bbR β ω) (popB ω) ν (Reg lo hi) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hl' : Measurable fun x => max (lo x) 0 := hl.max measurable_const
  have hh' : Measurable fun x => min (hi x) 1 := hh.min measurable_const
  have e0 := epsH_nonneg K M H
  have n0 : 0 ≤ ((K * b : ℕ) : ℝ) ^ 2 / M := by positivity
  have cov1 := gen_cover ν P₁ hb hK hβ mr₁ t0 ρ0 hα mB₁ hB₁ c1 hl hh hcov
  have mA : Measurable fun x : (Pt K b → ℝ) × Sd' K b M H 𝒰 => max (lo (fake x)) 0 - t := (hl'.comp measurable_fake).sub_const t
  have mB : Measurable fun x : (Pt K b → ℝ) × Sd' K b M H 𝒰 => min (hi (fake x)) 1 + t := (hh'.comp measurable_fake).add_const t
  have s4 := hlow (Sd' K b M H 𝒰) (sdLaw' K b M H ν) _ _ mA mB cov1
  let w : OS K b M H × 𝒰 → ℝ≥0∞ := fun x => ENNReal.ofReal (min (hi x) 1 - max (lo x) 0)
  have mw : Measurable w := (hh'.sub hl').ennreal_ofReal
  have w1 : ∀ x, w x ≤ 1 := fun x => by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : min (hi x) 1 ≤ 1 := min_le_right _ _
    have a2 : 0 ≤ max (lo x) 0 := le_max_right _ _
    linarith
  have s5 : meanWidth K b (ellB β) P₀ (sdLaw' K b M H ν) (Reg (fun x => max (lo (fake x)) 0 - t) (fun x => min (hi (fake x)) 1 + t))
      ≤ ∫⁻ q, w (fake (lossTable (ellB β) q.1, q.2)) ∂((sampleLaw K b P₀).prod (sdLaw' K b M H ν)) + ENNReal.ofReal (2 * t) := by
    unfold meanWidth
    calc _ ≤ ∫⁻ q, (w (fake (lossTable (ellB β) q.1, q.2)) + ENNReal.ofReal (2 * t)) ∂((sampleLaw K b P₀).prod (sdLaw' K b M H ν)) := by
          refine lintegral_mono fun q => ?_
          rw [volume_Reg]
          refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) ENNReal.ofReal_add_le
          ring
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
  have s6 := width_avg ν P₀ hb hβ mr₀ mw w1
  by_contra hno
  push Not at hno
  have s7 : ∫⁻ ω, ∫⁻ q, w (obs (bbR β ω) q.1, q.2) ∂((sampleLaw K b (popB ω)).prod ν) ∂LamO M H P₀
      ≤ ENNReal.ofReal W' + ENNReal.ofReal ρ := by
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal W' + B₀.indicator (1 : (Fin M → 𝒵) → ℝ≥0∞) ω.1) ∂LamO M H P₀ := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω.1 ∈ B₀
          · refine le_trans ?_ le_add_self
            rw [indicator_of_mem hω]
            calc _ ≤ ∫⁻ _q, (1 : ℝ≥0∞) ∂((sampleLaw K b (popB ω)).prod ν) := lintegral_mono fun q => w1 _
              _ = _ := by simp
          · exact ((width_trunc ν ω lo hi).trans (hno ω hω).le).trans le_self_add
      _ = ENNReal.ofReal W' + ∫⁻ ω : Om M H 𝒵, B₀.indicator (1 : (Fin M → 𝒵) → ℝ≥0∞) ω.1 ∂LamO M H P₀ := by
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ _ := add_le_add le_rfl (prob_lint P₀ mB₀ hB₀)
  have s8 := (s4.trans s5).trans (add_le_add (s6.trans (add_le_add s7 le_rfl)) le_rfl)
  rw [← ENNReal.ofReal_add e0 n0, ← ENNReal.ofReal_add W0 ρ0, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at s8
  linarith

end
end PriceOfTable.BW
