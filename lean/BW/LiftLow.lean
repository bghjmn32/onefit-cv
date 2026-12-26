import BW.Bad
/-! # Lifting the lower bound -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

section
variable {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}

lemma Rbar_member (hK : 0 < K) (ω : Om M H 𝒵) (d : Pt K b → Xin M H × Bool) :
    0 ≤ Rbar (err01 (bbR β ω)) (popB ω) d ∧ Rbar (err01 (bbR β ω)) (popB ω) d ≤ 1 := by
  have h01 : ∀ S z, 0 ≤ err01 (bbR β ω) S z ∧ err01 (bbR β ω) S z ≤ 1 := fun S z => by
    rcases err01_two (bbR β ω) S z with h | h <;> rw [h] <;> norm_num
  have a2 : ∀ k, 0 ≤ foldRisk (err01 (bbR β ω)) (popB ω) d k ∧ foldRisk (err01 (bbR β ω)) (popB ω) d k ≤ 1 := fun k => by
    constructor
    · exact integral_nonneg fun z => (h01 _ _).1
    · calc foldRisk (err01 (bbR β ω)) (popB ω) d k ≤ ∫ _z, (1 : ℝ) ∂popB ω :=
            integral_mono Integrable.of_finite (integrable_const _) fun z => (h01 _ _).2
        _ = 1 := by simp
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  unfold Rbar
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun k _ => (a2 k).1) K0.le
  · rw [div_le_one K0]
    refine (Finset.sum_le_sum fun k _ => (a2 k).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

variable {𝒰 : Type} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]

lemma cover_trunc (hK : 0 < K) (ω : Om M H 𝒵) (lo hi : OS K b M H × 𝒰 → ℝ) :
    bbCover (bbR β ω) ev01 (popB ω) ν (Reg lo hi)
      ≤ bbCover (bbR β ω) ev01 (popB ω) ν (Reg (fun x => max (lo x) 0) (fun x => min (hi x) 1)) := by
  unfold bbCover
  refine measure_mono fun q hq => ?_
  have h := Rbar_member (β := β) hK ω q.1
  have h1 : lo (obs (bbR β ω) q.1, q.2) ≤ Rbar (err01 (bbR β ω)) (popB ω) q.1 := hq.1
  have h2 : Rbar (err01 (bbR β ω)) (popB ω) q.1 ≤ hi (obs (bbR β ω) q.1, q.2) := hq.2
  exact ⟨max_le h1 h.1, le_min h2 h.2⟩

lemma width_trunc (ω : Om M H 𝒵) (lo hi : OS K b M H × 𝒰 → ℝ) :
    ∫⁻ q, ENNReal.ofReal (min (hi (obs (bbR β ω) q.1, q.2)) 1 - max (lo (obs (bbR β ω) q.1, q.2)) 0)
        ∂((sampleLaw K b (popB ω)).prod ν) ≤ bbWidth (bbR β ω) (popB ω) ν (Reg lo hi) := by
  unfold bbWidth
  refine lintegral_mono fun q => ?_
  rw [volume_Reg]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub (min_le_left _ _) (le_max_left _ _))

lemma prob_Bad_lint (P : Measure 𝒵) [IsProbabilityMeasure P] (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) (w : ℝ) {κ : ℝ} (k0 : 0 < κ) :
    ∫⁻ ω : Om M H 𝒵, (Bad K b β P w κ).indicator (1 : (Fin M → 𝒵) → ℝ≥0∞) ω.1 ∂LamO M H P ≤ ENNReal.ofReal (badB K b M κ) := by
  have mB := measurableSet_Bad (M := M) P hβ mr w κ
  have mp : MeasurePreserving (Prod.fst : Om M H 𝒵 → Fin M → 𝒵) (LamO M H P) (Measure.pi fun _ : Fin M => P) := measurePreserving_fst
  rw [mp.lintegral_comp (measurable_one.indicator mB), lintegral_indicator_one mB, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (prob_Bad P hb hK hβ mr w k0)

theorem lift_lower (P₀ P₁ : Measure 𝒵) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hb : 0 < b) (hK : 0 < K)
    (hβ : MeasB K b β) (mr₀ : Measurable (foldRisk (ellB β) P₀ : (Pt K b → 𝒵) → Fin K → ℝ))
    (mr₁ : Measurable (foldRisk (ellB β) P₁ : (Pt K b → 𝒵) → Fin K → ℝ)) {α α₁ W W' t κ w₀ w₁ : ℝ} (t0 : 0 < t) (k0 : 0 < κ)
    (hα : 0 ≤ α) (W0 : 0 ≤ W') (bn : 0 ≤ badB K b M κ)
    (hlow : ∀ (𝒱 : Type) [MeasurableSpace 𝒱] (ν' : Measure 𝒱) [IsProbabilityMeasure ν'] (A B : (Pt K b → ℝ) × 𝒱 → ℝ),
      Measurable A → Measurable B → 1 - α₁ ≤ coverage K b (ellB β) P₁ ν' (Reg A B) →
      ENNReal.ofReal W ≤ meanWidth K b (ellB β) P₀ ν' (Reg A B))
    (c1 : α + badB K b M κ + (4 * K ^ 3 * b / M / t ^ 2 + epsH K M H + ((K * b : ℕ) : ℝ) ^ 2 / M) ≤ α₁)
    (c2 : W' + badB K b M κ + (epsH K M H + ((K * b : ℕ) : ℝ) ^ 2 / M) + 2 * t < W)
    {lo hi : OS K b M H × 𝒰 → ℝ} (hl : Measurable lo) (hh : Measurable hi)
    (hcov : ∀ ω : Om M H 𝒵, ω.1 ∉ Bad K b β P₁ w₁ κ →
      ENNReal.ofReal (1 - α) ≤ bbCover (bbR β ω) ev01 (popB ω) ν (Reg lo hi)) :
    ∃ ω : Om M H 𝒵, ω.1 ∉ Bad K b β P₀ w₀ κ ∧ ENNReal.ofReal W' ≤ bbWidth (bbR β ω) (popB ω) ν (Reg lo hi) := by
  have M0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  let lo' : OS K b M H × 𝒰 → ℝ := fun x => max (lo x) 0
  let hi' : OS K b M H × 𝒰 → ℝ := fun x => min (hi x) 1
  have hl' : Measurable lo' := hl.max measurable_const
  have hh' : Measurable hi' := hh.min measurable_const
  have e0 := epsH_nonneg K M H
  have d0 : 0 ≤ 4 * (K : ℝ) ^ 3 * b / M / t ^ 2 := by positivity
  have n0 : 0 ≤ ((K * b : ℕ) : ℝ) ^ 2 / M := by positivity
  have s1 : ENNReal.ofReal (1 - α) ≤ ∫⁻ ω, bbCover (bbR β ω) ev01 (popB ω) ν (Reg lo' hi') ∂LamO M H P₁
      + ENNReal.ofReal (badB K b M κ) := by
    calc ENNReal.ofReal (1 - α) = ∫⁻ _ω, ENNReal.ofReal (1 - α) ∂LamO M H P₁ := by simp
      _ ≤ ∫⁻ ω, (bbCover (bbR β ω) ev01 (popB ω) ν (Reg lo' hi')
            + (Bad K b β P₁ w₁ κ).indicator (1 : (Fin M → 𝒵) → ℝ≥0∞) ω.1) ∂LamO M H P₁ := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω.1 ∈ Bad K b β P₁ w₁ κ
          · refine le_trans ?_ le_add_self
            rw [indicator_of_mem hω]
            exact ENNReal.ofReal_le_one.2 (by linarith)
          · exact ((hcov ω hω).trans (cover_trunc ν hK ω lo hi)).trans le_self_add
      _ = _ := lintegral_add_right _ ((measurable_one.indicator (measurableSet_Bad P₁ hβ mr₁ w₁ κ)).comp measurable_fst)
      _ ≤ _ := add_le_add le_rfl (prob_Bad_lint P₁ hb hK hβ mr₁ w₁ k0)
  have s2 := cover_avg ν P₁ hb hβ mr₁ hl' hh' (t := t) fun j hj => dev_prob P₁ hb hK hβ mr₁ hj t0
  have s3 := s1.trans (add_le_add s2 le_rfl)
  set c := coverage K b (ellB β) P₁ (sdLaw' K b M H ν) (Reg (fun x => lo' (fake x) - t) (fun x => hi' (fake x) + t)) with hc
  have c0 : 0 ≤ c := measureReal_nonneg
  rw [← ENNReal.ofReal_add d0 e0, ← ENNReal.ofReal_add (by positivity) n0, ← ENNReal.ofReal_add c0 (by positivity),
    ← ENNReal.ofReal_add (by positivity) bn, ENNReal.ofReal_le_ofReal_iff (by positivity)] at s3
  have cov1 : 1 - α₁ ≤ c := by linarith
  have mA : Measurable fun x : (Pt K b → ℝ) × Sd' K b M H 𝒰 => lo' (fake x) - t := (hl'.comp measurable_fake).sub_const t
  have mB : Measurable fun x : (Pt K b → ℝ) × Sd' K b M H 𝒰 => hi' (fake x) + t := (hh'.comp measurable_fake).add_const t
  have s4 := hlow (Sd' K b M H 𝒰) (sdLaw' K b M H ν) _ _ mA mB cov1
  let w : OS K b M H × 𝒰 → ℝ≥0∞ := fun x => ENNReal.ofReal (hi' x - lo' x)
  have mw : Measurable w := (hh'.sub hl').ennreal_ofReal
  have w1 : ∀ x, w x ≤ 1 := fun x => by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : hi' x ≤ 1 := min_le_right _ _
    have a2 : 0 ≤ lo' x := le_max_right _ _
    linarith
  have s5 : meanWidth K b (ellB β) P₀ (sdLaw' K b M H ν) (Reg (fun x => lo' (fake x) - t) (fun x => hi' (fake x) + t))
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
      ≤ ENNReal.ofReal W' + ENNReal.ofReal (badB K b M κ) := by
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal W' + (Bad K b β P₀ w₀ κ).indicator (1 : (Fin M → 𝒵) → ℝ≥0∞) ω.1) ∂LamO M H P₀ := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω.1 ∈ Bad K b β P₀ w₀ κ
          · refine le_trans ?_ le_add_self
            rw [indicator_of_mem hω]
            calc _ ≤ ∫⁻ _q, (1 : ℝ≥0∞) ∂((sampleLaw K b (popB ω)).prod ν) := lintegral_mono fun q => w1 _
              _ = _ := by simp
          · exact ((width_trunc ν ω lo hi).trans (hno ω hω).le).trans le_self_add
      _ = ENNReal.ofReal W' + ∫⁻ ω : Om M H 𝒵, (Bad K b β P₀ w₀ κ).indicator (1 : (Fin M → 𝒵) → ℝ≥0∞) ω.1 ∂LamO M H P₀ := by
          rw [lintegral_add_left measurable_const]; simp
      _ ≤ _ := add_le_add le_rfl (prob_Bad_lint P₀ hb hK hβ mr₀ w₀ k0)
  have s8 := (s4.trans s5).trans (add_le_add (s6.trans (add_le_add s7 le_rfl)) le_rfl)
  rw [← ENNReal.ofReal_add e0 n0, ← ENNReal.ofReal_add W0 bn, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at s8
  linarith

end
end PriceOfTable.BW
