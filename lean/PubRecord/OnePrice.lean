import PubRecord.OneDiff
/-! # Exact factors for the comparison of two runs -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

section
variable {κ₁ κ₂ : Const}

theorem one_diff_s2 (hT₁ : κ₁.T = 1) (hT₂ : κ₂.T = 1) {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ J : Duel.{u} κ₁ κ₂, N ≤ J.b → Symm J → J.diff.s2 J.P ≤ 2 * J.diff.Dn J.P + r := by
  obtain ⟨C, hC, h⟩ := one_joint_cn.{u} hT₁ hT₂ (max κ₁.c κ₂.c) (CH := κ₁.C + κ₂.C) (MH := κ₁.M + κ₂.M)
    (by linarith [κ₁.one_le_C, κ₂.one_le_C]) (by linarith [κ₁.one_le_M, κ₂.one_le_M]) (ε := 1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := NetPrice.small_n.{u} (κ₁.duel κ₂) (c := C) (y := 1 / 4) hC (by norm_num) hr
  refine ⟨N, fun J hb hs => ?_⟩
  have h1 := h J J.subScore J.subScore_hyp hs.1.2 hs.2.2
  rw [J.joint_subScore, show (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) by norm_num] at h1
  have h2 : C * J.n ^ (-(1 / 4) : ℝ) ≤ r := hN J.toInstDiff hb
  have h3 : J.diff.Cn J.P = J.diff.s2 J.P - J.diff.Dn J.P := Cn_eq J
  linarith

theorem table_suffices_one (hT₁ : κ₁.T = 1) (hT₂ : κ₂.T = 1) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ J : Duel.{u} κ₁ κ₂, N ≤ J.b → Symm J → σ ^ 2 ≤ J.diff.s2 J.P →
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        1 - α ≤ pubCover J ν (wideLo ((1 + η) * zq (α / 2)) 2) (wideHi ((1 + η) * zq (α / 2)) 2) ∧
        pubWidth J ν (wideLo ((1 + η) * zq (α / 2)) 2) (wideHi ((1 + η) * zq (α / 2)) 2)
          ≤ ENNReal.ofReal ((1 + η) ^ 2 * √2 * (2 * zq (α / 2) * √(J.diff.Dn J.P / J.n))) := by
  obtain ⟨r, hr, N₁, H⟩ := NetPrice.table_interval.{u, v} (κ₁.duel κ₂) hσ h0 h1 (mb := 2) (by norm_num) hη
  obtain ⟨N₂, H₂⟩ := one_diff_s2.{u} hT₁ hT₂ hr
  refine ⟨max N₁ N₂, fun J hN hJ hs 𝒰 _ ν _ => ?_⟩
  have h2 := H₂ J ((le_max_right _ _).trans hN) hJ
  have h := H J.toInstDiff ((le_max_left _ _).trans hN) (by rw [s2_toInstDiff]; exact hs) 2 (by norm_num) le_rfl
    (by rw [s2_toInstDiff, dn_diffInst]; exact h2) 𝒰 ν
  rw [dn_diffInst] at h
  rw [pubCover_wide, pubWidth_wide]
  exact h

theorem tablesOK_one (hT₁ : κ₁.T = 1) (hT₂ : κ₂.T = 1) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ρ : ℝ}
    (hρ : √2 < ρ) : ∃ N : ℕ, ∀ b, N ≤ b → TablesOK κ₁ κ₂ σ α ρ b := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨η, hη, hη2⟩ := NetPrice.exists_eta (m := 2) (ρ := ρ) (by norm_num) hρ
  obtain ⟨N, H⟩ := table_suffices_one.{0, 0} hT₁ hT₂ hσ h0 h1 hη
  refine ⟨N, fun b hb => ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
    fun b => Between (wideLo ((1 + η) * zq (α / 2)) 2) (wideHi ((1 + η) * zq (α / 2)) 2),
    fun b => measurableSet_between (measurable_wideLo _ _) (measurable_wideHi _ _), fun J hJ hs hs2 => ?_⟩⟩
  obtain ⟨a1, a2⟩ := H J (by rw [hJ]; exact hb) hs hs2 Unit (Measure.dirac ())
  refine ⟨a1, (pubSetSize_between J _ _ _).trans_le (a2.trans (ENNReal.ofReal_le_ofReal ?_))⟩
  exact mul_le_mul_of_nonneg_right hη2 (by positivity)
end

theorem pair_price_exact_all (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (ρ : ℝ) :
    (√(1 + cKT K T) < ρ → ∀ κ₁ κ₂ : Const, κ₁.K = K → κ₁.T = T → κ₂.T = T → ∀ σ : ℝ, 0 < σ →
      ∃ N : ℕ, ∀ b, N ≤ b → TablesOK κ₁ κ₂ σ α ρ b) ∧
    (ρ < √(1 + cKT K T) → ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ σ : ℝ, 0 < σ ∧ ∀ b, 2 ≤ b → ¬ TablesOK κ κ σ α ρ b) := by
  refine ⟨fun hρ κ₁ κ₂ hκ e₁ e₂ σ hσ => ?_, fun hρ => not_tablesOK K T hK hT h0 h1 hρ⟩
  by_cases h : T = 1
  · have e : cKT K T = 1 := by unfold cKT; rw [ite_eq_left h]
    rw [e, show (1 : ℝ) + 1 = 2 by norm_num] at hρ
    exact tablesOK_one (e₁.trans h) (e₂.trans h) hσ h0 h1 hρ
  · have e : cKT K T = muLim K := by unfold cKT; rw [ite_eq_right h]
    rw [e] at hρ
    exact tablesOK_of κ₁ κ₂ hσ h0 h1 (by rw [hκ]; exact hρ)

end PubRecord
