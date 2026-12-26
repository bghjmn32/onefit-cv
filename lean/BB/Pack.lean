import BB.Lvl
/-! # One layer: environment, two families and the finite-sample lower bound -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace PriceOfTable.BB

universe u

theorem level_pack (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) {cs ρ : ℝ} (hcs0 : 0 < cs) (hcsμ : cs < mu K b)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (J : ℕ) :
    ∃ (N : ℕ) (Y O : Type) (_ : MeasurableSpace Y) (_ : MeasurableSpace O) (ev : O → Y → ℝ) (σ : ℝ)
      (Easy Hard : Set (BBRule (Fin N) Y O × Measure (Fin N × Y))),
      StandardBorelSpace Y ∧ StandardBorelSpace O ∧ Measurable (Function.uncurry ev) ∧
      (∀ o y, ev o y ∈ Icc (0 : ℝ) 1) ∧ 0 < σ ∧ Easy.Nonempty ∧ Hard.Nonempty ∧
      (∀ M ∈ Easy, Lvl K b ev σ 0 ρ J M) ∧ (∀ M ∈ Hard, Lvl K b ev σ cs ρ J M) ∧
      ∀ (𝒰 : Type u) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
        (C : Set ((ObsSpace K b (Fin N) Y O × 𝒰) × ℝ)) (β : ℝ), MeasurableSet C → 0 < β → β + 3 * ρ < 1 →
        (∀ M ∈ Hard, ENNReal.ofReal (1 - β) ≤ bbCover M.1 ev M.2 ν C) →
        ∃ M ∈ Easy, ENNReal.ofReal (σ * (2 * ((√(1 + cs) - ρ) * √(1 / ((K : ℝ) * b))) * zq ((β + 3 * ρ) / 2)))
          ≤ bbWidth M.1 M.2 ν C := by
  have hμ := mu_pos hK hb
  have hK1 : 1 ≤ K := by omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  set π₀ := easyP cs (mu K b) with hπ₀
  set π₁ := hardP cs (mu K b) with hπ₁
  have u₀ : π₀.a0 ^ 2 + π₀.a1 ^ 2 = 1 := easyP_unit
  have u₁ : π₁.a0 ^ 2 + π₁.a1 ^ 2 = 1 := hardP_unit hcs0.le hcsμ
  have a₀ : π₀.a1 ^ 2 * mu K b = 0 := by rw [hπ₀, easyP_a1, zero_mul]
  have a₁ : π₁.a1 ^ 2 * mu K b = cs := hardP_a1 hcs0.le hcsμ
  obtain ⟨N₁, h₁⟩ := good_eventually hK hb u₀ hρ J
  obtain ⟨N₂, h₂⟩ := good_eventually hK hb u₁ hρ J
  have t3 : Tendsto (fun N : ℕ => dltN K b N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have t4 : Tendsto (fun N : ℕ => (1 + bigA cs (mu K b)) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hρn : 0 < ρ ^ 2 * (1 / ((K : ℝ) * b)) := by positivity
  obtain ⟨N, hN₁, hN₂, hN₃, hN₄, hN₀⟩ :=
    ((eventually_ge_atTop N₁).and ((eventually_ge_atTop N₂).and
      ((t3.eventually (gt_mem_nhds hρ)).and ((t4.eventually (gt_mem_nhds hρn)).and
        (eventually_ge_atTop 1))))).exists
  have : NeZero N := ⟨by omega⟩
  obtain ⟨H₀, hH₀, g₀⟩ := h₁ N hN₁
  obtain ⟨H₁, hH₁, g₁⟩ := h₂ N hN₂
  set H := max H₀ H₁ with hH
  have hHpos : 0 < H := lt_max_of_lt_left hH₀
  obtain ⟨E₀, mE₀, pE₀, G₀⟩ := g₀ H (le_max_left _ _)
  obtain ⟨E₁, mE₁, pE₁, G₁⟩ := g₁ H (le_max_right _ _)
  have ha : 0 < (2 * H)⁻¹ := by positivity
  set a := (2 * H)⁻¹ with had
  let ev : Out N UnitAddCircle → Lab N UnitAddCircle → ℝ := evLoss decC
  let ev' : Out N UnitAddCircle → Lab N UnitAddCircle → ℝ := fun o y => clamp01 H (ev o y)
  let pr : HPar → Hid N UnitAddCircle → BBRule (Fin N) (Lab N UnitAddCircle) (Out N UnitAddCircle)
      × Measure (Fin N × Lab N UnitAddCircle) := fun π ω => (memR K encC 0 π ω, memP ω)
  have aff : ∀ (π : HPar) (ω : Hid N UnitAddCircle), (∀ A x, |lam K 0 π ω.1 A x| ≤ H) →
      AffOn ev ev' (pr π ω).1 (pr π ω).2 a (1 / 2) := fun π ω hω =>
    (loss_bounded (by simpa using hHpos.le) hω).mono fun z hz S => clamp01_eq (hz S)
  refine ⟨N, Lab N UnitAddCircle, Out N UnitAddCircle, inferInstance, inferInstance, ev', a,
    pr π₀ '' E₀, pr π₁ '' E₁, inferInstance, inferInstance,
    (measurable_clamp01 H).comp (measurable_evLoss measurable_decC), fun o y => clamp01_mem hHpos _, ha,
    (nonempty_of_compl hρ1 pE₀).image _, (nonempty_of_compl hρ1 pE₁).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨ω, hω, rfl⟩
    exact (lvl_of_good a₀ hμ (G₀ ω hω)).aff hK1 hb ha (aff π₀ ω (G₀ ω hω).bd)
  · rintro _ ⟨ω, hω, rfl⟩
    exact (lvl_of_good a₁ hμ (G₁ ω hω)).aff hK1 hb ha (aff π₁ ω (G₁ ω hω).bd)
  · intro 𝒰 _ ν _ C β hC hβ hβ1 hcov
    have hcov' : ∀ ω ∈ E₁, ENNReal.ofReal (1 - β)
        ≤ bbCover (hardR K b 0 cs ω) (evLoss decC) (memP ω) ν (affC C a (1 / 2)) := fun ω hω => by
      have h1 := hcov (pr π₁ ω) ⟨ω, hω, rfl⟩
      have R := (lvl_of_good a₁ hμ (G₁ ω hω)).reg
      rw [cover_aff hK1 (aff π₁ ω (G₁ ω hω).bd) R ν C] at h1
      exact h1
    have havg : ENNReal.ofReal (1 - (β + ρ))
        ≤ ∫⁻ ω, bbCover (hardR K b 0 cs ω) (evLoss decC) (memP ω) ν (affC C a (1 / 2)) ∂priorC N :=
      cover_avg_of_good mE₁ hβ.le (by linarith) hρ.le pE₁ hcov'
    have hδ0 : 0 ≤ dltN K b N := by unfold dltN; positivity
    have hsig : (√(1 + cs) - ρ) * √(1 / ((K : ℝ) * b)) ≤ sigN K b N cs := by
      unfold sigN
      have e1 : √((1 + cs) / ((K : ℝ) * b)) = √(1 + cs) * √(1 / ((K : ℝ) * b)) := by
        rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
      have e2 : √((1 + bigA cs (mu K b)) / N) ≤ ρ * √(1 / ((K : ℝ) * b)) := by
        calc _ ≤ √(ρ ^ 2 * (1 / ((K : ℝ) * b))) := Real.sqrt_le_sqrt hN₄.le
          _ = _ := by rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
      rw [e1]; linarith
    have h1ρ : 0 < √(1 + cs) - ρ := by
      have : √1 ≤ √(1 + cs) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_one] at this
      linarith
    have hr : 0 < √(1 / ((K : ℝ) * b)) := Real.sqrt_pos.2 (by positivity)
    have hsig0 : 0 < sigN K b N cs := (mul_pos h1ρ hr).trans_le hsig
    obtain ⟨ω, hω, hw⟩ := blackbox_exists hK hb 0 hcs0.le hcsμ (α := β + ρ) (ε := ρ) hρ.le (by linarith)
      (by linarith) hsig0 ν (measurableSet_affC hC a (1 / 2)) mE₀ pE₀ havg
    refine ⟨pr π₀ ω, ⟨ω, hω, rfl⟩, ?_⟩
    rw [width_aff ha (pr π₀ ω).1 (pr π₀ ω).2 ν C (c := 1 / 2), ENNReal.ofReal_mul ha.le]
    refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal ?_).trans hw) _
    have hz : zq ((β + 3 * ρ) / 2) ≤ zq ((β + ρ + dltN K b N + ρ) / 2) := by
      rcases hN₃.le.eq_or_lt with h | h
      · rw [h]; refine le_of_eq (congrArg zq ?_); ring
      · exact (zq_strictAnti (by linarith) (by linarith) (by linarith)).le
    have hz0 : 0 < zq ((β + 3 * ρ) / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsig (by norm_num)) hz hz0.le (by linarith)

end PriceOfTable.BB
