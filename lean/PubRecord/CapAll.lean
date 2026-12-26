import PubRecord.CapPub
import PubRecord.OwnAll
/-! # The shortest interval from existing records, for every correlation -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

theorem cap_optimal_all (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) (hKT : 2 ≤ T ∨ K ≤ 3) {α ε ϖ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hϖ0 : -1 < ϖ) (hϖ1 : ϖ < 1) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ b, 2 ≤ b → N ≤ b → ∃ D : Pair κ b,
      Symm D.hard ∧ Symm D.easy ∧ D.Own (min (muLim K) ((1 + ϖ) / (1 - ϖ))) ϖ ε ∧
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (C : Set ((PubIn κ.K b κ.T κ.T × 𝒰) × ℝ)),
        MeasurableSet C → 1 - α - δ ≤ pubSetCover D.hard ν C →
          ENNReal.ofReal ((1 - ε) * (2 * zq (α / 2) * √(capOf D.easy / D.easy.n))) ≤ pubSetSize D.easy ν C := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have ec := cKT_eq_muLim hK hKT
  have hμ : 0 < muLim K := ec ▸ cKT_gt hK T
  obtain ⟨hc, hcμ, hcϖ, hc1⟩ := cw_all hμ hϖ0 hϖ1
  obtain ⟨c, hcd⟩ : ∃ c, c = min (muLim K) ((1 + ϖ) / (1 - ϖ)) := ⟨_, rfl⟩
  rw [← hcd] at hc hcμ hcϖ hc1 ⊢
  have h1ϖ : 0 < 1 - ϖ := by linarith
  have lim0 : Tendsto (fun e : ℝ => (√(2 / (1 - ϖ)) - e) * √(2 * (1 - ϖ) - e) - (1 - ε) * √(4 * (1 + e))) (𝓝 0)
      (𝓝 ((√(2 / (1 - ϖ)) - 0) * √(2 * (1 - ϖ) - 0) - (1 - ε) * √(4 * (1 + 0)))) :=
    Continuous.tendsto (f := fun e : ℝ => (√(2 / (1 - ϖ)) - e) * √(2 * (1 - ϖ) - e) - (1 - ε) * √(4 * (1 + e))) (by fun_prop) 0
  have val : (√(2 / (1 - ϖ)) - 0) * √(2 * (1 - ϖ) - 0) - (1 - ε) * √(4 * (1 + 0)) = 2 * ε := by
    have a1 : 2 / (1 - ϖ) * (2 * (1 - ϖ)) = 2 ^ 2 := by field_simp
    rw [sub_zero, sub_zero, ← Real.sqrt_mul (by positivity), a1, show (4 : ℝ) * (1 + 0) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [val] at lim0
  obtain ⟨e₀, he₀, hball⟩ := Metric.eventually_nhds_iff.1 (lim0.eventually (lt_mem_nhds (show 0 < 2 * ε by linarith)))
  obtain ⟨e, hed⟩ : ∃ e, e = min (ε / 2) (e₀ / 2) := ⟨_, rfl⟩
  have he : 0 < e := by rw [hed]; positivity
  have e1 : e ≤ ε / 2 := hed ▸ min_le_left _ _
  have e2 : e ≤ e₀ / 2 := hed ▸ min_le_right _ _
  have hB := hball (show dist e 0 < e₀ by rw [Real.dist_eq, sub_zero, abs_of_pos he]; linarith)
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := public_record_lower_all.{v} K T hK hT hα hα1 he hc (by rw [ec]; exact hcμ) hcϖ hϖ1
  have hq1 : 1 < √(1 + muLim K) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hlim : Tendsto (fun b => (1 - ε) * √(1 + mu K b)) atTop (𝓝 ((1 - ε) * √(1 + muLim K))) :=
    (((mu_tendsto hK).const_add 1).sqrt).const_mul _
  have hlt : (1 - ε) * √(1 + muLim K) < √(1 + muLim K) - ε / 2 := by nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hlt))
  refine ⟨κ, hκK, hκT, δ, hδ, N, fun b hb hNb => ?_⟩
  obtain ⟨D, -, hO, hP⟩ := h b hb
  refine ⟨D, D.symm_hard, D.symm_easy, hO.mono (by linarith), fun 𝒰 _ ν _ C mC hcov => ?_⟩
  rcases le_or_gt (1 - ε) 0 with h3 | h3
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h3 (by positivity))]
    exact zero_le
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hP 𝒰 ν C mC hcov)
  have hn : 0 < D.easy.n := D.easy.n_pos
  have key : (1 - ε) * √(capOf D.easy) ≤ (√(1 + c) - e) * √(D.easy.diff.Dn D.PE) := by
    rcases le_total (muLim K) ((1 + ϖ) / (1 - ϖ)) with hle | hle
    ·
      have hc' : c = muLim K := by rw [hcd]; exact min_eq_left hle
      have hm : 0 ≤ 1 + mu K b := by have := mu_pos hK (Nat.le_of_succ_le hb); linarith
      have hcap : capOf D.easy ≤ (1 + mu K b) * D.easy.diff.Dn D.PE := by
        have h1 := capOf_le_table D.easy
        have e3 : mu κ.K D.easy.b = mu K b := congrArg (fun k => mu k b) hκK
        rw [e3] at h1
        exact h1
      calc (1 - ε) * √(capOf D.easy) ≤ (1 - ε) * √((1 + mu K b) * D.easy.diff.Dn D.PE) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcap) h3.le
        _ = ((1 - ε) * √(1 + mu K b)) * √(D.easy.diff.Dn D.PE) := by rw [Real.sqrt_mul hm]; ring
        _ ≤ (√(1 + c) - e) * √(D.easy.diff.Dn D.PE) :=
            mul_le_mul_of_nonneg_right (by rw [hc']; linarith [(hN b hNb).le]) (Real.sqrt_nonneg _)
    ·
      have hc' : 1 + c = 2 / (1 - ϖ) := by
        rw [hcd, min_eq_right hle]; field_simp; ring
      have s1 : D.easy.cvA.s2 D.PE ≤ 1 + e := by
        rw [← hO.s2_HE]; linarith [(abs_le.1 hO.s2_one).2]
      have s2 : D.easy.cvB.s2 D.PE ≤ 1 + e := by
        rw [← hO.s2_HE']; linarith [(abs_le.1 hO.s2_one).2]
      have hs : capOf D.easy ≤ 4 * (1 + e) := by
        refine (capOf_le_sum D.easy).trans ?_
        have b1 : √(D.easy.cvA.s2 D.easy.P) ≤ √(1 + e) := Real.sqrt_le_sqrt s1
        have b2 : √(D.easy.cvB.s2 D.easy.P) ≤ √(1 + e) := Real.sqrt_le_sqrt s2
        have b3 : √(1 + e) ^ 2 = 1 + e := Real.sq_sqrt (by linarith)
        have b4 := Real.sqrt_nonneg (D.easy.cvA.s2 D.easy.P)
        have b5 := Real.sqrt_nonneg (D.easy.cvB.s2 D.easy.P)
        nlinarith
      have hdl : 2 * (1 - ϖ) - e ≤ D.easy.diff.Dn D.PE := by linarith [(abs_le.1 hO.dE).1]
      have hq : 0 ≤ √(2 / (1 - ϖ)) - e := by
        have h4 : 1 ≤ √(2 / (1 - ϖ)) := by
          rw [Real.one_le_sqrt, le_div_iff₀ h1ϖ]; linarith
        linarith
      calc (1 - ε) * √(capOf D.easy) ≤ (1 - ε) * √(4 * (1 + e)) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) h3.le
        _ ≤ (√(2 / (1 - ϖ)) - e) * √(2 * (1 - ϖ) - e) := by linarith [hB]
        _ ≤ (√(1 + c) - e) * √(D.easy.diff.Dn D.PE) := by
            rw [hc']; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdl) hq
  rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
  have hw : 0 ≤ 2 * zq (α / 2) / √(D.easy.n) := by positivity
  calc (1 - ε) * (2 * zq (α / 2) * (√(capOf D.easy) / √(D.easy.n)))
      = 2 * zq (α / 2) / √(D.easy.n) * ((1 - ε) * √(capOf D.easy)) := by ring
    _ ≤ 2 * zq (α / 2) / √(D.easy.n) * ((√(1 + c) - e) * √(D.easy.diff.Dn D.PE)) := mul_le_mul_of_nonneg_left key hw
    _ = _ := by ring

end PubRecord
