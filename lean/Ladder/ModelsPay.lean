import Ladder.FreshChain
import Ladder.FreshParams
import Ladder.FurtherRecord
import Ladder.RungsApart
/-! # The final models and fresh points do not replace the training record

`ladder_models`: for every number `Q` of labelled fresh points there is one pair of populations of one class on which all four rungs of
the ladder hold and, in addition, every confidence set that reads the loss tables of all training steps, the losses of the `K` final
models on at most `Q` labelled fresh points and an independent seed is on average at least `√(1+c) - ε` textbook widths long on the easy
population, if it covers on the hard one. On the same pair the retraining (rung 3) and the training record (rung 4) give `1 + ε`. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace Ladder.Fresh
open PriceOfTable NetPrice CVNet PolyPrice Ladder
open PolyPrice.Train (stp)
universe u

/-- A confidence set for the target may read the loss tables of all training steps, the losses of the `K` final models on `q` labelled
fresh points, and an independent seed. If it covers with probability at least `1 - α` on the hard population, its average length on the
easy population is at least `w` textbook widths. -/
def ModelsPay {κ : Const} {b : ℕ} (D : Duo κ b) (α : ℝ) (q : ℕ) (w : ℝ) : Prop :=
  ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (C : Set ((((Fin (κ.T + 1) → CVNet.Pt κ.K b → ℝ) × (Fin κ.K → Fin q → ℝ)) × 𝒰) × ℝ)), MeasurableSet C →
    1 - α ≤ ((D.hard.law.prod (Measure.pi fun _ : Fin q => D.PH)).prod ν).real
      {s | (((pathTbl D.hard s.1.1, freshLosses D.hard q s.1), s.2), D.hard.cv.Rbar D.PH s.1.1) ∈ C} →
    ENNReal.ofReal (w * (2 * zq (α / 2) * √(D.dE / D.easy.n)))
      ≤ ∫⁻ s, volume {r : ℝ | (((pathTbl D.easy s.1.1, freshLosses D.easy q s.1), s.2), r) ∈ C}
          ∂(D.easy.law.prod (Measure.pi fun _ : Fin q => D.PE)).prod ν

lemma small_of_large (A B : ℝ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ b : ℕ, N ≤ b → A * √(B / b) ≤ η := by
  have h1 : Tendsto (fun b : ℕ => A * √(B / b)) atTop (𝓝 (A * √0)) := (tendsto_const_div_atTop_nhds_zero_nat B).sqrt.const_mul A
  rw [Real.sqrt_zero, mul_zero] at h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hη))
  exact ⟨N, fun b hb => (hN b hb).le⟩

/-- The arithmetic of the last step. -/
lemma width_num {c ε x z e e0 δ S d W : ℝ} (hz : 0 < z) (hc : 0 ≤ c) (hδ : 0 < δ) (hx : x ≤ ε / 2) (he : e ≤ e0)
    (he0 : e0 ≤ ε / 2 * (2 * z) / √(8 * (2 + c) / δ)) (h0 : 0 ≤ e) (hS : S ≤ 2 + c) (hd : 1 ≤ d) (hW : 0 ≤ W) :
    (√(1 + c) - ε) * W ≤ ((√(1 + c) - x) - e * √(8 * S / δ) / (2 * z * √d)) * W := by
  refine mul_le_mul_of_nonneg_right ?_ hW
  have hs : 0 < √(8 * (2 + c) / δ) := Real.sqrt_pos.2 (by positivity)
  have h1 : √(8 * S / δ) ≤ √(8 * (2 + c) / δ) := Real.sqrt_le_sqrt (by gcongr)
  have h2 : 1 ≤ √d := Real.one_le_sqrt.2 hd
  have h3 : e * √(8 * S / δ) / (2 * z * √d) ≤ e0 * √(8 * (2 + c) / δ) / (2 * z * 1) := by
    refine div_le_div₀ (mul_nonneg (h0.trans he) hs.le) (mul_le_mul he h1 (Real.sqrt_nonneg _) (h0.trans he)) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : e0 * √(8 * (2 + c) / δ) / (2 * z * 1) ≤ ε / 2 := by
    rw [mul_one, div_le_iff₀ (by positivity)]
    exact (le_div_iff₀ hs).1 he0
  linarith

set_option maxHeartbeats 1000000 in
/-- **The four rungs with rung 2 separated from rungs 3 and 4.** -/
theorem ladder_models (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) (Q : ℕ) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ RungsOnClass.{u} κ α ∧ ∃ D : ∀ b, 2 ≤ b → Duo κ b,
      (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ Calm.Numbers (D b hb) (cKT K T) ε) ∧
      RungsOnPair.{0} κ α ε (cKT K T) D ∧
      ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∀ q : ℕ, q ≤ Q → ModelsPay (D b hb) α q (√(1 + cKT K T) - ε) := by
  have hz := isTwoSided_zq hα hα1
  have hz0 : 0 < zq (α / 2) := hz.1
  have hc : 0 ≤ cKT K T := (cKT_pos hK T).le
  obtain ⟨x, hx, h2x, hx1, hx2⟩ := exists_small hc (show 0 < min ε 1 by positivity)
  have h2x' : 2 * x ≤ ε := h2x.trans (min_le_left _ _)
  have hx1' : (1 + x) * (1 + x) ≤ 1 + ε := hx1.trans (by linarith [min_le_left ε 1])
  have hx2' : ∀ V d : ℝ, V ≤ 1 + cKT K T + x → 1 - x ≤ d → (1 + x) * √V ≤ (√(1 + cKT K T) + ε) * √d := fun V d h1 h2 =>
    (hx2 V d h1 h2).trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) (Real.sqrt_nonneg _))
  have hx3 : x ≤ 1 := by linarith [h2x.trans (min_le_right ε 1)]
  -- the constant of the comparison, for every degree
  have hCr : ∀ r : ℕ, ∃ C : ℝ, 1 ≤ r → (0 ≤ C ∧ ∀ m b : ℕ, 1 ≤ m → 1 ≤ b → ∀ (q : ℕ) (H tau lam : ℝ) (T : ℕ), stp r ≤ T →
      ∃ R : Measure (Fin K → Fin q → ℝ), IsProbabilityMeasure R ∧ ∀ (hd : Bool) (kap : ℝ), kap ^ 2 ≤ 1 →
        TVLe (((CVNet.sampleLaw K b (Train.popP hd kap m r ((K - 1) * b))).prod (Measure.pi fun _ : Fin q => Train.popP hd kap m r ((K - 1) * b))).map
            fun s => (s.1, fun k j => ((Train.specP H tau lam m r ((K - 1) * b) K b).toCV T).φ s.1 k ∅ (s.2 j)))
          ((CVNet.sampleLaw K b (Train.popP hd kap m r ((K - 1) * b))).prod R)
          (√(q * C / m) + q * ((√(wLow K r))⁻¹ * (K * √(2 * lam ^ 2 / ((K : ℝ) * b)))))) := fun r => by
    by_cases hr : 1 ≤ r
    · obtain ⟨C, h1, h2⟩ := fresh_near hK hr
      exact ⟨C, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose Cr hCr using hCr
  -- the accuracy that is needed
  obtain ⟨e0, he0⟩ : ∃ e0 : ℝ → ℝ, e0 = fun tau => min (tau / 8) (ε / 2 * (2 * zq (α / 2)) / √(8 * (2 + cKT K T) / (tau / 4))) := ⟨_, rfl⟩
  have e0pos : ∀ tau : ℝ, 0 < tau → 0 < e0 tau := fun tau ht => by
    rw [he0]
    have : 0 < √(8 * (2 + cKT K T) / (tau / 4)) := Real.sqrt_pos.2 (by positivity)
    exact lt_min (by positivity) (by positivity)
  have hneed : ∀ (r : ℕ) (tau : ℝ), ∃ M : ℕ, 0 < tau → ∀ m : ℕ, M ≤ m → √(Q * Cr r / m) ≤ e0 tau / 2 := fun r tau => by
    by_cases ht : 0 < tau
    · obtain ⟨M, hM⟩ := small_of_large 1 (Q * Cr r) (half_pos (e0pos tau ht))
      exact ⟨M, fun _ m hm => by simpa only [one_mul] using hM m hm⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose need hneed using hneed
  obtain ⟨m, r, H, hH, tau, κE, hκ, ⟨hm, hr, hTr, ht0, hnm⟩, hp⟩ := big_params.{0} need K T hK hT hα hα1 (show 0 < x / 2 by positivity)
  obtain ⟨hC0, near⟩ := hCr r hr
  have hw := wLow_pos (K := K) (r := r) hK
  have num : ∀ b (hb : 2 ≤ b), Calm.Numbers (Train.duoC hK hH tau (lamC K r tau) hκ T m r hb) (cKT K T) (x / 2) := fun b hb => by
    obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7, d8⟩, hD, d9⟩ := hp b hb
    have h := Train.near_C hK hH tau (lamC K r tau) hκ T m r hb ⟨d9, d1, d2, d3, d4, d8, d5, d6, d7⟩
    exact ⟨h.dH, h.dE, h.s2H, h.s2E, h.s2H_ge, h.s2E_ge, h.dE_ge⟩
  have pays : ∀ b (hb : 2 ≤ b), PathPays.{0} (Train.duoC hK hH tau (lamC K r tau) hκ T m r hb) α (tau / 4) (√(1 + cKT K T) - x / 2) :=
    fun b hb => Train.path_of_table hK hH tau (lamC K r tau) hκ T m r hb (hp b hb).2.2.1
  refine ⟨Train.tabC K T m r hK hH (lamC K r tau), rfl, rfl, ladder_class.{u} _ hα hα1,
    fun b hb => Train.duoC hK hH tau (lamC K r tau) hκ T m r hb, fun b hb => ⟨fun _ => rfl, ?_⟩, ?_, ?_⟩
  · have h := num b hb
    have hxε : x / 2 ≤ ε := by linarith
    exact ⟨h.dH.trans hxε, h.dE.trans hxε, h.s2H.trans hxε, h.s2E.trans hxε, h.s2H_ge, h.s2E_ge, h.dE_ge⟩
  · exact Calm.rungs_of_numbers (κ := Train.tabC K T m r hK hH (lamC K r tau)) hα hα1 hε hx h2x' hx1' hx2' num
      ⟨tau / 4, by positivity, fun b hb => (pays b hb).mono hz.1.le (show √(1 + cKT K T) - ε ≤ √(1 + cKT K T) - x / 2 by linarith)⟩
  · obtain ⟨N, hN⟩ := small_of_large (Q * ((√(wLow K r))⁻¹ * K)) (2 * lamC K r tau ^ 2 / K) (half_pos (e0pos tau ht0))
    refine ⟨N, fun b hb hNb q hq 𝒰 _ ν _ C hC hcov => ?_⟩
    have hb1 : 1 ≤ b := by omega
    have hq' : (q : ℝ) ≤ Q := by exact_mod_cast hq
    obtain ⟨R, pR, hR⟩ := near m b hm hb1 q H tau (lamC K r tau) T hTr
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have small : √(q * Cr r / m) + q * ((√(wLow K r))⁻¹ * (K * √(2 * lamC K r tau ^ 2 / ((K : ℝ) * b)))) ≤ e0 tau := by
      have h1 : √(q * Cr r / m) ≤ √(Q * Cr r / m) := Real.sqrt_le_sqrt (by gcongr)
      have h2 := hneed r tau ht0 m hnm
      have h3 := hN b hNb
      have h4 : q * ((√(wLow K r))⁻¹ * (K * √(2 * lamC K r tau ^ 2 / ((K : ℝ) * b))))
          ≤ Q * ((√(wLow K r))⁻¹ * K) * √(2 * lamC K r tau ^ 2 / K / b) := by
        rw [div_div, mul_assoc (Q : ℝ), mul_assoc (√(wLow K r))⁻¹]
        exact mul_le_mul_of_nonneg_right hq' (by positivity)
      linarith
    have nn := num b hb
    have h0 : 0 ≤ e0 tau := (e0pos tau ht0).le
    have e1 : e0 tau ≤ tau / 4 / 2 := by rw [he0]; exact (min_le_left _ _).trans (by linarith)
    have e2 : e0 tau ≤ ε / 2 * (2 * zq (α / 2)) / √(8 * (2 + cKT K T) / (tau / 4)) := by rw [he0]; exact min_le_right _ _
    have nH := fresh_chain (T := T) hK hb1 H tau (lamC K r tau) true (1 / 2) ((hR true (1 / 2) (by norm_num)).mono small)
    have nE := fresh_chain (T := T) hK hb1 H tau (lamC K r tau) false κE ((hR false κE hκ).mono small)
    have key := @models_pay _ b (Train.duoC hK hH tau (lamC K r tau) hκ T m r hb) α (tau / 4) _ _ hα hα1 (by positivity)
      (lt_of_lt_of_le one_pos nn.s2H_ge) (lt_of_lt_of_le one_pos nn.dE_ge) (pays b hb) e1 q R pR nH nE 𝒰 _ ν _ C hC hcov
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
    exact width_num hz0 hc (show 0 < tau / 4 by positivity) (by linarith) le_rfl e2 h0
      (by linarith [(abs_le.1 nn.s2H).2]) nn.dE_ge (by positivity)

end Ladder.Fresh
