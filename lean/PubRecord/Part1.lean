import PubRecord.Reduce
import PubRecord.LowerTV
import PubRecord.PathTv
import PolyPrice.Core
import PolyPrice.VarId
import PolyPrice.Combine
/-! # Public records: individual standard errors do not suffice -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

lemma PubPays.mono {κ : Const} {b : ℕ} {D : Pair κ b} {α δ q q' : ℝ} (hz : 0 ≤ zq (α / 2)) (h : PubPays.{v} D α δ q)
    (hq : q' ≤ q) : PubPays.{v} D α δ q' := fun 𝒰 _ ν _ C hC hc =>
  (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hq (by positivity))).trans (h 𝒰 ν C hC hc)

lemma Pair.Near.mono {κ : Const} {b : ℕ} {D : Pair κ b} {c ε ε' : ℝ} (h : D.Near c ε) (hε : ε ≤ ε') : D.Near c ε' :=
  ⟨h.s2_AB, h.s2_HE, h.s2_HE', h.d₁H.trans hε, h.d₂H.trans hε, h.d₁E.trans hε, h.d₂E.trans hε, h.dH.trans hε, h.dE.trans hε,
    h.cH.trans hε, h.cE.trans hε⟩

theorem public_record_lower (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b, 2 ≤ b → ∃ D : Pair κ b,
      (∀ t, D.S₁.lr t = 1) ∧ D.Near (cKT K T) ε ∧ PubPays.{v} D α δ (√(1 + cKT K T) - ε) := by
  have hc := cKT_nonneg hK T
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨x, hx⟩ : ∃ x, x = min (1 / 2) (ε / (2 * (2 + cKT K T))) := ⟨_, rfl⟩
  have h2 : 0 < 2 * (2 + cKT K T) := by linarith
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 / 2 := hx ▸ min_le_left _ _
  have hx2 : 2 * x * (2 + cKT K T) ≤ ε := by
    have h3 : x ≤ ε / (2 * (2 + cKT K T)) := hx ▸ min_le_right _ _
    rw [le_div_iff₀ h2] at h3
    linarith
  have hxε : x ≤ ε := by nlinarith [mul_nonneg hx0.le hc]
  obtain ⟨m, r, H, hH, tau, lam, κE, hκ, δ, hδ, h⟩ := lower_params_tv.{v} core var_id K T hK hT hα hα1 hx0
  refine ⟨(Train.tabC K T m r hK hH lam).dbl, rfl, rfl, δ - δ / 2, by linarith, fun b hb => ?_⟩
  obtain ⟨⟨d1, d2, d3, d4⟩, ⟨d5, d6, d7, d8⟩, hD, tv, d9⟩ := h b hb
  have near : (Train.duoP hK hH tau lam hκ T m r hb).Near (cKT K T) x := ⟨d9, d1, d2, d3, d4, d8, d5, d6, d7⟩
  have nearC := Train.near_C hK hH tau lam hκ T m r hb near
  have hdH : 1 / 2 ≤ (Train.duoC hK hH tau lam hκ T m r hb).dH := by linarith [(abs_le.1 nearC.dH).1]
  refine ⟨dblPair (Train.duoC hK hH tau lam hκ T m r hb), fun _ => rfl, (dblPair_near _ hc nearC hdH).mono hx2, ?_⟩
  have h1 : PathPays.{v} (Train.duoC hK hH tau lam hκ T m r hb) α δ (√(1 + cKT K T) - x) :=
    Train.path_of_table hK hH tau lam hκ T m r hb fun 𝒰 _ ν _ C hC hcv => hD 𝒰 ν C hC hcv
  exact (pubPays_of_path _ h1 (path_tv hK hH tau lam hκ T m r hb tv)).mono hz.le (by linarith)

end PubRecord
