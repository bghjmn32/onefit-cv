import PriceLean.Final
/-! # The textbook interval fails and the table does not show it -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- Probability that the textbook interval `R̂ ± t√(D̂/n)` covers `R̄`. -/
noncomputable def usualCover {Z : Type*} [MeasurableSpace Z] (K b : ℕ) (ℓ : Rule Z) (P : Measure Z)
    (t : ℝ) : ℝ :=
  (sampleLaw K b P).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x|
    ≤ t * √(Dhat (lossTable ℓ x) / ((K : ℝ) * b))}

lemma muLim_pos' {K : ℕ} (hK : 2 ≤ K) : 0 < muLim K := by
  unfold muLim
  rcases Nat.lt_or_ge K 3 with h | h
  · have : K = 2 := by omega
    subst this; norm_num
  · have h3 : (3 : ℝ) ≤ K := by exact_mod_cast h
    have a1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
    have a2 : (0 : ℝ) < (K : ℝ) - 2 := by linarith
    positivity

theorem usual_interval_silent {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {η : ℝ}
    (hη : 0 < η) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z), Measurable (lossTable (K := K) (b := b) ℓ) ∧ ∀ D : ℝ, 0 < D →
      ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        Regular K b ℓ P₀ ∧ Regular K b ℓ P₁ ∧
        Dn K b ℓ P₀ = D ∧ Dn K b ℓ P₁ = D ∧ Cn K b ℓ P₀ = 0 ∧
        TVLe (tableLaw K b ℓ P₀) (tableLaw K b ℓ P₁) η ∧
        |usualCover K b ℓ P₀ (zq (α / 2)) - (1 - α)| ≤ η ∧
        |usualCover K b ℓ P₁ (zq (α / 2)) - (2 * Phi (zq (α / 2) / √(1 + muLim K)) - 1)| ≤ η := by
  have hμ := muLim_pos' hK
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hPz : Phi (zq (α / 2)) = 1 - α / 2 := Phi_zq (by linarith) (by linarith)
  have hc : ContinuousAt (fun c : ℝ => 2 * Phi (zq (α / 2) / √(1 + c)) - 1) (muLim K) := by
    have h1 : ContinuousAt (fun c : ℝ => zq (α / 2) / √(1 + c)) (muLim K) := by
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      exact (Real.sqrt_pos.2 (by linarith)).ne'
    exact ((Phi_continuous.continuousAt.comp h1).const_mul 2).sub continuousAt_const
  have h1 := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (muLim K)))).eventually
    (Metric.ball_mem_nhds _ (by linarith : 0 < η / 3))
  obtain ⟨cs, h2, h3⟩ := (h1.and (Ioo_mem_nhdsLT hμ)).exists
  have h2' : |(2 * Phi (zq (α / 2) / √(1 + cs)) - 1) - (2 * Phi (zq (α / 2) / √(1 + muLim K)) - 1)| < η / 3 := by
    rw [← Real.dist_eq]; exact Metric.mem_ball.1 h2
  have hcs0 : 0 < cs := h3.1
  have hs1 : 0 < √(1 + cs) := Real.sqrt_pos.2 (by linarith)
  have t0 := (tCover_tendsto (K := K) (by omega) hz.le).eventually
    (Metric.ball_mem_nhds _ (by linarith : 0 < η / 3))
  have t1 := (tCover_tendsto (K := K) (by omega) (div_nonneg hz.le hs1.le)).eventually
    (Metric.ball_mem_nhds _ (by linarith : 0 < η / 3))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 ((t0.and t1).and (eventually_ge_atTop 1))
  refine ⟨b₀, fun b hb => ?_⟩
  obtain ⟨⟨a0, a1⟩, hb1⟩ := hb₀ b hb
  have a0' : |tCover K b (zq (α / 2)) - (2 * Phi (zq (α / 2)) - 1)| < η / 3 := by
    rw [← Real.dist_eq]; exact Metric.mem_ball.1 a0
  have a1' : |tCover K b (zq (α / 2) / √(1 + cs)) - (2 * Phi (zq (α / 2) / √(1 + cs)) - 1)| < η / 3 := by
    rw [← Real.dist_eq]; exact Metric.mem_ball.1 a1
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := price_of_table_only (K := K) (b := b) hK hb1 (by linarith : 0 < η / 3)
  refine ⟨Z, mZ, ℓ, hℓ, fun D hD => ?_⟩
  obtain ⟨P, hP, HP⟩ := H 0 cs D (by norm_num) le_rfl hcs0.le (h3.2.trans_le (muLim_le_mu hK hb1)) hD
  obtain ⟨g1, g2, -, -, -, -, -, g8⟩ := HP 0
  have m0 : (0 : ℝ) ∈ Icc 0 cs := ⟨le_rfl, hcs0.le⟩
  have m1 : cs ∈ Icc 0 cs := ⟨hcs0.le, le_rfl⟩
  have u0 := g8 0 m0 (zq (α / 2))
  have u1 := g8 cs m1 (zq (α / 2))
  rw [add_zero, Real.sqrt_one, div_one] at u0
  refine ⟨P 0 0, P cs 0, hP _ _, hP _ _, (g1 0 m0).1, (g1 cs m1).1, (g1 0 m0).2.1, (g1 cs m1).2.1, ?_,
    (g2 0 m0 cs m1).mono (by linarith), ?_, ?_⟩
  · rw [(g1 0 m0).2.2.1, zero_mul]
  · rw [hPz] at a0'
    unfold usualCover
    rw [abs_le] at u0 ⊢; rw [abs_lt] at a0'
    constructor <;> linarith
  · unfold usualCover
    rw [abs_le] at u1 ⊢; rw [abs_lt] at a1' h2'
    constructor <;> linarith

end PriceOfTable
