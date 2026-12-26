import PubRecord.Noise
import PubRecord.PublishRec
/-! # Standard errors computed from the record and published with noise -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

/-- The price when both learners compute `V̂` from their own training records and publish it with
undisclosed noise `λ·ξ`: every measurable confidence set that reads the loss columns of both
learners at every step, the two published numbers, the whole public draw and an independent seed,
and covers `R̄¹ - R̄²` with probability at least `1-α-δ` on the hard population, has expected
length at least `q` times the textbook width of the difference on the easy one. -/
def OwnNoisyPays {κ : Const} {b : ℕ} (D : Pair κ b) (η : Measure ℝ) (α δ q lam : ℝ) (h : ℕ) (w : ℝ) (all : Bool) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (C : Set ((PubIn κ.K b κ.T κ.T × (Draw κ.K b × 𝒰)) × ℝ)), MeasurableSet C →
      1 - α - δ ≤ hidCover D.hard ((drawLaw κ.K b h).prod ν) (η.prod η)
        (blur (fun q => D.i₁H.Vtr h w all q.2.1.1 q.2.1.2 q.1) (fun q => D.i₂H.Vtr h w all q.2.1.1 q.2.1.2 q.1) lam) C →
      ENNReal.ofReal (q * D.ref α) ≤ hidSize D.easy ((drawLaw κ.K b h).prod ν) (η.prod η)
        (blur (fun q => D.i₁H.Vtr h w all q.2.1.1 q.2.1.2 q.1) (fun q => D.i₂H.Vtr h w all q.2.1.1 q.2.1.2 q.1) lam) C

lemma NoisyPays.own (κ : Const) {ρ ζ lam₀ : ℝ} (hρ : 0 < ρ) (hζ : 0 < ζ) (hl₀ : 0 < lam₀) :
    ∃ N : ℕ, ∀ (b : ℕ) (D : Pair κ b) (η : Measure ℝ) (α δ q lam : ℝ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w → lam₀ ≤ lam →
      NoisyPays.{v} D η α δ ζ q → OwnNoisyPays.{v} D η α δ q lam h w all := by
  have hm : 0 < ζ * min 1 lam₀ := mul_pos hζ (lt_min one_pos hl₀)
  obtain ⟨N, H⟩ := accurate_one.{0, v} κ hρ hm
  refine ⟨N, fun b D η α δ q lam h w all hN hr hl pays 𝒰 _ ν _ C hC hc => ?_⟩
  have := isProb_drawLaw (K := κ.K) (hr.range hρ (le_trans one_le_two D.two_le_b)).2
  have hle : ζ * min 1 lam₀ ≤ ζ * min 1 lam := mul_le_mul_of_nonneg_left (min_le_min le_rfl hl) hζ.le
  have up : ∀ (μ : Measure ((Pt κ.K b → D.Z) × (Draw κ.K b × 𝒰))) [IsProbabilityMeasure μ] (f : (Pt κ.K b → D.Z) × (Draw κ.K b × 𝒰) → ℝ),
      μ.real {q | ζ * min 1 lam₀ < f q} ≤ ζ * min 1 lam₀ → μ.real {q | ζ * min 1 lam < f q} ≤ ζ * min 1 lam := fun μ _ f h1 =>
    ((measureReal_mono (fun q hq => lt_of_le_of_lt hle hq) (measure_ne_top _ _)).trans h1).trans hle
  have a1 := up _ _ (H D.i₁H h w all hN hr 𝒰 ν)
  have a2 := up _ _ (H D.i₂H h w all hN hr 𝒰 ν)
  have a3 := up _ _ (H D.i₁E h w all hN hr 𝒰 ν)
  have a4 := up _ _ (H D.i₂E h w all hN hr 𝒰 ν)
  exact pays (Draw κ.K b × 𝒰) ((drawLaw κ.K b h).prod ν) id _ _ lam (measurable_est D.i₁H h w all 𝒰) (measurable_est D.i₂H h w all 𝒰)
    (hl₀.trans_le hl) ⟨a1, a2⟩ ⟨a3, a4⟩ C hC hc

theorem public_record_numbers_not_noisy_errors (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε ϖ c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hc0 : 0 < c) (hcc : c ≤ cKT K T) (hcϖ : 1 + c ≤ 2 / (1 - ϖ)) (hϖ1 : ϖ < 1) {L : ℝ} (hL : 0 ≤ L) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Pair κ b), 0 < δ ∧
      (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S₁.lr t = 1) ∧ (D b hb).Own c ϖ ε) ∧
      ∀ ρ : ℝ, 0 < ρ → ∀ lam₀ : ℝ, 0 < lam₀ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
        (∀ (η : Measure ℝ) [IsProbabilityMeasure η], Blur η L → ∀ lam : ℝ, lam₀ ≤ lam →
          OwnNoisyPays.{v} (D b hb) η α δ (√(1 + c) - ε) lam h w all) ∧
        1 - α - ε ≤ recCover (D b hb).hard h w all (zq (α / 2)) ∧
        1 - α - ε ≤ recCover (D b hb).easy h w all (zq (α / 2)) ∧
        recWidth (D b hb).easy h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + ε) * (D b hb).ref α) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨y, hy0, hyε, R⟩ := own_records hα hα1 hε hc0 hcϖ hϖ1
  obtain ⟨κ, hκK, hκT, δ, ζ, hδ, hζ, H⟩ := public_record_noisy.{v} K T hK hT hα hα1 hy0 hc0 hcc hcϖ hϖ1 hL
  choose D hD using H
  refine ⟨κ, hκK, hκT, δ, D, hδ, fun b hb => ⟨(hD b hb).1, (hD b hb).2.1.mono hyε⟩, fun ρ hρ lam₀ hl₀ => ?_⟩
  obtain ⟨N₁, h1⟩ := R κ ρ hρ
  obtain ⟨N₂, h2⟩ := NoisyPays.own.{v} κ hρ hζ hl₀
  refine ⟨max N₁ N₂, fun b hb h w all hN hr => ⟨fun η _ hη lam hl => ?_, h1 b (D b hb) h w all (hD b hb).2.1 ((le_max_left _ _).trans hN) hr⟩⟩
  have key := h2 b (D b hb) η α δ _ lam h w all ((le_max_right _ _).trans hN) hr hl ((hD b hb).2.2 η hη)
  intro 𝒰 _ ν _ C hC hc
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) ?_)) (key 𝒰 ν C hC hc)
  unfold Pair.ref; positivity

end PubRecord
