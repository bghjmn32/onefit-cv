import PolyPrice.Headline
import PolyPrice.ReadLow
import NetPrice.Robust
/-! # Widths in units of the true width, and arbitrary confidence sets -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open CVNet
open PriceOfTable (zq zq_pos_iff)
universe u v

/-- The statement of `PathPays` with the true width `2z_{α/2}√(s²/n)` of the easy side as unit. -/
def PathPaysTrue {κ : Const} {b : ℕ} (D : Duo κ b) (α δ q : ℝ) : Prop :=
  ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (C : Set (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) × ℝ)), MeasurableSet C → 1 - α - δ ≤ setCover D.hard ν C →
      ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.s2E / D.easy.n))) ≤ setSize D.easy ν C

lemma PathPaysTrue.interval {κ : Const} {b : ℕ} {D : Duo κ b} {α δ q : ℝ} (h : PathPaysTrue.{v} D α δ q) (𝒰 : Type v)
    [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {A B : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰 → ℝ}
    (hA : Measurable A) (hB : Measurable B) (hc : 1 - α - δ ≤ pathCover D.hard ν A B) :
    ENNReal.ofReal (q * (2 * zq (α / 2) * √(D.s2E / D.easy.n))) ≤ pathWidth D.easy ν A B :=
  (h 𝒰 ν (Between A B) (measurableSet_between hA hB) hc).trans_eq (setSize_between D.easy ν A B)

lemma PathPays.true_width {κ : Const} {b : ℕ} {D : Duo κ b} {α δ q q' c x : ℝ} (hz : 0 ≤ zq (α / 2)) (near : D.Near c x)
    (h : PathPays.{v} D α δ q) (hq : q' * (1 + x) ≤ q) : PathPaysTrue.{v} D α δ q' := by
  intro 𝒰 _ ν _ C hC hc
  rcases le_or_gt q' 0 with hq0 | hq0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hq0 (by positivity))]; exact bot_le
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h 𝒰 ν C hC hc)
  have hn := D.easy.n_pos
  have hd1 : 1 ≤ D.dE := near.dE_ge
  have hd : 0 < D.dE := by linarith
  have h3 : √(D.s2E) ≤ √(D.dE) * (1 + x) := by
    refine (sqrt_near hd D.s2E).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have h4 : |D.s2E - D.dE| / (2 * D.dE) ≤ x := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [near.s2E_dE, (abs_nonneg _).trans near.dE]
    linarith
  have hw : 0 ≤ 2 * zq (α / 2) / √(D.easy.n) := by positivity
  rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
  have a : q' * √(D.s2E) ≤ q * √(D.dE) :=
    calc q' * √(D.s2E) ≤ q' * (√(D.dE) * (1 + x)) := mul_le_mul_of_nonneg_left h3 hq0.le
      _ = q' * (1 + x) * √(D.dE) := by ring
      _ ≤ q * √(D.dE) := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
  calc q' * (2 * zq (α / 2) * (√(D.s2E) / √(D.easy.n))) = 2 * zq (α / 2) / √(D.easy.n) * (q' * √(D.s2E)) := by ring
    _ ≤ 2 * zq (α / 2) / √(D.easy.n) * (q * √(D.dE)) := mul_le_mul_of_nonneg_left a hw
    _ = _ := by ring

lemma exists_unit {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) : ∃ x, 0 < x ∧ x ≤ ε ∧ (p - ε) * (1 + x) ≤ p - x := by
  refine ⟨ε / (p + 1), by positivity, div_le_self hε.le (by linarith), ?_⟩
  have h1 : ε / (p + 1) * (p + 1) = ε := by field_simp
  have h2 : 0 < ε / (p + 1) := by positivity
  nlinarith [mul_pos hε h2]

theorem widen {κ κ' : Const} (h : NetPrice.Below κ κ') {b : ℕ} {c ε α δ q q' : ℝ} (D : Duo κ b)
    (hlr : ∀ t, D.S.lr t = 1) (near : D.Near c ε) (pays : PathPays.{v} D α δ q) (pays' : PathPaysTrue.{v} D α δ q') :
    ∃ D' : Duo κ' b, (∀ t, D'.S.lr t = 1) ∧ D'.Near c ε ∧ PathPays.{v} D' α δ q ∧ PathPaysTrue.{v} D' α δ q' := by
  obtain ⟨K, T, cc, A, C₀, C, M, Cp, k1, k2, k3, k4, k5, k6⟩ := κ
  obtain ⟨K', T', cc', A', C₀', C', M', Cp', k1', k2', k3', k4', k5', k6'⟩ := κ'
  obtain ⟨hK, hT, hA, hC₀, hC, hM, hc, hCp⟩ := h
  dsimp only at hK hT hA hC₀ hC hM hc hCp
  subst hK
  subst hT
  refine ⟨{ two_le_b := D.two_le_b, Z := D.Z, Θ := D.Θ, E := D.E, S := D.S, PH := D.PH, PE := D.PE,
            hypH := NetPrice.hyp_mono D.hypH (zero_le_one.trans k4) hA hC₀ hC hM hc hCp
            hypE := NetPrice.hyp_mono D.hypE (zero_le_one.trans k4) hA hC₀ hC hM hc hCp
            trainLoss := D.trainLoss, isGrad := D.isGrad, fullBatch := D.fullBatch, sameInit := D.sameInit
            noMomentum := D.noMomentum, noDecay := D.noDecay }, hlr, ?_, ?_, ?_⟩
  · exact ⟨near.dH_eq, near.dH, near.dE, near.s2H, near.s2E, near.s2E_dE, near.s2H_ge, near.s2E_ge, near.dE_ge⟩
  · exact fun 𝒰 _ ν _ C hC hc => pays 𝒰 ν C hC hc
  · exact fun 𝒰 _ ν _ C hC hc => pays' 𝒰 ν C hC hc

theorem headline_wide (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ₀ : Const, κ₀.K = K ∧ κ₀.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ κ : Const, NetPrice.Below κ₀ κ → ∀ b, 2 ≤ b → ∃ D : Duo κ b,
      (∀ t, D.S.lr t = 1) ∧ D.Near (cKT K T) ε ∧ PathPays.{v} D α δ (√(1 + cKT K T) - ε) ∧
        PathPaysTrue.{v} D α δ (√(1 + cKT K T) - ε) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hxε, hx2⟩ := exists_unit (one_lt_price hK T) hε
  obtain ⟨κ₀, h1, h2, δ, hδ, h⟩ := headline_path.{v} K T hK hT hα hα1 hx
  refine ⟨κ₀, h1, h2, δ, hδ, fun κ hκ b hb => ?_⟩
  obtain ⟨D, hlr, near, pays⟩ := h b hb
  obtain ⟨D', e1, e2, e3, e4⟩ := widen hκ D hlr near pays (pays.true_width hz.le near hx2)
  exact ⟨D', e1, e2.mono hxε, e3.mono hz.le (by linarith), e4⟩

/-- The main theorem in units of the true width, with one table of constants and one sequence of
pairs of populations `D b`; the true width is `2z_{α/2}√(s²/n)`. (1) Keeping only the loss tables
(all `T+1` along the training path): every measurable confidence set with coverage at least
`1-α-δ` on the hard population has expected length at least `√(1+c) - ε` times the true width on
the easy population. (2) Keeping the training run, without retraining: for large sample sizes the
interval has coverage at least `1-α-ε` on both populations, and its expected width lies between
`1-ε` and `1+ε` times the true width. -/
theorem headline_true_width (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b), 0 < δ ∧
      (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near (cKT K T) ε ∧
        PathPaysTrue.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
      (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
        (1 - α - ε ≤ readCover (D b hb).hard h w all (zq (α / 2)) ∧
          ENNReal.ofReal ((1 - ε) * (2 * zq (α / 2) * √((D b hb).s2H / (D b hb).hard.n)))
            ≤ readWidth (D b hb).hard h w all (zq (α / 2)) ∧
          readWidth (D b hb).hard h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).s2H / (D b hb).hard.n)))) ∧
        (1 - α - ε ≤ readCover (D b hb).easy h w all (zq (α / 2)) ∧
          ENNReal.ofReal ((1 - ε) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n)))
            ≤ readWidth (D b hb).easy h w all (zq (α / 2)) ∧
          readWidth (D b hb).easy h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n))))) := by
  obtain ⟨κ, h1, h2, δ, hδ, h⟩ := headline_wide.{v} K T hK hT hα hα1 hε
  choose D hD using h κ (NetPrice.Below.refl κ)
  refine ⟨κ, h1, h2, δ, D, hδ, fun b hb => ⟨(hD b hb).1, (hD b hb).2.1, (hD b hb).2.2.2⟩, fun ρ hρ => ?_⟩
  obtain ⟨N, hN⟩ := read_ratio.{0} κ hα hα1 one_pos hρ hε
  refine ⟨N, fun b hb h w all hNb hr => ?_⟩
  have near := (hD b hb).2.1
  obtain ⟨a1, a2, a3⟩ := hN (D b hb).hard h w all hNb hr (by rw [one_pow]; exact near.s2H_ge)
  obtain ⟨b1, b2, b3⟩ := hN (D b hb).easy h w all hNb hr (by rw [one_pow]; exact near.s2E_ge)
  exact ⟨⟨by linarith [(abs_le.1 a1).1], a2, a3⟩, ⟨by linarith [(abs_le.1 b1).1], b2, b3⟩⟩

end PolyPrice
