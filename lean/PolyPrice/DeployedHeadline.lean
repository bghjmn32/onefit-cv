import PolyPrice.DeployedPrice
/-! # The headline for the model that is deployed

One table of constants, one sequence of pairs of populations, and the target `R(f_n)`: the risk of the model trained on all `n = K b`
points by the same rule (same initial value, same step sizes, weight `1/n` on every point).

* Keep the training trace: the reading interval covers `R(f_n)` with probability `1-α` up to `ε`, on both populations; the same interval
  covers `R̄` and `R(f_n)` together with probability `1-α` up to `ε`; its width on the easy population is the usual width up to a factor
  `1 ± ε`. No retraining.
* Keep only the loss tables, those of every step included: a measurable confidence set that covers `R(f_n)` on the hard population with
  probability at least `1-α-δ` is on the easy population on average at least `√(1+c) - ε` times as long as the usual interval.
* The factor cannot be larger: an interval that reads only the final loss table covers `R(f_n)` with probability at least `1-α` on both
  populations and is at most `√(1+c) + ε` times as wide as the usual one on the easy population.

That the two targets are close, `√n E|R(f_n) - R̄| ≤ ε`, is part of the conclusion. The factor is stated up to `ε` on purpose: the pair depends
on `ε` through the height at which the score is squashed.

The class statement (first item of `headline_deployed`) and the statements on the pair are separate: the pair has feature dimension `(K-1) b`,
which grows with the sample, so it is not claimed to satisfy `RowHyp` with moments free of `b`; for it the closeness of the targets is proved
directly (`pair_gap`). -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open CVNet
open PriceOfTable (zq zq_pos_iff)
universe u v

/-- Probability that the interval `[A, B]`, read from the final loss table and an independent seed, covers the target `g`. With `g = R̄` this is
`tableCover`. -/
noncomputable def tableCoverOf {κ : Const} (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰] (g : I.Ω → ℝ) (ν : Measure 𝒰)
    (A B : (Pt κ.K I.b → ℝ) × 𝒰 → ℝ) : ℝ :=
  (I.law.prod ν).real {q | A (tbl I q.1, q.2) ≤ g q.1 ∧ g q.1 ≤ B (tbl I q.1, q.2)}

/-- **An interval of fixed width covers every target close to `R̄`.** The allowed distance `t` is chosen from `α`, `σ`, `η` alone, before the
table `κ`; then, from some sample size on, `R̂ ± (1+η) z√(V/n)` with any `V ≥ s²` covers the target with probability at least `1-α`. -/
theorem fixed_cover_of {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ κ : Const, ∃ N : ℕ, ∀ (I : Inst.{u} κ) (g : I.Ω → ℝ), N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → Measurable g →
      Integrable (fun x => g x - I.cv.Rbar I.P x) I.law → √(I.n) * ∫ x, |g x - I.cv.Rbar I.P x| ∂I.law ≤ t → ∀ V, I.cv.s2 I.P ≤ V →
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
      1 - α ≤ tableCoverOf I g ν (fixLo 𝒰 ((1 + η) * (zq (α / 2) * √(V / I.n)))) (fixHi 𝒰 ((1 + η) * (zq (α / 2) * √(V / I.n)))) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨y, hy⟩ : ∃ y, y = min η 1 / 4 := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; have := lt_min hη one_pos; positivity
  have hy1 : y ≤ 1 / 4 := by rw [hy]; linarith [min_le_right η 1]
  have hy2 : 4 * y ≤ η := by rw [hy]; linarith [min_le_left η 1]
  obtain ⟨α', ha0, ha1, hz'⟩ := exists_tight h0 h1 hy0
  have hd : 0 < α - α' := by linarith
  refine ⟨(α - α') * (y * zq (α / 2) * σ), by positivity, fun κ => ?_⟩
  obtain ⟨N, hN⟩ := fixed_cover.{u, v} κ ha0 (ha1.trans h1) hσ hy0
  refine ⟨N, fun I g hNb hs mg ig hg V hV 𝒰 _ ν _ => ?_⟩
  have hn := I.n_pos
  have hrn : 0 < √(I.n) := Real.sqrt_pos.2 hn
  have h2 := hN I hNb hs V hV 𝒰 ν
  rw [tableCover_fix] at h2
  obtain ⟨X, hX⟩ : ∃ X : Set I.Ω, X = {x | y * zq (α / 2) * σ ≤ √(I.n) * |g x - I.cv.Rbar I.P x|} := ⟨_, rfl⟩
  have pX : I.law.real X ≤ α - α' := by
    have h3 := mul_meas_ge_le_integral_of_nonneg (μ := I.law) (f := fun x => √(I.n) * |g x - I.cv.Rbar I.P x|)
      (ae_of_all _ fun x => mul_nonneg hrn.le (abs_nonneg _)) (ig.abs.const_mul _) (y * zq (α / 2) * σ)
    rw [integral_const_mul, ← hX] at h3
    have h4 : 0 < y * zq (α / 2) * σ := by positivity
    exact le_of_mul_le_mul_left ((h3.trans hg).trans (le_of_eq (mul_comm _ _))) h4
  obtain ⟨c, hc⟩ : ∃ c, c = (1 + η) * (zq (α / 2) * √(V / I.n)) := ⟨_, rfl⟩
  rw [← hc]
  have mS : MeasurableSet {x | |I.cv.Rhat x - g x| ≤ c} := measurableSet_le ((measurable_RhatI I).sub mg).abs measurable_const
  have e : tableCoverOf I g ν (fixLo 𝒰 c) (fixHi 𝒰 c) = I.law.real {x | |I.cv.Rhat x - g x| ≤ c} := by
    have h := (measurePreserving_fst (μ := I.law) (ν := ν)).measureReal_preimage mS.nullMeasurableSet
    rw [← h]
    unfold tableCoverOf
    congr 1
    ext q
    show (I.cv.Rhat q.1 - c ≤ g q.1 ∧ g q.1 ≤ I.cv.Rhat q.1 + c) ↔ |I.cv.Rhat q.1 - g q.1| ≤ c
    rw [abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e]
  have sub : I.law.real {x | |I.cv.Rhat x - I.cv.Rbar I.P x| ≤ (1 + y) * (zq (α' / 2) * √(V / I.n))}
      ≤ I.law.real {x | |I.cv.Rhat x - g x| ≤ c} + I.law.real X := by
    refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ X)
    by_cases hxX : x ∈ X
    · exact Or.inr hxX
    · refine Or.inl ?_
      rw [hX] at hxX
      simp only [Set.mem_ofPred_eq, not_le] at hxX hx
      have hsV : σ ≤ √V := Real.le_sqrt_of_sq_le (hs.trans hV)
      have q0 := Real.sqrt_nonneg (V / I.n)
      have a1 : |g x - I.cv.Rbar I.P x| ≤ y * (zq (α / 2) * √(V / I.n)) := by
        rw [Real.sqrt_div' _ hn.le, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hrn, mul_comm]
        refine hxX.le.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsV hz.le) hy0.le
      have a2 : (1 + y) * (zq (α' / 2) * √(V / I.n)) ≤ (1 + y) * ((1 + y) * zq (α / 2) * √(V / I.n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz' q0) (by linarith)
      have a3 := abs_sub_le (I.cv.Rhat x) (I.cv.Rbar I.P x) (g x)
      rw [abs_sub_comm (I.cv.Rbar I.P x)] at a3
      have a4 : 0 ≤ zq (α / 2) * √(V / I.n) := by positivity
      show |I.cv.Rhat x - g x| ≤ c
      rw [hc]
      have a5 : (1 + y) * (1 + y) + y ≤ 1 + η := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right a5 a4]
  linarith

/-- On the easy population the true width and the usual width agree up to a factor `1 ± ε`. -/
lemma usual_true {κ : Const} {b : ℕ} {D : Duo κ b} {c x ε : ℝ} (near : D.Near c x) (hx : 0 < x) (hx2 : 2 * x ≤ 1) (h2x : 2 * x ≤ ε)
    (hx1 : (1 + x) * (1 + x) ≤ 1 + ε) :
    (1 - ε) * √(D.dE / D.easy.n) ≤ (1 - x) * √(D.s2E / D.easy.n) ∧
      (1 + x) * √(D.s2E / D.easy.n) ≤ (1 + ε) * √(D.dE / D.easy.n) := by
  have hn := D.easy.n_pos
  have hrn : 0 < √(D.easy.n) := Real.sqrt_pos.2 hn
  have hd1 := near.dE_ge
  have hd : 0 < D.dE := by linarith
  have hsd := near.s2E_dE
  have h1 : √(D.dE) * (1 - x) ≤ √(D.s2E) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hd.le]
    have a1 := (abs_le.1 hsd).1
    have a2 : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 hd.le
    have a4 : x ≤ D.dE * x := by nlinarith
    linarith
  have h3 : √(D.s2E) ≤ √(D.dE) * (1 + x) := by
    refine (sqrt_near hd D.s2E).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    have h4 : |D.s2E - D.dE| / (2 * D.dE) ≤ x := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
  have sd := Real.sqrt_nonneg D.dE
  constructor
  · rw [← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hrn.le
    calc (1 - ε) * √(D.dE) ≤ (1 - x) * (1 - x) * √(D.dE) := mul_le_mul_of_nonneg_right (by nlinarith) sd
      _ = (1 - x) * (√(D.dE) * (1 - x)) := by ring
      _ ≤ (1 - x) * √(D.s2E) := mul_le_mul_of_nonneg_left h1 (by linarith)
  · rw [← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hrn.le
    calc (1 + x) * √(D.s2E) ≤ (1 + x) * (√(D.dE) * (1 + x)) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = (1 + x) * (1 + x) * √(D.dE) := by ring
      _ ≤ (1 + ε) * √(D.dE) := mul_le_mul_of_nonneg_right hx1 sd

/-- **The headline for the deployed model.** Any number of folds `K ≥ 2`, any number of steps `T ≥ 1`, any level `α ∈ (0,1)`, any `ε > 0`;
`c = cKT K T`, which is `1` for one step and `(K-1)((K-2)/(K-1))^{K-2}` for two steps or more. There is one table of constants `κ` such that:

1. *the training trace is kept, the whole class*: uniformly over the balanced rules of the class of `κ` whose single samples have the moments
   `Rp` and whose true variance is at least `σ²`, from some sample size on the reading interval covers `R(f_n)`, and covers `R̄` and `R(f_n)`
   together, with probability within `η` of `1-α`, and its average width is at most `1+η` times the exact one;

and there are one margin `δ > 0` and, for every `b ≥ 2`, one training rule (full-batch gradient descent with constant step size one) with a hard
and an easy population, all in the class of `κ`, such that

2. *only the loss tables are kept*: `√n E|R(f_n) - R̄| ≤ ε` on both populations, and every measurable confidence set read from the loss tables of
   all `T+1` steps and an independent seed that covers `R(f_n)` on the hard population with probability at least `1-α-δ` is on the easy
   population on average at least `√(1+c) - ε` times as long as the usual interval; the same for the target `R̄`;
3. *the training trace is kept, the same pair*: from some sample size on, the reading interval covers `R(f_n)`, and covers `R̄` and `R(f_n)`
   together, with probability within `ε` of `1-α` on both populations, and its average width on the easy population is within a factor `1 ± ε`
   of the usual width;
4. *the factor cannot be larger*: from some sample size on, an interval that reads only the final loss table covers `R(f_n)` with probability at
   least `1-α` on both populations and is on the easy population at most `√(1+c) + ε` times as wide as the usual interval. -/
theorem headline_deployed (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ (Rp : ℕ → ℝ) (σ : ℝ), 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool),
        N ≤ I.b → I.Balanced → RowHyp I.S I.P Rp → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
          |readCoverOf I I.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          |readCoverTwo I I.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          readWidth I h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ s, (D b hb).S.lr s = 1) ∧ (D b hb).Near (cKT K T) ε ∧ PathAlike.{v} (D b hb) ε ∧
          gapOf (D b hb).hard ≤ ε ∧ gapOf (D b hb).easy ≤ ε ∧
          PathPays.{v} (D b hb) α δ (√(1 + cKT K T) - ε) ∧ DeployPays.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          (|readCoverOf (D b hb).hard (D b hb).hard.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ ε ∧
            |readCoverTwo (D b hb).hard (D b hb).hard.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ ε) ∧
          (|readCoverOf (D b hb).easy (D b hb).easy.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ ε ∧
            |readCoverTwo (D b hb).easy (D b hb).easy.riskAll h w all (zq (α / 2)) - (1 - α)| ≤ ε) ∧
          ENNReal.ofReal ((1 - ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))
            ≤ readWidth (D b hb).easy h w all (zq (α / 2)) ∧
          readWidth (D b hb).easy h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : (Pt κ.K b → ℝ) × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ tableCoverOf (D b hb).hard (D b hb).hard.riskAll (Measure.dirac ()) A B ∧
          1 - α ≤ tableCoverOf (D b hb).easy (D b hb).easy.riskAll (Measure.dirac ()) A B ∧
          tableWidth (D b hb).easy (Measure.dirac ()) A B
            ≤ ENNReal.ofReal ((√(1 + cKT K T) + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, h2x', hx1', hx2'⟩ := exists_small (cKT_nonneg hK T) (lt_min hε one_pos)
  have h2x : 2 * x ≤ ε := h2x'.trans (min_le_left _ _)
  have h2x1 : 2 * x ≤ 1 := h2x'.trans (min_le_right _ _)
  have hx1 : (1 + x) * (1 + x) ≤ 1 + ε := hx1'.trans (by linarith [min_le_left ε 1])
  have hxε : x ≤ ε := by linarith
  obtain ⟨δ, hδ, h⟩ := lower_high.{v} K T hK hT hα hα1 hx
  obtain ⟨t, ht, hread⟩ := read_cover_of.{0} hα hα1 one_pos hε
  obtain ⟨t', ht', hfix⟩ := fixed_cover_of.{0, 0} hα hα1 one_pos hx
  obtain ⟨κ, h1, h2, h3⟩ := h (min (min ε t) t') (lt_min (lt_min hε ht) ht')
  choose D hD using h3
  have g0 : ∀ {q : ℝ}, q ≤ min (min ε t) t' → q ≤ ε ∧ q ≤ t ∧ q ≤ t' := fun hq =>
    ⟨hq.trans ((min_le_left _ _).trans (min_le_left _ _)), hq.trans ((min_le_left _ _).trans (min_le_right _ _)), hq.trans (min_le_right _ _)⟩
  refine ⟨κ, h1, h2, fun Rp σ hσ ρ hρ η hη => ?_, δ, D, hδ, fun b hb => ?_, fun ρ hρ => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := deployed_read.{u} κ Rp hα hα1 hσ hρ hη
    refine ⟨N, fun I h w all hb hB hR hr hs => ?_⟩
    obtain ⟨c1, c2, -, c4⟩ := hN I h w all hb hB hR hr hs
    exact ⟨c1, c2, c4⟩
  · obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hD b hb
    refine ⟨d1, d2.mono hxε, d5.mono hxε, (g0 d6).1, (g0 d7).1, d3.mono hz.le (by linarith), fun 𝒰 _ ν _ C hC hc => ?_⟩
    refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (d4 𝒰 ν C hC hc)
  · obtain ⟨N₁, hN₁⟩ := hread κ hρ
    obtain ⟨N₂, hN₂⟩ := read_ratio.{0} κ hα hα1 one_pos hρ hx
    refine ⟨max N₁ N₂, fun b hb h w all hN hr => ?_⟩
    obtain ⟨-, near, -, -, -, d6, d7⟩ := hD b hb
    have hb1 : N₁ ≤ b := (le_max_left _ _).trans hN
    have hb2 : N₂ ≤ b := (le_max_right _ _).trans hN
    have sH : (1 : ℝ) ^ 2 ≤ (D b hb).hard.cv.s2 (D b hb).hard.P := by rw [one_pow]; exact near.s2H_ge
    have sE : (1 : ℝ) ^ 2 ≤ (D b hb).easy.cv.s2 (D b hb).easy.P := by rw [one_pow]; exact near.s2E_ge
    have g1 := hN₁ (D b hb).hard h w all (D b hb).hard.riskAll hb1 hr sH (D b hb).hard.gap_integrable (g0 d6).2.1
    have g2 := hN₁ (D b hb).easy h w all (D b hb).easy.riskAll hb1 hr sE (D b hb).easy.gap_integrable (g0 d7).2.1
    obtain ⟨-, w1, w2⟩ := hN₂ (D b hb).easy h w all hb2 hr sE
    obtain ⟨u1, u2⟩ := usual_true near hx h2x1 h2x hx1
    have hz2 : 0 ≤ 2 * zq (α / 2) := by positivity
    refine ⟨g1, g2, le_trans (ENNReal.ofReal_le_ofReal ?_) w1, w2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · have := mul_le_mul_of_nonneg_left u1 hz2
      calc _ = 2 * zq (α / 2) * ((1 - ε) * √((D b hb).dE / (D b hb).easy.n)) := by ring
        _ ≤ 2 * zq (α / 2) * ((1 - x) * √((D b hb).s2E / (D b hb).easy.n)) := this
        _ = (1 - x) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n)) := by ring
    · have := mul_le_mul_of_nonneg_left u2 hz2
      calc (1 + x) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n))
          = 2 * zq (α / 2) * ((1 + x) * √((D b hb).s2E / (D b hb).easy.n)) := by ring
        _ ≤ 2 * zq (α / 2) * ((1 + ε) * √((D b hb).dE / (D b hb).easy.n)) := this
        _ = _ := by ring
  · obtain ⟨N, hN⟩ := hfix κ
    refine ⟨N, fun b hb hNb => ?_⟩
    obtain ⟨-, near, -, -, -, d6, d7⟩ := hD b hb
    have sH : (1 : ℝ) ^ 2 ≤ (D b hb).hard.cv.s2 (D b hb).hard.P := by rw [one_pow]; exact near.s2H_ge
    have sE : (1 : ℝ) ^ 2 ≤ (D b hb).easy.cv.s2 (D b hb).easy.P := by rw [one_pow]; exact near.s2E_ge
    obtain ⟨V, hV⟩ : ∃ V, V = max (D b hb).s2H (D b hb).s2E := ⟨_, rfl⟩
    have v1 : (D b hb).s2H ≤ V := hV ▸ le_max_left _ _
    have v2 : (D b hb).s2E ≤ V := hV ▸ le_max_right _ _
    have v3 : V ≤ 1 + cKT K T + x := by
      have hc := cKT_nonneg hK T
      rw [hV]; exact max_le (by linarith [(abs_le.1 near.s2H).2]) (by linarith [(abs_le.1 near.s2E).2])
    have hn := (D b hb).easy.n_pos
    refine ⟨_, _, measurable_fixLo _, measurable_fixHi _,
      hN (D b hb).hard (D b hb).hard.riskAll hNb sH (D b hb).hard.measurable_riskAll (D b hb).hard.gap_integrable (g0 d6).2.2 V v1 Unit
        (Measure.dirac ()),
      hN (D b hb).easy (D b hb).easy.riskAll hNb sE (D b hb).easy.measurable_riskAll (D b hb).easy.gap_integrable (g0 d7).2.2 V v2 Unit
        (Measure.dirac ()), ?_⟩
    refine (tableWidth_fix (D b hb).easy (Measure.dirac ()) _).le.trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 := (hx2' V (D b hb).dE v3 (by linarith [(abs_le.1 near.dE).1])).trans
      (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1] : √(1 + cKT K T) + min ε 1 ≤ √(1 + cKT K T) + ε) (Real.sqrt_nonneg _))
    have en : (D b hb).hard.n = (D b hb).easy.n := rfl
    rw [en, Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
    have h5 : 0 ≤ 2 * zq (α / 2) / √((D b hb).easy.n) := by positivity
    calc 2 * ((1 + x) * (zq (α / 2) * (√V / √((D b hb).easy.n)))) = 2 * zq (α / 2) / √((D b hb).easy.n) * ((1 + x) * √V) := by ring
      _ ≤ 2 * zq (α / 2) / √((D b hb).easy.n) * ((√(1 + cKT K T) + ε) * √((D b hb).dE)) := mul_le_mul_of_nonneg_left h4 h5
      _ = _ := by ring

/-- The deployed model of a `Duo` really is full-batch gradient descent on the whole sample: weight `1/n` on every point, at every step. -/
theorem Duo.allWt_eq {κ : Const} {b : ℕ} (D : Duo κ b) (t : ℕ) (s : Pt κ.K b) : D.S.allWt t s = ((κ.K : ℝ) * b)⁻¹ :=
  D.S.allWt_fullBatch κ.two_le_K D.fullBatch t s

/-- The rule of a `Duo` is balanced, so its deployed model does not depend on a choice of fold. -/
theorem Duo.balanced {κ : Const} {b : ℕ} (D : Duo κ b) : D.hard.Balanced ∧ D.easy.Balanced :=
  ⟨D.hard.balanced_fullBatch D.sameInit D.fullBatch, D.easy.balanced_fullBatch D.sameInit D.fullBatch⟩

/-- **The deployed model of a `Duo` is trained by gradient descent on the average loss of all `n = K b` points**: one step is
`θ ← θ - lr · (1/n) ∑ₛ ∇θ trainLoss (x s) (read (x s) θ)`. -/
theorem Duo.deployed_step {κ : Const} {b : ℕ} (D : Duo κ b) (θ₀ : D.Θ) (x : Pt κ.K b → D.Z) (t : ℕ) :
    (D.S.wrun D.S.allWt θ₀ x (t + 1)).1 = (D.S.wrun D.S.allWt θ₀ x t).1
      - D.S.lr t • ((κ.K : ℝ) * b)⁻¹ • ∑ s, D.S.psi (x s) (D.S.wrun D.S.allWt θ₀ x t).1 := by
  have h1 := D.noMomentum t
  obtain ⟨h2, h3⟩ := D.noDecay t
  simp only [GDSpec.wrun, GDSpec.stp, h1, h2, h3, D.allWt_eq, zero_smul, zero_add, one_smul, sub_zero, Finset.smul_sum,
    Finset.sum_const_zero]

end PolyPrice
