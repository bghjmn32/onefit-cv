import PubRecord.ReadIntegrable
import CVNet.SourceWindow
import CVNet.Width.FromL1
/-! # Width of the interval read from two records, relative to the ideal width, in mean

* `readOK_nonempty`: for `0 < ρ < 1/2` and all large `b` there are admissible designs, `b ^ ρ ≤ h ≤ b ^ (1 - ρ)`, with pair weight `1`;
* `record_width_ratio`: the mean of `|width / ideal width - 1|` tends to zero, uniformly over all pairs of runs whose difference has standardised variance at least `σ²`. The ideal width is `2 z_{α/2} √(s²/n)` with the
  true variance `s²` of `√n ((R̂¹ - R̂²) - (R̄¹ - R̄²))`. This is stronger than the one-sided bound on the mean width in `record_reading`;
* `board_width_ratio`: the same for every compared pair of a leaderboard. -/
open MeasureTheory ProbabilityTheory Finset

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u

/-- For `0 < ρ < 1/2` the admissible designs of `record_reading` exist for all large `b`; the pair weight `w = 1` is always admissible. -/
theorem readOK_nonempty {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) : ∃ N : ℕ, ∀ b : ℕ, N ≤ b → ∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ ReadOK ρ b h 1 := by
  obtain ⟨N, hN⟩ := source_window_nonempty hρ hρ2
  refine ⟨N, fun b hb => ?_⟩
  obtain ⟨h, h1, h2, h3, h4⟩ := hN b hb
  refine ⟨h, h1, h2, h3, h4, ?_⟩
  rw [sub_self, abs_zero]
  positivity

/-- **The interval read from two records has the ideal width, in mean.** For two tables of constants, `σ > 0`, `ρ > 0` and `η > 0` there is `N` such that for all pairs of runs with `b ≥ N`, every design with `b ^ ρ ≤ h ≤ b ^ (1 - ρ)` and
standardised variance of the difference at least `σ²`: for every design and every assignment of signs `|width / ideal width - 1|` is integrable, and its mean over data, design and signs is at most `η`. -/
theorem record_width_ratio (κ₁ κ₂ : Const) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (J : Duel.{u} κ₁ κ₂) (h : ℕ) (w : ℝ) (all : Bool), N ≤ J.b → ReadOK ρ J.b h w → σ ^ 2 ≤ J.diff.s2 J.P →
      (∀ a ∈ srcs κ₁.K J.b h, ∀ e : Pt κ₁.K J.b → Bool,
        Integrable (fun x => |2 * (recA J w all a e x).half (recB J w all a e x) h (zq (α / 2)) / (2 * zq (α / 2) * √(J.diff.s2 J.P / J.n)) - 1|) J.law) ∧
      srcMean h (fun a => signMean fun e =>
        ∫ x, |2 * (recA J w all a e x).half (recB J w all a e x) h (zq (α / 2)) / (2 * zq (α / 2) * √(J.diff.s2 J.P / J.n)) - 1| ∂J.law) ≤ η := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hσ2 : 0 < σ ^ 2 := by positivity
  obtain ⟨N, hN⟩ := read_L1.{u} (κ₁.duel κ₂) hρ (t := η * σ ^ 2) (by positivity)
  refine ⟨N, fun J h w all hb hr hs => ?_⟩
  obtain ⟨hh, hhb⟩ := hr.range hρ (le_trans one_le_two J.two_le_b)
  have hS : 0 < J.diff.s2 J.P := lt_of_lt_of_le hσ2 hs
  have hn : 0 < J.n := J.n_pos
  have hn' : 0 < √J.n := Real.sqrt_pos.2 hn
  have e1 : ∀ a e x, 2 * (recA J w all a e x).half (recB J w all a e x) h (zq (α / 2)) / (2 * zq (α / 2) * √(J.diff.s2 J.P / J.n))
      = √((recA J w all a e x).var (recB J w all a e x) h) / √(J.diff.s2 J.P) := fun a e x => by
    have h2 : (recA J w all a e x).half (recB J w all a e x) h (zq (α / 2)) = zq (α / 2) * √((recA J w all a e x).var (recB J w all a e x) h / J.n) := rfl
    have hS' : 0 < √(J.diff.s2 J.P) := Real.sqrt_pos.2 hS
    rw [h2, Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
    field_simp
  have key : ∀ a ∈ srcs κ₁.K J.b h, ∀ e : Pt κ₁.K J.b → Bool,
      Integrable (fun x => |√((recA J w all a e x).var (recB J w all a e x) h) / √(J.diff.s2 J.P) - 1|) J.law ∧
      ∫ x, |√((recA J w all a e x).var (recB J w all a e x) h) / √(J.diff.s2 J.P) - 1| ∂J.law
        ≤ (∫ x, |(recA J w all a e x).var (recB J w all a e x) h - J.diff.s2 J.P| ∂J.law) * (σ ^ 2)⁻¹ := fun a ha e => by
    obtain ⟨h2, h3⟩ := wid_width_of_L1 (record_var_integrable J all hh hhb hr.2.2 ha e) hS
    refine ⟨h2, h3.trans ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hσ2 hs) (integral_nonneg fun x => abs_nonneg _)
  simp only [e1]
  refine ⟨fun a ha e => (key a ha e).1, ?_⟩
  have h2 : srcMean h (fun a => signMean fun e => ∫ x, |(recA J w all a e x).var (recB J w all a e x) h - J.diff.s2 J.P| ∂J.law) ≤ η * σ ^ 2 := by
    refine le_trans (le_of_eq ?_) (hN J.toInstDiff h w all hb hr)
    refine congrArg (srcMean h) (funext fun a => congrArg signMean (funext fun e => ?_))
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show |_ - _| = |_ - _|
    rw [vtr_diff J h w all a e x, s2_toInstDiff J]
  refine (dsg_srcMean_mono fun a ha => dsg_signMean_mono fun e => (key a ha e).2).trans ?_
  have h3 : ∀ a, signMean (fun e : Pt κ₁.K J.b → Bool => (∫ x, |(recA J w all a e x).var (recB J w all a e x) h - J.diff.s2 J.P| ∂J.law) * (σ ^ 2)⁻¹)
      = signMean (fun e => ∫ x, |(recA J w all a e x).var (recB J w all a e x) h - J.diff.s2 J.P| ∂J.law) * (σ ^ 2)⁻¹ := fun a => dsg_signMean_mul_const _ _
  simp only [h3]
  rw [dsg_srcMean_mul_const]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp

/-- **Leaderboard: every interval has the ideal width, in mean.** `Q` is the finite set of compared pairs, fixed in advance, and the intervals use the quantile `z_{α/(2|Q|)}`. For all large `b`, every admissible design and every board whose compared
differences have standardised variance at least `σ²`: for every compared pair `|width / ideal width - 1|` is integrable, and its mean over data, design and signs is at most `η`. -/
theorem board_width_ratio (κ : Const) {M : ℕ} (T : Fin M → ℕ) (Q : Finset (Fin M × Fin M)) (hne : Q.Nonempty) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (B : Board.{u} κ T) (h : ℕ) (w : ℝ) (all : Bool), N ≤ B.b → ReadOK ρ B.b h w → (∀ q ∈ Q, σ ^ 2 ≤ B.s2 q.1 q.2) → ∀ q ∈ Q,
      (∀ a ∈ srcs κ.K B.b h, ∀ e : Pt κ.K B.b → Bool, Integrable (fun x => |2 * (B.record w all a e x q.1).half (B.record w all a e x q.2) h (zq (α / (2 * Q.card)))
          / (2 * zq (α / (2 * Q.card)) * √(B.s2 q.1 q.2 / B.n)) - 1|) (sampleLaw κ.K B.b B.P)) ∧
      srcMean h (fun a => signMean fun e => ∫ x, |2 * (B.record w all a e x q.1).half (B.record w all a e x q.2) h (zq (α / (2 * Q.card)))
          / (2 * zq (α / (2 * Q.card)) * √(B.s2 q.1 q.2 / B.n)) - 1| ∂sampleLaw κ.K B.b B.P) ≤ η := by
  have hc : (1 : ℝ) ≤ Q.card := by exact_mod_cast hne.card_pos
  have hc0 : (0 : ℝ) < Q.card := by linarith
  have hα0 : 0 < α / Q.card := by positivity
  have hα1 : α / Q.card < 1 := (div_le_self h0.le hc).trans_lt h1
  have hz : zq (α / Q.card / 2) = zq (α / (2 * Q.card)) := by congr 1; rw [div_div, mul_comm]
  choose N hN using fun q : Fin M × Fin M => record_width_ratio.{u} (κ.steps (T q.1)) (κ.steps (T q.2)) hα0 hα1 hσ hρ hη
  refine ⟨Q.sup N, fun B h w all hb hr hs q hq => ?_⟩
  have key := hN q (B.duel q.1 q.2) h w all ((Finset.le_sup hq).trans hb) hr (hs q hq)
  simp only [hz] at key
  exact key

end PubRecord
