import PubRecord.Board
/-! # Two published records, with the integrability of every integrand in the conclusion

`record_reading` and `board_reading` bound means of `|V̂ - s²|`. Here the same bounds are stated together with the facts that make them bounds on actual expectations:
for every design `a` of `h` sources per fold and every assignment `e` of signs, the variance estimate read from two records is integrable, the coverage event is
measurable, and the width of the interval is integrable.

* `record_var_integrable`, `record_half_integrable`: the two integrability facts, for every pair of runs;
* `record_reading_integrable`: two records;
* `board_reading_integrable`: a leaderboard, all comparisons at the same time. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) {h : ℕ} {w : ℝ} (all : Bool)

/-- The variance estimate read from the two records is integrable: every `b ≥ 2`, `1 ≤ h ≤ b`, every design with `h` sources per fold, every assignment of signs, every pair weight
`|w - 1| ≤ 2 h / b`. -/
theorem record_var_integrable (hh : 1 ≤ h) (hhb : h ≤ J.b) (hw : |w - 1| ≤ 2 * h / J.b) {a : Fin κ₁.K → Finset (Fin J.b)}
    (ha : a ∈ srcs κ₁.K J.b h) (e : Pt κ₁.K J.b → Bool) :
    Integrable (fun x => (recA J w all a e x).var (recB J w all a e x) h) J.law := by
  have h1 := (Pooled.am_Vtr J.toInstDiff ⟨h, a, w, all, hh, hhb, Pooled.mem_srcs.1 ha, hw⟩ e).integrable
  exact h1.congr (ae_of_all _ fun x => vtr_diff J h w all a e x)

/-- The half width `z √(V̂/n)` of the interval read from the two records is integrable. -/
theorem record_half_integrable (hh : 1 ≤ h) (hhb : h ≤ J.b) (hw : |w - 1| ≤ 2 * h / J.b) {a : Fin κ₁.K → Finset (Fin J.b)}
    (ha : a ∈ srcs κ₁.K J.b h) (e : Pt κ₁.K J.b → Bool) (z : ℝ) :
    Integrable (fun x => (recA J w all a e x).half (recB J w all a e x) h z) J.law := by
  have h1 := record_var_integrable J all hh hhb hw ha e
  have h2 := h1.div_const ((κ₁.K : ℝ) * J.b)
  have h3 : Integrable (fun x => √((recA J w all a e x).var (recB J w all a e x) h / ((κ₁.K : ℝ) * J.b))) J.law := by
    refine ((integrable_const (1 : ℝ)).add h2.abs).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable h2.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨by have := abs_nonneg ((recA J w all a e x).var (recB J w all a e x) h / ((κ₁.K : ℝ) * J.b)); show (0 : ℝ) ≤ 1 + |(recA J w all a e x).var (recB J w all a e x) h / ((κ₁.K : ℝ) * J.b)|; linarith, ?_⟩
    show _ ≤ (1 + |(recA J w all a e x).var (recB J w all a e x) h / ((κ₁.K : ℝ) * J.b)|) ^ 2
    have h4 := le_abs_self ((recA J w all a e x).var (recB J w all a e x) h / ((κ₁.K : ℝ) * J.b))
    have h5 := abs_nonneg ((recA J w all a e x).var (recB J w all a e x) h / ((κ₁.K : ℝ) * J.b))
    nlinarith
  exact h3.const_mul z

end

/-- **Two published records suffice; every expectation in the statement is that of an integrable function.** For two tables of constants `κ₁`, `κ₂`, uniformly over all pairs `J` of runs
on the same data and folds:

(1) for `1 ≤ h ≤ b` sources per fold and a pair weight `|w - 1| ≤ 2 h / b`, each `|V̂ - s²|` is integrable, and its mean over the data, the design and the signs is at most `C n^ε (√(h/b) + 1/√h)`; `C ≥ 0`;
(2) for an admissible design (`ReadOK`: `b^ρ ≤ h ≤ b^{1-ρ}` and the same condition on `w`) and variance of the difference at least `σ²`: each coverage event is measurable and each interval width is integrable; the interval
  `(R̂¹ - R̂²) ± z_{α/2} √(V̂/n)` covers `R̄¹ - R̄²` with probability within `η` of `1 - α`, and its mean width is at most `(1+η)` times `2 z_{α/2} √(s²/n)`. -/
theorem record_reading_integrable (κ₁ κ₂ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Duel.{u} κ₁ κ₂) (h : ℕ) (w : ℝ) (all : Bool), 1 ≤ h → h ≤ J.b → |w - 1| ≤ 2 * h / J.b →
      (∀ a ∈ srcs κ₁.K J.b h, ∀ e : Pt κ₁.K J.b → Bool,
        Integrable (fun x => |(recA J w all a e x).var (recB J w all a e x) h - J.diff.s2 J.P|) J.law) ∧
      srcMean h (fun a => signMean fun e =>
          ∫ x, |(recA J w all a e x).var (recB J w all a e x) h - J.diff.s2 J.P| ∂J.law)
        ≤ C * J.n ^ ε * (√((h : ℝ) / J.b) + 1 / √(h : ℝ))) ∧
    (∀ α : ℝ, 0 < α → α < 1 → ∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (J : Duel.{u} κ₁ κ₂) (h : ℕ) (w : ℝ) (all : Bool), N ≤ J.b → ReadOK ρ J.b h w → σ ^ 2 ≤ J.diff.s2 J.P →
        (∀ a ∈ srcs κ₁.K J.b h, ∀ e : Pt κ₁.K J.b → Bool,
          MeasurableSet {x | (recA J w all a e x).mean (recB J w all a e x) - (recA J w all a e x).half (recB J w all a e x) h (zq (α / 2)) ≤ gap J x ∧
            gap J x ≤ (recA J w all a e x).mean (recB J w all a e x) + (recA J w all a e x).half (recB J w all a e x) h (zq (α / 2))} ∧
          Integrable (fun x => 2 * (recA J w all a e x).half (recB J w all a e x) h (zq (α / 2))) J.law) ∧
        |recCover J h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
        recWidth J h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(J.diff.s2 J.P / J.n)))) := by
  constructor
  · intro ε hε
    obtain ⟨C, hC⟩ := (record_reading.{u} κ₁ κ₂).1 ε hε
    refine ⟨max C 0, le_max_right _ _, fun J h w all hh hhb hw => ⟨fun a ha e => ?_, (hC J h w all hh hhb hw).trans ?_⟩⟩
    · exact ((record_var_integrable J all hh hhb hw ha e).sub (integrable_const _)).abs
    · have hn : 0 ≤ J.n ^ ε := by exact Real.rpow_nonneg J.n_pos.le _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn) (by positivity)
  · intro α h0 h1 σ hσ ρ hρ η hη
    obtain ⟨N, hN⟩ := (record_reading.{u} κ₁ κ₂).2 α h0 h1 σ hσ ρ hρ η hη
    refine ⟨N, fun J h w all hb hr hs => ⟨fun a ha e => ⟨measurableSet_hit J h w all _ a e, ?_⟩, hN J h w all hb hr hs⟩⟩
    obtain ⟨hh, hhb⟩ := hr.range hρ (le_trans one_le_two J.two_le_b)
    exact (record_half_integrable J all hh hhb hr.2.2 ha e _).const_mul 2

/-- **A leaderboard; every expectation in the statement is that of an integrable function.** The statement of `board_reading` with, for every compared pair, every design and every
assignment of signs: `|V̂ - s²|` integrable in part (1); measurable coverage event and integrable width in part (2). -/
theorem board_reading_integrable (κ : Const) {M : ℕ} (T : Fin M → ℕ) (Q : Finset (Fin M × Fin M)) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Board.{u} κ T) (h : ℕ) (w : ℝ) (all : Bool), 1 ≤ h → h ≤ B.b → |w - 1| ≤ 2 * h / B.b →
      (∀ q ∈ Q, ∀ a ∈ srcs κ.K B.b h, ∀ e : Pt κ.K B.b → Bool,
        Integrable (fun x => |(B.record w all a e x q.1).var (B.record w all a e x q.2) h - B.s2 q.1 q.2|) (sampleLaw κ.K B.b B.P)) ∧
      ∑ q ∈ Q, srcMean h (fun a => signMean fun e =>
          ∫ x, |(B.record w all a e x q.1).var (B.record w all a e x q.2) h - B.s2 q.1 q.2| ∂sampleLaw κ.K B.b B.P)
        ≤ C * B.n ^ ε * (√((h : ℝ) / B.b) + 1 / √(h : ℝ))) ∧
    (Q.Nonempty → ∀ α : ℝ, 0 < α → α < 1 → ∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (B : Board.{u} κ T) (h : ℕ) (w : ℝ) (all : Bool), N ≤ B.b → ReadOK ρ B.b h w → (∀ q ∈ Q, σ ^ 2 ≤ B.s2 q.1 q.2) →
        (∀ a ∈ srcs κ.K B.b h, ∀ e : Pt κ.K B.b → Bool,
          MeasurableSet {x | ∀ q ∈ Q,
            (B.record w all a e x q.1).mean (B.record w all a e x q.2) - (B.record w all a e x q.1).half (B.record w all a e x q.2) h (zq (α / (2 * Q.card)))
                ≤ B.risk q.1 x - B.risk q.2 x ∧
              B.risk q.1 x - B.risk q.2 x
                ≤ (B.record w all a e x q.1).mean (B.record w all a e x q.2) + (B.record w all a e x q.1).half (B.record w all a e x q.2) h (zq (α / (2 * Q.card)))} ∧
          ∀ q ∈ Q, Integrable (fun x => 2 * (B.record w all a e x q.1).half (B.record w all a e x q.2) h (zq (α / (2 * Q.card)))) (sampleLaw κ.K B.b B.P)) ∧
        1 - α - η ≤ B.cover Q h w all (zq (α / (2 * Q.card))) ∧
        ∀ q ∈ Q, B.width q h w all (zq (α / (2 * Q.card)))
          ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / (2 * Q.card)) * √(B.s2 q.1 q.2 / B.n)))) := by
  constructor
  · intro ε hε
    obtain ⟨C, hC⟩ := (board_reading.{u} κ T Q).1 ε hε
    refine ⟨max C 0, le_max_right _ _, fun B h w all hh hhb hw => ⟨fun q _ a ha e => ?_, (hC B h w all hh hhb hw).trans ?_⟩⟩
    · exact ((record_var_integrable (B.duel q.1 q.2) all hh hhb hw ha e).sub (integrable_const _)).abs
    · have hn : 0 ≤ B.n ^ ε := by unfold Board.n; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hn) (by positivity)
  · intro hne α h0 h1 σ hσ ρ hρ η hη
    obtain ⟨N, hN⟩ := (board_reading.{u} κ T Q).2 hne α h0 h1 σ hσ ρ hρ η hη
    refine ⟨N, fun B h w all hb hr hs => ⟨fun a ha e => ⟨?_, fun q _ => ?_⟩, hN B h w all hb hr hs⟩⟩
    · let S : Fin M × Fin M → Set (Pt κ.K B.b → B.Z) := fun q => hit (B.duel q.1 q.2) h w all (zq (α / (2 * Q.card))) a e
      have hS : ∀ q, MeasurableSet (S q) := fun q => measurableSet_hit (B.duel q.1 q.2) h w all _ a e
      have e1 : {x | ∀ q ∈ Q,
            (B.record w all a e x q.1).mean (B.record w all a e x q.2) - (B.record w all a e x q.1).half (B.record w all a e x q.2) h (zq (α / (2 * Q.card)))
                ≤ B.risk q.1 x - B.risk q.2 x ∧
              B.risk q.1 x - B.risk q.2 x
                ≤ (B.record w all a e x q.1).mean (B.record w all a e x q.2) + (B.record w all a e x q.1).half (B.record w all a e x q.2) h (zq (α / (2 * Q.card)))}
          = ⋂ q ∈ Q, S q := by
        refine Set.ext fun x => ?_
        rw [Set.mem_iInter₂]
        exact Iff.rfl
      rw [e1]
      exact Finset.measurableSet_biInter Q fun q _ => hS q
    · obtain ⟨hh, hhb⟩ := hr.range hρ (le_trans one_le_two B.two_le_b)
      exact (record_half_integrable (B.duel q.1 q.2) all hh hhb hr.2.2 ha e _).const_mul 2

end PubRecord
