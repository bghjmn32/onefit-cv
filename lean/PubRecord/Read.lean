import PubRecord.Rec
import PolyPrice.ReadSide
/-! # Two public records suffice for the difference of two runs -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂)

/-- Probability that the interval `(R̂¹ - R̂²) ± z√(V̂/n)`, computed from two public records,
covers `R̄¹ - R̄²`, averaged over the data, the draw of `h` sources per fold and the signs. -/
noncomputable def recCover (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : ℝ :=
  srcMean h fun a => signMean fun e => J.law.real
    {x | (recA J w all a e x).mean (recB J w all a e x) - (recA J w all a e x).half (recB J w all a e x) h z ≤ gap J x ∧
      gap J x ≤ (recA J w all a e x).mean (recB J w all a e x) + (recA J w all a e x).half (recB J w all a e x) h z}

/-- Expected width of the same interval, with values in `[0, ∞]`. -/
noncomputable def recWidth (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : ℝ≥0∞ :=
  (∑ a ∈ srcs κ₁.K J.b h, ∑ e : Pt κ₁.K J.b → Bool,
      ∫⁻ x, ENNReal.ofReal (2 * (recA J w all a e x).half (recB J w all a e x) h z) ∂J.law)
    / ((srcs κ₁.K J.b h).card * 2 ^ (κ₁.K * J.b))

/-- Mean distance between the variance estimate read from the two records and a number `s`, with
values in `[0, ∞]`. -/
noncomputable def recErr (h : ℕ) (w : ℝ) (all : Bool) (s : ℝ) : ℝ≥0∞ :=
  (∑ a ∈ srcs κ₁.K J.b h, ∑ e : Pt κ₁.K J.b → Bool,
      ∫⁻ x, ENNReal.ofReal |(recA J w all a e x).var (recB J w all a e x) h - s| ∂J.law)
    / ((srcs κ₁.K J.b h).card * 2 ^ (κ₁.K * J.b))

lemma half_eq (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) (a : Fin κ₁.K → Finset (Fin J.b)) (e : Pt κ₁.K J.b → Bool) (x : Pt κ₁.K J.b → J.Z) :
    (recA J w all a e x).half (recB J w all a e x) h z = z * √(J.toInstDiff.Vtr h w all a e x / J.toInstDiff.n) := by
  rw [vtr_diff J h w all a e x]; rfl

theorem recCover_eq (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : recCover J h w all z = readCover J.toInstDiff h w all z := by
  refine congrArg (srcMean h) (funext fun a => congrArg signMean (funext fun e => ?_))
  refine congrArg J.law.real (Set.ext fun x => ?_)
  show (_ ≤ _ ∧ _ ≤ _) ↔ (_ ≤ _ ∧ _ ≤ _)
  rw [half_eq J h w all z a e x, ← rhat_diff J w all a e x, ← rbar_diff J x]

theorem recWidth_eq (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : recWidth J h w all z = readWidth J.toInstDiff h w all z := by
  refine congrArg (· / ((srcs κ₁.K J.b h).card * 2 ^ (κ₁.K * J.b) : ℝ≥0∞)) ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun e _ => lintegral_congr fun x => ?_
  rw [half_eq J h w all z a e x]

theorem recErr_eq (h : ℕ) (w : ℝ) (all : Bool) (s : ℝ) : recErr J h w all s = readErr J.toInstDiff h w all s := by
  refine congrArg (· / ((srcs κ₁.K J.b h).card * 2 ^ (κ₁.K * J.b) : ℝ≥0∞)) ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun e _ => lintegral_congr fun x => ?_
  rw [vtr_diff J h w all a e x]

theorem n_toInstDiff : J.toInstDiff.n = J.n := rfl
theorem b_toInstDiff : J.toInstDiff.b = J.b := rfl
end

theorem record_reading (κ₁ κ₂ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (J : Duel.{u} κ₁ κ₂) (h : ℕ) (w : ℝ) (all : Bool), 1 ≤ h → h ≤ J.b → |w - 1| ≤ 2 * h / J.b →
      srcMean h (fun a => signMean fun e =>
          ∫ x, |(recA J w all a e x).var (recB J w all a e x) h - J.diff.s2 J.P| ∂J.law)
        ≤ C * J.n ^ ε * (√((h : ℝ) / J.b) + 1 / √(h : ℝ))) ∧
    (∀ α : ℝ, 0 < α → α < 1 → ∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (J : Duel.{u} κ₁ κ₂) (h : ℕ) (w : ℝ) (all : Bool), N ≤ J.b → ReadOK ρ J.b h w → σ ^ 2 ≤ J.diff.s2 J.P →
        |recCover J h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
        recWidth J h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(J.diff.s2 J.P / J.n)))) := by
  constructor
  · intro ε hε
    obtain ⟨C, hC⟩ := (trace_reading.{u} (κ₁.duel κ₂)).1 ε hε
    refine ⟨C, fun J h w all hh hhb hw => ?_⟩
    refine le_trans (le_of_eq ?_) (hC J.toInstDiff h w all hh hhb hw)
    refine congrArg (srcMean h) (funext fun a => congrArg signMean (funext fun e => ?_))
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show |_ - _| = |_ - _|
    rw [vtr_diff J h w all a e x, s2_toInstDiff J]
  · intro α h0 h1 σ hσ ρ hρ η hη
    have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
    obtain ⟨N₁, h1⟩ := read_cover.{u} (κ₁.duel κ₂) h0 h1 hσ hρ hη
    obtain ⟨N₂, h2⟩ := read_width.{u} (κ₁.duel κ₂) hz hσ hρ hη
    refine ⟨max N₁ N₂, fun J h w all hb hr hs => ?_⟩
    have hs' : σ ^ 2 ≤ J.toInstDiff.cv.s2 J.toInstDiff.P := by rw [s2_toInstDiff]; exact hs
    refine ⟨?_, ?_⟩
    · rw [recCover_eq]; exact h1 J.toInstDiff h w all ((le_max_left _ _).trans hb) hr hs'
    · rw [recWidth_eq, ← s2_toInstDiff J]; exact h2 J.toInstDiff h w all ((le_max_right _ _).trans hb) hr hs'

theorem record_err (κ₁ κ₂ : Const) {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (ht : 0 < t) :
    ∃ N : ℕ, ∀ (J : Duel.{u} κ₁ κ₂) (h : ℕ) (w : ℝ) (all : Bool), N ≤ J.b → ReadOK ρ J.b h w → ∀ s : ℝ, |J.diff.s2 J.P - s| ≤ t →
      recErr J h w all s ≤ ENNReal.ofReal (2 * t) := by
  obtain ⟨N, h⟩ := read_err.{u} (κ₁.duel κ₂) hρ ht
  refine ⟨N, fun J h' w all hb hr s hs => ?_⟩
  rw [recErr_eq]
  exact h J.toInstDiff h' w all hb hr s (by rw [s2_toInstDiff]; exact hs)

end PubRecord
