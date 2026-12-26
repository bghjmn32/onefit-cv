import Stein.LogScore

/-! # Ridge logistic regression: no table estimator is accurate, given a local lower bound -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open LogPair

theorem logit_gap_iff (lam : ℝ) (hlam : 0 < lam) (d : ℕ → ℕ) (hd : ∀ b, 0 < d b) :
    LiminfPos atTop (fun b => (RidgeLogistic.cv 2 b (hd b) lam hlam).sSq - 1/4) ↔
      LiminfPos atTop (fun b => crossMoment b (hd b) lam) := by
  constructor
  · rintro ⟨c,hc,he⟩
    refine ⟨c*4, by positivity, ?_⟩
    filter_upwards [he,eventually_gt_atTop 0] with b h hb
    rw [logit_formula _ _ hb] at h
    linarith
  · rintro ⟨c,hc,he⟩
    refine ⟨c/4,by positivity,?_⟩
    filter_upwards [he,eventually_gt_atTop 0] with b h hb
    rw [logit_formula _ _ hb]
    exact div_le_div_of_nonneg_right h (by norm_num)

theorem logit_black_box (lam : ℝ) (hlam : 0 < lam) (γ : ℝ) (hγ : 0 < γ)
    (d : ℕ → ℕ) (hd : ∀ b, 0 < d b) (hA5 : RatioA5 2 d γ)
    (u : ∀ b, Row (d b)) (hu : ∀ b, ‖u b‖ = 1)
    {Aux : ℕ → Type*} [∀ b, MeasurableSpace (Aux b)] (νaux : ∀ b, Measure (Aux b))
    [∀ b, IsProbabilityMeasure (νaux b)]
    (hc : ∃ c > 0, ∀ᶠ b in atTop, ∀ s ∈ box 2 b 1,
      c / (b:ℝ) ≤ (RidgeLogistic.cv 2 b (hd b) lam hlam).tableLaw.real (countIs s))
    (hm : LiminfPos atTop (fun b => crossMoment b (hd b) lam)) :
    let PF := fun b => Rule.fixed.cv 2 b (hd b) (u b) (hu b)
    let PL := fun b => RidgeLogistic.cv 2 b (hd b) lam hlam
    ∃ δ > 0, (∀ᶠ b in atTop, SharesMass (PF b).tableLaw (PL b).tableLaw δ) ∧
      ∃ g > 0, (∀ᶠ b in atTop, g ≤ (PL b).sSq - 1/4) ∧
      (∀ᶠ b in atTop, ∀ V : TableEstimator 2 b (Aux b),
        δ/2 ≤ max ((PF b).errProb (νaux b) V (PF b).sSq (g/2))
          ((PL b).errProb (νaux b) V (PL b).sSq (g/2))) ∧
      ∀ V : ∀ b, TableEstimator 2 b (Aux b),
        ¬ ((∀ ε > 0, Tendsto (fun b => (PF b).errProb (νaux b) (V b) (PF b).sSq ε) atTop (𝓝 0)) ∧
           (∀ ε > 0, Tendsto (fun b => (PL b).errProb (νaux b) (V b) (PL b).sSq ε) atTop (𝓝 0))) := by
  intro PF PL
  obtain ⟨δ,hδ,hs⟩ := item5_sharedMass_of_counts lam hlam d hd u hu hc
  obtain ⟨g,hg,hgap⟩ := (logit_gap_iff lam hlam d hd).mpr hm
  refine ⟨δ,hδ,hs,g,hg,hgap,?_,?_⟩
  · filter_upwards [hs,item5_lower lam hlam γ hγ d hd hA5 u hu νaux g hg hgap] with b ht he
    intro V
    have hh := tvN00_le_one_sub_of_sharesMass ht
    exact le_trans (div_le_div_of_nonneg_right (by linarith) (by norm_num)) (he V)
  · have hh : ∀ᶠ b in atTop, g ≤ |(PL b).sSq - (PF b).sSq| := by
      filter_upwards [hgap,eventually_gt_atTop 0] with b h hb
      have he : (PF b).sSq = 1/4 := fixed_sSq le_rfl hb (hd b) (u b) (hu b)
      rw [he]; exact h.trans (le_abs_self _)
    exact item3_not_consistent (K:=2) PF PL νaux hδ hs hg hh
end CVBasics.Statements.Section02
