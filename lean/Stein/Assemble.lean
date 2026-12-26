import Stein.VarianceLimit

/-! # Statements 2 and 4 on moment rules, from limits on the grid of error counts -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open Histogram
theorem item2_local_of_grid (K : ℕ) (hK : 2 ≤ K) (γ : ℝ) (hγ : 0 < γ) (q : ℝ → ℝ) (ρ : Rule)
    (hρ : ρ.Valid γ q) (d : ℕ → ℕ) (hd : ∀ b, 0 < d b) (_hA5 : RatioA5 K d γ)
    (u : ∀ b, Row (d b)) (hu : ∀ b, ‖u b‖ = 1)
    (hl : LocalApprox K (fun b => ρ.toMoment (hd b) (u b) (hu b)) (ρ.H K γ q)) :
    let P := fun b => ρ.cv K b (hd b) (u b) (hu b)
    let Γ := GammaH K (ρ.H K γ q)
    -- `sup_{s∈{0,…,b}^k} |b^{k/2} P(S=s) − g_Γ(x_s)| → 0`
    Tendsto (fun b => ⨆ s : Fin K → Fin (b + 1),
      |(b : ℝ) ^ ((K : ℝ) / 2) * (P b).tableLaw.real (countIs fun t => (s t : ℕ)) -
        gaussDens Γ (xs b fun t => ((s t : ℕ) : ℝ))|) atTop (𝓝 0) ∧
    -- `x_S ⇒ N_k(0, Γ)`
    ConvDistGaussian atTop (fun b => (P b).law)
      (fun b ω => WithLp.toLp 2 (xs b fun t => foldCount ((P b).lossTable ω) t)) 0 Γ ∧
    -- `W_n → W = 1/4 + H/(2π)`
    Tendsto (fun b => (P b).sSq) atTop (𝓝 (1 / 4 + ρ.H K γ q / (2 * Real.pi))) ∧
    (∀ C > 0, Tendsto (fun b => ⨆ s : {s : Fin K → Fin (b + 1) //
        ∀ t, |((s t : ℕ) : ℝ) - b / 2| ≤ C * Real.sqrt b},
      |(b : ℝ) ^ ((K : ℝ) / 2) * (P b).tableLaw.real (countIs fun t => (s.1 t : ℕ)) /
        gaussDens Γ (xs b fun t => ((s.1 t : ℕ) : ℝ)) - 1|) atTop (𝓝 0)) := by
  intro P Γ
  let r := fun b => ρ.toMoment (hd b) (u b) (hu b)
  have h₀ := rule_nonneg hK hγ hρ
  have h₁ := H_bounds hK hγ hρ
  exact ⟨hl,weak_of_local r hK h₀ h₁ hl,variance_of_local r hK h₀ h₁ hl,
    relative_of_local hK h₁
      (fun b s => height K b * pm (r b) (Measure.dirac ()) s) hl⟩

theorem item4_of_grid (K : ℕ) (hK : 2 ≤ K) (lam : ℝ) (hlam : 0 < lam) (γ : ℝ) (hγ : 0 < γ)
    (ς₀ ς₁ : ℝ) (h₀ : 0 < ς₀) (h₁ : 0 < ς₁) (hne : ς₀ ≠ ς₁) (q₀ q₁ : ℝ)
    (hq₀ : IsQRoot γ (lam / ς₀) q₀) (hq₁ : IsQRoot γ (lam / ς₁) q₁)
    (d : ℕ → ℕ) (hd : ∀ b, 0 < d b) (hA5 : RatioA5 K d γ)
    {Aux : ℕ → Type*} [∀ b, MeasurableSpace (Aux b)] (νaux : ∀ b, Measure (Aux b))
    [∀ b, IsProbabilityMeasure (νaux b)]
    (hl₀ : LocalApprox K (fun b => MomentRule.ridgeLS (hd b) (lam/ς₀)) (Hlam K γ q₀))
    (hl₁ : LocalApprox K (fun b => MomentRule.ridgeLS (hd b) (lam/ς₁)) (Hlam K γ q₁)) :
    let P₀ := fun b => lsScaled K b (hd b) lam ς₀
    let P₁ := fun b => lsScaled K b (hd b) lam ς₁
    let W₀ := 1 / 4 + Hlam K γ q₀ / (2 * Real.pi)
    let W₁ := 1 / 4 + Hlam K γ q₁ / (2 * Real.pi)
    Tendsto (fun b => (P₀ b).sSq) atTop (𝓝 W₀) ∧ Tendsto (fun b => (P₁ b).sSq) atTop (𝓝 W₁) ∧
    W₀ ≠ W₁ ∧
    ∃ δ > 0, (∀ᶠ b in atTop, SharesMass (P₀ b).tableLaw (P₁ b).tableLaw δ) ∧
      ∀ᶠ b in atTop, ∀ V : TableEstimator K b (Aux b),
        δ / 2 ≤ max ((P₀ b).errProb (νaux b) V (P₀ b).sSq (|W₁ - W₀| / 4))
                    ((P₁ b).errProb (νaux b) V (P₁ b).sSq (|W₁ - W₀| / 4)) := by
  have ht (w x : ℝ) (hw : 0 < w) (hx : IsQRoot γ (lam/w) x)
      (hl : LocalApprox K (fun b => MomentRule.ridgeLS (hd b) (lam/w)) (Hlam K γ x)) :
      Tendsto (fun b => (lsStd K b (hd b) (lam/w)).sSq) atTop
        (𝓝 (1/4 + Hlam K γ x / (2 * Real.pi))) := by
    have hr : (Rule.ridge (lam/w)).Valid γ (fun _ => x) := ⟨div_pos hlam hw,hx⟩
    exact variance_of_local _ hK (rule_nonneg hK hγ hr) (H_bounds hK hγ hr) hl
  exact item4_of_standard_limits K hK lam hlam γ hγ ς₀ ς₁ h₀ h₁ hne q₀ q₁ hq₀ hq₁ d hd hA5
    νaux (ht ς₀ q₀ h₀ hq₀ hl₀) (ht ς₁ q₁ h₁ hq₁ hl₁)
end CVBasics.Statements.Section02
