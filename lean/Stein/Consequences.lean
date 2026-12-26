import Stein.ScaleLaw

/-! # Consequences for least squares, and the lower bound of statement 5 -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open MomentRule

theorem ls_shared (K : ℕ) (hK : 2 ≤ K) (l : ℝ) {v w : ℝ}
    (hv : 0 < v) (hw : 0 < w) (d : ℕ → ℕ) (hd : ∀ b, 0 < d b) :
    ∃ δ > 0, ∀ᶠ b in atTop, SharesMass (lsScaled K b (hd b) l v).tableLaw
      (lsScaled K b (hd b) l w).tableLaw δ := by
  obtain ⟨δ,hδ,he⟩ := uniform_mass K hK
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with b hb
  obtain ⟨ν,hν,h⟩ := hb
  rw [scale_table hv, scale_table hw]
  exact ⟨ν,h _ (hd b) Unit (Measure.dirac ()) (ridgeLS _ (l/v)),
    h _ (hd b) Unit (Measure.dirac ()) (ridgeLS _ (l/w)),hν⟩

theorem ls_limits_ne (hK : 2 ≤ K) {l γ v w x y : ℝ}
    (hl : 0 < l) (hγ : 0 < γ) (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w)
    (hx : IsQRoot γ (l/v) x) (hy : IsQRoot γ (l/w) y) :
    1 / 4 + Hlam K γ x / (2 * Real.pi) ≠ 1 / 4 + Hlam K γ y / (2 * Real.pi) := by
  rcases lt_or_gt_of_ne hne with h|h
  · have H := H_strict hK hγ (div_pos hl hw) hy hx (div_lt_div_of_pos_left hl hv h)
    exact ne_of_gt (by gcongr)
  · have H := H_strict hK hγ (div_pos hl hv) hx hy (div_lt_div_of_pos_left hl hw h)
    exact ne_of_lt (by gcongr)

theorem item4_of_standard_limits (K : ℕ) (hK : 2 ≤ K) (lam : ℝ) (hlam : 0 < lam) (γ : ℝ) (hγ : 0 < γ)
    (ς₀ ς₁ : ℝ) (h₀ : 0 < ς₀) (h₁ : 0 < ς₁) (hne : ς₀ ≠ ς₁) (q₀ q₁ : ℝ)
    (hq₀ : IsQRoot γ (lam / ς₀) q₀) (hq₁ : IsQRoot γ (lam / ς₁) q₁)
    (d : ℕ → ℕ) (hd : ∀ b, 0 < d b) (_hA5 : RatioA5 K d γ)
    {Aux : ℕ → Type*} [∀ b, MeasurableSpace (Aux b)] (νaux : ∀ b, Measure (Aux b))
    [∀ b, IsProbabilityMeasure (νaux b)]
    (hlim₀ : Tendsto (fun b => (lsStd K b (hd b) (lam/ς₀)).sSq) atTop
      (𝓝 (1 / 4 + Hlam K γ q₀ / (2 * Real.pi))))
    (hlim₁ : Tendsto (fun b => (lsStd K b (hd b) (lam/ς₁)).sSq) atTop
      (𝓝 (1 / 4 + Hlam K γ q₁ / (2 * Real.pi)))) :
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
  intro P₀ P₁ W₀ W₁
  have ha : Tendsto (fun b => (P₀ b).sSq) atTop (𝓝 W₀) := by
    unfold P₀; simp_rw [scale_sSq h₀]; exact hlim₀
  have hb : Tendsto (fun b => (P₁ b).sSq) atTop (𝓝 W₁) := by
    unfold P₁; simp_rw [scale_sSq h₁]; exact hlim₁
  have hne' := ls_limits_ne hK hlam hγ h₀ h₁ hne hq₀ hq₁
  obtain ⟨δ,hδ,hs⟩ := ls_shared K hK lam h₀ h₁ d hd
  refine ⟨ha,hb,hne',δ,hδ,hs,?_⟩
  exact item3_theorem2 P₀ P₁ νaux hδ hs ha hb (abs_pos.mpr (sub_ne_zero.mpr hne'.symm))

theorem item5_lower (lam : ℝ) (hlam : 0 < lam) (γ : ℝ) (_hγ : 0 < γ)
    (d : ℕ → ℕ) (hd : ∀ b, 0 < d b) (_hA5 : RatioA5 2 d γ)
    (u : ∀ b, Row (d b)) (hu : ∀ b, ‖u b‖ = 1)
    {Aux : ℕ → Type*} [∀ b, MeasurableSpace (Aux b)] (νaux : ∀ b, Measure (Aux b))
    [∀ b, IsProbabilityMeasure (νaux b)] :
    let PF := fun b => Rule.fixed.cv 2 b (hd b) (u b) (hu b)
    let PL := fun b => RidgeLogistic.cv 2 b (hd b) lam hlam
    ∀ g > 0, (∀ᶠ b in atTop, g ≤ (PL b).sSq - 1 / 4) →
      ∀ᶠ b in atTop, ∀ V : TableEstimator 2 b (Aux b),
        (1 - tvN00 (PF b).tableLaw (PL b).tableLaw) / 2 ≤
          max ((PF b).errProb (νaux b) V (PF b).sSq (g / 2))
              ((PL b).errProb (νaux b) V (PL b).sSq (g / 2)) := by
  intro PF PL g hg hgap
  filter_upwards [hgap, eventually_gt_atTop 0] with b h hb
  intro V
  apply item3_finiteSample (K := 2) (𝒵₀ := fun b => Row (d b)) (𝒵₁ := fun b => Row (d b))
    (𝒰₀ := fun _ => Fin 2 → Unit) (𝒰₁ := fun _ => Fin 2 → Unit)
    (H₀ := fun b => Row (d b)) (H₁ := fun b => Row (d b)) (Aux := Aux)
    (PF b) (PL b) (νaux b) V _ (by positivity)
  have he : (PF b).sSq = 1/4 := fixed_sSq le_rfl hb (hd b) (u b) (hu b)
  rw [he]
  gcongr
  exact h.trans (le_abs_self _)

end CVBasics.Statements.Section02
