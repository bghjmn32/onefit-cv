import OneFit.AMean
import OneFit.BControl
import OneFit.CTables
import OneFit.CCentred
import OneFit.DNoise
import OneFit.DSignal
/-! # One pair of folds, one more fit

The statement about the mean error of one reading, without hypotheses. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (cross pick pairTarget DeletionTablesUpTo)

namespace OneFit

universe u

/-- **One pair of folds, one more fit.** For every learner whose deletion tables stay bounded after up to `2h` points have been
removed, the number `Ĉ₁` computed from one additional fit is within `C (n h^{-3/2} + ℓ³ h / n)` in mean of the contribution of the
pair, for `√n ≤ h ≤ b / 4`. The constant depends on `K`, `s`, `A₀` and `Cω` only. -/
theorem pairMean {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) :
    PairMean.{u} K s A₀ Cω :=
  pairMean_of hK hs0 hs1 hA Cω (blockControl hs0 hs1) (blockTables hK A₀ Cω) (blockNoise _) (blockSignal _ _)
    (blockCentred hs0 hs1 hA (blockCurve _))

/-- **The same statement in full.** The additional model is the model of fold `q` without the points `i` of fold `k` whose uniform
number `t i` is at most `π (1 + s e i / A₀)`, where `π = h / ((1 + s) b)` and `e i` is the held-out loss of `i`. The number read off
is `-(K - 1) A₀ / (s π)` times the average loss of the new model on fold `q`, minus the average of the old losses on fold `k`, minus
the weighted average over the deleted points of the change of their losses. The target is `(K - 1) / b` times the covariance of the
sums of the centred losses of the two folds. -/
theorem pairMean_full {K : ℕ} (hK : 2 ≤ K) {s A₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (Cω : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b) (c₀ ℓ : ℝ),
        2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → ∀ k q : Fin K, k ≠ q →
          let π : ℝ := (h : ℝ) / ((1 + s) * b)
          let e : (CVNet.Pt K b → Z) → Fin b → ℝ := fun x i => A.φ x k ∅ (x (k, i))
          let p : (CVNet.Pt K b → Z) → Fin b → ℝ := fun x i => π + s * π / A₀ * e x i
          let D : (CVNet.Pt K b → Z) → (Fin b → ℝ) → Finset (Fin b) := fun x t => univ.filter fun i => t i ≤ p x i
          let f : (CVNet.Pt K b → Z) → (Fin b → ℝ) → Z → ℝ :=
            fun x t ζ => A.φ x q ((D x t).map ⟨fun i => (k, i), fun _ _ h => (Prod.mk.inj h).2⟩) ζ
          let Ĉ : (CVNet.Pt K b → Z) → (Fin b → ℝ) → ℝ := fun x t =>
            -(((K : ℝ) - 1) / (s * π / A₀)) * ((∑ j, f x t (x (q, j))) / b - (∑ i, e x i) / b
              - (∑ i ∈ D x t, (f x t (x (k, i)) - e x i) / p x i) / b)
          let J : Fin K → (CVNet.Pt K b → Z) → Fin b → ℝ := fun m x i => A.φ x m ∅ (x (m, i)) - ∫ ζ, A.φ x m ∅ ζ ∂P
          let target : ℝ := ((K : ℝ) - 1) / b * ∫ x, (∑ i, J k x i) * (∑ j, J q x j) ∂Measure.pi fun _ : CVNet.Pt K b => P
          CVNet.BM (fun y : (CVNet.Pt K b → Z) × (Fin b → ℝ) => |Ĉ y.1 y.2 - target|) ∧
          ∫ y, |Ĉ y.1 y.2 - target|
              ∂(Measure.pi fun _ : CVNet.Pt K b => P).prod (Measure.pi fun _ : Fin b => (volume : Measure ℝ).restrict (Set.Icc 0 1))
            ≤ C * ((K : ℝ) * b / (h * √(h : ℝ)) + ℓ ^ 3 * h / ((K : ℝ) * b)) := by
  obtain ⟨C, hC0, hC⟩ := pairMean.{u} hK hs0 hs1 hA Cω
  refine ⟨C, hC0, fun Z _ P _ b h A c₀ ℓ hb T hlo hhi k q hkq => ?_⟩
  obtain ⟨h1, h2⟩ := hC Z P b h A c₀ ℓ hb T hlo hhi k q hkq
  exact ⟨h1, h2⟩

end OneFit
