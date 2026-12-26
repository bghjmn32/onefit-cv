import PubRecord.BiStat
/-! # Within-fold covariance and correlation of the losses of two runs -/
open MeasureTheory ProbabilityTheory Finset

namespace PubRecord
open CVNet
universe u

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- Within-fold covariance `𝖣₁₂` of the losses of the two learners. -/
noncomputable def Dxy (A A' : CVArray Z K b) (P : Measure Z) : ℝ :=
  (∑ k : Fin K, ∫ x, (∫ ζ, (A.φ x k ∅ ζ - A.risk P x k ∅) * (A'.φ x k ∅ ζ - A'.risk P x k ∅) ∂P) ∂sampleLaw K b P) / K

/-- Correlation `𝖣₁₂/√(D₁D₂)` of the losses of the two learners, centred at the true fold risks. -/
noncomputable def lossCorr (A A' : CVArray Z K b) (P : Measure Z) : ℝ := Dxy A A' P / √(A.Dn P * A'.Dn P)

variable (A A' : CVArray Z K b) {M M' : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hM' : ∀ x k B ζ, |A'.φ x k B ζ| ≤ M')
  (P : Measure Z) [IsProbabilityMeasure P]
include hM hM'

lemma condVar_sub (x : Pt K b → Z) (k : Fin K) :
    (A.sub A').condVar P x k ∅ = A.condVar P x k ∅ + A'.condVar P x k ∅
      - 2 * ∫ ζ, (A.φ x k ∅ ζ - A.risk P x k ∅) * (A'.φ x k ∅ ζ - A'.risk P x k ∅) ∂P := by
  have h1 : BM fun ζ : Z => A.φ x k ∅ ζ - A.risk P x k ∅ := (A.bm_phi hM x k ∅).sub (BM.const _)
  have h2 : BM fun ζ : Z => A'.φ x k ∅ ζ - A'.risk P x k ∅ := (A'.bm_phi hM' x k ∅).sub (BM.const _)
  have hr : (A.sub A').risk P x k ∅ = A.risk P x k ∅ - A'.risk P x k ∅ :=
    integral_sub (A.bm_phi hM x k ∅).integrable (A'.bm_phi hM' x k ∅).integrable
  have i1 : Integrable (fun ζ : Z => (A.φ x k ∅ ζ - A.risk P x k ∅) ^ 2) P := (h1.pow 2).integrable
  have i2 : Integrable (fun ζ : Z => (A'.φ x k ∅ ζ - A'.risk P x k ∅) ^ 2) P := (h2.pow 2).integrable
  have i3 : Integrable (fun ζ : Z => 2 * ((A.φ x k ∅ ζ - A.risk P x k ∅) * (A'.φ x k ∅ ζ - A'.risk P x k ∅))) P :=
    ((h1.mul h2).const_mul 2).integrable
  have e : ∀ ζ : Z, ((A.sub A').φ x k ∅ ζ - (A.sub A').risk P x k ∅) ^ 2
      = ((A.φ x k ∅ ζ - A.risk P x k ∅) ^ 2 + (A'.φ x k ∅ ζ - A'.risk P x k ∅) ^ 2)
        - 2 * ((A.φ x k ∅ ζ - A.risk P x k ∅) * (A'.φ x k ∅ ζ - A'.risk P x k ∅)) := fun ζ => by
    rw [hr]
    show ((A.φ x k ∅ ζ - A'.φ x k ∅ ζ) - (A.risk P x k ∅ - A'.risk P x k ∅)) ^ 2 = _
    ring
  have i12 : Integrable (fun ζ : Z => (A.φ x k ∅ ζ - A.risk P x k ∅) ^ 2 + (A'.φ x k ∅ ζ - A'.risk P x k ∅) ^ 2) P := i1.add i2
  unfold CVArray.condVar
  simp_rw [e]
  rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul]

theorem Dn_sub : (A.sub A').Dn P = A.Dn P + A'.Dn P - 2 * Dxy A A' P := by
  have hs : ∀ x k B ζ, |(A.sub A').φ x k B ζ| ≤ M + M' := fun x k B ζ =>
    (abs_sub _ _).trans (add_le_add (hM x k B ζ) (hM' x k B ζ))
  have h : ∀ k : Fin K, ∫ x, (∫ ζ, (A.φ x k ∅ ζ - A.risk P x k ∅) * (A'.φ x k ∅ ζ - A'.risk P x k ∅) ∂P) ∂sampleLaw K b P
      = ((∫ x, A.condVar P x k ∅ ∂sampleLaw K b P) + (∫ x, A'.condVar P x k ∅ ∂sampleLaw K b P)
        - ∫ x, (A.sub A').condVar P x k ∅ ∂sampleLaw K b P) / 2 := fun k => by
    have b1 := (A.bm_condVar P hM k ∅).integrable (μ := sampleLaw K b P)
    have b2 := (A'.bm_condVar P hM' k ∅).integrable (μ := sampleLaw K b P)
    have b3 := ((A.sub A').bm_condVar P hs k ∅).integrable (μ := sampleLaw K b P)
    have b12 : Integrable (fun x => A.condVar P x k ∅ + A'.condVar P x k ∅) (sampleLaw K b P) := b1.add b2
    rw [← integral_add b1 b2, ← integral_sub b12 b3, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h0 := condVar_sub A A' hM hM' P x k
    show _ = (A.condVar P x k ∅ + A'.condVar P x k ∅ - (A.sub A').condVar P x k ∅) / 2
    rw [h0]; ring
  unfold Dxy CVArray.Dn
  simp only [h, ← sum_div, sum_sub_distrib, sum_add_distrib]
  ring

end
end PubRecord
