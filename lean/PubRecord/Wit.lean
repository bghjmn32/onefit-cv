import PubRecord.Pub
import PolyPrice.Attain
/-! # A valid interval that reads only the public record exists -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

/-- Endpoints of the interval with fixed half-width `c`, computed from the last loss columns of
both learners. -/
noncomputable def pubLo {K b T₁ T₂ : ℕ} (𝒰 : Type v) (c : ℝ) (r : PubIn K b T₁ T₂ × 𝒰) : ℝ :=
  meanT (r.1.1.1 (Fin.last T₁)) - meanT (r.1.1.2 (Fin.last T₂)) - c
noncomputable def pubHi {K b T₁ T₂ : ℕ} (𝒰 : Type v) (c : ℝ) (r : PubIn K b T₁ T₂ × 𝒰) : ℝ :=
  meanT (r.1.1.1 (Fin.last T₁)) - meanT (r.1.1.2 (Fin.last T₂)) + c

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) {𝒰 : Type v} [MeasurableSpace 𝒰]

lemma measurable_pubLo {K b T₁ T₂ : ℕ} (c : ℝ) : Measurable (pubLo 𝒰 c : PubIn K b T₁ T₂ × 𝒰 → ℝ) := by
  unfold pubLo meanT; fun_prop
lemma measurable_pubHi {K b T₁ T₂ : ℕ} (c : ℝ) : Measurable (pubHi 𝒰 c : PubIn K b T₁ T₂ × 𝒰 → ℝ) := by
  unfold pubHi meanT; fun_prop

lemma mean_diff (x : Pt κ₁.K J.b → J.Z) :
    meanT (lossA J x (Fin.last κ₁.T)) - meanT (lossB J x (Fin.last κ₂.T)) = J.toInstDiff.cv.Rhat x := by
  rw [J.toInstDiff_cv]
  exact (J.diff_Rhat x).symm

lemma gap_diff (x : Pt κ₁.K J.b → J.Z) : gap J x = J.toInstDiff.cv.Rbar J.toInstDiff.P x := by
  rw [J.toInstDiff_cv]
  exact (J.diff_Rbar x).symm

variable (ν : Measure 𝒰) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
lemma pubCover_fix (c : ℝ) : pubCover J ν (pubLo 𝒰 c) (pubHi 𝒰 c) = tableCover J.toInstDiff ν (fixLo 𝒰 c) (fixHi 𝒰 c) := by
  unfold pubCover tableCover
  congr 1
  ext ⟨x, u⟩
  show (meanT (lossA J x (Fin.last κ₁.T)) - meanT (lossB J x (Fin.last κ₂.T)) - c ≤ gap J x ∧
      gap J x ≤ meanT (lossA J x (Fin.last κ₁.T)) - meanT (lossB J x (Fin.last κ₂.T)) + c)
    ↔ (J.toInstDiff.cv.Rhat x - c ≤ J.toInstDiff.cv.Rbar J.toInstDiff.P x ∧
      J.toInstDiff.cv.Rbar J.toInstDiff.P x ≤ J.toInstDiff.cv.Rhat x + c)
  rw [mean_diff J x, gap_diff J x]

lemma pubWidth_fix (c : ℝ) : pubWidth J ν (pubLo 𝒰 c) (pubHi 𝒰 c) = ENNReal.ofReal (2 * c) := by
  unfold pubWidth pubLo pubHi
  have h : ∀ q : (Pt κ₁.K J.b → J.Z) × 𝒰, ENNReal.ofReal (meanT ((pub J q.1).1.1 (Fin.last κ₁.T)) - meanT ((pub J q.1).1.2 (Fin.last κ₂.T)) + c
      - (meanT ((pub J q.1).1.1 (Fin.last κ₁.T)) - meanT ((pub J q.1).1.2 (Fin.last κ₂.T)) - c)) = ENNReal.ofReal (2 * c) :=
    fun q => by congr 1; ring
  simp only [h, lintegral_const, measure_univ, mul_one]

lemma s2_diffInst : J.toInstDiff.cv.s2 J.toInstDiff.P = J.diff.s2 J.P := by rw [J.toInstDiff_cv]; rfl

theorem pub_cheb {α : ℝ} (hα : 0 < α) (hs : 0 < J.diff.s2 J.P) {V : ℝ} (hV : J.diff.s2 J.P ≤ V) :
    1 - α ≤ pubCover J ν (pubLo 𝒰 √(V / (α * J.n))) (pubHi 𝒰 √(V / (α * J.n))) := by
  have hn := J.n_pos
  have h := cheb_cover J.toInstDiff ν hα (by rw [s2_diffInst]; exact hs)
  rw [pubCover_fix]
  refine h.trans ?_
  rw [tableCover_fix, tableCover_fix]
  refine measureReal_mono fun x hx => ?_
  refine le_trans hx (Real.sqrt_le_sqrt ?_)
  rw [s2_diffInst]
  exact div_le_div_of_nonneg_right hV (by have : (0 : ℝ) < J.toInstDiff.n := hn; positivity)

end

theorem pub_fixed (κ₁ κ₂ : Const) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (J : Duel.{u} κ₁ κ₂), N ≤ J.b → σ ^ 2 ≤ J.diff.s2 J.P → ∀ V, J.diff.s2 J.P ≤ V →
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        1 - α ≤ pubCover J ν (pubLo 𝒰 ((1 + η) * (zq (α / 2) * √(V / J.n)))) (pubHi 𝒰 ((1 + η) * (zq (α / 2) * √(V / J.n)))) := by
  obtain ⟨N, h⟩ := fixed_cover.{u, v} (κ₁.duel κ₂) h0 h1 hσ hη
  refine ⟨N, fun J hN hs V hV 𝒰 _ ν _ => ?_⟩
  rw [pubCover_fix]
  exact h J.toInstDiff hN (by rw [s2_diffInst]; exact hs) V (by rw [s2_diffInst]; exact hV) 𝒰 ν

end PubRecord
