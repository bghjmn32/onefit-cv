import Mathlib
/-! # Total variation distance -/
open MeasureTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

/-- The total variation distance between `P` and `Q` is at most `ε`: the probabilities of every
measurable event differ by at most `ε`. -/
def TVLe {α : Type*} [MeasurableSpace α] (P Q : Measure α) (ε : ℝ) : Prop :=
  ∀ S, MeasurableSet S → |P.real S - Q.real S| ≤ ε

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {P Q R : Measure α} {ε δ : ℝ}

lemma TVLe.refl (P : Measure α) (h : 0 ≤ ε) : TVLe P P ε := fun S _ => by simpa using h

lemma TVLe.symm (h : TVLe P Q ε) : TVLe Q P ε := fun S hS => by
  rw [abs_sub_comm]; exact h S hS

lemma TVLe.nonneg (h : TVLe P Q ε) : 0 ≤ ε := (abs_nonneg _).trans (h ∅ .empty)

lemma TVLe.trans (h : TVLe P Q ε) (h' : TVLe Q R δ) : TVLe P R (ε + δ) := fun S hS =>
  (abs_sub_le _ (Q.real S) _).trans (add_le_add (h S hS) (h' S hS))

lemma TVLe.mono (h : TVLe P Q ε) (hε : ε ≤ δ) : TVLe P Q δ := fun S hS => (h S hS).trans hε

lemma TVLe.map (h : TVLe P Q ε) {f : α → β} (hf : Measurable f) :
    TVLe (P.map f) (Q.map f) ε := fun S hS => by
  rw [map_measureReal_apply hf hS, map_measureReal_apply hf hS]; exact h _ (hf hS)

lemma hahn_le [IsFiniteMeasure P] [IsFiniteMeasure Q] {s : Set α} (hs : IsHahnDecomposition P Q s)
    {S : Set α} (hS : MeasurableSet S) : P.real S - Q.real S ≤ P.real sᶜ - Q.real sᶜ := by
  have key : ∀ (μ : Measure α) [IsFiniteMeasure μ], μ.real S = μ.real (S ∩ s) + μ.real (S ∩ sᶜ) ∧
      μ.real sᶜ = μ.real (S ∩ sᶜ) + μ.real (Sᶜ ∩ sᶜ) := fun μ _ => by
    constructor
    · rw [← Set.sdiff_eq, measureReal_inter_add_sdiff hs.measurableSet]
    · rw [inter_comm S, inter_comm Sᶜ, ← Set.sdiff_eq sᶜ S, measureReal_inter_add_sdiff hS]
  have h1 : P.real (S ∩ s) ≤ Q.real (S ∩ s) := by
    have := hs.le_on S
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS] at this
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  have h2 : Q.real (Sᶜ ∩ sᶜ) ≤ P.real (Sᶜ ∩ sᶜ) := by
    have := hs.ge_on_compl Sᶜ
    rw [Measure.restrict_apply hS.compl, Measure.restrict_apply hS.compl] at this
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  have a := key P; have b := key Q
  linarith [a.1, a.2, b.1, b.2]

theorem tvLe_iff_tvDist [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    TVLe P Q ε ↔ tvDist P Q ≤ 2 * ε := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  have hcP : P.real sᶜ = 1 - P.real s := by rw [measureReal_compl hs.measurableSet]; simp
  have hcQ : Q.real sᶜ = 1 - Q.real s := by rw [measureReal_compl hs.measurableSet]; simp
  rw [hs.tvDist_eq]
  constructor
  · intro h
    linarith [(abs_le.mp (h s hs.measurableSet)).1]
  · intro h S hS
    have h1 := hahn_le hs hS
    have h2 := hahn_le hs.compl hS
    rw [compl_compl] at h2
    rw [abs_le]; constructor <;> linarith

theorem TVLe.lintegral_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : TVLe P Q ε)
    {f : α → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂P ≤ ∫⁻ x, f x ∂Q + ENNReal.ofReal ε := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  have hms := hs.measurableSet
  have a : ∫⁻ x in s, f x ∂P ≤ ∫⁻ x in s, f x ∂Q := lintegral_mono' hs.le_on le_rfl
  have b : ∫⁻ x in sᶜ, (1 - f x) ∂Q ≤ ∫⁻ x in sᶜ, (1 - f x) ∂P :=
    lintegral_mono' hs.ge_on_compl le_rfl
  have split : ∀ μ : Measure α, ∫⁻ x in sᶜ, f x ∂μ + ∫⁻ x in sᶜ, (1 - f x) ∂μ = μ sᶜ := fun μ => by
    rw [← lintegral_add_left hf]
    simp only [add_tsub_cancel_of_le (h1 _), lintegral_one, Measure.restrict_apply_univ]
  have fin : ∫⁻ x in sᶜ, (1 - f x) ∂Q ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top Q sᶜ) ?_
    rw [← split Q]; exact le_add_self
  have c : P sᶜ ≤ Q sᶜ + ENNReal.ofReal ε := by
    have := (abs_le.mp (h sᶜ hms.compl)).2
    rw [← ofReal_measureReal (μ := P), ← ofReal_measureReal (μ := Q),
      ← ENNReal.ofReal_add measureReal_nonneg h.nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have d : ∫⁻ x in sᶜ, f x ∂P ≤ ∫⁻ x in sᶜ, f x ∂Q + ENNReal.ofReal ε := by
    refine (ENNReal.add_le_add_iff_right fin).mp ?_
    calc ∫⁻ x in sᶜ, f x ∂P + ∫⁻ x in sᶜ, (1 - f x) ∂Q
        ≤ ∫⁻ x in sᶜ, f x ∂P + ∫⁻ x in sᶜ, (1 - f x) ∂P := by gcongr
      _ = P sᶜ := split P
      _ ≤ Q sᶜ + ENNReal.ofReal ε := c
      _ = ∫⁻ x in sᶜ, f x ∂Q + ENNReal.ofReal ε + ∫⁻ x in sᶜ, (1 - f x) ∂Q := by
          rw [← split Q]; ring
  rw [← lintegral_add_compl f hms, ← lintegral_add_compl (μ := Q) f hms, add_assoc]
  exact add_le_add a d

end PriceOfTable
