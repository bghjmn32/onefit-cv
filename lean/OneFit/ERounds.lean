import OneFit.EFit
/-! # Several pairs of folds, one more fit each

If the pairs of folds do not contribute equally, several pairs chosen in advance are read, each with one additional model and
its own random numbers, and the readings are averaged. With all `K (K - 1) / 2` pairs nothing has to be assumed about the pairs. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (DeletionTablesUpTo EqualPairs MeanClose Reads pairTarget Cn_eq_pairTarget Cn_eq_average foldPairs)

namespace OneFit

universe u

section Defs
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- The average of the numbers `Ĉ₁` over rounds. Round `r` uses the pair of folds `p r`, one additional model and its own
random numbers. -/
noncomputable def ConeAvg {ι : Type} [Fintype ι] (A : CVNet.CVArray Z K b) (s M : ℝ) (h : ℕ) (p : ι → Fin K × Fin K)
    (x : CVNet.Pt K b → Z) (t : ι → Fin b → ℝ) : ℝ :=
  (∑ r, Cone A s M h (p r).1 (p r).2 x (t r)) / Fintype.card ι

/-- The random numbers of different rounds are independent. -/
noncomputable def diceRounds (ι : Type) [Fintype ι] (b : ℕ) : Measure (ι → Fin b → ℝ) := Measure.pi fun _ => dice b

instance (ι : Type) [Fintype ι] (b : ℕ) : IsProbabilityMeasure (diceRounds ι b) := by unfold diceRounds; infer_instance

theorem measurable_ConeAvg {ι : Type} [Fintype ι] (A : CVNet.CVArray Z K b) (s M : ℝ) (h : ℕ) (p : ι → Fin K × Fin K) :
    Measurable fun y : (CVNet.Pt K b → Z) × (ι → Fin b → ℝ) => ConeAvg A s M h p y.1 y.2 :=
  (Finset.measurable_sum _ fun r _ => (measurable_Cone A s M h (p r).1 (p r).2).comp
    (measurable_fst.prodMk ((measurable_pi_apply r).comp measurable_snd))).div_const _

end Defs

/-- **Pairs chosen in advance.** Nothing is assumed about the pairs except that the average of their contributions is the missing
term. The constant does not depend on the number of pairs. -/
theorem average_of_pairs {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (H : PairMean.{u} K s A₀ Cω) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ι → Fin K × Fin K), (∀ r, (p r).1 ≠ (p r).2) →
        A.Cn P = (∑ r, pairTarget A P (p r).1 (p r).2) / Fintype.card ι →
        Reads A P (diceRounds ι b) (fun y => ConeAvg A s A₀ h p y.1 y.2) κ₀ C (rate K b h ℓ) (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C₂, hC20, hC₂⟩ := H
  obtain ⟨C, hC0, hC⟩ := reads_of_close.{u} hK A₀ c₀ Cω κ₀ C₂ hc hC20 hκ
  refine ⟨C, hC0, fun Z _ P _ b h A ℓ hb T h1 h2 ι _ _ p hp hCn => ?_⟩
  refine hC Z P b h A ℓ hb T h1 _ _ _ (measurable_ConeAvg A s A₀ h p) ?_
  rw [hCn]
  exact MeanClose.average (fun r => measurable_Cone A s A₀ h (p r).1 (p r).2) fun r =>
    hC₂ Z P b h A c₀ ℓ hb T h1 h2 (p r).1 (p r).2 (hp r)

/-- **Any number of rounds**, for learners whose pairs of folds contribute equally: each round trains one more model for a pair of
folds chosen in advance, repetitions allowed. The average of the readings has the same guarantee with the same constant. -/
theorem more_rounds_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (H : PairMean.{u} K s A₀ Cω) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → EqualPairs A P →
      ∀ (R : ℕ) (p : Fin R → Fin K × Fin K), 0 < R → (∀ r, (p r).1 ≠ (p r).2) →
        Reads A P (diceRounds (Fin R) b) (fun y => ConeAvg A s A₀ h p y.1 y.2) κ₀ C (rate K b h ℓ)
          (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C, hC0, hC⟩ := average_of_pairs.{u} hK H c₀ κ₀ hc hκ
  refine ⟨C, hC0, fun Z _ P _ b h A ℓ hb T h1 h2 hE R p hR hp => ?_⟩
  have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  refine hC Z P b h A ℓ hb T h1 h2 (Fin R) p hp ?_
  have hN : (0 : ℝ) < Fintype.card (Fin R) := by exact_mod_cast Fintype.card_pos
  rw [eq_div_iff hN.ne', Finset.sum_congr rfl fun r _ =>
    (Cn_eq_pairTarget hK (by omega) A P T.bdd hE (hp r)).symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **`K (K - 1) / 2` more fits are enough for every learner.** Nothing is assumed about symmetry: the learner may treat the folds
differently and may depend on the order of its training points. Each of the `K (K - 1) / 2` pairs of folds is read once with one
more fit, and the variance estimate uses the average of the readings. -/
theorem all_pairs_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (H : PairMean.{u} K s A₀ Cω) (c₀ κ₀ : ℝ) (hc : 0 < c₀)
    (hκ : 0 ≤ κ₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
        Reads A P (diceRounds (foldPairs K) b) (fun y => ConeAvg A s A₀ h (fun r : foldPairs K => r.1) y.1 y.2) κ₀ C
          (rate K b h ℓ) (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨C, hC0, hC⟩ := average_of_pairs.{u} hK H c₀ κ₀ hc hκ
  refine ⟨C, hC0, fun Z _ P _ b h A ℓ hb T h1 h2 => ?_⟩
  have : Nonempty (foldPairs K) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr zero_lt_one⟩⟩⟩
  exact hC Z P b h A ℓ hb T h1 h2 (foldPairs K) (fun r => r.1) (fun r => (Finset.mem_filter.mp r.2).2.ne)
    (Cn_eq_average hK (by omega) A P T.bdd)

end OneFit
