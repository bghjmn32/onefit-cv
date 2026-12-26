import Mathlib
/-! # Two folds of four fair signs: the readings as finite sums

The learner's loss is the scored sign times the sum of the training signs, divided by two. All means are sums over the `256` sign vectors, computed
with rational numbers by the kernel. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

namespace Signs

/-- The sign of a row. -/
def sg (z : Bool) : ℚ := if z then 1 else -1

/-- The held-out loss of the two old models. -/
def old (ω : Fin 2 × Fin 4 → Bool) (p : Fin 2 × Fin 4) : ℚ := sg (ω p) * (∑ q with q.1 ≠ p.1, sg (ω q)) / 2

/-- The loss of the new model, which is trained on the last two rows of both folds. -/
def new (ω : Fin 2 × Fin 4 → Bool) (p : Fin 2 × Fin 4) : ℚ := sg (ω p) * (∑ q with ¬ q.2.val < 2, sg (ω q)) / 2

/-- The within-fold reading. -/
def dq (ω : Fin 2 × Fin 4 → Bool) : ℚ := (∑ k, ∑ i, (old ω (k, i) - (∑ j, old ω (k, j)) / 4) ^ 2) / 6

/-- The reading of the new model. -/
def gq (ω : Fin 2 × Fin 4 → Bool) : ℚ :=
  (∑ k, ∑ p : Fin 2 × Fin 4 with p.2.val < 2 ∧ p.1 = k,
    (new ω p - old ω p - (∑ q : Fin 2 × Fin 4 with q.2.val < 2 ∧ q.1 = k, (new ω q - old ω q)) / 2) ^ 2) / 4

/-- The eight signs from two groups of four. -/
def row (s : (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool)) : Fin 2 × Fin 4 → Bool :=
  fun p => ![![s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2], ![s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2]] p.1 p.2

lemma row_bijective : Function.Bijective row := by
  refine ⟨fun s t h => ?_, fun ω => ⟨((ω (0, 0), ω (0, 1), ω (0, 2), ω (0, 3)), (ω (1, 0), ω (1, 1), ω (1, 2), ω (1, 3))), ?_⟩⟩
  · have e := fun p => congrFun h p
    have a0 := e (0, 0); have a1 := e (0, 1); have a2 := e (0, 2); have a3 := e (0, 3)
    have b0 := e (1, 0); have b1 := e (1, 1); have b2 := e (1, 2); have b3 := e (1, 3)
    exact Prod.ext (Prod.ext a0 (Prod.ext a1 (Prod.ext a2 a3))) (Prod.ext b0 (Prod.ext b1 (Prod.ext b2 b3)))
  · funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl

/-- The sum of four signs. -/
def tot (s : Bool × Bool × Bool × Bool) : ℚ := sg s.1 + sg s.2.1 + sg s.2.2.1 + sg s.2.2.2

/-- The sum of the four signs that the new model is trained on. -/
def last (s : (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool)) : ℚ := sg s.1.2.2.1 + sg s.1.2.2.2 + sg s.2.2.2.1 + sg s.2.2.2.2

/-- The within-fold reading in terms of the two fold sums. -/
def dc (s : (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool)) : ℚ :=
  (8 * (tot s.1 ^ 2 + tot s.2 ^ 2) - tot s.1 ^ 2 * tot s.2 ^ 2) / 48

/-- The reading of the new model in terms of partial sums. -/
def gc (s : (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool)) : ℚ :=
  ((last s - tot s.2) ^ 2 * (4 - (sg s.1.1 + sg s.1.2.1) ^ 2) + (last s - tot s.1) ^ 2 * (4 - (sg s.2.1 + sg s.2.2.1) ^ 2)) / 32

lemma dq_row : ∀ s, dq (row s) = dc s := by decide +kernel
lemma gq_row : ∀ s, gq (row s) = gc s := by decide +kernel
lemma old_row : ∀ s, ∑ p, old (row s) p = tot s.1 * tot s.2 := by decide +kernel

lemma sum_dq : ∑ s, dq (row s) = 256 := by simp only [dq_row]; decide +kernel
lemma sum_gq : ∑ s, gq (row s) = 128 := by simp only [gq_row]; decide +kernel
lemma sum_vq : ∑ s, (dq (row s) + min (dq (row s)) (2 * gq (row s))) = 368 := by simp only [dq_row, gq_row]; decide +kernel
lemma sum_mq : ∑ s, max (dq (row s) - 2 * gq (row s)) 0 = 144 := by simp only [dq_row, gq_row]; decide +kernel
lemma sum_eq : ∑ s, ∑ p, old (row s) p = 0 := by simp only [old_row]; decide +kernel
lemma sum_eq_sq : ∑ s, (∑ p, old (row s) p) ^ 2 = 4096 := by simp only [old_row]; decide +kernel

/-- The mean over eight fair signs is a finite sum. -/
lemma mean {P : Measure Bool} [IsProbabilityMeasure P] (hP : P.real {true} = 1 / 2) {f : (Fin 2 × Fin 4 → Bool) → ℝ}
    {g : (Fin 2 × Fin 4 → Bool) → ℚ} (h : ∀ ω, f ω = g ω) : ∫ ω, f ω ∂(Measure.pi fun _ => P) = (∑ s, g (row s) : ℚ) / 256 := by
  have hf : P.real {false} = 1 / 2 := by
    have := probReal_compl_eq_one_sub (μ := P) (measurableSet_singleton true)
    rw [show ({true} : Set Bool)ᶜ = {false} by ext z; cases z <;> simp] at this
    rw [this, hP]; norm_num
  have w : ∀ ω : Fin 2 × Fin 4 → Bool, (Measure.pi fun _ : Fin 2 × Fin 4 => P).real {ω} = 1 / 256 := fun ω => by
    have : ∀ z, P.real {z} = 1 / 2 := fun z => by cases z; exacts [hf, hP]
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    simp only [← measureReal_def, this]
    norm_num
  rw [integral_fintype Integrable.of_finite]
  simp only [w, smul_eq_mul, h]
  rw [← Finset.mul_sum, ← row_bijective.sum_comp fun ω => ((g ω : ℚ) : ℝ)]
  push_cast; ring

end Signs

end Reciprocity
