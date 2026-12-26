import Mathlib

/-!
# NoSignal: definitions

Labels are fair signs, folds are given by an arbitrary map `fold : ι → Fin K`, and the prediction at
`i` is the sign of `∑ j, h i j * y j`, with `h i j = 0` inside folds.
-/

namespace NoSignal
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the two labels as real numbers -/
def sg (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sg_true : sg true = 1 := rfl
@[simp] lemma sg_false : sg false = -1 := by simp [sg]
@[simp] lemma sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> norm_num
@[simp] lemma sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num
@[simp] lemma abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> norm_num
lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> norm_num

/-- average over all `2 ^ n` label vectors -/
noncomputable def avg (F : (ι → Bool) → ℝ) : ℝ := (∑ s, F s) / 2 ^ Fintype.card ι

/-- linear form in the labels -/
noncomputable def lin (w : ι → ℝ) (s : ι → Bool) : ℝ := ∑ l, w l * sg (s l)

/-- the sign with value `0` at `0` (a tie) -/
noncomputable def sgn (z : ℝ) : ℝ := (SignType.sign z : ℝ)

end NoSignal
