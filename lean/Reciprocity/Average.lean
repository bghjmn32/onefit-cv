import Ladder.AnyResample
/-! # Averages over sets of rows

`Ladder.avgOver P B F` averages `F` over the rows in `B`. These averages are orthogonal projections, and the inner product of two of them
is the second moment of the average over the union of the two sets. This gives the facts about the overlap curve that are needed for a
learner that is not symmetric in its rows: the second moments are convex in the set of rows, and two held-out losses at rows that lie in
each other's training sets have a covariance of at most one increment. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (put avgOver diag Free Pt dataLaw)

namespace Reciprocity

section Ignore
variable {Z R : Type*} {K b : ℕ} {F H : (Pt K b → Z) × R → ℝ} {B B' : Finset (Pt K b)}

/-- `F` does not depend on the rows in `B`. -/
def Ignores (B : Finset (Pt K b)) (F : (Pt K b → Z) × R → ℝ) : Prop := ∀ x y r, F (put B x y, r) = F (x, r)

lemma Ignores.mono (h : Ignores B F) (hB : B' ⊆ B) : Ignores B' F := fun x y r => by
  have e : put B (put B' x y) x = put B x x := by
    funext p
    by_cases hp : p ∈ B
    · simp [put, hp]
    · have hp' : p ∉ B' := fun h => hp (hB h)
      simp [put, hp, hp']
  rw [← h (put B' x y) x r, e, h]

lemma Ignores.union (h : Ignores B F) (h' : Ignores B' F) : Ignores (B ∪ B') F := fun x y r => by
  have e : put (B ∪ B') x y = put B (put B' x y) y := by
    funext p
    by_cases hp : p ∈ B <;> by_cases hp' : p ∈ B' <;> simp [put, hp, hp']
  rw [e, h, h']

lemma Ignores.update (h : Ignores B F) {p : Pt K b} (hp : p ∈ B) (x : Pt K b → Z) (z : Z) (r : R) : F (Function.update x p z, r) = F (x, r) := by
  have e : Function.update x p z = put {p} x fun _ => z := by
    funext q
    by_cases hq : q = p
    · subst hq; simp [put]
    · simp [put, hq]
  rw [e]
  exact h.mono (Finset.singleton_subset_iff.2 hp) x _ r

variable [MeasurableSpace Z] {P : Measure Z}

lemma ignores_avg (B : Finset (Pt K b)) (F : (Pt K b → Z) × R → ℝ) : Ignores B (avgOver P B F) :=
  fun x y r => Ladder.avgOver_put P B F x y r

lemma Ignores.avg (h : Ignores B' F) (B : Finset (Pt K b)) : Ignores B' (avgOver P B F) := fun x y' r => by
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have e : put B (put B' x y') y = put B' (put B x y) (put B y' y) := by
    funext p
    by_cases hp : p ∈ B <;> by_cases hp' : p ∈ B' <;> simp [put, hp, hp']
  show F (put B (put B' x y') y, r) = F (put B x y, r)
  rw [e, h]

/-- Averaging also over rows that `F` ignores changes nothing. -/
lemma Ignores.avg_union (h : Ignores B' F) (B : Finset (Pt K b)) : avgOver P (B ∪ B') F = avgOver P B F := by
  funext ⟨x, r⟩
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have e : put (B ∪ B') x y = put B' (put B x y) y := by
    funext p
    by_cases hp : p ∈ B <;> by_cases hp' : p ∈ B' <;> simp [put, hp, hp']
  show F (put (B ∪ B') x y, r) = F (put B x y, r)
  rw [e, h]

end Ignore

section Square
variable {Z R : Type*} [MeasurableSpace Z] [MeasurableSpace R] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {η : Measure R}
  [IsProbabilityMeasure η] {F H : (Pt K b → Z) × R → ℝ} {B X Y : Finset (Pt K b)}

/-- Measurable and square integrable. -/
structure L2 (P : Measure Z) (η : Measure R) (F : (Pt K b → Z) × R → ℝ) : Prop where
  meas : Measurable F
  sq : MemLp F 2 ((dataLaw K b P).prod η)

lemma L2.avg (h : L2 P η F) (B : Finset (Pt K b)) : L2 P η (avgOver P B F) :=
  ⟨Ladder.measurable_avgOver P B h.meas, Ladder.memLp_avgOver P η B h.meas h.sq⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure η] in
lemma L2.sub (h : L2 P η F) (h' : L2 P η H) : L2 P η fun q => F q - H q := ⟨h.meas.sub h'.meas, h.sq.sub h'.sq⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure η] in
lemma L2.mul (h : L2 P η F) (h' : L2 P η H) : Integrable (fun q => F q * H q) ((dataLaw K b P).prod η) := Ladder.int_mul h.sq h'.sq

omit [IsProbabilityMeasure P] [IsProbabilityMeasure η] in
lemma mul_swap (F H : (Pt K b → Z) × R → ℝ) :
    ∫ q, F q * H q ∂(dataLaw K b P).prod η = ∫ q, H q * F q ∂(dataLaw K b P).prod η :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

/-- Against a function that ignores `B`, a function may be replaced by its average over `B`. -/
theorem avg_adj (h : L2 P η F) (h' : L2 P η H) (hH : Ignores B H) :
    ∫ q, F q * H q ∂(dataLaw K b P).prod η = ∫ q, avgOver P B F q * H q ∂(dataLaw K b P).prod η := by
  have o := Ladder.orth_put P η B (F := fun q => F q - avgOver P B F q) (H := H) ((h.sub (h.avg B)).mul h')
    (Ladder.avgOver_sub P η B (h.sq.integrable one_le_two)) hH
  simp only [sub_mul] at o
  rw [integral_sub (h.mul h') ((h.avg B).mul h')] at o
  linarith

/-- The second moment of the average over `B`. -/
noncomputable def avg2 (P : Measure Z) (η : Measure R) (B : Finset (Pt K b)) (F : (Pt K b → Z) × R → ℝ) : ℝ :=
  ∫ q, avgOver P B F q ^ 2 ∂(dataLaw K b P).prod η

/-- The inner product of two averages. -/
theorem avg_mul (h : L2 P η F) (X Y : Finset (Pt K b)) :
    ∫ q, avgOver P X F q * avgOver P Y F q ∂(dataLaw K b P).prod η = avg2 P η (X ∪ Y) F := by
  have hX := h.avg X
  have hY := h.avg Y
  have hU := h.avg (X ∪ Y)
  have hM := hY.avg X
  have iM : Ignores (X ∪ Y) (avgOver P X (avgOver P Y F)) := (ignores_avg X _).union ((ignores_avg Y F).avg X)
  have iU : Ignores (X ∪ Y) (avgOver P (X ∪ Y) F) := ignores_avg _ F
  have s : avg2 P η (X ∪ Y) F = ∫ q, avgOver P (X ∪ Y) F q * avgOver P (X ∪ Y) F q ∂(dataLaw K b P).prod η := by
    unfold avg2; simp only [sq]
  rw [s, mul_swap, avg_adj hY hX (ignores_avg X F), mul_swap, ← avg_adj h hM (iM.mono Finset.subset_union_left), avg_adj h hM iM,
    mul_swap, ← avg_adj hY hU (iU.mono Finset.subset_union_left), ← avg_adj h hU (iU.mono Finset.subset_union_right), avg_adj h hU iU]

/-- The mean squared difference of two nested averages. -/
theorem avg2_sub (h : L2 P η F) (hXY : X ⊆ Y) :
    ∫ q, (avgOver P X F q - avgOver P Y F q) ^ 2 ∂(dataLaw K b P).prod η = avg2 P η X F - avg2 P η Y F := by
  have a := (h.avg X).sq
  have b' := (h.avg Y).sq
  have e : ∀ q, (avgOver P X F q - avgOver P Y F q) ^ 2
      = avgOver P X F q ^ 2 + avgOver P Y F q ^ 2 + (-2) * (avgOver P X F q * avgOver P Y F q) := fun q => by ring
  simp only [e]
  rw [Ladder.integral_comb3 a.integrable_sq b'.integrable_sq ((Ladder.int_mul a b').const_mul _), integral_const_mul, avg_mul h,
    Finset.union_eq_right.2 hXY]
  show avg2 P η X F + avg2 P η Y F + _ = _
  ring

/-- The second moments are convex in the set of rows. -/
theorem avg2_convex (h : L2 P η F) (X : Finset (Pt K b)) (i j : Pt K b) :
    avg2 P η (X ∪ {i}) F + avg2 P η (X ∪ {j}) F ≤ avg2 P η X F + avg2 P η (X ∪ {i} ∪ {j}) F := by
  have a := h.avg X
  have b' := h.avg (X ∪ {i})
  have c := h.avg (X ∪ {j})
  have d := h.avg (X ∪ {i} ∪ {j})
  have u1 : X ∪ (X ∪ {j}) = X ∪ {j} := by ext; simp
  have u2 : X ∪ (X ∪ {i} ∪ {j}) = X ∪ {i} ∪ {j} := by ext; simp
  have u3 : X ∪ {i} ∪ (X ∪ {j}) = X ∪ {i} ∪ {j} := by ext; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
  have u4 : X ∪ {i} ∪ (X ∪ {i} ∪ {j}) = X ∪ {i} ∪ {j} := by ext; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
  have s1 := avg2_sub h (X := X) (Y := X ∪ {i}) Finset.subset_union_left
  have s2 := avg2_sub h (X := X ∪ {j}) (Y := X ∪ {i} ∪ {j}) (by intro p; simp only [Finset.mem_union, Finset.mem_singleton]; tauto)
  have s3 : ∫ q, (avgOver P X F q - avgOver P (X ∪ {i}) F q) * (avgOver P (X ∪ {j}) F q - avgOver P (X ∪ {i} ∪ {j}) F q)
      ∂(dataLaw K b P).prod η = avg2 P η (X ∪ {j}) F - avg2 P η (X ∪ {i} ∪ {j}) F := by
    have e : ∀ q, (avgOver P X F q - avgOver P (X ∪ {i}) F q) * (avgOver P (X ∪ {j}) F q - avgOver P (X ∪ {i} ∪ {j}) F q)
        = avgOver P X F q * avgOver P (X ∪ {j}) F q - avgOver P X F q * avgOver P (X ∪ {i} ∪ {j}) F q
          - avgOver P (X ∪ {i}) F q * avgOver P (X ∪ {j}) F q
          + avgOver P (X ∪ {i}) F q * avgOver P (X ∪ {i} ∪ {j}) F q := fun q => by ring
    simp only [e]
    rw [Ladder.integral_comb4 (a.mul c) (a.mul d) (b'.mul c) (b'.mul d), avg_mul h, avg_mul h, avg_mul h, avg_mul h, u1, u2, u3, u4]
    ring
  have p := integral_nonneg (μ := (dataLaw K b P).prod η) (fun q => sq_nonneg
    ((avgOver P X F q - avgOver P (X ∪ {i}) F q) - (avgOver P (X ∪ {j}) F q - avgOver P (X ∪ {i} ∪ {j}) F q)))
  have e : ∀ q, ((avgOver P X F q - avgOver P (X ∪ {i}) F q) - (avgOver P (X ∪ {j}) F q - avgOver P (X ∪ {i} ∪ {j}) F q)) ^ 2
      = (avgOver P X F q - avgOver P (X ∪ {i}) F q) ^ 2 + (avgOver P (X ∪ {j}) F q - avgOver P (X ∪ {i} ∪ {j}) F q) ^ 2
        + (-2) * ((avgOver P X F q - avgOver P (X ∪ {i}) F q) * (avgOver P (X ∪ {j}) F q - avgOver P (X ∪ {i} ∪ {j}) F q)) :=
    fun q => by ring
  simp only [e] at p
  have i1 := (a.sub b').sq.integrable_sq
  have i2 := (c.sub d).sq.integrable_sq
  rw [Ladder.integral_comb3 i1 i2 (((a.sub b').mul (c.sub d)).const_mul _), integral_const_mul, s1, s2, s3] at p
  linarith

omit [IsProbabilityMeasure P] [IsProbabilityMeasure η] in
lemma abs_mul_le (h : L2 P η F) (h' : L2 P η H) : |∫ q, F q * H q ∂(dataLaw K b P).prod η|
    ≤ (∫ q, F q ^ 2 ∂(dataLaw K b P).prod η + ∫ q, H q ^ 2 ∂(dataLaw K b P).prod η) / 2 := by
  have i1 := h.sq.integrable_sq
  have i2 := h'.sq.integrable_sq
  rw [← integral_add i1 i2, ← integral_div]
  refine (abs_integral_le_integral_abs).trans (integral_mono (h.mul h').abs ((i1.add i2).div_const _) fun q => ?_)
  show |F q * H q| ≤ (F q ^ 2 + H q ^ 2) / 2
  rw [abs_mul]
  nlinarith [sq_nonneg (|F q| - |H q|), sq_abs (F q), sq_abs (H q)]

end Square

end Reciprocity
