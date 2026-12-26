import Reciprocity.RowSeed
/-! # Bounds along the curve of a learner with randomness attached to rows

Two held-out losses at rows that lie in each other's training sets have a covariance of at most one increment of the curve. A second fit
reads at least the drop of the curve between the full training set and the shared rows. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (put avgOver diag Free Pt dataLaw)

namespace Reciprocity

section General
variable {Z R : Type*} [MeasurableSpace Z] [MeasurableSpace R] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {η : Measure R}
  [IsProbabilityMeasure η] {F H : (Pt K b → Z) × R → ℝ} {B B' S S' : Finset (Pt K b)}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure η] in
lemma Ignores.avg2_union (h : Ignores B' F) (B : Finset (Pt K b)) : avg2 P η (B ∪ B') F = avg2 P η B F := by
  unfold avg2; rw [h.avg_union]

omit [IsProbabilityMeasure η] in
lemma avg2_empty (F : (Pt K b → Z) × R → ℝ) : avg2 P η ∅ F = ∫ q, F q ^ 2 ∂(dataLaw K b P).prod η := by
  have e : avgOver P (∅ : Finset (Pt K b)) F = F := by
    funext ⟨x, r⟩
    show ∫ y, F (put ∅ x y, r) ∂dataLaw K b P = F (x, r)
    have : ∀ y : Pt K b → Z, put (∅ : Finset (Pt K b)) x y = x := fun y => by funext p; simp [put]
    simp only [this, integral_const, probReal_univ, one_smul]
  unfold avg2; rw [e]

omit [IsProbabilityMeasure η] in
lemma Ignores.avg2_self (h : Ignores B F) : ∫ q, F q ^ 2 ∂(dataLaw K b P).prod η = avg2 P η B F := by
  rw [← avg2_empty (P := P) (η := η) F, ← h.avg2_union ∅, Finset.empty_union]

/-- The mean product of two functions of the rows `S` and `S'`. -/
theorem mul_le_shared (h : L2 P η F) (h' : L2 P η H) (hF : Ignores (univ \ S) F) (hH : Ignores (univ \ S') H) :
    ∫ q, F q * H q ∂(dataLaw K b P).prod η ≤ (avg2 P η (univ \ (S ∩ S')) F + avg2 P η (univ \ (S ∩ S')) H) / 2 := by
  have u1 : (univ \ (S ∩ S') : Finset (Pt K b)) = univ \ S' ∪ univ \ S := by ext p; simp; tauto
  have u2 : (univ \ (S ∩ S') : Finset (Pt K b)) = univ \ S ∪ univ \ S' := by ext p; simp; tauto
  rw [avg_adj h h' hH, mul_swap, avg_adj h' (h.avg _) (hF.avg _)]
  refine (le_abs_self _).trans ((abs_mul_le (h'.avg _) ((h.avg _))).trans (le_of_eq ?_))
  show (avg2 P η (univ \ S) H + avg2 P η (univ \ S') F) / 2 = _
  rw [← hF.avg2_union (univ \ S'), ← hH.avg2_union (univ \ S), ← u1, ← u2]
  ring

/-- No function that ignores `B` is closer to `F` than the average of `F` over `B`. -/
theorem drop_le (h : L2 P η F) (h' : L2 P η H) (hH : Ignores B H) :
    ∫ q, F q ^ 2 ∂(dataLaw K b P).prod η - avg2 P η B F ≤ ∫ q, (F q - H q) ^ 2 ∂(dataLaw K b P).prod η := by
  have a := h.avg B
  have e1 : ∀ q, (F q - H q) ^ 2 = F q ^ 2 + H q ^ 2 + (-2) * (F q * H q) := fun q => by ring
  have e2 : ∀ q, (avgOver P B F q - H q) ^ 2 = avgOver P B F q ^ 2 + H q ^ 2 + (-2) * (avgOver P B F q * H q) := fun q => by ring
  have p := integral_nonneg (μ := (dataLaw K b P).prod η) (fun q => sq_nonneg (avgOver P B F q - H q))
  simp only [e2] at p
  rw [Ladder.integral_comb3 a.sq.integrable_sq h'.sq.integrable_sq ((a.mul h').const_mul _), integral_const_mul] at p
  simp only [e1]
  rw [Ladder.integral_comb3 h.sq.integrable_sq h'.sq.integrable_sq ((h.mul h').const_mul _), integral_const_mul, avg_adj h h' hH]
  unfold avg2
  linarith

end General

section Cross
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure 𝒰}
  [IsProbabilityMeasure ν] {F F' : (Pt K b → Z) × (𝒰 × Z) → ℝ} {B S S' : Finset (Pt K b)} {i j : Pt K b}

omit [MeasurableSpace Z] [MeasurableSpace 𝒰] in
lemma Ignores.free (h : Ignores B F) (hi : i ∈ B) : Free i F := fun x z r z' => h.update hi x z (r, z')

/-- A fresh row and a row of the sample that the function ignores. -/
lemma avg2_diag (h : L2 P (ν.prod P) F) (hF : Ignores {i} F) (hi : i ∉ B) : avg2 P ν B (diag i F) = avg2 P (ν.prod P) B F := by
  have e : avgOver P B (diag i F) = diag i (avgOver P B F) := by
    funext ⟨x, u⟩
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show F (put B x y, (u, put B x y i)) = F (put B x y, (u, x i))
    rw [Ladder.put_not_mem hi]
  unfold avg2
  rw [e]
  exact Ladder.integral_diag_sq P ν ((hF.avg B).free (Finset.mem_singleton_self i)) (Ladder.measurable_avgOver P B h.meas)

omit [MeasurableSpace Z] [MeasurableSpace 𝒰] in
lemma Ignores.diag (hF : Ignores (univ \ S) F) : Ignores (univ \ insert i S) (diag i F) := fun x y r => by
  have s : (univ \ insert i S : Finset (Pt K b)) ⊆ univ \ S := fun p hp => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hp ⊢; exact hp.2
  show F (put _ x y, (r, put _ x y i)) = F (x, (r, x i))
  rw [Ladder.put_not_mem (by simp), hF.mono s]

/-- Two held-out losses at rows that lie in each other's training sets. -/
theorem cross_le (h : L2 P (ν.prod P) F) (h' : L2 P (ν.prod P) F') (hF : Ignores (univ \ S) F) (hF' : Ignores (univ \ S') F')
    (hi : i ∉ S) (hj : j ∉ S') (hi' : i ∈ S') (hj' : j ∈ S) (m : ∀ x u, ∫ z, F (x, (u, z)) ∂P = 0)
    (m' : ∀ x u, ∫ z, F' (x, (u, z)) ∂P = 0) :
    |∫ q, diag i F q * diag j F' q ∂(dataLaw K b P).prod ν|
      ≤ ((avg2 P (ν.prod P) (univ \ insert j (S ∩ S')) F - avg2 P (ν.prod P) (univ \ (S ∩ S')) F)
        + (avg2 P (ν.prod P) (univ \ insert i (S ∩ S')) F' - avg2 P (ν.prod P) (univ \ (S ∩ S')) F')) / 2 := by
  have fi : Ignores {i} F := hF.mono (Finset.singleton_subset_iff.2 (by simp [hi]))
  have fj : Ignores {j} F' := hF'.mono (Finset.singleton_subset_iff.2 (by simp [hj]))
  have qi := fi.free (Finset.mem_singleton_self i)
  have qj := fj.free (Finset.mem_singleton_self j)
  have a : L2 P ν (diag i F) := ⟨Ladder.measurable_diag i h.meas, Ladder.memLp_diag P ν qi h.meas h.sq⟩
  have a' : L2 P ν (diag j F') := ⟨Ladder.measurable_diag j h'.meas, Ladder.memLp_diag P ν qj h'.meas h'.sq⟩
  have ig : Ignores (univ \ insert i S) (diag i F) := hF.diag
  have ig' : Ignores (univ \ insert j S') (diag j F') := hF'.diag
  have mi : i ∈ (univ \ S : Finset (Pt K b)) := by simp [hi]
  have mj : j ∈ (univ \ S' : Finset (Pt K b)) := by simp [hj]
  have z1 : ∫ q, avgOver P (univ \ S') (diag i F) q * diag j F' q ∂(dataLaw K b P).prod ν = 0 := by
    rw [mul_swap]
    exact Ladder.orth_diag P ν qj (a'.mul (a.avg _)) (Filter.Eventually.of_forall fun q => m' q.1 q.2)
      fun x z r => (ignores_avg _ _).update mj x z r
  have z2 : ∫ q, diag i F q * avgOver P (univ \ S) (diag j F') q ∂(dataLaw K b P).prod ν = 0 :=
    Ladder.orth_diag P ν qi (a.mul (a'.avg _)) (Filter.Eventually.of_forall fun q => m q.1 q.2)
      fun x z r => (ignores_avg _ _).update mi x z r
  have z3 : ∫ q, avgOver P (univ \ S') (diag i F) q * avgOver P (univ \ S) (diag j F') q ∂(dataLaw K b P).prod ν = 0 := by
    rw [avg_adj (a.avg _) (a'.avg _) (ignores_avg _ _), mul_swap, ← avg_adj a' ((a.avg _).avg _) (ignores_avg _ _)]
    exact Ladder.orth_diag P ν qj (a'.mul ((a.avg _).avg _)) (Filter.Eventually.of_forall fun q => m' q.1 q.2)
      fun x z r => ((ignores_avg _ _).avg _).update mj x z r
  have e1 : ∫ q, diag i F q * diag j F' q ∂(dataLaw K b P).prod ν
      = ∫ q, avgOver P (univ \ insert j S') (diag i F) q * avgOver P (univ \ insert i S) (diag j F') q ∂(dataLaw K b P).prod ν := by
    rw [avg_adj a a' ig', mul_swap, avg_adj a' (a.avg _) (ig.avg _), mul_swap]
  have e2 : ∫ q, avgOver P (univ \ S') (diag i F) q * avgOver P (univ \ insert i S) (diag j F') q ∂(dataLaw K b P).prod ν = 0 := by
    rw [mul_swap, ← avg_adj a' (a.avg _) (ig.avg _), mul_swap]; exact z1
  have e3 : ∫ q, avgOver P (univ \ insert j S') (diag i F) q * avgOver P (univ \ S) (diag j F') q ∂(dataLaw K b P).prod ν = 0 := by
    rw [← avg_adj a (a'.avg _) (ig'.avg _)]; exact z2
  have s : (univ \ insert j S' : Finset (Pt K b)) ⊆ univ \ S' := Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert _ _)
  have s' : (univ \ insert i S : Finset (Pt K b)) ⊆ univ \ S := Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert _ _)
  have d := (a.avg (univ \ insert j S')).sub (a.avg (univ \ S'))
  have d' := (a'.avg (univ \ insert i S)).sub (a'.avg (univ \ S))
  have e : ∫ q, diag i F q * diag j F' q ∂(dataLaw K b P).prod ν
      = ∫ q, (avgOver P (univ \ insert j S') (diag i F) q - avgOver P (univ \ S') (diag i F) q)
        * (avgOver P (univ \ insert i S) (diag j F') q - avgOver P (univ \ S) (diag j F') q) ∂(dataLaw K b P).prod ν := by
    have x : ∀ q, (avgOver P (univ \ insert j S') (diag i F) q - avgOver P (univ \ S') (diag i F) q)
        * (avgOver P (univ \ insert i S) (diag j F') q - avgOver P (univ \ S) (diag j F') q)
        = avgOver P (univ \ insert j S') (diag i F) q * avgOver P (univ \ insert i S) (diag j F') q
          - avgOver P (univ \ insert j S') (diag i F) q * avgOver P (univ \ S) (diag j F') q
          - avgOver P (univ \ S') (diag i F) q * avgOver P (univ \ insert i S) (diag j F') q
          + avgOver P (univ \ S') (diag i F) q * avgOver P (univ \ S) (diag j F') q := fun q => by ring
    simp only [x]
    rw [Ladder.integral_comb4 ((a.avg _).mul (a'.avg _)) ((a.avg _).mul (a'.avg _)) ((a.avg _).mul (a'.avg _)) ((a.avg _).mul (a'.avg _)),
      e3, e2, z3, e1]
    ring
  rw [e]
  refine (abs_mul_le d d').trans (le_of_eq ?_)
  have n1 : i ∉ (univ \ insert j S' : Finset (Pt K b)) := by simp [hi']
  have n2 : i ∉ (univ \ S' : Finset (Pt K b)) := by simp [hi']
  have n3 : j ∉ (univ \ insert i S : Finset (Pt K b)) := by simp [hj']
  have n4 : j ∉ (univ \ S : Finset (Pt K b)) := by simp [hj']
  have u1 : (univ \ insert j (S ∩ S') : Finset (Pt K b)) = univ \ insert j S' ∪ univ \ S := by
    ext p; by_cases hp : p = j
    · subst hp; simp [hj']
    · simp [hp]; tauto
  have u2 : (univ \ (S ∩ S') : Finset (Pt K b)) = univ \ S' ∪ univ \ S := by ext p; simp; tauto
  have u3 : (univ \ insert i (S ∩ S') : Finset (Pt K b)) = univ \ insert i S ∪ univ \ S' := by
    ext p; by_cases hp : p = i
    · subst hp; simp [hi']
    · simp [hp]; tauto
  have u4 : (univ \ (S ∩ S') : Finset (Pt K b)) = univ \ S ∪ univ \ S' := by ext p; simp; tauto
  rw [avg2_sub a s, avg2_sub a' s', avg2_diag h fi n1, avg2_diag h fi n2, avg2_diag h' fj n3, avg2_diag h' fj n4,
    ← hF.avg2_union (univ \ insert j S'), ← hF.avg2_union (univ \ S'), ← hF'.avg2_union (univ \ insert i S), ← hF'.avg2_union (univ \ S),
    ← u1, ← u2, ← u3, ← u4]

end Cross

end Reciprocity
