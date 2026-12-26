import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt
/-! # The 2,200 observations, by class and fold

The new fold takes 20 rows from each of ten old folds of 200 rows. An observation is an old row scored by the model that left out its fold, or a
row of the new fold scored by the new model. In each fold there are three classes: the 180 rows outside the new fold, the 20 rows inside it, and
the same 20 rows scored by the new model. `clsMat` maps classes to observations, `pairMat` exchanges the two observations of one row. -/

open Matrix

namespace LengthBound

/-- Rows of the observation: ten old folds of 200, and the new fold, 20 rows from each old fold. -/
abbrev Obs : Type := (Fin 10 × Fin 200) ⊕ (Fin 10 × Fin 20)

/-- The class of an observation (`0`: a row outside the new fold, `1`: a row inside it, `2`: the new model) and its fold. -/
def cls (row : Fin 10 → Fin 20 → Fin 200) : Obs → Fin 3 × Fin 10
  | .inl (k, i) => (if ∃ j, row k j = i then 1 else 0, k)
  | .inr (k, _) => (2, k)

/-- The weight of an observation: `1 / 3` outside the new fold, so that each class of each fold has total squared weight `20`. -/
noncomputable def wt (row : Fin 10 → Fin 20 → Fin 200) : Obs → ℝ
  | .inl (k, i) => if ∃ j, row k j = i then 1 else 1 / 3
  | .inr _ => 1

/-- The map from the classes of the ten folds to the observations: the column of a class holds the weights of its observations. -/
noncomputable def clsMat (row : Fin 10 → Fin 20 → Fin 200) : Matrix Obs (Fin 3 × Fin 10) ℝ :=
  Matrix.of fun x m => if cls row x = m then wt row x else 0

/-- The pairing of the two observations of one row. -/
def pairMat (row : Fin 10 → Fin 20 → Fin 200) : Matrix Obs Obs ℝ
  | .inl (k, i), .inr (l, j) => if k = l ∧ i = row l j then 1 else 0
  | .inr (l, j), .inl (k, i) => if k = l ∧ i = row l j then 1 else 0
  | .inl _, .inl _ => 0
  | .inr _, .inr _ => 0

section
variable {row : Fin 10 → Fin 20 → Fin 200}

lemma pairMat_mul_in (hrow : ∀ k, Function.Injective (row k)) {κ : Type*} (M : Matrix Obs κ ℝ) (k : Fin 10) (j : Fin 20) (c : κ) :
    (pairMat row * M) (.inl (k, row k j)) c = M (.inr (k, j)) c := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [pairMat, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single (k, j)]
  · simp
  · rintro ⟨l, j'⟩ - h
    refine mul_eq_zero_of_left (ite_eq_right ?_) _
    rintro ⟨rfl, h2⟩
    exact h (by rw [hrow k h2])
  · simp

lemma pairMat_mul_out {κ : Type*} (M : Matrix Obs κ ℝ) {k : Fin 10} {i : Fin 200} (h : ¬∃ j, row k j = i) (c : κ) :
    (pairMat row * M) (.inl (k, i)) c = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [pairMat, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_eq_zero fun p _ => mul_eq_zero_of_left (ite_eq_right ?_) _
  rintro ⟨rfl, h2⟩
  exact h ⟨p.2, h2.symm⟩

lemma pairMat_mul_new {κ : Type*} (M : Matrix Obs κ ℝ) (l : Fin 10) (j : Fin 20) (c : κ) :
    (pairMat row * M) (.inr (l, j)) c = M (.inl (l, row l j)) c := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [pairMat, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (l, row l j)]
  · simp
  · rintro ⟨k, i⟩ - h
    refine mul_eq_zero_of_left (ite_eq_right ?_) _
    rintro ⟨h1, h2⟩
    exact h (Prod.ext h1 h2)
  · simp

lemma pairMat_transpose : (pairMat row)ᵀ = pairMat row := by
  ext x y
  rcases x with ⟨k, i⟩ | ⟨k, i⟩ <;> rcases y with ⟨l, j⟩ | ⟨l, j⟩ <;> rfl

lemma pairMat_cube (hrow : ∀ k, Function.Injective (row k)) : pairMat row * pairMat row * pairMat row = pairMat row := by
  rw [Matrix.mul_assoc]
  ext x y
  rcases x with ⟨k, i⟩ | ⟨l, j⟩
  · by_cases h : ∃ j, row k j = i
    · obtain ⟨j, rfl⟩ := h
      rw [pairMat_mul_in hrow, pairMat_mul_new]
    · rw [pairMat_mul_out _ h]
      rcases y with ⟨l, j⟩ | ⟨l, j⟩
      · rfl
      · refine (ite_eq_right ?_).symm
        rintro ⟨rfl, h2⟩
        exact h ⟨j, h2.symm⟩
  · rw [pairMat_mul_new, pairMat_mul_in hrow]

/-- A sum over an old fold, split by membership in the new fold. -/
lemma sum_ite_row {g : Fin 20 → Fin 200} (hg : Function.Injective g) (a b : ℝ) : ∑ i, (if ∃ j, g j = i then a else b) = 20 * a + 180 * b := by
  have h1 : (Finset.univ.filter fun i => ∃ j, g j = i) = Finset.univ.image g := by ext i; simp
  have h2 : (Finset.univ.filter fun i => ∃ j, g j = i).card = 20 := by
    rw [h1, Finset.card_image_of_injective _ hg]; simp
  have h3 : (Finset.univ.filter fun i => ¬∃ j, g j = i).card = 180 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 200))) fun i => ∃ j, g j = i
    rw [h2, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, h2, h3]
  simp

lemma trace_pairMat : (pairMat row).trace = 0 := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  simp [Matrix.diag_apply, pairMat]

lemma trace_pairMat_sq (hrow : ∀ k, Function.Injective (row k)) : (pairMat row * pairMat row).trace = 400 := by
  have h1 : ∀ k i, (pairMat row * pairMat row) (.inl (k, i)) (.inl (k, i)) = if ∃ j, row k j = i then 1 else 0 := fun k i => by
    by_cases h : ∃ j, row k j = i
    · rw [ite_eq_left h]
      obtain ⟨j, rfl⟩ := h
      rw [pairMat_mul_in hrow]
      exact ite_eq_left ⟨rfl, rfl⟩
    · rw [ite_eq_right h, pairMat_mul_out _ h]
  have h2 : ∀ l j, (pairMat row * pairMat row) (.inr (l, j)) (.inr (l, j)) = 1 := fun l j => by
    rw [pairMat_mul_new]
    exact ite_eq_left ⟨rfl, rfl⟩
  rw [Matrix.trace, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, h1, h2, sum_ite_row (hrow _)]
  norm_num

lemma cls_in {k : Fin 10} {i : Fin 200} (h : ∃ j, row k j = i) : cls row (.inl (k, i)) = (1, k) := by simp only [cls, ite_eq_left h]

lemma cls_out {k : Fin 10} {i : Fin 200} (h : ¬∃ j, row k j = i) : cls row (.inl (k, i)) = (0, k) := by simp only [cls, ite_eq_right h]

lemma wt_in {k : Fin 10} {i : Fin 200} (h : ∃ j, row k j = i) : wt row (.inl (k, i)) = 1 := ite_eq_left h

lemma wt_out {k : Fin 10} {i : Fin 200} (h : ¬∃ j, row k j = i) : wt row (.inl (k, i)) = 1 / 3 := ite_eq_right h

/-- Each class of each fold has total squared weight `20`. -/
lemma clsMat_gram (hrow : ∀ k, Function.Injective (row k)) : ((1 / 20 : ℝ) • (clsMat row)ᵀ) * clsMat row = 1 := by
  ext ⟨s, l⟩ m
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, clsMat, Matrix.of_apply]
  by_cases h : (s, l) = m
  · subst h
    have e : ∀ x, (if cls row x = (s, l) then wt row x else 0) * (if cls row x = (s, l) then wt row x else 0)
        = if cls row x = (s, l) then wt row x ^ 2 else 0 := fun x => by split_ifs <;> ring
    simp only [e, Matrix.one_apply_eq, smul_eq_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have f1 : ∀ k, (∑ i, if cls row (.inl (k, i)) = (s, l) then wt row (.inl (k, i)) ^ 2 else 0)
        = if k = l then (if s = 1 then 20 else if s = 0 then 20 else 0) else 0 := fun k => by
      by_cases hk : k = l
      · subst hk
        have g : ∀ i, (if cls row (.inl (k, i)) = (s, k) then wt row (.inl (k, i)) ^ 2 else 0)
            = if ∃ j, row k j = i then (if s = 1 then (1 : ℝ) else 0) else (if s = 0 then 1 / 9 else 0) := fun i => by
          by_cases h : ∃ j, row k j = i
          · rw [cls_in h, wt_in h, ite_eq_left h]
            by_cases hs : s = 1
            · subst hs; simp
            · rw [ite_eq_right hs, ite_eq_right fun e => hs (congrArg Prod.fst e).symm]
          · rw [cls_out h, wt_out h, ite_eq_right h]
            by_cases hs : s = 0
            · subst hs; norm_num
            · rw [ite_eq_right hs, ite_eq_right fun e => hs (congrArg Prod.fst e).symm]
        simp only [g, sum_ite_row (hrow k), ite_true]
        fin_cases s <;> norm_num
      · simp [cls, hk]
    have f2 : ∀ k, (∑ j, if cls row (.inr (k, j)) = (s, l) then wt row (.inr (k, j)) ^ 2 else 0)
        = if k = l then (if s = 2 then 20 else 0) else 0 := fun k => by
      by_cases hk : k = l
      · subst hk
        by_cases hs : s = 2
        · subst hs; simp [cls, wt]
        · simp [cls, hs, Ne.symm hs]
      · simp [cls, hk]
    simp only [f1, f2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    fin_cases s <;> norm_num
  · rw [Matrix.one_apply_ne h]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
    by_cases h1 : cls row x = (s, l)
    · rw [ite_eq_right fun h2 => h (h1.symm.trans h2), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

end

end LengthBound
