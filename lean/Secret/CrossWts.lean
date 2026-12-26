import Secret.CrossLaw
import Secret.RawGram
/-! # The vectors of the construction as rows of one Gaussian matrix: weights and inner products -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Secret
variable {K b d : ℕ}

/-- Weights that are constant on every block: `α` on the unknown mean, `β s m` on block `m` of
sample `s`. -/
def bw (α : ℝ) (β : Bool → Fin K → ℝ) : Sg K b → ℝ := fun o => o.elim α fun q => β q.1 q.2.1

theorem dot_bw (α α' : ℝ) (β β' : Bool → Fin K → ℝ) : dot (bw (b := b) α β) (bw α' β') = α * α' + b * ∑ s, ∑ m, β s m * β' s m := by
  unfold dot bw
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]

theorem row_bw (α : ℝ) (β : Bool → Fin K → ℝ) (z : GmX K b d) (j : Fin d) :
    row (bw α β) z.1 j = α * vz z j + ∑ s, ∑ m, β s m * ∑ i : Fin b, (sz s z (m, i)).1 j := by
  unfold row bw
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, Fintype.sum_prod_type, ← Finset.mul_sum]
  rfl

/-- Weights of `ξ̄_k` in sample `s`. -/
noncomputable def wX (K b : ℕ) (s : Bool) (k : Fin K) : Sg K b → ℝ := bw 0 fun s' m => if s' = s ∧ m = k then (√((K : ℝ) * b))⁻¹ else 0
/-- Weights of `A_k` in sample `s`. -/
noncomputable def wA (K b d : ℕ) (s : Bool) (k : Fin K) : Sg K b → ℝ :=
  bw ((√((((K : ℝ) - 1) * b) * d))⁻¹ * ((((K : ℝ) - 1) * b) * sc d)) fun s' m => if s' = s ∧ m ≠ k then (√((((K : ℝ) - 1) * b) * d))⁻¹ else 0
/-- Weights of the unknown mean. -/
noncomputable def wU (K b d : ℕ) : Sg K b → ℝ := bw (sc d) fun _ _ => 0
/-- Weights of one example. -/
noncomputable def wP (d : ℕ) (s : Bool) (p : Pt K b) : Sg K b → ℝ := fun o => o.elim (sc d) fun q => if q = (s, p) then 1 else 0

/-- Raw data of sample `s`. -/
noncomputable def xz (s : Bool) (z : GmX K b d) : Pt K b → Raw d := shift (vz z) (sz s z)

theorem xib_row (s : Bool) (k : Fin K) (z : GmX K b d) : xib (sz s z) k = row (wX K b s k) z.1 := by
  funext j
  unfold wX xib
  rw [row_bw, zero_mul, zero_add, Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s' _ hs; simp [hs]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem meanOf_row (z : GmX K b d) : meanOf (vz z) = row (wU K b d) z.1 := by
  funext j
  unfold wU meanOf
  rw [row_bw]; simp

theorem shift_row (s : Bool) (p : Pt K b) (z : GmX K b d) : (xz s z p).1 = row (wP d s p) z.1 := by
  funext j
  unfold xz shift row wP meanOf vz sz
  rw [Fintype.sum_option]
  simp

theorem avec_row (s : Bool) (k : Fin K) (z : GmX K b d) : avec (xz s z) k = row (wA K b d s k) z.1 := by
  funext j
  have h1 : ∑ p ∈ GDSpec.trainPts k ∅, (xz s z p).1 j = (((K : ℝ) - 1) * b) * (sc d * vz z j) + ∑ m ∈ univ.erase k, ∑ i : Fin b, (sz s z (m, i)).1 j := by
    have : ∀ p : Pt K b, (xz s z p).1 j = sc d * vz z j + (sz s z p).1 j := fun p => rfl
    simp only [this]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_train, sum_train k fun p => (sz s z p).1 j]
  unfold avec wA
  rw [h1, row_bw, Finset.sum_eq_single s]
  · have h2 : ∑ m, (if s = s ∧ m ≠ k then (√((((K : ℝ) - 1) * b) * d))⁻¹ else 0) * ∑ i : Fin b, (sz s z (m, i)).1 j
        = (√((((K : ℝ) - 1) * b) * d))⁻¹ * ∑ m ∈ univ.erase k, ∑ i : Fin b, (sz s z (m, i)).1 j := by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ k), ite_eq_right (by simp), zero_mul, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m hm => by rw [ite_eq_left ⟨rfl, Finset.ne_of_mem_erase hm⟩]
    rw [h2]; ring
  · intro s' _ hs; simp [hs]
  · intro h; exact absurd (Finset.mem_univ _) h

section Gram
variable {κ : ℕ} (S : Big K b d κ)
include S

theorem wX_wX (s s' : Bool) (k m : Fin K) : dot (wX K b s k) (wX K b s' m) = if s = s' ∧ k = m then 1 / (K : ℝ) else 0 := by
  have hK := S.K2; have hb := S.b1
  have h0 := inv_sqrt_sq (a := (K : ℝ) * b) (by positivity)
  unfold wX
  rw [dot_bw, Finset.sum_eq_single s, Finset.sum_eq_single k]
  · by_cases h : s = s' ∧ k = m
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨rfl, rfl⟩, h0]; field_simp; ring
    · rw [ite_eq_right h, ite_eq_right h]; ring
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem wX_wU (s : Bool) (k : Fin K) : dot (wX K b s k) (wU K b d) = 0 := by unfold wX wU; rw [dot_bw]; simp

theorem wU_wU : dot (wU K b d) (wU K b d) = 1 / d := by
  unfold wU; rw [dot_bw]; simp [sc_sq S.d1']

theorem wX_wP (s s' : Bool) (k : Fin K) (q : Pt K b) (h : q.1 ≠ k) : dot (wP d s' q) (wX K b s k) = 0 := by
  unfold dot wX wP bw
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h1 h2
  · subst h1; exact absurd h2.2 h
  all_goals ring

theorem wP_wP (s : Bool) (q : Pt K b) : dot (wP d s q) (wP d s q) = 1 / d + 1 := by
  unfold dot wP
  rw [Fintype.sum_option]
  simp [sc_sq S.d1']

/-- Constant `(L d)^{-1/2}` squared. -/
theorem Ld_sq : (√((((K : ℝ) - 1) * b) * d))⁻¹ * (√((((K : ℝ) - 1) * b) * d))⁻¹ = 1 / ((((K : ℝ) - 1) * b) * d) := by
  have hK := S.K2; have hb := S.b1; have hd := S.d1
  rw [inv_sqrt_sq (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)), one_div]

theorem wA_wA (s s' : Bool) (k m : Fin K) : dot (wA K b d s k) (wA K b d s' m)
    = (1 / κ + if s = s' then (if k = m then 1 else ((K : ℝ) - 2) / (K - 1)) else 0) / d := by
  have hK := S.K2; have hb := S.b1; have hd := S.d1; have hκ := S.κ1
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have hL : ((K : ℝ) - 1) * b ≠ 0 := mul_ne_zero hK1 (by linarith)
  have h0 := Ld_sq S
  unfold wA
  rw [dot_bw]
  have e1 : (√((((K : ℝ) - 1) * b) * d))⁻¹ * ((((K : ℝ) - 1) * b) * sc d) * ((√((((K : ℝ) - 1) * b) * d))⁻¹ * ((((K : ℝ) - 1) * b) * sc d)) = 1 / κ / d := by
    rw [show (√((((K : ℝ) - 1) * b) * d))⁻¹ * ((((K : ℝ) - 1) * b) * sc d) * ((√((((K : ℝ) - 1) * b) * d))⁻¹ * ((((K : ℝ) - 1) * b) * sc d))
      = ((√((((K : ℝ) - 1) * b) * d))⁻¹ * (√((((K : ℝ) - 1) * b) * d))⁻¹) * (((K : ℝ) - 1) * b) ^ 2 * (sc d * sc d) by ring, h0, sc_sq S.d1']
    have : (κ : ℝ) = d / (((K : ℝ) - 1) * b) := by rw [S.hd]; field_simp
    rw [this]; field_simp
  rw [e1, Finset.sum_eq_single s]
  · by_cases hs : s = s'
    · subst hs
      have e2 : ∀ i : Fin K, (if s = s ∧ i ≠ k then (√((((K : ℝ) - 1) * b) * d))⁻¹ else 0) * (if s = s ∧ i ≠ m then (√((((K : ℝ) - 1) * b) * d))⁻¹ else 0)
          = 1 / ((((K : ℝ) - 1) * b) * d) * (1 - (if i = k then 1 else 0) - (if i = m then 1 else 0) + if i = k then (if k = m then 1 else 0) else 0) := fun i => by
        rw [← h0]
        by_cases h1 : i = k
        · subst h1; by_cases h2 : i = m
          · subst h2; simp
          · simp [h2]
        · by_cases h2 : i = m
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [Finset.sum_congr rfl fun i _ => e2 i, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      split_ifs
      · field_simp; ring
      · field_simp; ring
    · simp [hs]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `1/√(K(K-1))`. -/
theorem wX_wA (s s' : Bool) (k m : Fin K) : dot (wX K b s k) (wA K b d s' m)
    = if s = s' ∧ k ≠ m then (√((K : ℝ) * (K - 1)))⁻¹ * (√(d : ℝ))⁻¹ else 0 := by
  have hK := S.K2; have hb := S.b1; have hd := S.d1
  unfold wX wA
  rw [dot_bw, Finset.sum_eq_single s, Finset.sum_eq_single k]
  · by_cases h : s = s' ∧ k ≠ m
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨rfl, rfl⟩, zero_mul, zero_add]
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (mul_nonneg (by linarith) (by linarith))]
      have e : (K : ℝ) * b * ((((K : ℝ) - 1) * b) * d) = b ^ 2 * (K * (K - 1) * d) := by ring
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), mul_inv, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
    · rw [ite_eq_right h, ite_eq_right h]; ring
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

end Gram

end Secret
