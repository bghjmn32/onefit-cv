import BlindFit.CSplit
/-! # Block C, part 3: covariances of the scores at different points -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit.BlkC
variable {N K b : ℕ}

/-- The coefficients of the score of the model of fold `k` at the point `a`. -/
noncomputable def row (ρ : ℝ) (x : CVNet.Pt K b → Fin N) (k : Fin K) (a : Fin N) : Fin N → (Fin N ⊕ Fin N) → ℝ :=
  (√((K : ℝ) * b))⁻¹ • ∑ p ∈ univ.filter (fun p : CVNet.Pt K b => p.1 ≠ k), coef ρ a (x p)

/-- For the random table the loss is the sine of a linear form. -/
theorem val_tab (ρ : ℝ) (γ : Fin N → (Fin N ⊕ Fin N) → ℝ) (x : CVNet.Pt K b → Fin N) (k : Fin K) (a : Fin N) :
    val (tab ρ γ) x k a = Real.sin (lin (row ρ x k a) γ) := by
  unfold val row
  rw [fit_rows, lin_smul, lin_sum, div_eq_inv_mul]
  simp only [← tab_eq_lin, Finset.notMem_empty, not_false_eq_true, and_true]

theorem ip_row {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x x' : CVNet.Pt K b → Fin N) (k l : Fin K) (a a' : Fin N) :
    ip (row ρ x k a) (row ρ x' l a')
      = (∑ p ∈ univ.filter (fun p : CVNet.Pt K b => p.1 ≠ k), ∑ q ∈ univ.filter (fun q : CVNet.Pt K b => q.1 ≠ l),
          ((if a = a' ∧ x p = x' q then 1 else 0) + ρ * (if a = x' q ∧ x p = a' then 1 else 0))) / ((K : ℝ) * b) := by
  unfold row
  have hs : (√((K : ℝ) * b))⁻¹ * (√((K : ℝ) * b))⁻¹ = ((K : ℝ) * b)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [ip_smul_left, ip_smul_right, ip_sum_left, ← mul_assoc, hs, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ip_sum_right]
  exact Finset.sum_congr rfl fun q _ => ip_coef h0 h1 _ _ _ _

/-- Scores at different points are uncorrelated unless each of the two points belongs to the training set of the other
model. -/
theorem ip_row_zero {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {x x' : CVNet.Pt K b → Fin N} {k l : Fin K} {a a' : Fin N}
    (ha : a ≠ a') (h : ∀ p q : CVNet.Pt K b, p.1 ≠ k → q.1 ≠ l → ¬(a = x' q ∧ x p = a')) :
    ip (row ρ x k a) (row ρ x' l a') = 0 := by
  rw [ip_row h0 h1, Finset.sum_eq_zero, zero_div]
  intro p hp
  refine Finset.sum_eq_zero fun q hq => ?_
  have e1 : ¬(a = a' ∧ x p = x' q) := fun e => ha e.1
  have e2 := h p q (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2
  simp only [e1, e2, ite_false, mul_zero, add_zero]

/-- The number of training points of one fold model. -/
theorem card_train (k : Fin K) :
    ((univ.filter (fun p : CVNet.Pt K b => p.1 ≠ k)).card : ℝ) = ((K : ℝ) - 1) * b := by
  have e : ((univ.filter (fun p : CVNet.Pt K b => p.1 ≠ k)).card : ℝ)
      = ∑ p : CVNet.Pt K b, (1 - if p.1 = k then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 = k <;> simp [h]
  have e' : ∀ m : Fin K, ∑ i : Fin b, (1 - if ((m, i) : CVNet.Pt K b).1 = k then (1 : ℝ) else 0)
      = (b : ℝ) * (1 - if m = k then (1 : ℝ) else 0) := by
    intro m
    by_cases h : m = k <;> simp [h]
  rw [e, Fintype.sum_prod_type, Finset.sum_congr rfl fun m _ => e' m, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- The variance of a score at a point outside the training set. -/
theorem ip_row_self {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hK : 1 ≤ K) (hb : 1 ≤ b) {x : CVNet.Pt K b → Fin N}
    (hx : Function.Injective x) {k : Fin K} {a : Fin N} (ha : ∀ p : CVNet.Pt K b, p.1 ≠ k → a ≠ x p) :
    ip (row ρ x k a) (row ρ x k a) = share K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [ip_row h0 h1]
  have e : ∀ p ∈ univ.filter (fun p : CVNet.Pt K b => p.1 ≠ k),
      ∑ q ∈ univ.filter (fun q : CVNet.Pt K b => q.1 ≠ k),
        ((if a = a ∧ x p = x q then (1 : ℝ) else 0) + ρ * (if a = x q ∧ x p = a then 1 else 0)) = 1 := by
    intro p hp
    rw [Finset.sum_eq_single p]
    · have e2 := ha p (Finset.mem_filter.1 hp).2
      simp only [e2, false_and, ite_false, mul_zero, add_zero, and_self, ite_true]
    · intro q hq hqp
      have e1 : x p ≠ x q := fun e => hqp (hx e).symm
      have e2 := ha q (Finset.mem_filter.1 hq).2
      simp only [e1, e2, and_false, false_and, ite_false, mul_zero, add_zero]
    · intro h; exact absurd hp h
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, mul_one, card_train, share]
  field_simp

/-- The covariance of the scores of two models of different folds at two test points. -/
theorem ip_row_cross {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {x : CVNet.Pt K b → Fin N}
    (hx : Function.Injective x) {p₀ q₀ : CVNet.Pt K b} (h : p₀.1 ≠ q₀.1) :
    ip (row ρ x p₀.1 (x p₀)) (row ρ x q₀.1 (x q₀)) = ρ / ((K : ℝ) * b) := by
  rw [ip_row h0 h1]
  congr 1
  have hpq : x p₀ ≠ x q₀ := fun e => h (congrArg Prod.fst (hx e))
  rw [Finset.sum_eq_single q₀]
  · rw [Finset.sum_eq_single p₀]
    · simp only [hpq, false_and, ite_false, and_self, ite_true, mul_one, zero_add]
    · intro q _ hq
      have e2 : x p₀ ≠ x q := fun e => hq (hx e).symm
      simp only [hpq, e2, false_and, ite_false, mul_zero, add_zero]
    · intro hq
      exact (hq (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).elim
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    have e2 : x p ≠ x q₀ := fun e => hp (hx e)
    simp only [hpq, e2, false_and, and_false, ite_false, mul_zero, add_zero]
  · intro hq
    exact (hq (Finset.mem_filter.2 ⟨Finset.mem_univ _, Ne.symm h⟩)).elim

#print axioms ip_row_self
#print axioms ip_row_cross

end BlindFit.BlkC
