import Secret.Cross
/-! # The covariance difference as a sum of rank-one terms -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

variable {K b d κ : ℕ} {t e0 R h : ℝ} {x : Pt K b → Raw d}

/-- The error coordinate. -/
def oneF (K d : ℕ) : Ix K d → ℝ := Sum.elim (fun _ => 0) fun _ => 1

/-- Covariances of the error with the output weights on the hard family. -/
noncomputable def yF (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) : Ix K d → ℝ :=
  Sum.elim (fun q => dot (cV true e0 κ x q.1 (Pi.single q.2 1) (uc x q.2)) (cF true e0 κ x)) fun _ => 0

/-- Coefficient of the weight-weight difference. -/
noncomputable def coK (e0 : ℝ) (x : Pt K b → Raw d) (k l : Fin K) : ℝ := (d : ℝ)⁻¹ * ((1 - e0) * (((K : ℝ) - 1) * dot (avec x k) (avec x l) ^ (K - 2)))

/-- Left factors of the rank-one terms. -/
noncomputable def aL (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (V : ℝ) : (Fin K × Fin K) ⊕ Fin 3 → Ix K d → ℝ :=
  Sum.elim (fun p => Sum.elim (fun q => if q.1 = p.1 then coK e0 x p.1 p.2 * avec x p.2 q.2 else 0) fun _ => 0) ![yF e0 κ x, oneF K d, fun i => V * oneF K d i]

/-- Right factors of the rank-one terms. -/
noncomputable def aR (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) : (Fin K × Fin K) ⊕ Fin 3 → Ix K d → ℝ :=
  Sum.elim (fun p => Sum.elim (fun q => if q.1 = p.2 then avec x p.1 q.2 else 0) fun _ => 0) ![oneF K d, yF e0 κ x, oneF K d]

/-- The covariance difference is a sum of rank-one terms. -/
theorem diff_rankOnes (C : Cmp K b d κ t e0 R h x) {v : ℝ} (hv : 0 ≤ v) (s s' : Ix K d) :
    dot (uH e0 κ x s) (uH e0 κ x s') = dot (uE e0 κ x v s) (uE e0 κ x v s')
      + ∑ j, aL e0 κ x (dot (cF true e0 κ x) (cF true e0 κ x) - v) j s * aR e0 κ x j s' := by
  have hE : ∀ (f f' : Hid K d → ℝ) (g g' : Unit → ℝ), dot (Sum.elim f g) (Sum.elim f' g') = dot f f' + g () * g' () := fun f f' g g' => by
    simp [dot, Fintype.sum_sum_type]
  have hsg : ∀ (j : Fin d) (c : Fin d → ℝ), dot (Pi.single j 1) c = c j := fun j c => by simp [dot, Pi.single_apply]
  have hsg' : ∀ (j : Fin d) (c : Fin d → ℝ), dot c (Pi.single j 1) = c j := fun j c => by rw [dot_comm, hsg]
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  rcases s with ⟨k, j⟩ | _ <;> rcases s' with ⟨l, j'⟩ | _
  · simp only [uH, uE, aL, aR, Sum.elim_inl, Sum.elim_inr, hE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, oneF, yF]
    rw [dot_cV true C.he.le C.he1, dot_cV false C.he.le C.he1, hsg j (avec x l), hsg' j' (avec x k)]
    have e1 : ∑ p : Fin K × Fin K, ((if k = p.1 then coK e0 x p.1 p.2 * avec x p.2 j else 0) * if l = p.2 then avec x p.1 j' else 0)
        = coK e0 x k l * avec x l j * avec x k j' := by
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [e1]
    unfold coK
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  · simp only [uH, uE, aL, aR, Sum.elim_inl, Sum.elim_inr, hE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, oneF, yF]
    simp [dot]
  · simp only [uH, uE, aL, aR, Sum.elim_inl, Sum.elim_inr, hE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, oneF, yF]
    rw [dot_comm (cF true e0 κ x)]
    simp [dot]
  · simp only [uH, uE, aL, aR, Sum.elim_inl, Sum.elim_inr, hE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, oneF, yF]
    rw [Real.mul_self_sqrt hv]
    simp [dot]

end Secret
