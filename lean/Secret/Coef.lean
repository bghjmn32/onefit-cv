import Secret.Basic
/-! # Output weights as linear functions of the hidden normals, and their covariances

`cV hard e0 κ x k p η` is the coefficient vector of the linear function
`⟨p, w_k⟩`-with-`⟨u, p⟩`-replaced-by-`η` of the hidden standard normals. `dot_cV` is the
covariance formula on which the whole comparison rests. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

section Tensor
variable {K d : ℕ}

theorem ten_slot (a w : Fin d → ℝ) (s : Fin K) (J : Fin K → Fin d) :
    ten (slot a w s) J = w (J s) * ∏ m ∈ univ.erase s, a (J m) := by
  unfold ten
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ s)]
  congr 1
  · rw [slot_apply, ite_eq_left rfl]
  · refine Finset.prod_congr rfl fun m hm => ?_
    rw [slot_apply, ite_eq_right (Finset.ne_of_mem_erase hm)]

/-- Inner product of two rank-one tensors. -/
theorem sum_ten_mul_ten (v v' : Fin K → Fin d → ℝ) : ∑ J : Fin K → Fin d, ten v J * ten v' J = ∏ s, dot (v s) (v' s) := by
  unfold ten dot
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun J _ => Finset.prod_mul_distrib.symm

theorem prod_dot_slot_same (a a' w w' : Fin d → ℝ) (s : Fin K) :
    ∏ m, dot (slot a w s m) (slot a' w' s m) = dot w w' * dot a a' ^ (K - 1) := by
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ s)]
  congr 1
  · rw [slot_apply, slot_apply, ite_eq_left rfl, ite_eq_left rfl]
  · rw [Finset.prod_congr rfl (g := fun _ => dot a a') fun m hm => by
      rw [slot_apply, slot_apply, ite_eq_right (Finset.ne_of_mem_erase hm), ite_eq_right (Finset.ne_of_mem_erase hm)]]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]

theorem prod_dot_slot_ne (a a' w w' : Fin d → ℝ) {s t : Fin K} (h : s ≠ t) :
    ∏ m, dot (slot a w s m) (slot a' w' t m) = dot w a' * dot a w' * dot a a' ^ (K - 2) := by
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ s), ← Finset.mul_prod_erase (univ.erase s) _ (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ t⟩),
    ← mul_assoc]
  congr 1
  · rw [slot_apply, slot_apply, slot_apply, slot_apply, ite_eq_left rfl, ite_eq_right h, ite_eq_right h.symm, ite_eq_left rfl]
  · rw [Finset.prod_congr rfl (g := fun _ => dot a a') fun m hm => by
      have h1 := Finset.ne_of_mem_erase hm
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
      rw [slot_apply, slot_apply, ite_eq_right h2, ite_eq_right h1]]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ t⟩),
      Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
    congr 1

end Tensor

section Coef
variable {K b d : ℕ}

/-- Coefficients on the tensor entries. -/
noncomputable def cT (hard : Bool) (a p : Fin d → ℝ) : Fin K × (Fin K → Fin d) → ℝ :=
  fun q => ∑ s : Fin K, if tagOf hard s = q.1 then ten (slot a p s) q.2 else 0

/-- Tensor part of the covariance. The cross term is present only when the slots share one
tensor. -/
theorem dot_cT (hard : Bool) (a a' p p' : Fin d → ℝ) :
    dot (cT (K := K) hard a p) (cT hard a' p')
      = K * (dot a a' ^ (K - 1) * dot p p' + if hard then ((K : ℝ) - 1) * (dot a a' ^ (K - 2) * (dot p a' * dot a p')) else 0) := by
  have h1 : dot (cT (K := K) hard a p) (cT hard a' p')
      = ∑ s : Fin K, ∑ t : Fin K, if tagOf hard s = tagOf hard t then ∏ m, dot (slot a p s m) (slot a' p' t m) else 0 := by
    have h0 : dot (cT (K := K) hard a p) (cT hard a' p')
        = ∑ q : Fin K × (Fin K → Fin d), (∑ s : Fin K, if tagOf hard s = q.1 then ten (slot a p s) q.2 else 0)
            * ∑ s : Fin K, if tagOf hard s = q.1 then ten (slot a' p' s) q.2 else 0 := rfl
    rw [h0, Fintype.sum_prod_type]
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h2 : ∀ l : Fin K, ∑ J : Fin K → Fin d, ((if tagOf hard s = l then ten (slot a p s) J else 0) * if tagOf hard t = l then ten (slot a' p' t) J else 0)
        = if tagOf hard s = l then (if tagOf hard t = l then ∏ m, dot (slot a p s m) (slot a' p' t m) else 0) else 0 := fun l => by
      split_ifs
      · exact sum_ten_mul_ten _ _
      all_goals simp
    simp only [h2]
    rw [Finset.sum_ite_eq univ (tagOf hard s) fun l => if tagOf hard t = l then ∏ m, dot (slot a p s m) (slot a' p' t m) else 0]
    simp only [Finset.mem_univ, ite_true, eq_comm]
  rw [h1]
  have h3 : ∀ s : Fin K, (∑ t : Fin K, if tagOf hard s = tagOf hard t then ∏ m, dot (slot a p s m) (slot a' p' t m) else 0)
      = dot a a' ^ (K - 1) * dot p p' + if hard then ((K : ℝ) - 1) * (dot a a' ^ (K - 2) * (dot p a' * dot a p')) else 0 := fun s => by
    rw [← Finset.add_sum_erase univ _ (Finset.mem_univ s), ite_eq_left rfl, prod_dot_slot_same, mul_comm (dot p p')]
    congr 1
    cases hard
    · refine (Finset.sum_eq_zero fun t ht => ?_).trans (by simp)
      have : ¬ tagOf false s = tagOf false t := by
        simp only [tagOf, Bool.false_eq_true, ite_false]
        exact fun h => Finset.ne_of_mem_erase ht h.symm
      rw [ite_eq_right this]
    · rw [Finset.sum_congr rfl (g := fun _ => dot p a' * dot a p' * dot a a' ^ (K - 2)) fun t ht => by
        rw [ite_eq_left (by simp [tagOf]), prod_dot_slot_ne _ _ _ _ (Finset.ne_of_mem_erase ht).symm]]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by have := s.pos; omega)]
      simp only [Nat.cast_one, ite_true]
      ring
  rw [Finset.sum_congr rfl fun s _ => h3 s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Coefficients on the entries of the two matrices and the hidden vector. -/
noncomputable def cR (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (k : Fin K) (p : Fin d → ℝ) (η : ℝ) :
    (Fin d × Fin d) ⊕ ((Fin d × Fin d) ⊕ Fin d) → ℝ :=
  Sum.elim (fun q => √e0 * (p q.1 * avec x k q.2))
    (Sum.elim (fun q => (κ : ℝ) ^ (-(3 / 4) : ℝ) * (mk x k p q.1 * avec x k q.2)) fun i => (κ : ℝ) ^ (3 / 4 : ℝ) * (η * avec x k i))

theorem sum_prod_mul (p p' a a' : Fin d → ℝ) (c : ℝ) :
    ∑ q : Fin d × Fin d, c * (p q.1 * a q.2) * (c * (p' q.1 * a' q.2)) = c ^ 2 * (dot a a' * dot p p') := by
  rw [Fintype.sum_prod_type]
  unfold dot
  rw [Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem dot_cR {e0 : ℝ} (he : 0 ≤ e0) (κ : ℕ) (x : Pt K b → Raw d) (k l : Fin K) (p p' : Fin d → ℝ) (η η' : ℝ) :
    dot (cR e0 κ x k p η) (cR e0 κ x l p' η') = dot (avec x k) (avec x l) *
      (e0 * dot p p' + ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * dot (mk x k p) (mk x l p') + ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (η * η')) := by
  have h0 : dot (cR e0 κ x k p η) (cR e0 κ x l p' η')
      = ∑ q : Fin d × Fin d, √e0 * (p q.1 * avec x k q.2) * (√e0 * (p' q.1 * avec x l q.2))
        + (∑ q : Fin d × Fin d, (κ : ℝ) ^ (-(3 / 4) : ℝ) * (mk x k p q.1 * avec x k q.2) * ((κ : ℝ) ^ (-(3 / 4) : ℝ) * (mk x l p' q.1 * avec x l q.2))
          + ∑ i, (κ : ℝ) ^ (3 / 4 : ℝ) * (η * avec x k i) * ((κ : ℝ) ^ (3 / 4 : ℝ) * (η' * avec x l i))) := by
    unfold dot cR
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∑ i, (κ : ℝ) ^ (3 / 4 : ℝ) * (η * avec x k i) * ((κ : ℝ) ^ (3 / 4 : ℝ) * (η' * avec x l i))
      = ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (η * η' * dot (avec x k) (avec x l)) := by
    unfold dot
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h0, sum_prod_mul, sum_prod_mul, h1, Real.sq_sqrt he]
  ring

/-- All coefficients. -/
noncomputable def cV (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (k : Fin K) (p : Fin d → ℝ) (η : ℝ) : Hid K d → ℝ :=
  fun i => sc d * Sum.elim (fun q => √(1 - e0) * (√(K : ℝ))⁻¹ * cT hard (avec x k) p q) (cR e0 κ x k p η) i

/-- **Covariance formula.** -/
theorem dot_cV (hard : Bool) {e0 : ℝ} (he : 0 ≤ e0) (he1 : e0 ≤ 1) (κ : ℕ) (x : Pt K b → Raw d) (k l : Fin K) (p p' : Fin d → ℝ) (η η' : ℝ) :
    dot (cV hard e0 κ x k p η) (cV hard e0 κ x l p' η') = (d : ℝ)⁻¹ *
      ((1 - e0) * (dot (avec x k) (avec x l) ^ (K - 1) * dot p p'
          + if hard then ((K : ℝ) - 1) * (dot (avec x k) (avec x l) ^ (K - 2) * (dot p (avec x l) * dot (avec x k) p')) else 0)
        + dot (avec x k) (avec x l) * (e0 * dot p p' + ((κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * dot (mk x k p) (mk x l p')
          + ((κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 * (η * η'))) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast k.pos
  have h1 : dot (cV hard e0 κ x k p η) (cV hard e0 κ x l p' η')
      = sc d ^ 2 * ((√(1 - e0) * (√(K : ℝ))⁻¹) ^ 2 * dot (cT (K := K) hard (avec x k) p) (cT hard (avec x l) p') + dot (cR e0 κ x k p η) (cR e0 κ x l p' η')) := by
    unfold cV
    rw [NetPrice.dot_smul_left, NetPrice.dot_smul_right, sq, mul_assoc]
    congr 2
    unfold dot
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have h2 : sc d ^ 2 = (d : ℝ)⁻¹ := by unfold sc; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [h1, h2, dot_cT, dot_cR he, mul_pow, inv_pow, Real.sq_sqrt hK.le, Real.sq_sqrt (by linarith)]
  congr 2
  field_simp

end Coef

end Secret
