import NetPrice.Gram
import NetPrice.Law
/-! # A hidden normal matrix shifted along an independent normal vector

`rot_close`: `(H + ϑ g ⊗ p, g)` has nearly the law of `(H, ϑ/(1+ρ) H p + g'/√(1+ρ))` with `g'`
independent of `H` and `ρ = ϑ² |p|²`. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (TVLe)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

variable {d : ℕ}

/-- Entries of a square matrix together with a vector. -/
abbrev Rx (d : ℕ) := (Fin d × Fin d) ⊕ Fin d

/-- Coefficient vector supported on row `i`. -/
def ro (a : Fin d → ℝ) (c : ℝ) (i : Fin d) : Rx d → ℝ := Sum.elim (fun q => if q.1 = i then a q.2 else 0) fun i' => if i' = i then c else 0

/-- The same with one more independent vector. -/
def ro3 (a : Fin d → ℝ) (c c2 : ℝ) (i : Fin d) : Rx d ⊕ Fin d → ℝ := Sum.elim (ro a c i) fun i' => if i' = i then c2 else 0

theorem sum_row (a a' : Fin d → ℝ) (i i' : Fin d) :
    ∑ q : Fin d × Fin d, (if q.1 = i then a q.2 else 0) * (if q.1 = i' then a' q.2 else 0) = if i = i' then dot a a' else 0 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [ite_true]
    split_ifs
    · rfl
    · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_one (c c' : ℝ) (i i' : Fin d) : ∑ k : Fin d, (if k = i then c else 0) * (if k = i' then c' else 0) = if i = i' then c * c' else 0 := by
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]; split_ifs <;> simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem dot_ro (a a' : Fin d → ℝ) (c c' : ℝ) (i i' : Fin d) : dot (ro a c i) (ro a' c' i') = if i = i' then dot a a' + c * c' else 0 := by
  have h1 : dot (ro a c i) (ro a' c' i') = ∑ q : Fin d × Fin d, (if q.1 = i then a q.2 else 0) * (if q.1 = i' then a' q.2 else 0)
      + ∑ k : Fin d, (if k = i then c else 0) * (if k = i' then c' else 0) := by
    simp only [dot, ro, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [h1, sum_row, sum_one]; split_ifs <;> simp

theorem dot_ro3 (a a' : Fin d → ℝ) (c c' c2 c2' : ℝ) (i i' : Fin d) :
    dot (ro3 a c c2 i) (ro3 a' c' c2' i') = if i = i' then dot a a' + c * c' + c2 * c2' else 0 := by
  have h1 : dot (ro3 a c c2 i) (ro3 a' c' c2' i') = dot (ro a c i) (ro a' c' i') + ∑ k : Fin d, (if k = i then c2 else 0) * (if k = i' then c2' else 0) := by
    simp only [dot, ro3, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [h1, dot_ro, sum_one]; split_ifs <;> simp

theorem dot_ro_apply (a : Fin d → ℝ) (c : ℝ) (i : Fin d) (y : Rx d → ℝ) :
    dot (ro a c i) y = ∑ j, a j * y (Sum.inl (i, j)) + c * y (Sum.inr i) := by
  simp only [dot, ro, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp

theorem dot_ro3_apply (a : Fin d → ℝ) (c c2 : ℝ) (i : Fin d) (y : Rx d ⊕ Fin d → ℝ) :
    dot (ro3 a c c2 i) y = ∑ j, a j * y (Sum.inl (Sum.inl (i, j))) + c * y (Sum.inl (Sum.inr i)) + c2 * y (Sum.inr i) := by
  have h1 : dot (ro3 a c c2 i) y = dot (ro a c i) (fun s => y (Sum.inl s)) + ∑ k, (if k = i then c2 else 0) * y (Sum.inr k) := by
    simp only [dot, ro3, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [h1, dot_ro_apply]; simp

theorem dot_single1 (j : Fin d) (p : Fin d → ℝ) : dot (Pi.single j 1) p = p j := by simp [dot, Pi.single_apply]

/-- Reading matrix and vector, with the vector replaced by a mixture of `H p` and itself. -/
def mixL (p : Fin d → ℝ) (c c2 : ℝ) (y : Rx d → ℝ) : (Fin d × Fin d → ℝ) × (Fin d → ℝ) :=
  (fun s => y (Sum.inl s), fun i => c * ∑ j, p j * y (Sum.inl (i, j)) + c2 * y (Sum.inr i))

theorem measurable_mixL (p : Fin d → ℝ) (c c2 : ℝ) : Measurable (mixL p c c2) := by unfold mixL; fun_prop

/-- **Rotation.** -/
theorem rot_close (p : Fin d → ℝ) (ϑ : ℝ) {ρ : ℝ} (hρ : ρ = ϑ ^ 2 * dot p p) :
    TVLe (((gs (Fin d × Fin d)).prod (gs (Fin d))).map fun q => ((fun s => q.1 s + ϑ * p s.2 * q.2 s.1), q.2))
      (((gs (Fin d × Fin d)).prod (gs (Fin d))).map fun q => (q.1, fun i => ϑ / (1 + ρ) * ∑ j, p j * q.1 (i, j) + (√(1 + ρ))⁻¹ * q.2 i))
      (√(2 * (d * ρ ^ 2))) := by
  have hρ0 : 0 ≤ ρ := by rw [hρ]; have := dot_self_nonneg p; positivity
  have h1ρ : (1 : ℝ) + ρ ≠ 0 := by positivity
  set c := ϑ / (1 + ρ) with hc
  set c2 := (√(1 + ρ))⁻¹ with hc2
  have hc22 : c2 * c2 = (1 + ρ)⁻¹ := by rw [hc2, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  let v : Rx d → Rx d → ℝ := Sum.elim (fun s => ro (Pi.single s.2 1) (ϑ * p s.2) s.1) fun i => ro 0 1 i
  let v' : Rx d → Rx d ⊕ Fin d → ℝ := Sum.elim (fun s => ro3 (Pi.single s.2 1) (ϑ * p s.2) 0 s.1) fun i => ro3 (fun j => c * p j) (c * (ϑ * dot p p)) c2 i
  let u : Rx d → Rx d ⊕ Fin d → ℝ := Sum.elim (fun s => ro3 (Pi.single s.2 1) (ϑ * p s.2) 0 s.1) fun i => ro3 0 0 1 i
  have hv : ∀ s t, dot (v s) (v t) = dot (v' s) (v' t) := by
    rintro (⟨i, j⟩ | i) (⟨i', j'⟩ | i')
    · simp only [v, v', Sum.elim_inl, dot_ro, dot_ro3, mul_zero, add_zero]
    · simp only [v, v', Sum.elim_inl, Sum.elim_inr, dot_ro, dot_ro3, dot_single1, Pi.zero_apply, zero_mul, add_zero, zero_add]
      split_ifs
      · rw [hc, show ϑ / (1 + ρ) * p j + ϑ * p j * (ϑ / (1 + ρ) * (ϑ * dot p p)) = ϑ / (1 + ρ) * p j * (1 + ϑ ^ 2 * dot p p) by ring, ← hρ]
        field_simp
      · rfl
    · simp only [v, v', Sum.elim_inl, Sum.elim_inr, dot_ro, dot_ro3]
      rw [dot_comm (0 : Fin d → ℝ), dot_comm (fun j => c * p j), dot_single1, dot_single1]
      simp only [Pi.zero_apply, mul_zero, add_zero, zero_add]
      split_ifs
      · rw [hc, show ϑ / (1 + ρ) * p j' + ϑ / (1 + ρ) * (ϑ * dot p p) * (ϑ * p j') = ϑ / (1 + ρ) * p j' * (1 + ϑ ^ 2 * dot p p) by ring, ← hρ]
        field_simp
      · rfl
    · simp only [v, v', Sum.elim_inr, dot_ro, dot_ro3]
      split_ifs
      · have h0 : dot (0 : Fin d → ℝ) 0 = 0 := by simp [dot]
        have h5 : ∀ a D : ℝ, ϑ * a * (ϑ * a * D) + ϑ * a * (ϑ * D) * (ϑ * a * (ϑ * D)) = (ϑ ^ 2 * D) * (1 + ϑ ^ 2 * D) * (a * a) := fun a D => by ring
        rw [h0, NetPrice.dot_smul_left, NetPrice.dot_smul_right, hc22, hc, div_eq_mul_inv, h5, ← hρ]
        field_simp
        ring
      · rfl
  have key := (NetPrice.tvLe_gram u).map (measurable_mixL p c c2)
  have mv : ∀ {ι : Type} [Fintype ι] (w : Rx d → ι → ℝ), Measurable fun (y : ι → ℝ) (t : Rx d) => dot (w t) y := fun w =>
    Measurable.of_eval fun t => NetPrice.measurable_dot _
  have ms : Measurable fun y : Rx d → ℝ => ((fun s => y (Sum.inl s)), fun i => y (Sum.inr i)) := by fun_prop
  have m1 : Measurable fun q : (Fin d × Fin d → ℝ) × (Fin d → ℝ) => ((fun s : Fin d × Fin d => q.1 s + ϑ * p s.2 * q.2 s.1), q.2) := by fun_prop
  have m2 : Measurable fun q : (Fin d × Fin d → ℝ) × (Fin d → ℝ) => (q.1, fun i => c * ∑ j, p j * q.1 (i, j) + c2 * q.2 i) := by fun_prop
  have e2 : ((gs (Fin d × Fin d)).prod (gs (Fin d))).map (fun q => (q.1, fun i => c * ∑ j, p j * q.1 (i, j) + c2 * q.2 i)) = (gs (Rx d)).map (mixL p c c2) := by
    rw [← NetPrice.gs_sum, Measure.map_map m2 ms]; rfl
  have e1 : ((gs (Fin d × Fin d)).prod (gs (Fin d))).map (fun q => ((fun s => q.1 s + ϑ * p s.2 * q.2 s.1), q.2))
      = ((gs (Rx d ⊕ Fin d)).map fun y t => dot (u t) y).map (mixL p c c2) := by
    have a1 : ((gs (Fin d × Fin d)).prod (gs (Fin d))).map (fun q => ((fun s => q.1 s + ϑ * p s.2 * q.2 s.1), q.2))
        = ((gs (Rx d)).map fun y t => dot (v t) y).map fun y => ((fun s => y (Sum.inl s)), fun i => y (Sum.inr i)) := by
      rw [← NetPrice.gs_sum, Measure.map_map m1 ms, Measure.map_map ms (mv v)]
      congr 1
      funext y
      refine Prod.ext ?_ ?_
      · funext s
        simp only [Function.comp, v, Sum.elim_inl, dot_ro_apply]
        simp [Pi.single_apply]
      · funext i
        simp only [Function.comp, v, Sum.elim_inr, dot_ro_apply]
        simp
    rw [a1, NetPrice.map_dot_eq v v' hv, Measure.map_map ms (mv v'), Measure.map_map (measurable_mixL p c c2) (mv u)]
    congr 1
    funext y
    refine Prod.ext rfl ?_
    funext i
    simp only [Function.comp, mixL, v', u, Sum.elim_inl, Sum.elim_inr, dot_ro3_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero, one_mul]
    have b1 : ∀ j, ∑ j', (Pi.single j 1 : Fin d → ℝ) j' * y (Sum.inl (Sum.inl (i, j'))) = y (Sum.inl (Sum.inl (i, j))) := fun j => by simp [Pi.single_apply]
    simp only [b1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · unfold dot
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  refine key.mono (le_of_eq ?_)
  congr 2
  unfold NetPrice.gramErr
  have h2 : ∀ s t, (dot (u s) (u t) - if s = t then 1 else 0) ^ 2 = Sum.elim (fun a : Fin d × Fin d => Sum.elim (fun b : Fin d × Fin d =>
      if a.1 = b.1 then (ϑ ^ 2 * (p a.2 * p b.2)) ^ 2 else 0) (fun _ => 0) t) (fun _ => 0) s := by
    rintro (⟨i, j⟩ | i) (⟨i', j'⟩ | i')
    · simp only [u, Sum.elim_inl, dot_ro3, dot_single1, Sum.inl.injEq, Prod.mk.injEq, Pi.single_apply]
      by_cases h : i = i'
      · by_cases h' : j = j'
        · subst h; subst h'; simp; ring
        · subst h; simp [h']; ring
      · simp [h]
    · simp only [u, Sum.elim_inl, Sum.elim_inr, dot_ro3, dot_single1]
      simp
    · simp only [u, Sum.elim_inl, Sum.elim_inr, dot_ro3]
      simp [dot]
    · simp only [u, Sum.elim_inr, dot_ro3]
      by_cases h : i = i'
      · subst h; simp [dot]
      · simp [h]
  simp only [h2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  have h3 : ∀ i : Fin d, ∀ j : Fin d, ∑ i' : Fin d, ∑ j', (if i = i' then (ϑ ^ 2 * (p j * p j')) ^ 2 else 0) = ∑ j', (ϑ ^ 2 * (p j * p j')) ^ 2 := fun i j => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  have h4 : ∑ j, ∑ j', (ϑ ^ 2 * (p j * p j')) ^ 2 = (ϑ ^ 2) ^ 2 * (dot p p * dot p p) := by
    unfold dot
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j' _ => by ring
  rw [h4, hρ]; ring

end Secret
