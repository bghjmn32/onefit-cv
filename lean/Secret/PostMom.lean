import BB.Wick
import NetPrice.Gs
/-! # Second moments of the bilinear forms in the posterior comparison -/

open MeasureTheory ProbabilityTheory Finset
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

variable {d : ℕ}

/-- `(H p)_i`. -/
def mv (h : Fin d × Fin d → ℝ) (p : Fin d → ℝ) (i : Fin d) : ℝ := ∑ j, p j * h (i, j)

theorem measurable_mv (p : Fin d → ℝ) : Measurable fun h : Fin d × Fin d → ℝ => mv h p := by unfold mv; fun_prop

/-- Coefficient vector of `(H p)_i`. -/
def rw1 (p : Fin d → ℝ) (i : Fin d) : Fin d × Fin d → ℝ := fun q => if q.1 = i then p q.2 else 0

theorem mv_eq (h : Fin d × Fin d → ℝ) (p : Fin d → ℝ) (i : Fin d) : mv h p i = dot (rw1 p i) h := by
  unfold mv dot rw1
  symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem dot_rw1 (p q : Fin d → ℝ) (i i' : Fin d) : dot (rw1 p i) (rw1 q i') = if i = i' then dot p q else 0 := by
  unfold rw1
  show ∑ s : Fin d × Fin d, _ = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [ite_true]
    split_ifs
    · rfl
    · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Mean square of a linear form. -/
theorem sq_lin {ι : Type*} [Fintype ι] (w : ι → ℝ) : Integrable (fun h => dot w h ^ 2) (gs ι) ∧ ∫ h, dot w h ^ 2 ∂gs ι = dot w w := by
  have h1 := PriceOfTable.BB.integral_dot_mul (κ := ι) w w
  have h2 : Integrable (fun h : ι → ℝ => dot w h * dot w h) (gs ι) :=
    (PriceOfTable.BB.memLp_dot (κ := ι) w).integrable_mul (PriceOfTable.BB.memLp_dot (κ := ι) w)
  simp only [← sq] at h2
  refine ⟨h2, ?_⟩
  simp only [sq]
  exact h1

/-- `E ⟨H p, r⟩² = |p|² |r|²`. -/
theorem mse_lin (p r : Fin d → ℝ) : Integrable (fun h => dot (mv h p) r ^ 2) (gs (Fin d × Fin d)) ∧
    ∫ h, dot (mv h p) r ^ 2 ∂gs (Fin d × Fin d) = dot p p * dot r r := by
  have h1 : ∀ h : Fin d × Fin d → ℝ, dot (mv h p) r = dot (fun s : Fin d × Fin d => r s.1 * p s.2) h := fun h => by
    unfold dot mv
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : dot (fun s : Fin d × Fin d => r s.1 * p s.2) (fun s : Fin d × Fin d => r s.1 * p s.2) = dot p p * dot r r := by
    unfold dot
    rw [Fintype.sum_prod_type, mul_comm, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [← h2]
  exact sq_lin _

/-- `E (⟨H p, H q⟩ - d ⟨p, q⟩)² = d (|p|² |q|² + ⟨p, q⟩²)`. -/
theorem mse_quad (p q : Fin d → ℝ) : Integrable (fun h => (dot (mv h p) (mv h q) - d * dot p q) ^ 2) (gs (Fin d × Fin d)) ∧
    ∫ h, (dot (mv h p) (mv h q) - d * dot p q) ^ 2 ∂gs (Fin d × Fin d) = d * (dot p p * dot q q + dot p q ^ 2) := by
  have h1 : ∀ h : Fin d × Fin d → ℝ, dot (mv h p) (mv h q) = ∑ i : Fin d, 1 * ((rw1 p i ⬝ᵥ h) * (rw1 q i ⬝ᵥ h)) := fun h => by
    unfold dot
    exact Finset.sum_congr rfl fun i _ => by rw [one_mul, mv_eq, mv_eq]; rfl
  have i1 := PriceOfTable.BB.integrable_avg_sq (κ := Fin d × Fin d) (fun _ : Fin d => (1 : ℝ)) (rw1 p) (rw1 q) (d * dot p q)
  have i2 := PriceOfTable.BB.avg_mse (κ := Fin d × Fin d) (fun _ : Fin d => (1 : ℝ)) (rw1 p) (rw1 q) (d * dot p q)
  simp only [h1]
  refine ⟨i1, i2.trans ?_⟩
  have e : ∀ (a b : Fin d → ℝ) (i j : Fin d), rw1 a i ⬝ᵥ rw1 b j = if i = j then dot a b else 0 := dot_rw1
  simp only [e, ite_true, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
  have e2 : ∀ i j : Fin d, ((if i = j then dot p p else 0) * (if i = j then dot q q else 0) + (if i = j then dot p q else 0) * if i = j then dot q p else 0)
      = if i = j then dot p p * dot q q + dot p q ^ 2 else 0 := fun i j => by
    split_ifs
    · rw [dot_comm q p]; ring
    · ring
  simp only [e2, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Chebyshev's inequality from a mean square. -/
theorem cheb {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] {f : A → ℝ} (hi : Integrable (fun a => f a ^ 2) μ)
    {v s : ℝ} (hs : 0 < s) (hv : ∫ a, f a ^ 2 ∂μ ≤ v) : μ.real {a | ¬ |f a| ≤ s} ≤ v / s ^ 2 := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun a => f a ^ 2) (ae_of_all _ fun a => sq_nonneg _) hi (s ^ 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) (h1.trans hv)
  intro a ha
  simp only [Set.mem_ofPred_eq, not_le] at ha ⊢
  rw [← sq_abs (f a)]
  exact pow_le_pow_left₀ hs.le ha.le 2

end Secret
