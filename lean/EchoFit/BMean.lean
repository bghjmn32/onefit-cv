import EchoFit.BKappa
/-! # The average response of a tame set function is its first-order expansion -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

namespace BlkB

omit [Tuning] in
/-- With all selection probabilities zero the group is empty. -/
theorem Ex_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Finset ι → ℝ) : Ex (fun _ : ι => (0 : ℝ)) F = F ∅ := by
  unfold Ex
  rw [Finset.sum_eq_single ∅]
  · simp [wt]
  · intro G _ hG
    obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hG
    unfold wt
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end BlkB

open BlkB in
/-- The average of a tame set function is its first-order expansion up to `ℓ Σ p²`. -/
theorem blockMean (A₁ : ℕ) (A₀ : ℝ) : BlockMean A₁ A₀ := by
  obtain ⟨C, hC, K⟩ := kappa_lip A₁ A₀
  refine ⟨C, hC, ?_⟩
  intro b h ℓ S Φ T p hp0 hp1 hps
  have hP : 0 ≤ ∑ j, p j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key := sum_sq_sub_le (fun i s => Ex (fun j => 0 + s * p j) (fun G => Φ G i) + s * ∑ j, p j * d1 Φ ∅ j i)
    (fun i s => -∑ j, p j * (Ex (fun j => 0 + s * p j) (fun H => d1 Φ (H.erase j) j i)
        - Ex (fun _ => 0) (fun H => d1 Φ (H.erase j) j i)))
    (M := C * ℓ ^ 2 * (∑ j, p j ^ 2) ^ 2) ?_ ?_
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) key
    have e1 : (fun j => 0 + 1 * p j) = p := funext fun j => by ring
    have e0 : (fun j => 0 + 0 * p j) = fun _ => (0 : ℝ) := funext fun j => by ring
    simp only [e1, e0, Ex_zero]
    ring
  · intro i s _
    have h1 := (hasDerivAt_Ex (fun _ => 0) p (fun G => Φ G i) s).add
      ((hasDerivAt_id s).mul_const (∑ j, p j * d1 Φ ∅ j i))
    refine h1.congr_deriv ?_
    rw [one_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Ex_zero, Finset.erase_empty]
    have h2 : Ex (fun j => 0 + s * p j) (fun G => Φ (insert j G) i - Φ (G.erase j) i)
        = -Ex (fun j => 0 + s * p j) (fun H => d1 Φ (H.erase j) j i) := by
      rw [← Ex_neg]
      exact Ex_congr fun G => by unfold d1; rw [Finset.insert_erase_eq_insert]; ring
    rw [h2]; ring
  · intro s hs
    have hq0 : ∀ j, 0 ≤ 0 + s * p j := fun j => by rw [zero_add]; exact mul_nonneg hs.1 (hp0 j)
    have hq1 : ∀ j, 0 + s * p j ≤ p j := fun j => by rw [zero_add]; exact mul_le_of_le_one_left (hp0 j) hs.2
    have h1 := K b h ℓ S Φ T (fun j => 0 + s * p j) (fun _ => 0) hq0 (fun j => (hq1 j).trans (hp1 j))
      ((Finset.sum_le_sum fun j _ => hq1 j).trans hps) (fun _ => le_refl _) (fun _ => theta_pos.le) (by simp)
    have h2 : ∑ r, (0 + s * p r - 0) ^ 2 ≤ ∑ r, p r ^ 2 := Finset.sum_le_sum fun r _ => by
      rw [sub_zero]; exact pow_le_pow_left₀ (hq0 r) (hq1 r) 2
    have h3 : ∀ i : Fin b, (-∑ j, p j * (Ex (fun j => 0 + s * p j) (fun H => d1 Φ (H.erase j) j i)
        - Ex (fun _ => 0) (fun H => d1 Φ (H.erase j) j i))) ^ 2
        ≤ (∑ j, p j ^ 2) * ∑ j, (Ex (fun j => 0 + s * p j) (fun H => d1 Φ (H.erase j) j i)
        - Ex (fun _ => 0) (fun H => d1 Φ (H.erase j) j i)) ^ 2 := fun i => by
      rw [neg_sq]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    rw [← Finset.mul_sum]
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C * ℓ ^ 2))
    calc _ ≤ (∑ j, p j ^ 2) * (C * ℓ ^ 2 * ∑ r, p r ^ 2) := mul_le_mul_of_nonneg_left h4 hP
      _ = _ := by ring

end EchoFit
