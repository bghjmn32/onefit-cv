import OneFit.BCross
/-! # Averages over a random group, weighted by the inverse selection probabilities

The weighted average over the group has the ordinary average as its mean, and its variance is at most `M² / (b c)` when the values are
at most `M` and the probabilities at least `c`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex)

namespace OneFit.BlkB

section Count
variable {b : ℕ} {p a : Fin b → ℝ}

/-- Average of the values `a` over the group `D`, weighted by the inverse selection probabilities `p`. -/
noncomputable def wavg (p a : Fin b → ℝ) (D : Finset (Fin b)) : ℝ := (∑ i ∈ D, a i * (p i)⁻¹) / b

/-- The weighted average over the random group is an unbiased estimate of the average. -/
theorem Ex_wavg (hp : ∀ i, 0 < p i) : Ex p (wavg p a) = (∑ i, a i) / b := by
  unfold wavg
  rw [EchoFit.Ex_div_const]
  congr 1
  have e : ∀ D : Finset (Fin b), ∑ i ∈ D, a i * (p i)⁻¹ = ∑ i, (if i ∈ D then a i * (p i)⁻¹ else 0) := fun D => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [EchoFit.Ex_congr e, EchoFit.Ex_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := EchoFit.Ex_ite_mem p i (a i * (p i)⁻¹) 0 (fun _ => 1)
  simp only [mul_one] at h
  rw [h, EchoFit.Ex_const, mul_zero, add_zero, mul_one]
  have := (hp i).ne'
  field_simp

/-- Its variance. -/
theorem Ex_wavg_sq_le {c M : ℝ} (hb : 0 < b) (hc : 0 < c) (hp : ∀ i, c ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ha : ∀ i, |a i| ≤ M) :
    Ex p (fun D => (wavg p a D - (∑ i, a i) / b) ^ 2) ≤ M ^ 2 / (b * c) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hp0 : ∀ i, 0 < p i := fun i => hc.trans_le (hp i)
  have h := EchoFit.Ex_var_le (fun i => (hp0 i).le) hp1 (wavg p a)
  rw [Ex_wavg hp0] at h
  refine h.trans ?_
  have h1 : ∀ j, p j * Ex p (fun D => (wavg p a D - wavg p a (insert j D)) ^ 2) ≤ M ^ 2 / ((b : ℝ) ^ 2 * c) := by
    intro j
    have h2 : ∀ D, (wavg p a D - wavg p a (insert j D)) ^ 2 ≤ (a j * (p j)⁻¹ / b) ^ 2 := fun D => by
      by_cases hj : j ∈ D
      · rw [Finset.insert_eq_of_mem hj, sub_self, zero_pow two_ne_zero]; positivity
      · unfold wavg
        rw [Finset.sum_insert hj]
        exact le_of_eq (by ring)
    have h3 : (a j) ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.mp (ha j)).1 (abs_le.mp (ha j)).2
    have h4 := (EchoFit.Ex_mono (fun i => (hp0 i).le) hp1 h2).trans (le_of_eq (EchoFit.Ex_const p _))
    refine (mul_le_mul_of_nonneg_left h4 (hp0 j).le).trans ?_
    have h5 := (hp0 j).ne'
    have e : p j * (a j * (p j)⁻¹ / b) ^ 2 = a j ^ 2 / ((b : ℝ) ^ 2 * p j) := by field_simp
    rw [e]
    have h6 := hp j
    gcongr
  refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Count

end OneFit.BlkB
