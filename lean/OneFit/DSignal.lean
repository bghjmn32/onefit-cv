import OneFit.DCurve
/-! # The signal: selection probabilities that are linear in the losses

The selection probabilities are linear in the losses of one fold. Replacing these losses by the losses of models that have not seen
one point `j` of the other fold changes the average of the loss at `j` by the product of the two first-order tables. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1)

namespace OneFit.BlkD

variable {b h m : ℕ} {ℓ A₀ : ℝ}

/-- The changes at all points caused by one deletion have a square sum of at most `ℓ²`. -/
theorem col_sq_le {φ : Finset (Fin b) → Fin b → ℝ} (T : Tame φ A₀ ℓ m) (j : Fin b) : ∑ i, d1 φ ∅ j i ^ 2 ≤ ℓ ^ 2 := by
  have h1 := T.first ∅ (by simp) (fun r => if r = j then 1 else 0)
  simpa using h1

/-- With all selection probabilities zero the average table is the table itself. -/
theorem meanTab_zero (Ψ : Finset (Fin b) → Fin b → ℝ) (r i : Fin b) : meanTab Ψ (fun _ => 0) r i = d1 Ψ ∅ r i := by
  rw [meanTab, EchoFit.BlkB.Ex_zero, Finset.erase_empty]

end OneFit.BlkD

open OneFit.BlkD in
/-- **The signal.** With selection probabilities `a + g φ ∅` and `a + g φ {j}` the averages of `Ψ · j` differ, summed over `j` and
divided by `g`, by minus the sum of the products of the two first-order tables, up to `C (ℓ² h + b g ℓ³)`. The constant depends on
the bound of `Ψ` only. -/
theorem OneFit.blockSignal (A₁ A₂ : ℝ) : OneFit.BlockSignal A₁ A₂ := by
  obtain ⟨C, hC, H⟩ := OneFit.blockCurve A₂
  refine ⟨C + 1, by linarith, ?_⟩
  intro b h ℓ W φ Ψ Tφ TΨ a g hg hp hp'
  have hℓ : 0 < ℓ := zero_lt_one.trans_le W.one_le
  have hb := b_pos W
  have hr : 0 ≤ (h : ℝ) / b := by positivity
  obtain ⟨p, hpdef⟩ : ∃ p : Fin b → ℝ, ∀ i, p i = a + g * φ ∅ i := ⟨_, fun _ => rfl⟩
  have hp0 : ∀ i, 0 ≤ p i := fun i => by rw [hpdef]; exact (hp i).1
  have hp1 : ∀ i, p i ≤ (h : ℝ) / b := fun i => by rw [hpdef]; exact (hp i).2
  have ep : (fun i => a + g * φ ∅ i) = p := funext fun i => (hpdef i).symm
  have hd : ∀ j i, p i - (a + g * φ {j} i) = g * d1 φ ∅ j i := fun j i => by
    rw [hpdef]; unfold d1; rw [insert_empty_eq]; ring
  -- one point `j`: first-order expansion of the average
  obtain ⟨E, hE⟩ : ∃ E : Fin b → ℝ, ∀ j, E j = Ex p (fun D => Ψ D j) - Ex (fun i => a + g * φ {j} i) (fun D => Ψ D j)
      + ∑ i, g * d1 φ ∅ j i * meanTab Ψ p i j := ⟨_, fun _ => rfl⟩
  have h1 : ∀ j, |E j| ≤ C * ℓ * (g ^ 2 * ℓ ^ 2) := fun j => by
    have h2 := ((H b h ℓ W Ψ TΨ p hp0 hp1).2 (fun i => a + g * φ {j} i) (fun i => (hp' j i).1) fun i => (hp' j i).2).1 j
    simp only [hd] at h2
    rw [hE]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h3 : ∑ i, (g * d1 φ ∅ j i) ^ 2 = g ^ 2 * ∑ i, d1 φ ∅ j i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (col_sq_le Tφ j) (sq_nonneg g)
  have h4 : |(∑ j, E j) / g| ≤ C * (b * g * ℓ ^ 3) := by
    rw [abs_div, abs_of_pos hg, div_le_iff₀ hg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- the average table against the table without deletions
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ j, ∑ i, d1 φ ∅ j i * (meanTab Ψ p i j - d1 Ψ ∅ i j) := ⟨_, rfl⟩
  have h5 : ∑ j, ∑ i, (meanTab Ψ p i j - d1 Ψ ∅ i j) ^ 2 ≤ C * ℓ ^ 2 * ((h : ℝ) ^ 2 / b) := by
    have h6 := ((H b h ℓ W Ψ TΨ p hp0 hp1).2 (fun _ => 0) (fun _ => le_refl _) fun _ => hr).2
    simp only [meanTab_zero, sub_zero] at h6
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hp0 i) (hp1 i) 2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h7 : ∑ j, ∑ i, d1 φ ∅ j i ^ 2 ≤ b * ℓ ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => col_sq_le Tφ j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h8 : R ^ 2 ≤ C * (ℓ ^ 2 * h) ^ 2 := by
    have h9 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin b × Fin b)) (fun k => d1 φ ∅ k.1 k.2)
      (fun k => meanTab Ψ p k.2 k.1 - d1 Ψ ∅ k.2 k.1)
    simp only [Fintype.sum_prod_type] at h9
    rw [← hR] at h9
    refine h9.trans ((mul_le_mul h7 h5 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans (le_of_eq ?_))
    field_simp
  have h10 : |R| ≤ (C + 1) * (ℓ ^ 2 * h) := by
    have h9 : C ≤ (C + 1) ^ 2 := by nlinarith [sq_nonneg C]
    refine abs_le_of_sq_le_sq (h8.trans ?_) (by positivity)
    rw [mul_pow (C + 1)]
    exact mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
  -- together
  have e : (∑ j, (Ex p (fun D => Ψ D j) - Ex (fun i => a + g * φ {j} i) (fun D => Ψ D j))) / g
      + ∑ j, ∑ i, d1 φ ∅ j i * d1 Ψ ∅ i j = (∑ j, E j) / g - R := by
    have e1 : ∑ j, E j = ∑ j, (Ex p (fun D => Ψ D j) - Ex (fun i => a + g * φ {j} i) (fun D => Ψ D j))
        + g * ∑ j, ∑ i, d1 φ ∅ j i * meanTab Ψ p i j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hE, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : R = ∑ j, ∑ i, d1 φ ∅ j i * meanTab Ψ p i j - ∑ j, ∑ i, d1 φ ∅ j i * d1 Ψ ∅ i j := by
      rw [hR, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, add_div, mul_div_cancel_left₀ _ hg.ne']
    ring
  rw [ep, e]
  have h11 : 0 ≤ b * g * ℓ ^ 3 := by positivity
  calc |(∑ j, E j) / g - R| ≤ |(∑ j, E j) / g| + |R| := abs_sub _ _
    _ ≤ C * (b * g * ℓ ^ 3) + (C + 1) * (ℓ ^ 2 * h) := add_le_add h4 h10
    _ ≤ (C + 1) * (ℓ ^ 2 * h + b * g * ℓ ^ 3) := by linarith
