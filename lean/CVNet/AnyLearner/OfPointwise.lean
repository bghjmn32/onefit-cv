import CVNet.AnyLearner.Interface
import CVNet.NormalApprox.Coupling
/-! # Pointwise bounds give the interface

If deleting one training point moves every held-out loss by at most `c / n`, possibly after another
point has been deleted, and every second-order deletion difference is at most `c / n²`, then both
tables have operator norm at most `c`, and the interface holds with `ℓ = c √log(e n)` and an empty bad event. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

theorem one_le_log_exp_mul_size {K b : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) :
    1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := by
  have hn := four_le_size hK hb
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (K : ℝ) * b)]

/-- Pointwise bounds of order `1/n` and `1/n²` give the interface. -/
noncomputable def CVArray.DeletionTables.ofPointwise {Z : Type u} [MeasurableSpace Z] {K b : ℕ}
    {A : CVArray Z K b} {P : Measure Z} {A₀ c₀ c : ℝ} (hK : 2 ≤ K) (hb : 2 ≤ b) (hc : 1 ≤ c)
    (bdd : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀)
    (h1 : ∀ (x : Pt K b → Z) (p j : Pt K b) (B : Finset (Pt K b)), p.1 ≠ j.1 → B.card ≤ 1 →
      |A.loss x p B - A.loss x p (insert j B)| ≤ c / ((K : ℝ) * b))
    (h2 : ∀ (x : Pt K b → Z) (p q r : Pt K b), q.1 ≠ p.1 → r.1 ≠ p.1 → r ≠ q →
      |A.del2 x p q r| ≤ c / ((K : ℝ) * b) ^ 2)
    (nondeg : c₀ ≤ A.s2 P) :
    A.DeletionTables P A₀ c₀ 0 (c * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  have hn4 := four_le_size hK hb
  have hlog := one_le_log_exp_mul_size hK hb
  have hs1 : 1 ≤ √(Real.log (Real.exp 1 * ((K : ℝ) * b))) := Real.one_le_sqrt.mpr hlog
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hbn : (b : ℝ) ≤ (K : ℝ) * b := le_mul_of_one_le_left hb0 hK1
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  set ℓ := c * √(Real.log (Real.exp 1 * n)) with hℓ
  have hcℓ : c ≤ ℓ := le_mul_of_one_le_right (by linarith) hs1
  have hc2 : c ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (by linarith) hcℓ 2
  have hfil : ∀ (s : Finset (Pt K b)), (s.card : ℝ) ≤ n := by
    intro s
    have h : (s.card : ℝ) ≤ (Fintype.card (Pt K b) : ℝ) := by exact_mod_cast Finset.card_le_univ s
    rwa [NormalApprox.card_pt] at h
  exact
    { good := Set.univ
      measurable_good := MeasurableSet.univ
      bdd := bdd
      prob := by simp
      entry := fun x _ p j B hpj hB => by
        refine (h1 x p j B hpj hB).trans ?_
        have hsn : 1 ≤ √n := Real.one_le_sqrt.mpr (by linarith)
        rw [div_le_div_iff₀ hn0 (by linarith)]
        have h3 : √n ≤ n := by nlinarith [Real.sq_sqrt hn0.le]
        exact mul_le_mul hcℓ h3 (by linarith) (by linarith)
      first := fun x _ k v => by
        set V := ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), v r ^ 2 with hV
        have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h3 : ∀ i ∈ (univ : Finset (Fin b)), (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k),
            v r * (A.loss x (k, i) ∅ - A.loss x (k, i) {r})) ^ 2 ≤ V * (c ^ 2 / n) := by
          intro i _
          refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hV0)
          refine (Finset.sum_le_card_nsmul _ _ ((c / n) ^ 2) fun r hr => ?_).trans ?_
          · simp only [mem_filter, mem_univ, true_and] at hr
            have h4 := h1 x (k, i) r ∅ (Ne.symm hr) (by simp)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h4 2
          · rw [nsmul_eq_mul]
            refine (mul_le_mul_of_nonneg_right (hfil _) (sq_nonneg _)).trans (le_of_eq ?_)
            field_simp
        refine (Finset.sum_le_sum h3).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (b : ℝ) * (V * (c ^ 2 / n)) = c ^ 2 * V * (b / n) := by ring
          _ ≤ c ^ 2 * V * 1 := mul_le_mul_of_nonneg_left ((div_le_one hn0).mpr hbn) (by positivity)
          _ ≤ ℓ ^ 2 * V := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hc2 hV0
      second := fun x _ k v => by
        set V := ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), v r ^ 2 with hV
        have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h3 : ∀ i ∈ (univ : Finset (Fin b)), ∑ q ∈ univ.filter (fun q : Pt K b => q.1 ≠ k),
            (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k ∧ r ≠ q), v r * A.del2 x (k, i) q r) ^ 2
              ≤ n * (V * (c ^ 2 / n ^ 3)) := by
          intro i _
          refine (Finset.sum_le_card_nsmul _ _ (V * (c ^ 2 / n ^ 3)) fun q hq => ?_).trans ?_
          · simp only [mem_filter, mem_univ, true_and] at hq
            refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ ?_ ?_ hV0)
            · refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun _ _ _ => sq_nonneg _
              simp only [mem_filter, mem_univ, true_and] at hr ⊢
              exact hr.1
            · refine (Finset.sum_le_card_nsmul _ _ ((c / n ^ 2) ^ 2) fun r hr => ?_).trans ?_
              · simp only [mem_filter, mem_univ, true_and] at hr
                have h4 := h2 x (k, i) q r hq hr.1 hr.2
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) h4 2
              · rw [nsmul_eq_mul]
                refine (mul_le_mul_of_nonneg_right (hfil _) (sq_nonneg _)).trans (le_of_eq ?_)
                field_simp
            · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
          · rw [nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hfil _) (by positivity)
        refine (Finset.sum_le_sum h3).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h5 : (b : ℝ) / n ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        calc (b : ℝ) * (n * (V * (c ^ 2 / n ^ 3))) = c ^ 2 * V * (b / n ^ 2) := by field_simp
          _ ≤ c ^ 2 * V * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ ≤ ℓ ^ 2 * V := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hc2 hV0
      one_le := hc.trans hcℓ
      log_le := by
        rw [hℓ, mul_pow, Real.sq_sqrt (by linarith)]
        exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hc)
      nondeg := nondeg }

end CVNet
