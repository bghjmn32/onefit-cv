import Secret.Defs
import Secret.GramForm
/-! # Limit of the error variance on the hard family -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Secret

variable {K : ℕ} {e0 : ℝ}

/-- Main part of the error variance on the hard family, from the Gram matrix and `β`. -/
noncomputable def VG (K : ℕ) (e0 : ℝ) (G : Fin K → Fin K → ℝ) (β : ℝ) : ℝ :=
  ∑ k, ∑ l, ((1 - e0) * (QG K G k l ^ (K - 1) * FG K G β k l + ((K : ℝ) - 1) * (QG K G k l ^ (K - 2) * (AG K G β l k * AG K G β k l)))
    + QG K G k l * (e0 * FG K G β k l))

/-- The Gram matrix of orthonormal vectors. -/
def GI (K : ℕ) (m p : Fin K) : ℝ := if m = p then 1 else 0

theorem QG_GI (hK : 2 ≤ K) (k l : Fin K) : QG K (GI K) k l = if k = l then 1 else ((K : ℝ) - 2) / ((K : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h3 : (K : ℝ) - 1 ≠ 0 := by linarith
  have hc : ∀ k : Fin K, ∑ m : Fin K, (if m = k then (1 : ℝ) else 0) = 1 := fun k => by simp
  have h1 : ∑ m ∈ univ.erase k, ∑ p ∈ univ.erase l, GI K m p = K - 1 - if k = l then 0 else 1 := by
    have e1 : ∀ m, ∑ p ∈ univ.erase l, GI K m p = 1 - if m = l then 1 else 0 := fun m => by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ l)]
      simp [GI]
    simp only [e1]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_sub_distrib, hc]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    split_ifs <;> ring
  unfold QG
  rw [h1]
  split_ifs
  · rw [sub_zero, inv_mul_cancel₀ h3]
  · field_simp; ring

theorem FG_GI (k l : Fin K) : FG K (GI K) 0 k l = (K : ℝ)⁻¹ * if k = l then 1 else 0 := by
  unfold FG GI; ring

theorem AG_GI (k l : Fin K) : AG K (GI K) 0 k l = (√((K : ℝ) - 1))⁻¹ * (√(K : ℝ))⁻¹ * if k = l then 0 else 1 := by
  unfold AG
  congr 1
  simp only [zero_mul, sub_zero]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)]
  simp only [GI, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> ring

theorem VG_GI (hK : 2 ≤ K) (e0 : ℝ) : VG K e0 (GI K) 0 = 1 + (1 - e0) * mu K := by
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h3 : (K : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (K : ℝ) ≠ 0 := by linarith
  set B : ℝ := (1 - e0) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2) * (K : ℝ)⁻¹ with hB
  have hs : (√((K : ℝ) - 1))⁻¹ * (√(K : ℝ))⁻¹ * ((√((K : ℝ) - 1))⁻¹ * (√(K : ℝ))⁻¹) = ((K : ℝ) - 1)⁻¹ * (K : ℝ)⁻¹ := by
    rw [mul_mul_mul_comm, ← mul_inv, ← mul_inv, Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt (by linarith)]
  have h1 : ∀ k l : Fin K, ((1 - e0) * (QG K (GI K) k l ^ (K - 1) * FG K (GI K) 0 k l
        + ((K : ℝ) - 1) * (QG K (GI K) k l ^ (K - 2) * (AG K (GI K) 0 l k * AG K (GI K) 0 k l))) + QG K (GI K) k l * (e0 * FG K (GI K) 0 k l))
      = B + if k = l then (K : ℝ)⁻¹ - B else 0 := fun k l => by
    rw [QG_GI hK, FG_GI, AG_GI, AG_GI]
    by_cases h : k = l
    · subst h; simp only [ite_true, one_pow]; ring
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), mul_one, mul_zero, zero_add, add_zero]
      rw [hs, hB]
      field_simp
  unfold VG
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold mu
  rw [hB]
  field_simp
  ring

theorem continuous_QG (k l : Fin K) : Continuous fun q : (Fin K → Fin K → ℝ) × ℝ => QG K q.1 k l := by unfold QG; fun_prop
theorem continuous_FG (k l : Fin K) : Continuous fun q : (Fin K → Fin K → ℝ) × ℝ => FG K q.1 q.2 k l := by unfold FG; fun_prop
theorem continuous_AG (k l : Fin K) : Continuous fun q : (Fin K → Fin K → ℝ) × ℝ => AG K q.1 q.2 k l := by unfold AG; fun_prop

theorem continuous_VG (e0 : ℝ) : Continuous fun q : (Fin K → Fin K → ℝ) × ℝ => VG K e0 q.1 q.2 := by
  unfold VG
  refine continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => ?_
  have h1 := continuous_QG k l; have h2 := continuous_FG k l; have h3 := continuous_AG k l; have h4 := continuous_AG l k
  exact (continuous_const.mul (((h1.pow _).mul h2).add (continuous_const.mul ((h1.pow _).mul (h4.mul h3))))).add (h1.mul (continuous_const.mul h2))

/-- Near an orthonormal Gram matrix and `β = 0` the main part is close to `1 + (1 - e0) μ_K`. -/
theorem VG_near (hK : 2 ≤ K) (e0 : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : Fin K → Fin K → ℝ) (β : ℝ), (∀ m p, |G m p - if m = p then 1 else 0| ≤ δ) → |β| ≤ δ →
      |VG K e0 G β - (1 + (1 - e0) * mu K)| ≤ h := by
  have hc := Metric.continuous_iff.1 (continuous_VG (K := K) e0) (GI K, 0) h hh
  obtain ⟨δ, hδ, H⟩ := hc
  refine ⟨δ / 2, half_pos hδ, fun G β hG hβ => ?_⟩
  have h1 : dist (G, β) (GI K, (0 : ℝ)) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_pi_lt_iff hδ).2 fun m => (dist_pi_lt_iff hδ).2 fun p => ?_, ?_⟩
    · rw [Real.dist_eq]; exact lt_of_le_of_lt (hG m p) (half_lt_self hδ)
    · rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hβ (half_lt_self hδ)
  have h2 := H _ h1
  rw [Real.dist_eq] at h2
  simp only [VG_GI hK] at h2
  exact h2.le

end Secret
