import CVNet.Nondeg.Adjoint
/-! # Bound for a gradient step -/

open MeasureTheory Finset

namespace CVNet

section
variable {d m H K b : ℕ}

theorem nd_gsum_small_op (q : HP d m H K b) (hK : 2 ≤ K) (hb : 1 ≤ b) {A V G : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hg : ∀ (y : Bool) (e : Rd m H), ‖e.snd‖ ≤ V → ‖netGrad m H y e‖ ≤ G) (x : Pt K b → Smp d) (k : Fin K)
    (B : Finset (Pt K b)) (t : ℕ) (hw : ∀ s, |q.wt k t s| ≤ A) (θ : Par d m H) (hθ : ‖θ.snd‖ ≤ V) :
    ‖(netSpec q).gsum x k B t θ‖ ≤ A * G * nd_Xt d m H x := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set L : ℝ := ((K : ℝ) - 1) * b with hL
  have hL0 : 0 < L := by rw [hL]; nlinarith
  set h : Pt K b → Rd m H := fun s => netGrad m H (x s).2 (rdL d m H (x s).1 θ) with hh
  have hhG : ∀ s, ‖h s‖ ≤ G := fun s => hg _ _ hθ
  have hAG : 0 ≤ A * G := mul_nonneg hA hG
  have hdef : (netSpec q).gsum x k B t θ
      = L⁻¹ • ∑ s ∈ GDSpec.trainPts k B, q.wt k t s • (ContinuousLinearMap.adjoint (rdL d m H (x s).1)) (h s) := rfl
  set β : Pt K b → Rd m H := fun s => if s ∈ GDSpec.trainPts k B then q.wt k t s • h s else 0 with hβ
  have hsum : ∑ s ∈ GDSpec.trainPts k B, q.wt k t s • (ContinuousLinearMap.adjoint (rdL d m H (x s).1)) (h s)
      = ∑ s, (ContinuousLinearMap.adjoint (rdL d m H (x s).1)) (β s) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun s => s ∈ GDSpec.trainPts k B)]
    have h0 : ∑ s ∈ univ.filter (fun s => s ∉ GDSpec.trainPts k B),
        (ContinuousLinearMap.adjoint (rdL d m H (x s).1)) (β s) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs' : s ∉ GDSpec.trainPts k B := (Finset.mem_filter.mp hs).2
      simp only [hβ, ite_eq_right hs', map_zero]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [hβ, ite_eq_left hs, map_smul]
  have hop : ∀ ϑ : Par d m H, √(∑ s, ‖rdL d m H (x s).1 ϑ‖ ^ 2)
      ≤ stackNorm (fun z : Smp d => rdL d m H z.1) x * ‖ϑ‖ := fun ϑ => stack_le (fun z : Smp d => rdL d m H z.1) x ϑ
  have hadj := grp_adj (fun s => rdL d m H (x s).1) (stackNorm_nonneg _ x) hop β
  have hN : l2N (fun s => ‖β s‖) ≤ √L * (A * G) := by
    refine l2N_le_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) hAG) ?_
    rw [mul_pow, Real.sq_sqrt hL0.le]
    have h1 : ∀ s, ‖β s‖ ^ 2 ≤ if s ∈ GDSpec.trainPts k B then (A * G) ^ 2 else 0 := by
      intro s
      by_cases hs : s ∈ GDSpec.trainPts k B
      · simp only [hβ, ite_eq_left hs]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hw s) (hhG s) (norm_nonneg _) hA
      · simp only [hβ, ite_eq_right hs]
        simp
    refine (Finset.sum_le_sum fun s _ => h1 s).trans ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (nd_card_trainPts_le k B) (sq_nonneg _)
  rw [hdef, hsum, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hL0, inv_mul_le_iff₀ hL0]
  refine (hadj.trans (mul_le_mul_of_nonneg_left hN (stackNorm_nonneg _ x))).trans (le_of_eq ?_)
  have hsq : √L * √L = L := Real.mul_self_sqrt hL0.le
  have hs0 : √L ≠ 0 := (Real.sqrt_pos.mpr hL0).ne'
  unfold nd_Xt
  rw [← hL]
  calc stackNorm (fun z : Smp d => rdL d m H z.1) x * (√L * (A * G))
      = A * G * (stackNorm (fun z : Smp d => rdL d m H z.1) x / √L) * (√L * √L) := by field_simp
    _ = L * (A * G * (stackNorm (fun z : Smp d => rdL d m H z.1) x / √L)) := by rw [hsq]; ring

end
end CVNet
