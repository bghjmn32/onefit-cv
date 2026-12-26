import CVNet.Nondeg.Lipschitz
/-! # Adjoint of the readout and normalised operator norm of the data -/

open MeasureTheory Finset

namespace CVNet

section
variable {d m H K b : ℕ}

theorem nd_adj_rdL_snd (ξ : EuclideanSpace ℝ (Fin d)) (e : Rd m H) :
    ((ContinuousLinearMap.adjoint (rdL d m H ξ)) e).snd = e.snd := by
  refine ext_inner_left ℝ fun w => ?_
  have h1 : inner ℝ (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m × Fin d)), w) : Par d m H)
      ((ContinuousLinearMap.adjoint (rdL d m H ξ)) e)
      = inner ℝ w ((ContinuousLinearMap.adjoint (rdL d m H ξ)) e).snd := by
    rw [WithLp.prod_inner_apply]; simp
  have h2 : rdL d m H ξ (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m × Fin d)), w))
      = (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), w) : Rd m H) := by
    have hf : (rdL d m H ξ (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m × Fin d)), w))).fst = 0 := by
      ext i
      rw [rdL_fst]
      simp
    exact WithLp.ofLp_injective 2 (Prod.ext hf rfl)
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, h2, WithLp.prod_inner_apply]
  simp

theorem nd_card_trainPts_le (k : Fin K) (B : Finset (Pt K b)) :
    ((GDSpec.trainPts k B).card : ℝ) ≤ ((K : ℝ) - 1) * b := by
  have h1 : GDSpec.trainPts k B ⊆ (univ.erase k) ×ˢ (univ : Finset (Fin b)) := by
    intro p hp
    simp only [GDSpec.trainPts, Finset.mem_filter] at hp
    simp [hp.2.1]
  have h2 := Finset.card_le_card h1
  rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin] at h2
  have hK : 1 ≤ K := by have := k.isLt; omega
  calc ((GDSpec.trainPts k B).card : ℝ) ≤ (((K - 1) * b : ℕ) : ℝ) := by exact_mod_cast h2
    _ = ((K : ℝ) - 1) * b := by push_cast [Nat.cast_sub hK]; ring

/-- Normalised operator norm of the data matrix, `X / √L`. -/
noncomputable def nd_Xt (d m H : ℕ) {K b : ℕ} (x : Pt K b → Smp d) : ℝ :=
  stackNorm (fun z : Smp d => rdL d m H z.1) x / √(((K : ℝ) - 1) * b)

theorem nd_Xt_nonneg (x : Pt K b → Smp d) : 0 ≤ nd_Xt d m H x :=
  div_nonneg (stackNorm_nonneg _ x) (Real.sqrt_nonneg _)

end
end CVNet
