import CVNet.Nondeg.Adjoint
/-! # Deterministic bound for the upper-layer part of a gradient step -/

open MeasureTheory Finset

namespace CVNet

section
variable {d m H K b : ℕ}

theorem nd_gsum_small_snd (q : HP d m H K b) (hK : 2 ≤ K) (hb : 1 ≤ b) {A V G : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hg : ∀ (y : Bool) (e : Rd m H), ‖e.snd‖ ≤ V → ‖netGrad m H y e‖ ≤ G) (x : Pt K b → Smp d) (k : Fin K)
    (B : Finset (Pt K b)) (t : ℕ) (hw : ∀ s, |q.wt k t s| ≤ A) (θ : Par d m H) (hθ : ‖θ.snd‖ ≤ V) :
    ‖((netSpec q).gsum x k B t θ).snd‖ ≤ A * G := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set L : ℝ := ((K : ℝ) - 1) * b with hL
  have hL0 : 0 < L := by rw [hL]; nlinarith
  set h : Pt K b → Rd m H := fun s => netGrad m H (x s).2 (rdL d m H (x s).1 θ) with hh
  have hhG : ∀ s, ‖h s‖ ≤ G := fun s => hg _ _ hθ
  have hAG : 0 ≤ A * G := mul_nonneg hA hG
  have hdef : (netSpec q).gsum x k B t θ
      = L⁻¹ • ∑ s ∈ GDSpec.trainPts k B, q.wt k t s • (ContinuousLinearMap.adjoint (rdL d m H (x s).1)) (h s) := rfl
  have hs : ((netSpec q).gsum x k B t θ).snd = L⁻¹ • ∑ s ∈ GDSpec.trainPts k B, q.wt k t s • (h s).snd := by
    rw [hdef]
    show WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m × Fin d)) (Up m H) (L⁻¹ • ∑ s ∈ GDSpec.trainPts k B, _) = _
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]
    congr 1
    exact nd_adj_rdL_snd _ _
  rw [hs, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hL0, inv_mul_le_iff₀ hL0]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ s ∈ GDSpec.trainPts k B, ‖q.wt k t s • (h s).snd‖ ≤ A * G := by
    intro s _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hw s) ((WithLp.norm_snd_le _ (h s)).trans (hhG s)) (norm_nonneg _) hA
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (nd_card_trainPts_le k B) hAG

end
end CVNet
