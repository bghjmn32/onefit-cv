import CVNet.NetDef
/-! # `tanh` networks: smoothness and polynomial growth -/

open MeasureTheory Finset

namespace CVNet

theorem netGrad_smooth (m H : ℕ) (y : Bool) : ContDiff ℝ 3 (netGrad m H y) := by
  exact_mod_cast contDiff_infty.1 (tg_temperate_netGrad y).1 3
theorem netGrad_le (m H : ℕ) : ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧ ∀ (y : Bool) (e : Rd m H), ∀ i ≤ 3,
    ‖iteratedFDeriv ℝ i (netGrad m H y) e‖ ≤ C * (1 + ‖e‖) ^ c :=
  tg_uniform_bound (netGrad m H) tg_temperate_netGrad 3

theorem netScore_smooth (m H : ℕ) (y : Bool) : ContDiff ℝ 3 fun e : Rd m H => brier y (netOut e) := by
  exact_mod_cast contDiff_infty.1 (tg_temperate_netScore y).1 3
theorem netScore_le (m H : ℕ) : ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧ ∀ (y : Bool) (e : Rd m H), ∀ i ≤ 3,
    ‖iteratedFDeriv ℝ i (fun e : Rd m H => brier y (netOut e)) e‖ ≤ C * (1 + ‖e‖) ^ c :=
  tg_uniform_bound (fun y (e : Rd m H) => brier y (netOut e)) tg_temperate_netScore 3
theorem brier_bdd (y : Bool) (f : ℝ) : |brier y f| ≤ 1 := by
  have h0 := Real.sigmoid_nonneg f
  have h1 := Real.sigmoid_le_one f
  have e : brier y f = (Real.sigmoid f - lab y) ^ 2 := rfl
  rw [e, abs_of_nonneg (sq_nonneg _)]
  cases y <;> simp only [lab, Bool.false_eq_true, ite_true, ite_false] <;> nlinarith

theorem gsum_eq_gradient {d m H K b : ℕ} (q : HP d m H K b) (x : Pt K b → Smp d) (k : Fin K)
    (B : Finset (Pt K b)) (t : ℕ) (hq : ∀ s, q.wt k t s = 1) (θ : Par d m H) :
    (netSpec q).gsum x k B t θ =
      gradient (fun θ : Par d m H => (((K : ℝ) - 1) * b)⁻¹ *
        ∑ s ∈ GDSpec.trainPts k B, logis (x s).2 (netOut (rdL d m H (x s).1 θ))) θ := by
  refine (HasGradientAt.gradient ?_).symm
  have h1 : ∀ s : Pt K b, HasFDerivAt (fun θ : Par d m H => logis (x s).2 (netOut (rdL d m H (x s).1 θ)))
      (InnerProductSpace.toDual ℝ (Par d m H) (ContinuousLinearMap.adjoint (rdL d m H (x s).1)
        (netGrad m H (x s).2 (rdL d m H (x s).1 θ)))) θ := fun s =>
    (tg_hasGradientAt_comp (rdL d m H (x s).1) θ
      ((tg_temperate_loss (x s).2).1.differentiable (by simp) _)).hasFDerivAt
  have h2 := (HasFDerivAt.fun_sum (u := GDSpec.trainPts k B) fun s _ => h1 s).const_mul (((K : ℝ) - 1) * b)⁻¹
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h2 using 1
  simp only [GDSpec.gsum, netSpec, hq, one_smul, map_smul, map_sum]
end CVNet
