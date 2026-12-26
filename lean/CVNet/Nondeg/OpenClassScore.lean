import CVNet.Nondeg.OpenClass
/-! # Training in the open set is training with small steps -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

theorem nd_near_smallStep {d m H K b : ℕ} {q : HP d m H K b} {T : ℕ} {A C₀ r η₀ : ℝ} (hC₀ : 0 < C₀)
    (hq : q.Near T A (C₀ / 2) r η₀) (hr : r ≤ C₀ / 2) : q.SmallStep T A C₀ η₀ := by
  refine ⟨fun k => ?_, hq.keep_eq, hq.mom_le, hq.lr_le, hq.ext_le, hq.wt_le⟩
  have h1 : ‖q.init k‖ ≤ ‖q.init k - biasInit d m H (C₀ / 2)‖ + ‖biasInit d m H (C₀ / 2)‖ := by
    simpa using norm_add_le (q.init k - biasInit d m H (C₀ / 2)) (biasInit d m H (C₀ / 2))
  have h2 : ‖biasInit d m H (C₀ / 2)‖ = C₀ / 2 := by rw [nd_norm_biasInit, abs_of_pos (by linarith)]
  have := hq.init_near k
  linarith

theorem nd_Rhat_le {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)
    [IsProbabilityMeasure P] {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hK : K ≠ 0) (hb : b ≠ 0)
    {β : (Pt K b → Z) → ℝ} (hβ : Integrable β (sampleLaw K b P)) (h : ∀ x k, ∫ ζ, A.φ x k ∅ ζ ∂P ≤ β x) :
    ∫ x, A.Rhat x ∂sampleLaw K b P ≤ ∫ x, β x ∂sampleLaw K b P := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  rw [A.nd_integral_Rhat P hM hb, div_le_iff₀ hKr]
  have hk : ∀ k ∈ (univ : Finset (Fin K)), ∫ ζ, A.meanLoss P k ζ ∂P ≤ ∫ x, β x ∂sampleLaw K b P := by
    intro k _
    have hBM : BM fun q : (Pt K b → Z) × Z => A.φ q.1 k ∅ q.2 := ⟨A.meas k ∅, M, fun q => hM q.1 k ∅ q.2⟩
    have h1 : ∫ x, ∫ ζ, A.φ x k ∅ ζ ∂P ∂sampleLaw K b P = ∫ ζ, A.meanLoss P k ζ ∂P :=
      integral_integral_swap (f := fun x ζ => A.φ x k ∅ ζ) hBM.integrable
    rw [← h1]
    exact integral_mono (BM.integral_right hBM P).integrable hβ fun x => h x k
  refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end CVNet
