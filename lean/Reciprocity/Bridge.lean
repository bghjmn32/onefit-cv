import Reciprocity.Influence
/-! # The curve as a covariance, and other links between the plain statements and the definitions of this development -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

attribute [local irreducible] gl

section Bridge
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n : ℕ}

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] in
/-- `pull₀` with the number of further rows written in another way. -/
lemma pull₀_of_len {r n c : ℕ} (e : r = n - (c + 1)) (u : 𝒰) (s : Fin c → Z) (z w : Z) :
    ∫ t : Fin r → Z, gl T P u (rows s + {w} + rows t) z ∂(Measure.pi fun _ => P) = pull₀ T P n c u s z w := by
  subst e; rfl

/-- A function that has mean zero over its middle argument has mean zero. -/
lemma mean_zero_mid {V : Type*} [MeasurableSpace V] {ρ : Measure V} [IsProbabilityMeasure ρ] {F : 𝒰 × Z × V → ℝ}
    (h0 : ∀ u v, ∫ z, F (u, z, v) ∂P = 0) : ∫ q, F q ∂ν.prod (P.prod ρ) = 0 := by
  by_cases hF : Integrable F (ν.prod (P.prod ρ))
  · rw [integral_prod _ hF]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hF.prod_right_ae] with u hu
    rw [integral_prod_symm _ hu]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v => h0 u v)
  · exact integral_undef hF

/-- The curve is the covariance of the centred losses of two models that share `c` rows. -/
theorem cov_eq_ov (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (ν : Measure 𝒰) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (n c : ℕ) : cov[fun q : 𝒰 × Z × (Fin c → Z) × (Fin (n - c) → Z) × (Fin (n - c) → Z) =>
          gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.1) q.2.1,
        fun q => gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.2) q.2.1; ovLaw P ν n c] = ov T P ν n c := by
  have e1 : ∫ q, gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.1) q.2.1 ∂ovLaw P ν n c = 0 := by
    refine mean_zero_mid (F := fun q : 𝒰 × Z × (Fin c → Z) × (Fin (n - c) → Z) × (Fin (n - c) → Z) =>
      gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.1) q.2.1) fun u v => ?_
    show ∫ z, gl T P u (rows v.1 + rows v.2.1) z ∂P = 0
    exact gl_mean u _
  have e2 : ∫ q, gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.2) q.2.1 ∂ovLaw P ν n c = 0 := by
    refine mean_zero_mid (F := fun q : 𝒰 × Z × (Fin c → Z) × (Fin (n - c) → Z) × (Fin (n - c) → Z) =>
      gl T P q.1 (rows q.2.2.1 + rows q.2.2.2.2) q.2.1) fun u v => ?_
    show ∫ z, gl T P u (rows v.1 + rows v.2.2) z ∂P = 0
    exact gl_mean u _
  unfold covariance
  simp only [e1, e2, sub_zero]
  rfl

end Bridge

end Reciprocity
