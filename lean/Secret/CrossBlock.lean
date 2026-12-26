import Secret.CrossWick
/-! # The off-diagonal terms of the error variance -/

open MeasureTheory ProbabilityTheory Finset Filter
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot)
open scoped ENNReal NNReal Topology

namespace Secret
variable {K : ℕ}

/-- The six mean squares are eventually below any level. -/
theorem cross_ev (hK : 2 ≤ K) {R : ℝ} (hR : 0 < R) : ∀ᶠ p in evF K, ∀ (hard : Bool) (k l : Fin K), k ≠ l →
    ∫⁻ h, ENNReal.ofReal (((∫ ξ : Pt K p.b → Raw p.d, Yk hard p.e0 p.κ h ξ k * Yk hard p.e0 p.κ h ξ l ∂sampleLaw K p.b (pop 0))
      - cLim hard K / (K * (K - 1))) ^ 2) ∂prior K p.d ≤ ENNReal.ofReal (3 * R) := by
  refine eventually_all.2 fun hard => eventually_all.2 fun k => eventually_all.2 fun l => ?_
  by_cases hkl : k = l
  · exact Eventually.of_forall fun p h => absurd hkl h
  have fin : ∀ (p : Prm K) (k : Fin K), ∫⁻ z, ENNReal.ofReal (dot (Cz hard p false k z) (Cz hard p false k z) ^ 2) ∂gmN K p.b p.d ≠ ∞ := fun p k => by
    obtain ⟨C, _, hC⟩ := (ub_cov hard false false k k).get 2
    have h1 := hC p
    simp only [sq_abs] at h1
    exact (h1.trans_lt ENNReal.ofReal_lt_top).ne
  have ft : false ≠ true := Bool.false_ne_true
  filter_upwards [sm_same hard false k l hK hkl R hR, sm_same hard true k l hK hkl R hR, sm_cross hard false true k k ft R hR,
    sm_cross hard false true l l ft R hR, sm_cross hard false true k l ft R hR, sm_cross hard false true l k ft R hR] with p h1 h2 h3 h4 h5 h6 _
  exact cross_fixed p hard k l _ hR.le (fin p k) (fin p l) h1 h2 h3 h4 h5 h6

/-- **The off-diagonal terms.** -/
theorem crossBlock : CrossBlock := by
  intro K hK ρ hρ
  have ev := eventually_evF.1 (cross_ev hK (R := ρ ^ 2 / 3) (by positivity))
  have adm : Ev fun e κ b => 0 < e ∧ e ≤ 1 ∧ 1 ≤ κ ∧ κ ≤ b :=
    ⟨1, one_pos, fun e0 h0 hle => ⟨1, fun κ hκ => ⟨κ, fun b hb => ⟨h0, hle, hκ, hb⟩⟩⟩⟩
  refine (ev.and adm).mono fun e0 κ b h hard k l hkl => ?_
  obtain ⟨h, h0, h1, h2, h3⟩ := h
  have key := h ⟨e0, κ, b, h0, h1, hK, h2, h3⟩ rfl rfl rfl hard k l hkl
  have mF := (measurable_F (b := b) (d := dim K b κ) hard e0 κ k l).sub_const (cLim hard K / (K * (K - 1)))
  have h4 : ∫⁻ _h, ENNReal.ofReal ((fun _ => 1 : Secrets K (dim K b κ) → ℝ) _h) ∂prior K (dim K b κ) ≤ ENNReal.ofReal 1 := by
    rw [lintegral_const, measure_univ, mul_one]
  refine (lint_dom (prior K (dim K b κ)) (mF.pow_const 2) measurable_const (fun _ => sq_nonneg _) (fun _ => zero_le_one) (α := 1 / (2 * ρ)) (β := ρ / 2) (by positivity)
    (by positivity) (by positivity) zero_le_one (fun a => ?_) key h4).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  · set t := (∫ ξ : Pt K b → Raw (dim K b κ), Yk hard e0 κ a ξ k * Yk hard e0 κ a ξ l ∂sampleLaw K b (pop 0)) - cLim hard K / (K * (K - 1))
    have e : 1 / (2 * ρ) * t ^ 2 + ρ / 2 * 1 - |t| = 1 / (2 * ρ) * (|t| - ρ) ^ 2 := by rw [← sq_abs t]; field_simp; ring
    have : 0 ≤ 1 / (2 * ρ) * (|t| - ρ) ^ 2 := by positivity
    linarith
  · field_simp; ring

end Secret
