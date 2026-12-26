import CVNet.Nondeg.PredictionFixed
/-! # Upper bound for the Brier risk of a network when one class dominates -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

attribute [local irreducible] netOut rdL in
theorem nd_risk_le {d m H : ℕ} (P : Measure (Smp d)) [IsProbabilityMeasure P] {π : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : LabelProb π P) (hπ : ∀ᵐ z ∂P, 3 / 4 ≤ π z.1) {c : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c ≤ 1) (θ : Par d m H) :
    ∫ z : Smp d, brier z.2 (netOut (rdL d m H z.1 θ)) ∂P
      ≤ 1 / 4 - (c - 1 / 2) * (1 - c) + 2 * ∫ z : Smp d, |prob1 (netOut (rdL d m H z.1 θ)) - c| ∂P := by
  obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ (Fin d) → ℝ, p = fun ξ => prob1 (netOut (rdL d m H ξ θ)) := ⟨_, rfl⟩
  have hpv : ∀ ξ, prob1 (netOut (rdL d m H ξ θ)) = p ξ := fun ξ => by rw [hp]
  have bpz : BM fun z : Smp d => p z.1 := by rw [hp]; exact nd_bm_prob_fix θ
  have bp : BM p := bpz.comp (φ := fun ξ : EuclideanSpace ℝ (Fin d) => ((ξ, true) : Smp d))
    (measurable_id.prodMk measurable_const)
  have p0 : ∀ ξ, 0 ≤ p ξ := fun ξ => by rw [← hpv]; exact (nd_prob1_pos _).le
  have p1 : ∀ ξ, p ξ ≤ 1 := fun ξ => by rw [← hpv]; exact nd_prob1_le_one _
  have bπ : BM π := ⟨h.meas, 1, fun x => abs_le.mpr ⟨by linarith [h.nonneg x], h.le_one x⟩⟩
  have bl : BM fun z : Smp d => lab01 z.2 := ⟨nd_measurable_lab01.comp measurable_snd, 1, fun z => nd_abs_lab01_le z.2⟩
  have bh : BM fun ξ => 1 - 2 * p ξ := (BM.const 1).sub (bp.const_mul 2)
  have e : ∀ z : Smp d, brier z.2 (netOut (rdL d m H z.1 θ)) = p z.1 ^ 2 + (1 - 2 * p z.1) * lab01 z.2 := by
    rintro ⟨ξ, y⟩
    cases y
    · show brier false (netOut (rdL d m H ξ θ)) = p ξ ^ 2 + (1 - 2 * p ξ) * lab01 false
      rw [nd_brier_false, hpv]; simp [lab01]
    · show brier true (netOut (rdL d m H ξ θ)) = p ξ ^ 2 + (1 - 2 * p ξ) * lab01 true
      rw [nd_brier_true, hpv]; simp only [lab01, ite_true]; ring
  have b1 : BM fun z : Smp d => p z.1 ^ 2 := bpz.pow 2
  have b2 : BM fun z : Smp d => (1 - 2 * p z.1) * lab01 z.2 := (bh.comp measurable_fst).mul bl
  have b3 : BM fun z : Smp d => (1 - 2 * p z.1) * π z.1 := (bh.comp measurable_fst).mul (bπ.comp measurable_fst)
  have b4 : BM fun z : Smp d => |p z.1 - c| := (bpz.sub (BM.const c)).abs
  simp only [e, hpv]
  rw [integral_add b1.integrable b2.integrable, h.cond _ bh, ← integral_add b1.integrable b3.integrable,
    ← integral_const_mul]
  have hr : ∫ z : Smp d, (1 / 4 - (c - 1 / 2) * (1 - c) + 2 * |p z.1 - c|) ∂P
      = 1 / 4 - (c - 1 / 2) * (1 - c) + ∫ z : Smp d, 2 * |p z.1 - c| ∂P := by
    rw [integral_add (BM.const _).integrable (b4.const_mul 2).integrable, integral_const, probReal_univ, one_smul]
  rw [← hr]
  refine integral_mono_ae (b1.add b3).integrable ((BM.const _).add (b4.const_mul 2)).integrable ?_
  filter_upwards [hπ] with z hz
  show p z.1 ^ 2 + (1 - 2 * p z.1) * π z.1 ≤ 1 / 4 - (c - 1 / 2) * (1 - c) + 2 * |p z.1 - c|
  have h0 := p0 z.1
  have h1 := p1 z.1
  have h2 := h.le_one z.1
  have h3 : (1 - 2 * c) * π z.1 ≤ (1 - 2 * c) * (3 / 4) := mul_le_mul_of_nonpos_left hz (by linarith)
  have h4 : (p z.1 - c) * (p z.1 + c - 2 * π z.1) ≤ 2 * |p z.1 - c| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  nlinarith

end CVNet
