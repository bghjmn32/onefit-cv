import CVNet.DeployedModel
import CVNet.Tangent.Measurable
import CVNet.Step
/-! # One sample: growth, Taylor remainders, population averages

`GDSpec.siz c z = (1 + ‖read z‖)^(c+3)` measures the size of a sample. While the parameters stay in a ball of radius `ρ ≥ 1`,
the gradient term, its derivative, the derivative of the score and all second-order remainders are at most `capQ κ ρ * siz c z`
(`Inst.samp`). Under `RowHyp` the size has moments of every order (`siz_mom`). -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- A family of linear maps, measurable in every direction, is strongly measurable for the operator norm. -/
theorem aesm_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (P : Measure Z) (D : Z → Θ →L[ℝ] F) (h : ∀ v, Measurable fun z => D z v) : AEStronglyMeasurable D P := by
  let L : Fin (Module.finrank ℝ Θ) → F →ₗ[ℝ] (Θ →L[ℝ] F) := fun i =>
    { toFun := fun f => (innerSL ℝ (stdOrthonormalBasis ℝ Θ i)).smulRight f
      map_add' := fun f g => by ext v; simp
      map_smul' := fun a f => ContinuousLinearMap.ext fun v => smul_comm _ _ _ }
  have e : D = fun z => ∑ i, L i (D z (stdOrthonormalBasis ℝ Θ i)) := by
    funext z
    refine ContinuousLinearMap.ext fun v => ?_
    have h0 := map_sum (ContinuousLinearMap.apply ℝ F v) (fun i => L i (D z (stdOrthonormalBasis ℝ Θ i))) Finset.univ
    simp only [ContinuousLinearMap.apply_apply] at h0
    rw [h0]
    conv_lhs => rw [← (stdOrthonormalBasis ℝ Θ).sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, OrthonormalBasis.repr_apply_apply]
    simp [L]
  rw [e]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (L i).continuous_of_finiteDimensional.comp_aestronglyMeasurable (h _).aestronglyMeasurable

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- The size of one sample. -/
noncomputable def siz (c : ℕ) (z : Z) : ℝ := (1 + ‖S.read z‖) ^ (c + 3)

theorem siz_nonneg (c : ℕ) (z : Z) : 0 ≤ S.siz c z := by unfold siz; positivity

/-- The derivative of the gradient term in the parameter. -/
noncomputable def dpsi (z : Z) (θ : Θ) : Θ →L[ℝ] Θ :=
  (ContinuousLinearMap.adjoint (S.read z)).comp ((fderiv ℝ (S.grad z) (S.read z θ)).comp (S.read z))

/-- The derivative of the loss of a sample in the parameter. -/
noncomputable def dsc (z : Z) (θ : Θ) : Θ →L[ℝ] ℝ := (fderiv ℝ (S.score z) (S.read z θ)).comp (S.read z)

theorem dpsi_apply (z : Z) (θ v : Θ) : S.dpsi z θ v
    = (ContinuousLinearMap.adjoint (S.read z)) (fderiv ℝ (S.grad z) (S.read z θ) (S.read z v)) := rfl

theorem dsc_apply (z : Z) (θ v : Θ) : S.dsc z θ v = fderiv ℝ (S.score z) (S.read z θ) (S.read z v) := rfl

theorem measurable_adj {G : Z → E} (hG : Measurable G) : Measurable fun z => (ContinuousLinearMap.adjoint (S.read z)) (G z) := by
  have h : Measurable fun z => (z, G z) := measurable_id.prodMk hG
  have h' := S.measurable_adjoint_uncurry.comp h
  exact h'

theorem measurable_psi (θ : Θ) : Measurable fun z => S.psi z θ := by
  have h1 : Measurable fun z => (z, S.read z θ) := measurable_id.prodMk (S.meas_read θ)
  exact S.measurable_adj (S.meas_grad.comp h1)

theorem measurable_dgrad (hd : ∀ z, Differentiable ℝ (S.grad z)) (θ v : Θ) :
    Measurable fun z => fderiv ℝ (S.grad z) (S.read z θ) (S.read z v) := by
  have h1 : Measurable fun z => (z, S.read z θ, S.read z v) := measurable_id.prodMk ((S.meas_read θ).prodMk (S.meas_read v))
  exact (tang_measurable_fderiv_uncurry S.grad S.meas_grad hd).comp h1

theorem measurable_dpsi (hd : ∀ z, Differentiable ℝ (S.grad z)) (θ v : Θ) : Measurable fun z => S.dpsi z θ v :=
  S.measurable_adj (S.measurable_dgrad hd θ v)

theorem measurable_dsc (hd : ∀ z, Differentiable ℝ (S.score z)) (θ v : Θ) : Measurable fun z => S.dsc z θ v := by
  have h1 : Measurable fun z => (z, S.read z θ, S.read z v) := measurable_id.prodMk ((S.meas_read θ).prodMk (S.meas_read v))
  have h2 : Measurable fun z => fderiv ℝ (S.score z) (S.read z θ) (S.read z v) :=
    Measurable.comp (g := fun q : Z × E × E => fderiv ℝ (S.score q.1) q.2.1 q.2.2) (f := fun z => (z, S.read z θ, S.read z v))
      (tang_measurable_fderiv_uncurry S.score S.meas_score hd) h1
  simp only [dsc_apply]
  exact h2

variable {S} in
/-- Moments of the size of a sample. -/
theorem siz_mom {P : Measure Z} [IsProbabilityMeasure P] {Rp : ℕ → ℝ} (h : RowHyp S P Rp) (c m : ℕ) :
    Integrable (fun z => S.siz c z ^ m) P ∧ ∫ z, S.siz c z ^ m ∂P ≤ 2 ^ ((c + 3) * m) * (1 + Rp ((c + 3) * m)) := by
  have hr : AEStronglyMeasurable (fun z => ‖S.read z‖) P := by
    simpa using (h.row_int 1).aestronglyMeasurable
  have hpt : ∀ z, S.siz c z ^ m ≤ 2 ^ ((c + 3) * m) * (1 + ‖S.read z‖ ^ ((c + 3) * m)) := by
    intro z
    unfold siz
    rw [← pow_mul]
    refine (add_pow_le zero_le_one (norm_nonneg _) _).trans ?_
    rw [one_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity)
  have hi : Integrable (fun z => 2 ^ ((c + 3) * m) * (1 + ‖S.read z‖ ^ ((c + 3) * m))) P :=
    ((integrable_const (1 : ℝ)).add (h.row_int _)).const_mul _
  have hF : Integrable (fun z => S.siz c z ^ m) P := by
    refine hi.mono' ?_ (ae_of_all _ fun z => ?_)
    · unfold siz
      exact ((aestronglyMeasurable_const.add hr).pow _).pow _
    · rw [Real.norm_of_nonneg (pow_nonneg (S.siz_nonneg c z) m)]; exact hpt z
  refine ⟨hF, (integral_mono hF hi hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) (h.row_int _)]
  simp only [integral_const, probReal_univ, one_smul]
  exact mul_le_mul_of_nonneg_left (by linarith [h.row_mom ((c + 3) * m)]) (by positivity)

end GDSpec
end

/-- The growth constant while parameters stay in the ball of radius `ρ`. -/
noncomputable def capQ (κ : Const) (ρ : ℝ) : ℝ := κ.C * (3 * ρ) ^ κ.c

theorem capQ_nonneg (κ : Const) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ capQ κ ρ :=
  mul_nonneg (zero_le_one.trans κ.one_le_C) (by positivity)

theorem capQ_mono (κ : Const) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') : capQ κ ρ ≤ capQ κ ρ' :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (zero_le_one.trans κ.one_le_C)

namespace Inst
variable {κ : Const} (I : Inst.{u} κ)

/-- **Size of all one-sample terms in the ball of radius `ρ`.** -/
theorem samp {ρ : ℝ} (hρ : 1 ≤ ρ) (z : I.Z) {θ θ' : I.Θ} (hθ : ‖θ‖ ≤ ρ) (hθ' : ‖θ'‖ ≤ ρ) :
    ‖I.S.psi z θ‖ ≤ capQ κ ρ * I.S.siz κ.c z ∧ ‖I.S.dpsi z θ‖ ≤ capQ κ ρ * I.S.siz κ.c z ∧
    ‖I.S.psi z θ' - I.S.psi z θ - I.S.dpsi z θ (θ' - θ)‖ ≤ capQ κ ρ * I.S.siz κ.c z * ‖θ' - θ‖ ^ 2 ∧
    ‖I.S.psi z θ' - I.S.psi z θ‖ ≤ capQ κ ρ * I.S.siz κ.c z * ‖θ' - θ‖ ∧
    ‖I.S.dsc z θ‖ ≤ capQ κ ρ * I.S.siz κ.c z ∧
    |I.S.score z (I.S.read z θ') - I.S.score z (I.S.read z θ) - I.S.dsc z θ (θ' - θ)|
      ≤ capQ κ ρ * I.S.siz κ.c z * ‖θ' - θ‖ ^ 2 := by
  have hC : 0 ≤ κ.C := zero_le_one.trans κ.one_le_C
  obtain ⟨r, hr⟩ : ∃ r, r = ‖I.S.read z‖ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact norm_nonneg _
  obtain ⟨q, hq⟩ : ∃ q, q = κ.C * (1 + 3 * (r * ρ)) ^ κ.c := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact mul_nonneg hC (by positivity)
  have hrd : ∀ ϑ : I.Θ, ‖I.S.read z ϑ‖ ≤ r * ‖ϑ‖ := fun ϑ => by rw [hr]; exact (I.S.read z).le_opNorm ϑ
  have hadj : ∀ e : I.E, ‖ContinuousLinearMap.adjoint (I.S.read z) e‖ ≤ r * ‖e‖ := fun e => by
    refine (ContinuousLinearMap.le_opNorm _ e).trans (le_of_eq ?_)
    rw [LinearIsometryEquiv.norm_map, hr]
  have hp : ‖I.S.read z θ‖ ≤ r * ρ := (hrd θ).trans (mul_le_mul_of_nonneg_left hθ hr0)
  have hp' : ‖I.S.read z θ'‖ ≤ r * ρ := (hrd θ').trans (mul_le_mul_of_nonneg_left hθ' hr0)
  have hd : ‖I.S.read z θ' - I.S.read z θ‖ ≤ r * ‖θ' - θ‖ := by rw [← map_sub]; exact hrd _
  have hQ : ∀ e : I.E, ‖e‖ ≤ 3 * (r * ρ) → κ.C * (1 + ‖e‖) ^ κ.c ≤ q := fun e he => by
    rw [hq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC
  have hQg : ∀ e, ‖e‖ ≤ 3 * (r * ρ) → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (I.S.grad z) e‖ ≤ q := fun e he i hi =>
    (I.hyp.grad_le z e i hi).trans (hQ e he)
  have hQs : ∀ e, ‖e‖ ≤ 3 * (r * ρ) → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (I.S.score z) e‖ ≤ q := fun e he i hi =>
    (I.hyp.score_le z e i hi).trans (hQ e he)
  obtain ⟨g1, g2, -⟩ := taylor_norms (I.S.grad z) (I.hyp.grad_smooth z) hQg hp
  obtain ⟨g3, g4⟩ := taylor_one (I.S.grad z) (I.hyp.grad_smooth z) hQg hp hp'
  obtain ⟨-, s2, -⟩ := taylor_norms (I.S.score z) (I.hyp.score_smooth z) hQs hp
  obtain ⟨-, s4⟩ := taylor_one (I.S.score z) (I.hyp.score_smooth z) hQs hp hp'
  have key : ∀ j ≤ 3, r ^ j * q ≤ capQ κ ρ * I.S.siz κ.c z := by
    intro j hj
    have h1 : q ≤ capQ κ ρ * (1 + r) ^ κ.c := by
      rw [hq]; unfold capQ
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC
      nlinarith [mul_nonneg hr0 (zero_le_one.trans hρ)]
    have h2 : r ^ j ≤ (1 + r) ^ 3 :=
      (pow_le_pow_left₀ hr0 (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj)
    calc r ^ j * q ≤ (1 + r) ^ 3 * (capQ κ ρ * (1 + r) ^ κ.c) := mul_le_mul h2 h1 hq0 (by positivity)
      _ = capQ κ ρ * I.S.siz κ.c z := by unfold GDSpec.siz; rw [← hr]; ring
  have n0 := norm_nonneg (θ' - θ)
  have hdsq : ‖I.S.read z θ' - I.S.read z θ‖ ^ 2 ≤ r ^ 2 * ‖θ' - θ‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ r * q := (hadj _).trans (mul_le_mul_of_nonneg_left g1 hr0)
      _ = r ^ 1 * q := by ring
      _ ≤ _ := key 1 (by norm_num)
  · refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) (key 2 (by norm_num))
    calc ‖I.S.dpsi z θ v‖ ≤ r * (q * (r * ‖v‖)) := by
          rw [GDSpec.dpsi_apply]
          refine (hadj _).trans (mul_le_mul_of_nonneg_left ?_ hr0)
          exact ((fderiv ℝ (I.S.grad z) (I.S.read z θ)).le_opNorm (I.S.read z v)).trans
            (mul_le_mul g2 (hrd v) (norm_nonneg _) hq0)
      _ = r ^ 2 * q * ‖v‖ := by ring
  · have e : I.S.psi z θ' - I.S.psi z θ - I.S.dpsi z θ (θ' - θ) = -ContinuousLinearMap.adjoint (I.S.read z)
        (I.S.grad z (I.S.read z θ) - I.S.grad z (I.S.read z θ')
          - fderiv ℝ (I.S.grad z) (I.S.read z θ) (I.S.read z θ - I.S.read z θ')) := by
      rw [GDSpec.dpsi_apply]
      unfold GDSpec.psi
      simp only [map_sub]
      abel
    rw [e, norm_neg]
    calc _ ≤ r * (q * (r ^ 2 * ‖θ' - θ‖ ^ 2)) := by
          refine (hadj _).trans (mul_le_mul_of_nonneg_left (g4.trans (mul_le_mul_of_nonneg_left ?_ hq0)) hr0)
          rw [norm_sub_rev]; exact hdsq
      _ = r ^ 3 * q * ‖θ' - θ‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (key 3 le_rfl) (by positivity)
  · have e : I.S.psi z θ' - I.S.psi z θ = -ContinuousLinearMap.adjoint (I.S.read z)
        (I.S.grad z (I.S.read z θ) - I.S.grad z (I.S.read z θ')) := by
      unfold GDSpec.psi; rw [map_sub]; abel
    rw [e, norm_neg]
    calc _ ≤ r * (q * (r * ‖θ' - θ‖)) := by
          refine (hadj _).trans (mul_le_mul_of_nonneg_left (g3.trans (mul_le_mul_of_nonneg_left ?_ hq0)) hr0)
          rw [norm_sub_rev]; exact hd
      _ = r ^ 2 * q * ‖θ' - θ‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (key 2 (by norm_num)) n0
  · refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) (key 1 (by norm_num))
    calc ‖I.S.dsc z θ v‖ ≤ q * (r * ‖v‖) := by
          rw [GDSpec.dsc_apply]
          exact ((fderiv ℝ (I.S.score z) (I.S.read z θ)).le_opNorm (I.S.read z v)).trans
            (mul_le_mul s2 (hrd v) (norm_nonneg _) hq0)
      _ = r ^ 1 * q * ‖v‖ := by ring
  · have e : I.S.score z (I.S.read z θ') - I.S.score z (I.S.read z θ) - I.S.dsc z θ (θ' - θ)
        = -(I.S.score z (I.S.read z θ) - I.S.score z (I.S.read z θ')
          - fderiv ℝ (I.S.score z) (I.S.read z θ) (I.S.read z θ - I.S.read z θ')) := by
      rw [GDSpec.dsc_apply]
      simp only [map_sub]
      ring
    rw [e, abs_neg, ← Real.norm_eq_abs]
    calc _ ≤ q * (r ^ 2 * ‖θ' - θ‖ ^ 2) := s4.trans (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hdsq) hq0)
      _ = r ^ 2 * q * ‖θ' - θ‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (key 2 (by norm_num)) (by positivity)

end Inst
end CVNet
