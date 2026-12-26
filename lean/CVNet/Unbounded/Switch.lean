import CVNet.Unbounded.Defs
import CVNet.Compare.PairHyp
/-! # Smooth switches and power means of the response -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

/-- Equal to 1 for `|s| ≤ 1` and to 0 for `|s| ≥ 2`. -/
noncomputable def bmp (s : ℝ) : ℝ := Real.smoothTransition (2 - s ^ 2)

theorem bmp_contDiff (n : ℕ∞) : ContDiff ℝ n bmp :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem bmp_eq_one {s : ℝ} (h : |s| ≤ 1) : bmp s = 1 := by
  have h1 : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem bmp_eq_zero {s : ℝ} (h : 2 ≤ |s|) : bmp s = 0 := by
  have h1 : 2 ≤ s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem bmp_tsupport : tsupport bmp ⊆ Set.Icc (-2) 2 := by
  refine closure_minimal (fun s hs => ?_) isClosed_Icc
  have h1 : ¬ 2 ≤ |s| := fun h => hs (bmp_eq_zero h)
  exact abs_le.mp (not_le.mp h1).le

theorem bmp_hasCompactSupport : HasCompactSupport bmp :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport _).trans bmp_tsupport)

theorem exists_bmpC : ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ 3, ∀ s, ‖iteratedFDeriv ℝ i bmp s‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_iter_bound (bmp_contDiff 3) bmp_hasCompactSupport
  exact ⟨max 1 C, le_max_left _ _, fun i hi s => (hC i hi s).trans (le_max_right _ _)⟩

/-- Common bound for the derivatives of order zero to three of the switch. -/
noncomputable def bmpC : ℝ := exists_bmpC.choose
theorem one_le_bmpC : 1 ≤ bmpC := exists_bmpC.choose_spec.1
theorem bmp_iter_le {i : ℕ} (hi : i ≤ 3) (s : ℝ) : ‖iteratedFDeriv ℝ i bmp s‖ ≤ bmpC := exists_bmpC.choose_spec.2 i hi s

theorem bmp_iter_eq_zero {s : ℝ} (h : 2 < |s|) (i : ℕ) : iteratedFDeriv ℝ i bmp s = 0 := by
  by_contra hne
  have h1 := bmp_tsupport (support_iteratedFDeriv_subset i (Function.mem_support.mpr hne))
  exact absurd (abs_le.mpr h1) (not_le.mpr h)

section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem sw_contDiff {f : E → F} (hf : ContDiff ℝ 3 f) (a : ℝ) : ContDiff ℝ 3 fun e : WithLp 2 (E × ℝ) => bmp (e.snd - a) • f e.fst :=
  (((bmp_contDiff 3).comp (contDiff_id.sub contDiff_const)).comp (Two.sndL E ℝ).contDiff).smul (hf.comp (Two.fstL E ℝ).contDiff)

theorem sw_le {f : E → F} (hf : ContDiff ℝ 3 f) {C : ℝ} {c : ℕ} (hC : 0 ≤ C) (a : ℝ)
    (h : ∀ e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f e‖ ≤ C * (1 + |a| + ‖e‖) ^ c) {i : ℕ} (hi : i ≤ 3) (e : WithLp 2 (E × ℝ)) :
    ‖iteratedFDeriv ℝ i (fun e : WithLp 2 (E × ℝ) => bmp (e.snd - a) • f e.fst) e‖ ≤ 8 * bmpC * 3 ^ c * C * (1 + ‖e‖) ^ c := by
  have hB : 0 ≤ bmpC := zero_le_one.trans one_le_bmpC
  have hb : ContDiff ℝ 3 fun s : ℝ => bmp (s - a) := (bmp_contDiff 3).comp (contDiff_id.sub contDiff_const)
  have hp : ContDiff ℝ 3 fun e : WithLp 2 (E × ℝ) => bmp (Two.sndL E ℝ e - a) := hb.comp (Two.sndL E ℝ).contDiff
  have hq : ContDiff ℝ 3 fun e : WithLp 2 (E × ℝ) => f (Two.fstL E ℝ e) := hf.comp (Two.fstL E ℝ).contDiff
  have hp' : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun e : WithLp 2 (E × ℝ) => bmp (Two.sndL E ℝ e - a)) e‖ ≤ ‖iteratedFDeriv ℝ i bmp (e.snd - a)‖ := by
    intro i hi
    refine (norm_iter_comp_right_le hb (Two.sndL E ℝ) hi e).trans ?_
    have h1 : iteratedFDeriv ℝ i (fun s : ℝ => bmp (s - a)) (Two.sndL E ℝ e) = iteratedFDeriv ℝ i bmp (e.snd - a) :=
      iteratedFDeriv_comp_sub i a _
    rw [h1]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) Two.opNorm_sndL_le)
  have hq' : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun e : WithLp 2 (E × ℝ) => f (Two.fstL E ℝ e)) e‖ ≤ C * (1 + |a| + ‖e.fst‖) ^ c := by
    intro i hi
    refine (norm_iter_comp_right_le hf (Two.fstL E ℝ) hi e).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) Two.opNorm_fstL_le)).trans (h e.fst i hi)
  by_cases hs : |e.snd - a| ≤ 2
  · have h2 : 1 + |a| + ‖e.fst‖ ≤ 3 * (1 + ‖e‖) := by
      have h3 := Two.norm_fst_le e
      have h4 : |e.snd| ≤ ‖e‖ := Two.norm_snd_le e
      have h5 : |a| - |e.snd| ≤ |a - e.snd| := abs_sub_abs_le_abs_sub a e.snd
      rw [abs_sub_comm] at h5
      linarith [norm_nonneg e]
    have h6 : C * (1 + |a| + ‖e.fst‖) ^ c ≤ 3 ^ c * C * (1 + ‖e‖) ^ c := by
      calc C * (1 + |a| + ‖e.fst‖) ^ c ≤ C * (3 * (1 + ‖e‖)) ^ c :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 c) hC
        _ = 3 ^ c * C * (1 + ‖e‖) ^ c := by rw [mul_pow]; ring
    exact (poly_smul hp hq (R := bmpC) (C := 3 ^ c * C * (1 + ‖e‖) ^ c) (fun i hi => (hp' i hi).trans (bmp_iter_le hi _))
      (fun i hi => (hq' i hi).trans h6) hi).trans (le_of_eq (by ring))
  · refine (poly_smul hp hq (R := 0) (C := C * (1 + |a| + ‖e.fst‖) ^ c)
      (fun i hi => (hp' i hi).trans (by rw [bmp_iter_eq_zero (not_le.mp hs), norm_zero])) hq' hi).trans ?_
    rw [zero_mul, mul_zero]; positivity

theorem sw_hasFDerivAt {f : E → F} (hf : Differentiable ℝ f) {a : ℝ} {e : WithLp 2 (E × ℝ)} (he : e.snd = a) :
    HasFDerivAt (fun e : WithLp 2 (E × ℝ) => bmp (e.snd - a) • f e.fst) ((fderiv ℝ f e.fst).comp (Two.fstL E ℝ)) e := by
  have h1 : (fun e : WithLp 2 (E × ℝ) => bmp (e.snd - a) • f e.fst) =ᶠ[nhds e] fun e => f (Two.fstL E ℝ e) := by
    have hc : Continuous fun e : WithLp 2 (E × ℝ) => |Two.sndL E ℝ e - a| := ((Two.sndL E ℝ).continuous.sub continuous_const).abs
    have h2 : {e : WithLp 2 (E × ℝ) | |Two.sndL E ℝ e - a| < 1} ∈ nhds e := (isOpen_lt hc continuous_const).mem_nhds (by
      show |e.snd - a| < 1
      rw [he, sub_self, abs_zero]; exact one_pos)
    filter_upwards [h2] with u hu
    show bmp (u.snd - a) • f u.fst = f u.fst
    have hu' : |u.snd - a| < 1 := hu
    rw [bmp_eq_one hu'.le, one_smul]
  have h3 : HasFDerivAt (fun e => f (Two.fstL E ℝ e)) ((fderiv ℝ f e.fst).comp (Two.fstL E ℝ)) e :=
    HasFDerivAt.comp e (hf e.fst).hasFDerivAt (Two.fstL E ℝ).hasFDerivAt
  exact h3.congr_of_eventuallyEq h1

end

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

theorem resp_stack_le (y : Z → ℝ) (x : Pt K b → Z) :
    stackNorm (fun z => (y z • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)) x ≤ √(∑ s, |y (x s)| ^ 2) := by
  refine stackNorm_le_of _ _ fun ϑ hϑ => Real.sqrt_le_sqrt (sum_le_sum fun s _ => ?_)
  have h1 : ‖(y (x s) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) ϑ‖ = |y (x s)| * ‖ϑ‖ := by
    show ‖y (x s) * ϑ‖ = _
    rw [norm_mul, Real.norm_eq_abs]
  rw [h1]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg _) hϑ) 2

theorem resp_pow_le (y : Z → ℝ) (hn : 0 < (K : ℝ) * b) (x : Pt K b → Z) (q : ℕ) :
    √(∑ s, |y (x s)| ^ 2) ^ q ≤ √((K : ℝ) * b) ^ q * (1 + ∑ s, ((K : ℝ) * b)⁻¹ * |y (x s)| ^ (2 * q)) := by
  set r : ℝ := √(∑ s, ((K : ℝ) * b)⁻¹ * |y (x s)| ^ 2) with hr
  have h0 : 0 ≤ ∑ s, ((K : ℝ) * b)⁻¹ * |y (x s)| ^ 2 := sum_nonneg fun s _ => by positivity
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h1 : √(∑ s, |y (x s)| ^ 2) = √((K : ℝ) * b) * r := by
    rw [hr, ← Real.sqrt_mul hn.le, ← mul_sum, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have h2 : r ^ q ≤ 1 + (r ^ 2) ^ q := by
    rw [← pow_mul]
    by_cases h : r ≤ 1
    · linarith [pow_le_one₀ (n := q) hr0 h, pow_nonneg hr0 (2 * q)]
    · linarith [pow_le_pow_right₀ (not_le.mp h).le (show q ≤ 2 * q by omega)]
  have h3 : (r ^ 2) ^ q ≤ ∑ s, ((K : ℝ) * b)⁻¹ * |y (x s)| ^ (2 * q) := by
    rw [hr, Real.sq_sqrt h0]
    have h4 : ∑ _s : Pt K b, ((K : ℝ) * b)⁻¹ = 1 := by
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      exact mul_inv_cancel₀ hn.ne'
    refine (Real.pow_arith_mean_le_arith_mean_pow univ (fun _ => ((K : ℝ) * b)⁻¹) (fun s => |y (x s)| ^ 2) (fun _ _ => by positivity) h4
      (fun _ _ => by positivity) q).trans (le_of_eq (sum_congr rfl fun s _ => ?_))
    rw [← pow_mul]
  rw [h1, mul_pow]
  exact mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by positivity)

theorem resp_int_one {P : Measure Z} [IsProbabilityMeasure P] {y : Z → ℝ} (hi : ∀ q : ℕ, Integrable (fun z => |y z| ^ q) P) (q : ℕ) (c : ℝ)
    (s : Pt K b) : Integrable (fun x : Pt K b → Z => c * |y (x s)| ^ q) (sampleLaw K b P) ∧
      ∫ x : Pt K b → Z, c * |y (x s)| ^ q ∂sampleLaw K b P = c * ∫ z, |y z| ^ q ∂P := by
  have h1 : Integrable (fun x : Pt K b → Z => |y (x s)| ^ q) (sampleLaw K b P) :=
    integrable_comp_eval (μ := fun _ : Pt K b => P) (i := s) (f := fun z => |y z| ^ q) (hi q)
  have h2 : ∫ x : Pt K b → Z, |y (x s)| ^ q ∂sampleLaw K b P = ∫ z, |y z| ^ q ∂P :=
    integral_comp_eval (μ := fun _ : Pt K b => P) (i := s) (f := fun z => |y z| ^ q) (hi q).aestronglyMeasurable
  exact ⟨h1.const_mul c, by rw [integral_const_mul, h2]⟩

theorem resp_int_sum {P : Measure Z} [IsProbabilityMeasure P] {y : Z → ℝ} (hi : ∀ q : ℕ, Integrable (fun z => |y z| ^ q) P) (q : ℕ) :
    Integrable (fun x : Pt K b → Z => √((K : ℝ) * b) ^ q * (1 + ∑ s, ((K : ℝ) * b)⁻¹ * |y (x s)| ^ (2 * q))) (sampleLaw K b P) := by
  have h1 : Integrable (fun x : Pt K b → Z => ∑ s, ((K : ℝ) * b)⁻¹ * |y (x s)| ^ (2 * q)) (sampleLaw K b P) :=
    integrable_finsetSum _ fun s _ => (resp_int_one hi (2 * q) _ s).1
  exact ((integrable_const (1 : ℝ)).add h1).const_mul _

theorem resp_int_eq {P : Measure Z} [IsProbabilityMeasure P] {y : Z → ℝ} (hn : 0 < (K : ℝ) * b)
    (hi : ∀ q : ℕ, Integrable (fun z => |y z| ^ q) P) (q : ℕ) :
    ∫ x : Pt K b → Z, √((K : ℝ) * b) ^ q * (1 + ∑ s, ((K : ℝ) * b)⁻¹ * |y (x s)| ^ (2 * q)) ∂sampleLaw K b P
      = √((K : ℝ) * b) ^ q * (1 + ∫ z, |y z| ^ (2 * q) ∂P) := by
  have h1 : Integrable (fun x : Pt K b → Z => ∑ s, ((K : ℝ) * b)⁻¹ * |y (x s)| ^ (2 * q)) (sampleLaw K b P) :=
    integrable_finsetSum _ fun s _ => (resp_int_one hi (2 * q) _ s).1
  have h2 : ∫ x : Pt K b → Z, ∑ s, ((K : ℝ) * b)⁻¹ * |y (x s)| ^ (2 * q) ∂sampleLaw K b P = ∫ z, |y z| ^ (2 * q) ∂P := by
    rw [integral_finsetSum _ fun s _ => (resp_int_one hi (2 * q) _ s).1, sum_congr rfl fun s _ => (resp_int_one hi (2 * q) (((K : ℝ) * b)⁻¹) s).2,
      sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← mul_assoc,
      mul_inv_cancel₀ hn.ne', one_mul]
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) h1, h2, integral_const, probReal_univ, one_smul]

end

end CVNet
