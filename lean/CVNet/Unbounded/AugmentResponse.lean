import CVNet.Unbounded.Switch
/-! # Moving the response into the readout -/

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

namespace MSpec
variable (S : MSpec Z Θ E K b) {y : Z → ℝ} (hy : Measurable y)

/-- Adds a frozen scalar coordinate to the parameters and a component `y z · θ_aux` to the
readout. -/
noncomputable def aug : MSpec Z (WithLp 2 (Θ × ℝ)) (WithLp 2 (E × ℝ)) K b where
  read z := Two.map (S.read z) (y z • ContinuousLinearMap.id ℝ ℝ)
  grad t z e := Two.inl E ℝ (bmp (e.snd - y z) • S.grad t z e.fst)
  score z e := bmp (e.snd - y z) • S.score z e.fst
  base k j := WithLp.toLp 2 (S.base k j, 1)
  coef := S.coef
  wt := S.wt
  meas_read ϑ := by
    have h1 : (fun z => Two.map (S.read z) (y z • ContinuousLinearMap.id ℝ ℝ) ϑ)
        = fun z => WithLp.toLp 2 (S.read z ϑ.fst, y z * ϑ.snd) := rfl
    rw [h1]
    exact (WithLp.measurable_toLp 2 _).comp ((S.meas_read _).prodMk (hy.mul_const _))
  meas_grad t := by
    have h1 : Measurable fun p : Z × WithLp 2 (E × ℝ) => bmp (p.2.snd - y p.1) := (bmp_contDiff 0).continuous.measurable.comp
      (((Two.sndL E ℝ).continuous.measurable.comp measurable_snd).sub (hy.comp measurable_fst))
    have h2 : Measurable fun p : Z × WithLp 2 (E × ℝ) => S.grad t p.1 p.2.fst :=
      (S.meas_grad t).comp (measurable_fst.prodMk ((Two.fstL E ℝ).continuous.measurable.comp measurable_snd))
    exact (Two.inl E ℝ).continuous.measurable.comp (h1.smul h2)
  meas_score := by
    have h1 : Measurable fun p : Z × WithLp 2 (E × ℝ) => bmp (p.2.snd - y p.1) := (bmp_contDiff 0).continuous.measurable.comp
      (((Two.sndL E ℝ).continuous.measurable.comp measurable_snd).sub (hy.comp measurable_fst))
    have h2 : Measurable fun p : Z × WithLp 2 (E × ℝ) => S.score p.1 p.2.fst :=
      S.meas_score.comp (measurable_fst.prodMk ((Two.fstL E ℝ).continuous.measurable.comp measurable_snd))
    exact h1.smul h2

theorem aug_grad_one (t : ℕ) (z : Z) {θ : WithLp 2 (Θ × ℝ)} (h : θ.snd = 1) :
    (S.aug hy).grad t z ((S.aug hy).read z θ) = Two.inl E ℝ (S.grad t z (S.read z θ.fst)) := by
  show Two.inl E ℝ (bmp (y z * θ.snd - y z) • S.grad t z (S.read z θ.fst)) = _
  rw [h, mul_one, sub_self, bmp_eq_one (by simp), one_smul]

theorem aug_adjoint_inl (z : Z) (v : E) :
    ContinuousLinearMap.adjoint ((S.aug hy).read z) (Two.inl E ℝ v) = Two.inl Θ ℝ (ContinuousLinearMap.adjoint (S.read z) v) := by
  show ContinuousLinearMap.adjoint (Two.map (S.read z) (y z • ContinuousLinearMap.id ℝ ℝ)) _ = _
  rw [Two.adjoint_map]
  exact Two.ext' rfl (map_zero _)

theorem aug_gsum (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) {θ : WithLp 2 (Θ × ℝ)} (h : θ.snd = 1) :
    (S.aug hy).gsum x k B t θ = Two.inl Θ ℝ (S.gsum x k B t θ.fst) := by
  unfold gsum
  simp only [S.aug_grad_one hy t _ h, S.aug_adjoint_inl hy, map_smul, map_sum]
  rfl

theorem aug_acc (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (S.aug hy).acc x k B t = fun j => WithLp.toLp 2 (S.acc x k B t j, 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    show (S.aug hy).acc x k B t j + (if t < j then S.coef j t else 0) • (S.aug hy).gsum x k B t ((S.aug hy).acc x k B t t) = _
    rw [ih, S.aug_gsum hy x k B t rfl]
    refine Two.ext' rfl ?_
    show (1 : ℝ) + (if t < j then S.coef j t else 0) • (0 : ℝ) = 1
    rw [smul_zero, add_zero]

theorem aug_pt (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (S.aug hy).pt x k B t = WithLp.toLp 2 (S.pt x k B t, 1) := by
  unfold pt; rw [aug_acc]

theorem aug_phi (T : ℕ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z) : (S.aug hy).phi T x k B ζ = S.phi T x k B ζ := by
  unfold phi; rw [aug_pt]
  show bmp (y ζ * 1 - y ζ) • S.score ζ (S.read ζ (S.pt x k B T)) = _
  rw [mul_one, sub_self, bmp_eq_one (by simp), one_smul]

theorem aug_toCV (T : ℕ) : (S.aug hy).toCV T = S.toCV T := CVArray.ext_phi fun x k B ζ => S.aug_phi hy T x k B ζ

theorem aug_force (x : Pt K b → Z) (k : Fin K) (t : ℕ) (j : Pt K b) :
    (S.aug hy).force x k t j = Two.inl Θ ℝ (S.force x k t j) := by
  unfold force
  rw [aug_pt, S.aug_grad_one hy t _ rfl, S.aug_adjoint_inl hy, map_smul, map_smul]
  rfl

theorem aug_curv (hg : ∀ t z, Differentiable ℝ (S.grad t z)) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (ϑ : Θ) :
    (S.aug hy).curv x k G t (Two.inl Θ ℝ ϑ) = Two.inl Θ ℝ (S.curv x k G t ϑ) := by
  have h1 : ∀ s, fderiv ℝ ((S.aug hy).grad t (x s)) ((S.aug hy).read (x s) ((S.aug hy).pt x k ∅ t)) ((S.aug hy).read (x s) (Two.inl Θ ℝ ϑ))
      = Two.inl E ℝ (fderiv ℝ (S.grad t (x s)) (S.read (x s) (S.pt x k ∅ t)) (S.read (x s) ϑ)) := by
    intro s
    rw [aug_pt]
    have h2 := sw_hasFDerivAt (hg t (x s)) (a := y (x s)) (e := (S.aug hy).read (x s) (WithLp.toLp 2 (S.pt x k ∅ t, 1))) (by
      show y (x s) * 1 = y (x s)
      rw [mul_one])
    have h3 : HasFDerivAt (fun e : WithLp 2 (E × ℝ) => Two.inl E ℝ (bmp (e.snd - y (x s)) • S.grad t (x s) e.fst))
        ((Two.inl E ℝ).comp ((fderiv ℝ (S.grad t (x s)) (S.read (x s) (S.pt x k ∅ t))).comp (Two.fstL E ℝ)))
        ((S.aug hy).read (x s) (WithLp.toLp 2 (S.pt x k ∅ t, 1))) := (Two.inl E ℝ).hasFDerivAt.comp _ h2
    have h4 : fderiv ℝ ((S.aug hy).grad t (x s)) ((S.aug hy).read (x s) (WithLp.toLp 2 (S.pt x k ∅ t, 1)))
        = (Two.inl E ℝ).comp ((fderiv ℝ (S.grad t (x s)) (S.read (x s) (S.pt x k ∅ t))).comp (Two.fstL E ℝ)) := h3.fderiv
    rw [h4]; rfl
  unfold curv
  simp only [h1, S.aug_adjoint_inl hy, map_smul, map_sum]
  rfl

theorem aug_accD (hg : ∀ t z, Differentiable ℝ (S.grad t z)) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    (S.aug hy).accD x k G j t = fun i => Two.inl Θ ℝ (S.accD x k G j t i) := by
  induction t with
  | zero => funext i; exact (map_zero _).symm
  | succ t ih =>
    funext i
    show (S.aug hy).accD x k G j t i + (if t < i then S.coef i t else 0) • ((S.aug hy).force x k t j
      + (S.aug hy).curv x k G t ((S.aug hy).accD x k G j t t)) = _
    rw [ih, S.aug_force hy, S.aug_curv hy hg, ← map_add, ← map_smul, ← map_add]
    rfl

theorem aug_dfold (hg : ∀ t z, Differentiable ℝ (S.grad t z)) (hs : ∀ z, Differentiable ℝ (S.score z)) (T : ℕ) :
    (S.aug hy).dfold T = S.dfold T := by
  funext x a i j
  unfold dfold
  split_ifs with h
  · rfl
  · have h1 : (S.aug hy).tan x i.1 (remSet false a j.1) j T = Two.inl Θ ℝ (S.tan x i.1 (remSet false a j.1) j T) := by
      unfold tan; rw [S.aug_accD hy hg]
    rw [aug_pt, h1]
    have h2 : HasFDerivAt ((S.aug hy).score (x i)) _ ((S.aug hy).read (x i) (WithLp.toLp 2 (S.pt x i.1 ∅ T, 1))) :=
      sw_hasFDerivAt (hs (x i)) (a := y (x i)) (e := (S.aug hy).read (x i) (WithLp.toLp 2 (S.pt x i.1 ∅ T, 1))) (by
        show y (x i) * 1 = y (x i)
        rw [mul_one])
    rw [h2.fderiv]; rfl

end MSpec

/-- Hypotheses for linear multistep methods in which the growth bounds of the gradient map and of
the score may contain the response `|y z|`; `y` has moments of all orders and need not be
bounded. -/
structure MHypR (S : MSpec Z Θ E K b) (P : Measure Z) (y : Z → ℝ) (T : ℕ) (A C₀ C : ℝ) (c : ℕ) (Cp : ℕ → ℝ) : Prop where
  base_le : ∀ k, ∀ j ≤ T, ‖S.base k j‖ ≤ C₀
  coef_le : ∀ j ≤ T, ∀ r < j, |S.coef j r| ≤ A
  wt_le : ∀ k, ∀ t < T, ∀ s, |S.wt k t s| ≤ A
  grad_smooth : ∀ t z, ContDiff ℝ 3 (S.grad t z)
  grad_le : ∀ t < T, ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.grad t z) e‖ ≤ C * (1 + |y z| + ‖e‖) ^ c
  score_smooth : ∀ z, ContDiff ℝ 3 (S.score z)
  score_le : ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.score z) e‖ ≤ C * (1 + |y z| + ‖e‖) ^ c
  dir_int : ∀ (q : ℕ) (ϑ : Θ), Integrable (fun z => ‖S.read z ϑ‖ ^ q) P
  dir_mom : ∀ (q : ℕ) (ϑ : Θ), ∫ z, ‖S.read z ϑ‖ ^ q ∂P ≤ Cp q * ‖ϑ‖ ^ q
  op_int : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => stackNorm S.read x ^ q) (sampleLaw K b P)
  op_mom : ∀ q : ℕ, ∫ x, stackNorm S.read x ^ q ∂sampleLaw K b P ≤ Cp q * √((K : ℝ) * b) ^ q
  resp_meas : Measurable y
  resp_int : ∀ q : ℕ, Integrable (fun z => |y z| ^ q) P
  resp_mom : ∀ q : ℕ, ∫ z, |y z| ^ q ∂P ≤ Cp q

end

/-- The enlarged constants. -/
noncomputable def ConstP.resp (κ : ConstP) : ConstP where
  K := κ.K
  T := κ.T
  c := κ.c
  A := κ.A
  C₀ := κ.C₀ + 1
  C := 8 * bmpC * 3 ^ κ.c * κ.C
  Cp := fun q => 2 ^ q * (2 * κ.Cp q + 1 + κ.Cp (2 * q))
  two_le_K := κ.two_le_K
  one_le_A := κ.one_le_A
  one_le_C₀ := by linarith [κ.one_le_C₀]
  one_le_C := by
    have h1 : (1 : ℝ) ≤ 8 * bmpC := by linarith [one_le_bmpC]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by norm_num))) κ.one_le_C
  one_le_Cp := fun q => one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [κ.one_le_Cp q, κ.one_le_Cp (2 * q)])

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem MHypR.aug (κ : ConstP) {b : ℕ} (hb : 2 ≤ b) {S : MSpec Z Θ E κ.K b} {P : Measure Z} [IsProbabilityMeasure P] {y : Z → ℝ}
    (h : MHypR S P y κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) :
    MHypP (S.aug h.resp_meas) P κ.resp.T κ.resp.A κ.resp.C₀ κ.resp.C κ.resp.c κ.resp.Cp := by
  have hC0 : 0 ≤ κ.C := zero_le_one.trans κ.one_le_C
  have hB : 0 ≤ bmpC := zero_le_one.trans one_le_bmpC
  have hn : 0 < (κ.K : ℝ) * b := by
    have h1 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
    have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hrd : ∀ (q : ℕ) (z : Z) (a : WithLp 2 (Θ × ℝ)), ‖(S.aug h.resp_meas).read z a‖ ^ q
      ≤ 2 ^ q * (‖S.read z a.fst‖ ^ q + |y z| ^ q * ‖a.snd‖ ^ q) := fun q z a => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (Two.norm_le_add _) q).trans ?_
    refine (add_pow_le_two _ _ (norm_nonneg _) (norm_nonneg _) q).trans (le_of_eq ?_)
    have h3 : ‖((S.aug h.resp_meas).read z a).snd‖ = |y z| * ‖a.snd‖ := by
      show ‖y z * a.snd‖ = _
      rw [norm_mul, Real.norm_eq_abs (y z)]
    rw [h3, mul_pow]; rfl
  have hdom : ∀ (q : ℕ) (a : WithLp 2 (Θ × ℝ)), Integrable (fun z => 2 ^ q * (‖S.read z a.fst‖ ^ q + |y z| ^ q * ‖a.snd‖ ^ q)) P := fun q a =>
    ((h.dir_int q a.fst).add ((h.resp_int q).mul_const _)).const_mul _
  have hdint : ∀ (q : ℕ) (a : WithLp 2 (Θ × ℝ)), Integrable (fun z => ‖(S.aug h.resp_meas).read z a‖ ^ q) P := by
    intro q a
    refine (hdom q a).mono' (((S.aug h.resp_meas).meas_read a).norm.pow_const q).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hrd q z a
  have hmX : Measurable fun x : Pt κ.K b → Z => stackNorm (S.aug h.resp_meas).read x :=
    measurable_stackNorm_of _ fun a => ((S.aug h.resp_meas).meas_read a).norm
  have hopt : ∀ (q : ℕ) (x : Pt κ.K b → Z), stackNorm (S.aug h.resp_meas).read x ^ q
      ≤ 2 ^ q * (stackNorm S.read x ^ q + √((κ.K : ℝ) * b) ^ q * (1 + ∑ s, ((κ.K : ℝ) * b)⁻¹ * |y (x s)| ^ (2 * q))) := fun q x => by
    have h1 : stackNorm (S.aug h.resp_meas).read x ≤ stackNorm S.read x + √(∑ s, |y (x s)| ^ 2) :=
      (pair_stackNorm_le S.read (fun z => (y z • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)) x).trans (add_le_add_right (resp_stack_le y x) _)
    refine (pow_le_pow_left₀ (stackNorm_nonneg _ _) h1 q).trans ((add_pow_le_two _ _ (stackNorm_nonneg _ _) (Real.sqrt_nonneg _) q).trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add_right (resp_pow_le y hn x q) _) (by positivity)
  have hodom : ∀ q : ℕ, Integrable (fun x : Pt κ.K b → Z => 2 ^ q * (stackNorm S.read x ^ q
      + √((κ.K : ℝ) * b) ^ q * (1 + ∑ s, ((κ.K : ℝ) * b)⁻¹ * |y (x s)| ^ (2 * q)))) (sampleLaw κ.K b P) := fun q =>
    ((h.op_int q).add (resp_int_sum h.resp_int q)).const_mul _
  have hoint : ∀ q : ℕ, Integrable (fun x : Pt κ.K b → Z => stackNorm (S.aug h.resp_meas).read x ^ q) (sampleLaw κ.K b P) := fun q => by
    refine (hodom q).mono' (hmX.pow_const q).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (stackNorm_nonneg _ _) q)]
    exact hopt q x
  exact
    { base_le := fun k j hj => by
        refine (Two.norm_le_add _).trans (add_le_add (h.base_le k j hj) ?_)
        show ‖(1 : ℝ)‖ ≤ 1
        rw [norm_one]
      coef_le := h.coef_le
      wt_le := h.wt_le
      grad_smooth := fun t z => (Two.inl E ℝ).contDiff.comp (sw_contDiff (h.grad_smooth t z) (y z))
      grad_le := fun t ht z e i hi => by
        have h1 := sw_le (h.grad_smooth t z) hC0 (y z) (h.grad_le t ht z) hi e
        exact (norm_iter_comp_left_le (sw_contDiff (h.grad_smooth t z) (y z)) (Two.inl E ℝ) Two.opNorm_inl_le hi e h1).trans
          (le_of_eq (one_mul _))
      score_smooth := fun z => sw_contDiff (h.score_smooth z) (y z)
      score_le := fun z e i hi => sw_le (h.score_smooth z) hC0 (y z) (h.score_le z) hi e
      dir_int := hdint
      dir_mom := fun q a => by
        have hq := zero_le_one.trans (κ.one_le_Cp q)
        have hq2 := zero_le_one.trans (κ.one_le_Cp (2 * q))
        refine (integral_mono (hdint q a) (hdom q a) fun z => hrd q z a).trans ?_
        rw [integral_const_mul, integral_add (h.dir_int q a.fst) ((h.resp_int q).mul_const _), integral_mul_const]
        have h3 := (h.dir_mom q a.fst).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Two.norm_fst_le a) q) hq)
        have h4 : (∫ z, |y z| ^ q ∂P) * ‖a.snd‖ ^ q ≤ κ.Cp q * ‖a‖ ^ q :=
          mul_le_mul (h.resp_mom q) (pow_le_pow_left₀ (norm_nonneg _) (Two.norm_snd_le a) q) (by positivity) hq
        calc (2 : ℝ) ^ q * ((∫ z, ‖S.read z a.fst‖ ^ q ∂P) + (∫ z, |y z| ^ q ∂P) * ‖a.snd‖ ^ q)
            ≤ 2 ^ q * (κ.Cp q * ‖a‖ ^ q + κ.Cp q * ‖a‖ ^ q) := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)
          _ = 2 ^ q * (2 * κ.Cp q) * ‖a‖ ^ q := by ring
          _ ≤ 2 ^ q * (2 * κ.Cp q + 1 + κ.Cp (2 * q)) * ‖a‖ ^ q :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      op_int := hoint
      op_mom := fun q => by
        have hq := zero_le_one.trans (κ.one_le_Cp q)
        refine (integral_mono (hoint q) (hodom q) (hopt q)).trans ?_
        rw [integral_const_mul, integral_add (h.op_int q) (resp_int_sum h.resp_int q), resp_int_eq hn h.resp_int q]
        calc (2 : ℝ) ^ q * ((∫ x, stackNorm S.read x ^ q ∂sampleLaw κ.K b P) + √((κ.K : ℝ) * b) ^ q * (1 + ∫ z, |y z| ^ (2 * q) ∂P))
            ≤ 2 ^ q * (κ.Cp q * √((κ.K : ℝ) * b) ^ q + √((κ.K : ℝ) * b) ^ q * (1 + κ.Cp (2 * q))) :=
              mul_le_mul_of_nonneg_left (add_le_add (h.op_mom q)
                (mul_le_mul_of_nonneg_left (by linarith [h.resp_mom (2 * q)]) (by positivity))) (by positivity)
          _ = 2 ^ q * (κ.Cp q + 1 + κ.Cp (2 * q)) * √((κ.K : ℝ) * b) ^ q := by ring
          _ ≤ 2 ^ q * (2 * κ.Cp q + 1 + κ.Cp (2 * q)) * √((κ.K : ℝ) * b) ^ q :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity) }

end
end CVNet
