import CVNet.Unbounded.TanhCrossEntropyVariance
import CVNet.Unbounded.WitnessCorrection
/-! # Witness: the premises for the cross-entropy can hold together -/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace CVNet

/-- A label that is `true` with probability 3/4. -/
noncomputable def coin : Measure Bool := (3 / 4 : ℝ≥0) • Measure.dirac true + (1 / 4 : ℝ≥0) • Measure.dirac false

instance isProb_coin : IsProbabilityMeasure coin := ⟨by
  unfold coin
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.coe_add]
  have h : (3 / 4 : ℝ≥0) + 1 / 4 = 1 := by ext; push_cast; norm_num
  rw [h]; rfl⟩

theorem integral_coin (g : Bool → ℝ) : ∫ y, g y ∂coin = 3 / 4 * g true + 1 / 4 * g false := by
  unfold coin
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, smul_eq_mul]
  push_cast
  ring

/-- Data law of the witness: `x ~ N(0, I_d)`, the label is independent of `x` and `P(y = 1) =
3/4`. -/
noncomputable def auditLawCE (d : ℕ) : Measure (Smp d) := (stdGaussian (EuclideanSpace ℝ (Fin d))).prod coin

instance isProb_auditCE (d : ℕ) : IsProbabilityMeasure (auditLawCE d) := by unfold auditLawCE; infer_instance

theorem auditCE_fst (d : ℕ) : (auditLawCE d).map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  unfold auditLawCE; rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem auditCE_lab (d : ℕ) (g : Bool → ℝ) : ∫ z : Smp d, g z.2 ∂auditLawCE d = 3 / 4 * g true + 1 / 4 * g false := by
  have h := integral_prod_mul (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) (ν := coin) (fun _ => (1 : ℝ)) g
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at h
  rw [← integral_coin]
  exact h

theorem auditCE_noisy (d : ℕ) : NoisyLabel (3 / 16) (auditLawCE d) := by
  refine ⟨fun _ => 3 / 4, ⟨measurable_const, fun _ => by norm_num, fun _ => by norm_num, fun h _ => ?_⟩, ae_of_all _ fun _ => by norm_num⟩
  have h1 := integral_prod_mul (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) (ν := coin) h lab01
  have h2 := integral_prod_mul (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) (ν := coin) h (fun _ => (3 / 4 : ℝ))
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [integral_coin, integral_coin]
  have a1 : lab01 true = 1 := by simp [lab01]
  have a2 : lab01 false = 0 := by simp [lab01]
  rw [a1, a2]; ring

/-- Index of the output bias. -/
abbrev bix (m : ℕ) : UpIx m 0 := .inr (.inr (.inr ()))

/-- Unit vector of the output bias in readout space. -/
noncomputable def biasE (m : ℕ) : Rd m 0 := WithLp.toLp 2 (0, EuclideanSpace.single (bix m) 1)
/-- Unit vector of the output bias in parameter space. -/
noncomputable def biasP (d m : ℕ) : Par d m 0 := WithLp.toLp 2 (0, EuclideanSpace.single (bix m) 1)

theorem inner_biasE {m : ℕ} (e : Rd m 0) : inner ℝ (biasE m) e = e.snd (bix m) := by
  unfold biasE
  rw [WithLp.prod_inner_apply]
  simp [EuclideanSpace.inner_single_left]

theorem inner_biasP {d m : ℕ} (θ : Par d m 0) : inner ℝ (biasP d m) θ = θ.snd (bix m) := by
  unfold biasP
  rw [WithLp.prod_inner_apply]
  simp [EuclideanSpace.inner_single_left]

theorem adj_biasE {d m : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ContinuousLinearMap.adjoint (rdL d m 0 x) (biasE m) = biasP d m := by
  refine ext_inner_right ℝ fun θ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_biasE, inner_biasP, rdL_snd]

theorem hid_zero {m : ℕ} (i : Fin m) : hid (0 : Rd m 0) 0 i = 0 := by
  show Real.tanh ((0 : Rd m 0).fst i + bias (0 : Rd m 0).snd 0 i) = 0
  have h1 : bias (0 : Rd m 0).snd 0 i = 0 := by unfold bias; simp
  rw [h1]
  show Real.tanh ((0 : ℝ) + 0) = 0
  rw [add_zero, Real.tanh_zero]

theorem netOut_zero {m : ℕ} : netOut (0 : Rd m 0) = 0 := by
  unfold netOut
  have h1 : ∀ i : Fin m, (0 : Rd m 0).snd (.inr (.inr (.inl i))) * hid (0 : Rd m 0) 0 i = 0 := fun i => by rw [hid_zero, mul_zero]
  simp only [h1, sum_const_zero]
  show (0 : ℝ) + 0 = 0
  norm_num

theorem hasFDerivAt_netOut {m : ℕ} : HasFDerivAt (fun e : Rd m 0 => netOut e) (InnerProductSpace.toDual ℝ (Rd m 0) (biasE m)) 0 := by
  have hc : ∀ ix : UpIx m 0, HasFDerivAt (fun e : Rd m 0 => e.snd ix)
      ((EuclideanSpace.proj ix : Up m 0 →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) (Up m 0))) 0 := fun ix =>
    ((EuclideanSpace.proj ix : Up m 0 →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) (Up m 0))).hasFDerivAt
  have h1 : ∀ i : Fin m, HasFDerivAt (fun e : Rd m 0 => e.snd (.inr (.inr (.inl i))) * hid e 0 i) (0 : Rd m 0 →L[ℝ] ℝ) 0 := fun i => by
    have t : DifferentiableAt ℝ (fun e : Rd m 0 => hid e 0 i) 0 := ((tg_temperate_hid 0 i).1.differentiable (by simp)) 0
    have h2 := (hc (.inr (.inr (.inl i)))).mul t.hasFDerivAt
    rw [hid_zero, zero_smul, add_zero] at h2
    have h3 : (0 : Rd m 0).snd (.inr (.inr (.inl i))) = 0 := rfl
    rw [h3, zero_smul] at h2
    exact h2
  have h4 := (HasFDerivAt.fun_sum (u := univ) fun i _ => h1 i).add (hc (bix m))
  simp only [sum_const_zero, zero_add] at h4
  have h5 : InnerProductSpace.toDual ℝ (Rd m 0) (biasE m)
      = (EuclideanSpace.proj (bix m) : Up m 0 →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) (Up m 0)) := by
    ext e
    rw [InnerProductSpace.toDual_apply_apply, inner_biasE]
    rfl
  rw [h5]
  exact h4

theorem netGrad_zero {m : ℕ} (y : Bool) : netGrad m 0 y 0 = (1 / 2 - lab y) • biasE m := by
  unfold netGrad
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasDerivAt (logis y) (1 / 2 - lab y) (netOut (0 : Rd m 0)) := by
    rw [netOut_zero]
    have a := ((Real.hasDerivAt_exp 0).const_add 1).log (by positivity)
    have b := a.sub ((hasDerivAt_id (0 : ℝ)).const_mul (lab y))
    have e : Real.exp 0 / (1 + Real.exp 0) - lab y * 1 = 1 / 2 - lab y := by rw [Real.exp_zero]; norm_num
    rw [e] at b
    exact b
  have h2 := h1.comp_hasFDerivAt (0 : Rd m 0) hasFDerivAt_netOut
  have h3 : InnerProductSpace.toDual ℝ (Rd m 0) ((1 / 2 - lab y) • biasE m) = (1 / 2 - lab y) • InnerProductSpace.toDual ℝ (Rd m 0) (biasE m) := by
    ext e
    rw [InnerProductSpace.toDual_apply_apply, inner_smul_left]
    rfl
  rw [h3]
  exact h2

section
variable {d m K b : ℕ}

/-- Output bias after one step: average of the training labels minus 1/2. -/
noncomputable def stepV (x : Pt K b → Smp d) (k : Fin K) : ℝ :=
  (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k ∅, (lab (x s).2 - 1 / 2)

theorem ce_theta (x : Pt K b → Smp d) (k : Fin K) :
    (netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)).theta x k ∅ 1 = stepV x k • biasP d m := by
  have h := LSpec.theta_gd (netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)) 1 (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) x k ∅ 0
  have h2 : (netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)).theta x k ∅ 0 = 0 :=
    (netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)).theta_zero x k ∅
  have h1 : ∀ s, (netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)).pgrad 0 (x s) 0 = (1 / 2 - lab (x s).2) • biasP d m := fun s => by
    show ContinuousLinearMap.adjoint (rdL d m 0 (x s).1) (netGrad m 0 (x s).2 (rdL d m 0 (x s).1 0)) = _
    rw [map_zero, netGrad_zero, map_smul, adj_biasE]
  rw [h2] at h
  simp only [h1] at h
  rw [← sum_smul, one_smul, zero_sub, smul_smul, ← neg_smul] at h
  have e : -((((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts (b := b) k ∅, (1 / 2 - lab (x s).2)) = stepV x k := by
    unfold stepV
    rw [← mul_neg, ← sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun s _ => by ring
  rw [e] at h
  exact h

theorem ce_phi (x : Pt K b → Smp d) (k : Fin K) (ζ : Smp d) :
    ((netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)).toCV 1).φ x k ∅ ζ = logis ζ.2 (stepV x k) := by
  show logis ζ.2 (netOut (rdL d m 0 ζ.1 ((netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)).theta x k ∅ 1))) = _
  rw [ce_theta, netOut_two_layer]
  have h1 : ∀ i : Fin m, (stepV x k • biasP d m).snd (.inr (.inr (.inl i))) = 0 := fun i => by
    show stepV x k * (EuclideanSpace.single (bix m) (1 : ℝ) : Up m 0) (.inr (.inr (.inl i))) = 0
    simp
  have h2 : (stepV x k • biasP d m).snd (.inr (.inr (.inr ()))) = stepV x k := by
    show stepV x k * (EuclideanSpace.single (bix m) (1 : ℝ) : Up m 0) (bix m) = _
    simp
  simp only [h1, zero_mul, sum_const_zero, zero_add, h2]

end

theorem logis_le (y : Bool) (v : ℝ) : logis y v ≤ Real.log 2 + (1 / 2 - lab y) * v + v ^ 2 / 8 := by
  have h1 : 1 + Real.exp v = 2 * Real.cosh (v / 2) * Real.exp (v / 2) := by
    rw [Real.cosh_eq]
    have e : Real.exp v = Real.exp (v / 2) * Real.exp (v / 2) := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(v / 2)) * Real.exp (v / 2) = 1 := by rw [← Real.exp_add]; simp
    rw [e]; linear_combination -e2
  have h2 : 1 + Real.exp v ≤ 2 * Real.exp (v ^ 2 / 8) * Real.exp (v / 2) := by
    rw [h1]
    have h3 := Real.cosh_le_exp_half_sq (v / 2)
    have h4 : (v / 2) ^ 2 / 2 = v ^ 2 / 8 := by ring
    rw [h4] at h3
    have h5 := Real.exp_pos (v / 2)
    nlinarith
  have h6 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp, Real.log_exp] at h6
  unfold logis
  linarith

theorem logis_nonneg (y : Bool) (v : ℝ) : 0 ≤ logis y v := by
  rw [logis_eq_pm]; exact Real.log_nonneg (by linarith [Real.exp_pos (-(pm y * v))])

section
variable {d K b : ℕ}

theorem sum_train (k : Fin K) (f : Pt K b → ℝ) : ∑ s ∈ GDSpec.trainPts k ∅, f s = ∑ s, if k = s.1 then 0 else f s := by
  unfold GDSpec.trainPts
  rw [sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : k = s.1
  · simp [h]
  · simp [h, Ne.symm h]

theorem abs_lab (y : Bool) : |lab y - 1 / 2| = 1 / 2 := by
  cases y
  · have : lab false = 0 := by simp [lab]
    rw [this]; norm_num
  · have : lab true = 1 := by simp [lab]
    rw [this]; norm_num

theorem stepV_sq (hK : 2 ≤ K) (hb : 1 ≤ b) (x : Pt K b → Smp d) (k : Fin K) : stepV x k ^ 2 ≤ 1 / 4 := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : 0 < ((K : ℝ) - 1) * b := by nlinarith
  have h1 : |∑ s ∈ GDSpec.trainPts k ∅, (lab (x s).2 - 1 / 2)| ≤ ((K : ℝ) - 1) * b * (1 / 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_lab]
    rw [sum_train k fun _ => (1 / 2 : ℝ), sum_other]
  have h2 : |stepV x k| ≤ 1 / 2 := by
    unfold stepV
    rw [abs_mul, abs_of_pos (inv_pos.2 hL)]
    exact (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hL).le).trans (le_of_eq (inv_mul_cancel_left₀ hL.ne' _))
  rw [← sq_abs]
  nlinarith [abs_nonneg (stepV x k)]

theorem lab_meas (p : Pt K b) (c : ℝ) : Measurable fun x : Pt K b → Smp d => lab (x p).2 - c :=
  ((measurable_of_countable lab).comp (measurable_snd.comp (measurable_pi_apply p))).sub_const c

theorem lab_pair {p s : Pt K b} (h : s ≠ p) :
    Integrable (fun x : Pt K b → Smp d => (1 / 2 - lab (x p).2) * (lab (x s).2 - 1 / 2)) (sampleLaw K b (auditLawCE d)) ∧
      ∫ x : Pt K b → Smp d, (1 / 2 - lab (x p).2) * (lab (x s).2 - 1 / 2) ∂sampleLaw K b (auditLawCE d) = -(1 / 16) := by
  have l1 : lab true = 1 := by simp [lab]
  have l0 : lab false = 0 := by simp [lab]
  have hm : Measurable fun x : Pt K b → Smp d => (1 / 2 - lab (x p).2) * (lab (x s).2 - 1 / 2) := by
    have e : (fun x : Pt K b → Smp d => (1 / 2 - lab (x p).2) * (lab (x s).2 - 1 / 2))
        = fun x => (-1 * (lab (x p).2 - 1 / 2)) * (lab (x s).2 - 1 / 2) := by funext x; ring
    rw [e]
    exact ((lab_meas (d := d) p (1 / 2)).const_mul (-1)).mul (lab_meas (d := d) s (1 / 2))
  have hi : Integrable (fun x : Pt K b → Smp d => (1 / 2 - lab (x p).2) * (lab (x s).2 - 1 / 2)) (sampleLaw K b (auditLawCE d)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (1 / 4) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_lab, abs_sub_comm, abs_lab]; norm_num
  refine ⟨hi, ?_⟩
  rw [integral_resample_int (auditLawCE d) p hi]
  have h1 : ∀ x : Pt K b → Smp d, ∫ z, (1 / 2 - lab (Function.update x p z p).2) * (lab (Function.update x p z s).2 - 1 / 2) ∂auditLawCE d
      = -(1 / 4) * (lab (x s).2 - 1 / 2) := fun x => by
    simp only [Function.update_self, Function.update_of_ne h]
    rw [integral_mul_const, auditCE_lab d fun y => 1 / 2 - lab y, l1, l0]
    norm_num
  simp only [h1]
  rw [integral_const_mul]
  have h2 : ∫ x : Pt K b → Smp d, (lab (x s).2 - 1 / 2) ∂sampleLaw K b (auditLawCE d) = ∫ z : Smp d, (lab z.2 - 1 / 2) ∂auditLawCE d := by
    have hev : MeasurePreserving (Function.eval s) (sampleLaw K b (auditLawCE d)) (auditLawCE d) :=
      measurePreserving_eval (fun _ : Pt K b => auditLawCE d) s
    have h7 : AEStronglyMeasurable (fun z : Smp d => lab z.2 - 1 / 2) ((sampleLaw K b (auditLawCE d)).map (Function.eval s)) :=
      (((measurable_of_countable lab).comp measurable_snd).sub_const (1 / 2)).aestronglyMeasurable
    have h8 := integral_map hev.measurable.aemeasurable h7
    rw [hev.map_eq] at h8
    exact h8.symm
  rw [h2, auditCE_lab d fun y => lab y - 1 / 2, l1, l0]
  norm_num

theorem lab_step (hK : 2 ≤ K) (hb : 1 ≤ b) (p : Pt K b) :
    Integrable (fun x : Pt K b → Smp d => (1 / 2 - lab (x p).2) * stepV x p.1) (sampleLaw K b (auditLawCE d)) ∧
      ∫ x : Pt K b → Smp d, (1 / 2 - lab (x p).2) * stepV x p.1 ∂sampleLaw K b (auditLawCE d) = -(1 / 16) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : 0 < ((K : ℝ) - 1) * b := by nlinarith
  have hne : ∀ s ∈ GDSpec.trainPts p.1 (∅ : Finset (Pt K b)), s ≠ p := fun s hs h => by
    rw [GDSpec.trainPts, mem_filter] at hs
    exact hs.2.1 (by rw [h])
  have e : (fun x : Pt K b → Smp d => (1 / 2 - lab (x p).2) * stepV x p.1)
      = fun x => (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts p.1 ∅, (1 / 2 - lab (x p).2) * (lab (x s).2 - 1 / 2) := by
    funext x; unfold stepV; rw [← mul_sum]; ring
  rw [e]
  refine ⟨(integrable_finsetSum _ fun s hs => (lab_pair (hne s hs)).1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun s hs => (lab_pair (hne s hs)).1, sum_congr rfl fun s hs => (lab_pair (hne s hs)).2,
    sum_train p.1 fun _ => (-(1 / 16) : ℝ), sum_other]
  exact inv_mul_cancel_left₀ hL.ne' _

theorem ce_beats (m : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ∫ x, ((netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)).toCV 1).Rhat x ∂sampleLaw K b (auditLawCE d) ≤ Real.log 2 - 1 / 32 := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : 0 < (K : ℝ) * b := by nlinarith
  have hR : ∀ x : Pt K b → Smp d, ((netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)).toCV 1).Rhat x
      = (∑ p : Pt K b, logis (x p).2 (stepV x p.1)) / ((K : ℝ) * b) := fun x => by
    unfold CVArray.Rhat CVArray.loss
    simp only [ce_phi]
  have hi : ∀ p : Pt K b, Integrable (fun x : Pt K b → Smp d => Real.log 2 + 1 / 32 + (1 / 2 - lab (x p).2) * stepV x p.1)
      (sampleLaw K b (auditLawCE d)) := fun p => (integrable_const _).add (lab_step hK hb p).1
  have h1 : ∫ x, ((netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)).toCV 1).Rhat x ∂sampleLaw K b (auditLawCE d)
      ≤ ∫ x : Pt K b → Smp d, (∑ p : Pt K b, (Real.log 2 + 1 / 32 + (1 / 2 - lab (x p).2) * stepV x p.1)) / ((K : ℝ) * b) ∂sampleLaw K b (auditLawCE d) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) ((integrable_finsetSum _ fun p _ => hi p).div_const _) (ae_of_all _ fun x => ?_)
    · show 0 ≤ ((netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)).toCV 1).Rhat x
      rw [hR]; exact div_nonneg (sum_nonneg fun p _ => logis_nonneg _ _) hn.le
    · show ((netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par d m 0)) 1)).toCV 1).Rhat x ≤ _
      rw [hR]
      refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) hn.le
      have a1 := logis_le (x p).2 (stepV x p.1)
      have a2 := stepV_sq hK hb x p.1
      linarith
  refine h1.trans (le_of_eq ?_)
  rw [integral_div, integral_finsetSum _ fun p _ => hi p]
  have h2 : ∀ p : Pt K b, ∫ x : Pt K b → Smp d, (Real.log 2 + 1 / 32 + (1 / 2 - lab (x p).2) * stepV x p.1) ∂sampleLaw K b (auditLawCE d)
      = Real.log 2 - 1 / 32 := fun p => by
    rw [integral_add (integrable_const _) (lab_step hK hb p).1, (lab_step hK hb p).2, integral_const, probReal_univ, one_smul]; ring
  simp only [h2]
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end

theorem audit_crossEntropy (K m : ℕ) (hK : 2 ≤ K) :
    (∀ b : ℕ, 2 ≤ b → NoisyLabel (3 / 16) (auditLawCE (K * b)) ∧
      ∫ x, ((netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par (K * b) m 0)) 1)).toCV 1).Rhat x ∂sampleLaw K b (auditLawCE (K * b))
        ≤ Real.log 2 - 1 / 32 ∧
      (3 / 128 : ℝ) ^ 2 ≤ ((netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par (K * b) m 0)) 1)).toCV 1).s2 (auditLawCE (K * b))) ∧
    (∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ b : ℕ, N ≤ b →
      BarsOK ((netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par (K * b) m 0)) 1)).toCV 1) (auditLawCE (K * b))
        ((netCE (gdHist (b := b) (fun _ : Fin K => (0 : Par (K * b) m 0)) 1)).dfold 1) τ z α η) := by
  refine ⟨fun b hb => ⟨auditCE_noisy _, ce_beats m hK (one_le_two.trans hb), ?_⟩, fun z α hz τ hτ η hη => ?_⟩
  · have h := netCE_s2_ge (γ := 3 / 16) (κ₀ := 1 / 32) (gdHist (b := b) (fun _ : Fin K => (0 : Par (K * b) m 0)) 1) 1 hK hb two_pos
      (subG_of_gauss (auditCE_fst (K * b))) (gdHist_bdd (fun _ : Fin K => (0 : Par (K * b) m 0)) 1 1 (C₀ := 1) fun k => by rw [norm_zero]; exact zero_le_one)
      (by norm_num) (auditCE_noisy _) (by norm_num) (ce_beats m hK (one_le_two.trans hb))
    refine le_trans (le_of_eq ?_) h
    norm_num
  · obtain ⟨N, hN⟩ := two_layer_tanh_crossEntropy_beats_chance K 1 m hK 1 1 1 (γ := 3 / 16) (κ₀ := 1 / 32) (by norm_num) (by norm_num) hz hτ hη
    refine ⟨max N 2, fun b hb => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN b (K * b) ((le_max_left _ _).trans hb) (by push_cast; linarith) (auditLawCE (K * b)) (auditCE_fst _) (auditCE_noisy _)
      (fun _ => 0) (fun k => by rw [norm_zero]; exact zero_le_one) (ce_beats m hK (one_le_two.trans hb2))

end CVNet
