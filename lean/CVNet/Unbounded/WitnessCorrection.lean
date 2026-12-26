import CVNet.Unbounded.WitnessRegression
import CVNet.Unbounded.VarianceLower
import CVNet.Nondeg.Adjoint
/-! # Witness: an instance whose correction has expectation `K/(K-1)` -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

section gauss
variable {d : ℕ}

theorem sg_inner (w : EuclideanSpace ℝ (Fin d)) : ∫ x, inner ℝ x w ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 ∧
    ∫ x, (inner ℝ x w) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = ‖w‖ ^ 2 := by
  have h0 : ∫ x, (innerSL ℝ w) x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := integral_strongDual_stdGaussian (innerSL ℝ w)
  have hv := variance_dual_stdGaussian (innerSL ℝ w)
  rw [variance_of_integral_eq_zero (innerSL ℝ w).continuous.aemeasurable h0, innerSL_apply_norm] at hv
  have hc : ∀ x : EuclideanSpace ℝ (Fin d), inner ℝ x w = (innerSL ℝ w) x := fun x => by
    rw [innerSL_apply_apply]; exact real_inner_comm _ _
  simp only [hc]
  exact ⟨h0, hv⟩

theorem sg_pow (q : ℕ) : Integrable (fun x => ‖x‖ ^ q) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) (q : ENNReal) (ENNReal.natCast_ne_top q)).integrable_norm_pow'

theorem sg_norm_sq : ∫ x, ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = d := by
  have h1 : ∀ (x : EuclideanSpace ℝ (Fin d)), ‖x‖ ^ 2 = ∑ i, (inner ℝ x (EuclideanSpace.single i (1 : ℝ))) ^ 2 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.inner_single_right]; simp
  simp only [h1]
  rw [integral_finsetSum]
  · simp only [(sg_inner _).2]
    simp
  · intro i _
    refine (sg_pow 2).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h2 := abs_real_inner_le_norm x (EuclideanSpace.single i (1 : ℝ))
    rw [PiLp.norm_single, norm_one, mul_one] at h2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2

variable {P : Measure (Sq d)} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem feat_int (hP : P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    ∫ z, f z.1 ∂P = ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
      (Integrable f (stdGaussian (EuclideanSpace ℝ (Fin d))) → Integrable (fun z : Sq d => f z.1) P) := by
  have hm : AEStronglyMeasurable f (P.map Prod.fst) := hf.aestronglyMeasurable
  refine ⟨?_, fun h => ?_⟩
  · rw [← hP]; exact (integral_map measurable_fst.aemeasurable hm).symm
  · rw [← hP] at h; exact (integrable_map_measure hm measurable_fst.aemeasurable).mp h

theorem pair_sq (hP : P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d))) {K b : ℕ} {p q : Pt K b} (hpq : p ≠ q) :
    Integrable (fun x : Pt K b → Sq d => (inner ℝ (x p).1 (x q).1) ^ 2) (sampleLaw K b P) ∧
      ∫ x : Pt K b → Sq d, (inner ℝ (x p).1 (x q).1) ^ 2 ∂sampleLaw K b P = d := by
  have hev : ∀ r : Pt K b, MeasurePreserving (Function.eval r) (sampleLaw K b P) P := fun r =>
    measurePreserving_eval (fun _ : Pt K b => P) r
  have h4 : Integrable (fun z : Sq d => ‖z.1‖ ^ 4) P := (feat_int hP (f := fun x => ‖x‖ ^ 4) (by fun_prop)).2 (sg_pow 4)
  have i4 : ∀ r : Pt K b, Integrable (fun x : Pt K b → Sq d => ‖(x r).1‖ ^ 4) (sampleLaw K b P) := fun r =>
    (hev r).integrable_comp_of_integrable h4
  have hm : Measurable fun x : Pt K b → Sq d => (inner ℝ (x p).1 (x q).1 : ℝ) ^ 2 := by
    have h1 : Measurable fun x : Pt K b → Sq d => (x p).1 := measurable_fst.comp (measurable_pi_apply p)
    have h2 : Measurable fun x : Pt K b → Sq d => (x q).1 := measurable_fst.comp (measurable_pi_apply q)
    exact (h1.inner h2).pow_const 2
  have hint : Integrable (fun x : Pt K b → Sq d => (inner ℝ (x p).1 (x q).1) ^ 2) (sampleLaw K b P) := by
    refine ((i4 p).add (i4 q)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h2 := abs_real_inner_le_norm (x p).1 (x q).1
    have h3 : (inner ℝ (x p).1 (x q).1 : ℝ) ^ 2 ≤ (‖(x p).1‖ * ‖(x q).1‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    show _ ≤ ‖(x p).1‖ ^ 4 + ‖(x q).1‖ ^ 4
    nlinarith [sq_nonneg (‖(x p).1‖ ^ 2 - ‖(x q).1‖ ^ 2), sq_nonneg (‖(x p).1‖ ^ 2), sq_nonneg (‖(x q).1‖ ^ 2)]
  refine ⟨hint, ?_⟩
  rw [integral_resample_int P p hint]
  have h5 : ∀ x : Pt K b → Sq d, ∫ z, (inner ℝ (Function.update x p z p).1 (Function.update x p z q).1 : ℝ) ^ 2 ∂P = ‖(x q).1‖ ^ 2 := fun x => by
    simp only [Function.update_self, Function.update_of_ne hpq.symm]
    rw [(feat_int hP (f := fun y => (inner ℝ y (x q).1 : ℝ) ^ 2) (by fun_prop)).1]
    exact (sg_inner _).2
  simp only [h5]
  have h6 : ∫ x : Pt K b → Sq d, ‖(x q).1‖ ^ 2 ∂sampleLaw K b P = ∫ z : Sq d, ‖z.1‖ ^ 2 ∂P := by
    have h7 : AEStronglyMeasurable (fun z : Sq d => ‖z.1‖ ^ 2) ((sampleLaw K b P).map (Function.eval q)) :=
      (by fun_prop : Measurable fun z : Sq d => ‖z.1‖ ^ 2).aestronglyMeasurable
    have h8 := integral_map (hev q).measurable.aemeasurable h7
    rw [(hev q).map_eq] at h8
    exact h8.symm
  rw [h6, (feat_int hP (f := fun y => ‖y‖ ^ 2) (by fun_prop)).1, sg_norm_sq]

theorem pair_zero (hP : P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d))) {K b : ℕ} {p q : Pt K b} (hpq : p ≠ q) :
    Integrable (fun x : Pt K b → Sq d => (inner ℝ (x p).1 (x q).1 : ℝ)) (sampleLaw K b P) ∧
      ∫ x : Pt K b → Sq d, (inner ℝ (x p).1 (x q).1 : ℝ) ∂sampleLaw K b P = 0 := by
  have hm : Measurable fun x : Pt K b → Sq d => (inner ℝ (x p).1 (x q).1 : ℝ) := by
    have h1 : Measurable fun x : Pt K b → Sq d => (x p).1 := measurable_fst.comp (measurable_pi_apply p)
    have h2 : Measurable fun x : Pt K b → Sq d => (x q).1 := measurable_fst.comp (measurable_pi_apply q)
    exact h1.inner h2
  have hint : Integrable (fun x : Pt K b → Sq d => (inner ℝ (x p).1 (x q).1 : ℝ)) (sampleLaw K b P) := by
    refine ((integrable_const (1 : ℝ)).add (pair_sq hP hpq).1).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    show |(inner ℝ (x p).1 (x q).1 : ℝ)| ≤ 1 + (inner ℝ (x p).1 (x q).1 : ℝ) ^ 2
    rw [← sq_abs (inner ℝ (x p).1 (x q).1 : ℝ)]
    nlinarith [sq_nonneg (|(inner ℝ (x p).1 (x q).1 : ℝ)| - 1), abs_nonneg (inner ℝ (x p).1 (x q).1 : ℝ)]
  refine ⟨hint, ?_⟩
  rw [integral_resample_int P p hint]
  have h5 : ∀ x : Pt K b → Sq d, ∫ z, (inner ℝ (Function.update x p z p).1 (Function.update x p z q).1 : ℝ) ∂P = 0 := fun x => by
    simp only [Function.update_self, Function.update_of_ne hpq.symm]
    rw [(feat_int hP (f := fun y => (inner ℝ y (x q).1 : ℝ)) (by fun_prop)).1]
    exact (sg_inner _).1
  simp only [h5, integral_zero]

theorem one_sq (hP : P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d))) {K b : ℕ} (r : Pt K b) :
    Integrable (fun x : Pt K b → Sq d => (inner ℝ (x r).1 (x r).1 : ℝ)) (sampleLaw K b P) ∧
      ∫ x : Pt K b → Sq d, (inner ℝ (x r).1 (x r).1 : ℝ) ∂sampleLaw K b P = d := by
  have hev : MeasurePreserving (Function.eval r) (sampleLaw K b P) P := measurePreserving_eval (fun _ : Pt K b => P) r
  have h2 : Integrable (fun z : Sq d => ‖z.1‖ ^ 2) P := (feat_int hP (f := fun x => ‖x‖ ^ 2) (by fun_prop)).2 (sg_pow 2)
  simp only [real_inner_self_eq_norm_sq]
  refine ⟨hev.integrable_comp_of_integrable h2, ?_⟩
  have h7 : AEStronglyMeasurable (fun z : Sq d => ‖z.1‖ ^ 2) ((sampleLaw K b P).map (Function.eval r)) :=
    (by fun_prop : Measurable fun z : Sq d => ‖z.1‖ ^ 2).aestronglyMeasurable
  have h8 := integral_map hev.measurable.aemeasurable h7
  rw [hev.map_eq, (feat_int hP (f := fun y => ‖y‖ ^ 2) (by fun_prop)).1, sg_norm_sq] at h8
  exact h8.symm

end gauss

/-- Unit vector in the readout direction. -/
noncomputable def linE : Rd 1 0 := WithLp.toLp 2 (EuclideanSpace.single 0 1, 0)

theorem inner_linE (e : Rd 1 0) : inner ℝ linE e = e.fst 0 := by
  unfold linE
  rw [WithLp.prod_inner_apply]
  simp [EuclideanSpace.inner_single_left]

/-- The linear model `f_θ(x) = ⟨θ, x⟩`: the readout is `f`, the training loss `-f` (gradient
`-1`), full-batch gradient descent with step size 1 from zero, and the score is `f`. -/
noncomputable def linSpec (d K b : ℕ) : LSpec (Sq d) (Par d 1 0) (Rd 1 0) K b where
  read z := rdL d 1 0 z.1
  grad _ _ _ := -linE
  score _ e := e.fst 0
  init _ := 0
  α t τ := if τ = t then 1 else 0
  β t τ := if τ = t then 1 else 0
  γ t τ := if τ = t then 1 else 0
  wt _ _ _ := 1
  meas_read := measurable_rdLx d 1 0
  meas_grad _ := measurable_const
  meas_score := (tg_temperate_fst (m := 1) (H := 0) 0).1.continuous.measurable.comp measurable_snd

theorem row_adj {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : feat_row (ContinuousLinearMap.adjoint (rdL d 1 0 x) linE) 0 = x := by
  ext j
  have h1 : inner ℝ (ContinuousLinearMap.adjoint (rdL d 1 0 x) linE)
      (WithLp.toLp 2 (EuclideanSpace.single ((0 : Fin 1), j) (1 : ℝ), (0 : Up 1 0)) : Par d 1 0) = x j := by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_linE, rdL_fst]
    simp
  rw [WithLp.prod_inner_apply] at h1
  simp only [inner_zero_right, add_zero] at h1
  rw [EuclideanSpace.inner_single_right] at h1
  show (WithLp.fst (ContinuousLinearMap.adjoint (rdL d 1 0 x) linE)).ofLp (0, j) = x.ofLp j
  simpa using h1

section
variable {d K b : ℕ}

theorem lin_theta (x : Pt K b → Sq d) (k : Fin K) (B : Finset (Pt K b)) : (linSpec d K b).theta x k B 1
    = (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B, ContinuousLinearMap.adjoint (rdL d 1 0 (x s).1) linE := by
  have h := LSpec.theta_gd (linSpec d K b) 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) x k B 0
  have h1 : ∀ s, (linSpec d K b).pgrad 0 (x s) ((linSpec d K b).theta x k B 0) = -ContinuousLinearMap.adjoint (rdL d 1 0 (x s).1) linE := fun s => by
    show ContinuousLinearMap.adjoint (rdL d 1 0 (x s).1) (-linE) = _
    exact map_neg _ _
  have h2 : (linSpec d K b).theta x k B 0 = 0 := (linSpec d K b).theta_zero x k B
  simp only [h1] at h
  rw [h2, sum_neg_distrib, smul_neg, one_smul, zero_sub, neg_neg] at h
  exact h

theorem lin_phi (x : Pt K b → Sq d) (k : Fin K) (B : Finset (Pt K b)) (ζ : Sq d) : ((linSpec d K b).toCV 1).φ x k B ζ
    = (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k B, inner ℝ ζ.1 (x s).1 := by
  show (rdL d 1 0 ζ.1 ((linSpec d K b).theta x k B 1)).fst 0 = _
  rw [lin_theta, map_smul, map_sum, ← inner_linE, inner_smul_right, inner_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [inner_linE, feat_rdL_fst, row_adj]

variable {P : Measure (Sq d)} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem lin_risk (hP : P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d))) (x : Pt K b → Sq d) (k : Fin K) (B : Finset (Pt K b)) :
    ((linSpec d K b).toCV 1).risk P x k B = 0 := by
  unfold CVArray.risk
  simp only [lin_phi]
  have hi : ∀ w : EuclideanSpace ℝ (Fin d), Integrable (fun z : Sq d => (inner ℝ z.1 w : ℝ)) P := fun w => by
    refine (feat_int hP (f := fun y => (inner ℝ y w : ℝ)) (by fun_prop)).2 (((sg_pow 1).mul_const ‖w‖).mono' (by fun_prop) (ae_of_all _ fun y => ?_))
    rw [pow_one]; exact abs_real_inner_le_norm y w
  rw [integral_const_mul, integral_finsetSum _ fun s _ => hi _]
  have h0 : ∀ w : EuclideanSpace ℝ (Fin d), ∫ z : Sq d, (inner ℝ z.1 w : ℝ) ∂P = 0 := fun w => by
    rw [(feat_int hP (f := fun y => (inner ℝ y w : ℝ)) (by fun_prop)).1]; exact (sg_inner w).1
  simp only [h0, sum_const_zero, mul_zero]

omit [IsProbabilityMeasure P] in
theorem lin_dJ (hP : P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d))) (x : Pt K b → Sq d) {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    ((linSpec d K b).toCV 1).dJ P x p q ∅ = (((K : ℝ) - 1) * b)⁻¹ * inner ℝ (x p).1 (x q).1 := by
  unfold CVArray.dJ CVArray.J CVArray.loss
  rw [lin_risk hP, lin_risk hP, lin_phi, lin_phi]
  have h1 : GDSpec.trainPts p.1 (insert q ∅) = (GDSpec.trainPts (b := b) p.1 ∅).erase q := by
    ext s
    simp only [GDSpec.trainPts, mem_filter, mem_univ, true_and, mem_erase, insert_empty_eq, mem_singleton, notMem_empty, not_false_eq_true, and_true]
    tauto
  have h2 : q ∈ GDSpec.trainPts (b := b) p.1 ∅ := by
    simp only [GDSpec.trainPts, mem_filter, mem_univ, true_and, notMem_empty, not_false_eq_true, and_true]
    exact fun h => hpq h.symm
  rw [h1, ← add_sum_erase _ (fun s => (inner ℝ (x p).1 (x s).1 : ℝ)) h2]
  ring

theorem sum_other (k : Fin K) (c : ℝ) : ∑ q : Pt K b, (if k = q.1 then 0 else c) = ((K : ℝ) - 1) * b * c := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ l : Fin K, ∑ _i : Fin b, (if k = l then (0 : ℝ) else c) = b * c - if k = l then b * c else 0 := fun l => by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; split_ifs <;> ring
  show ∑ l : Fin K, ∑ _i : Fin b, (if k = l then (0 : ℝ) else c) = _
  simp only [h1]
  rw [sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ k), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem lin_Cn (hP : P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d))) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ((linSpec d K b).toCV 1).Cn P = d / (((K : ℝ) - 1) * b) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : (0 : ℝ) < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  set L : ℝ := ((K : ℝ) - 1) * b with hLdef
  unfold CVArray.Cn Qform
  have h1 : ∀ (x : Pt K b → Sq d) (p q : Pt K b), (if p.1 = q.1 then (0 : ℝ) else
      (if p.1 = q.1 then 0 else ((linSpec d K b).toCV 1).dJ P x p q ∅) * (if q.1 = p.1 then 0 else ((linSpec d K b).toCV 1).dJ P x q p ∅))
      = if p.1 = q.1 then 0 else L⁻¹ ^ 2 * (inner ℝ (x p).1 (x q).1) ^ 2 := fun x p q => by
    by_cases h : p.1 = q.1
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right (fun h' => h h'.symm), lin_dJ hP x h, lin_dJ hP x (fun h' => h h'.symm), real_inner_comm (x p).1 (x q).1]
      ring
  simp only [h1]
  have hi : ∀ p q : Pt K b, Integrable (fun x : Pt K b → Sq d => if p.1 = q.1 then (0 : ℝ) else L⁻¹ ^ 2 * (inner ℝ (x p).1 (x q).1) ^ 2) (sampleLaw K b P) ∧
      ∫ x : Pt K b → Sq d, (if p.1 = q.1 then (0 : ℝ) else L⁻¹ ^ 2 * (inner ℝ (x p).1 (x q).1) ^ 2) ∂sampleLaw K b P
        = if p.1 = q.1 then 0 else L⁻¹ ^ 2 * d := fun p q => by
    by_cases h : p.1 = q.1
    · simp only [ite_eq_left h]; exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    · simp only [ite_eq_right h]
      have h2 := pair_sq hP (p := p) (q := q) fun h' => h (by rw [h'])
      exact ⟨h2.1.const_mul _, by rw [integral_const_mul, h2.2]⟩
  rw [integral_div, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hi p q).1]
  have h3 : ∀ p : Pt K b, ∫ x : Pt K b → Sq d, ∑ q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else L⁻¹ ^ 2 * (inner ℝ (x p).1 (x q).1) ^ 2) ∂sampleLaw K b P
      = L * (L⁻¹ ^ 2 * d) := fun p => by
    rw [integral_finsetSum _ fun q _ => (hi p q).1]
    simp only [(hi p _).2]
    exact sum_other p.1 _
  simp only [h3]
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  have hKb : ((K * b : ℕ) : ℝ) = (K : ℝ) * b := by push_cast; ring
  rw [hKb]
  have hn : (0 : ℝ) < (K : ℝ) * b := mul_pos (by linarith) (by linarith)
  field_simp

omit [IsProbabilityMeasure P] in
theorem lin_condVar (hP : P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d))) (x : Pt K b → Sq d) (k : Fin K) :
    ((linSpec d K b).toCV 1).condVar P x k ∅
      = (((K : ℝ) - 1) * b)⁻¹ ^ 2 * ∑ s ∈ GDSpec.trainPts k ∅, ∑ t ∈ GDSpec.trainPts k ∅, (inner ℝ (x s).1 (x t).1 : ℝ) := by
  unfold CVArray.condVar
  have h1 : ∀ ζ : Sq d, (((linSpec d K b).toCV 1).φ x k ∅ ζ - ((linSpec d K b).toCV 1).risk P x k ∅) ^ 2
      = (((K : ℝ) - 1) * b)⁻¹ ^ 2 * (inner ℝ ζ.1 (∑ s ∈ GDSpec.trainPts k ∅, (x s).1) : ℝ) ^ 2 := fun ζ => by
    rw [lin_risk hP, sub_zero, lin_phi, inner_sum, mul_pow]
  simp only [h1]
  rw [integral_const_mul, (feat_int hP (f := fun y => (inner ℝ y (∑ s ∈ GDSpec.trainPts k ∅, (x s).1) : ℝ) ^ 2) (by fun_prop)).1,
    (sg_inner _).2, ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]

theorem lin_Dn (hP : P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d))) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ((linSpec d K b).toCV 1).Dn P = d / (((K : ℝ) - 1) * b) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : (0 : ℝ) < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  unfold CVArray.Dn
  have h1 : ∀ s t : Pt K b, Integrable (fun x : Pt K b → Sq d => (inner ℝ (x s).1 (x t).1 : ℝ)) (sampleLaw K b P) ∧
      ∫ x : Pt K b → Sq d, (inner ℝ (x s).1 (x t).1 : ℝ) ∂sampleLaw K b P = if s = t then (d : ℝ) else 0 := fun s t => by
    by_cases h : s = t
    · subst h; rw [ite_eq_left rfl]; exact one_sq hP s
    · rw [ite_eq_right h]; exact pair_zero hP h
  have h2 : ∀ k : Fin K, ∫ x, ((linSpec d K b).toCV 1).condVar P x k ∅ ∂sampleLaw K b P = d / (((K : ℝ) - 1) * b) := fun k => by
    simp only [lin_condVar hP]
    rw [integral_const_mul, integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (h1 s t).1]
    have h3 : ∀ s ∈ GDSpec.trainPts (b := b) k ∅, ∫ x : Pt K b → Sq d, ∑ t ∈ GDSpec.trainPts k ∅, (inner ℝ (x s).1 (x t).1 : ℝ) ∂sampleLaw K b P = d := fun s hs => by
      rw [integral_finsetSum _ fun t _ => (h1 s t).1]
      simp only [(h1 s _).2]
      rw [sum_ite_eq, ite_eq_left hs]
    rw [sum_congr rfl h3]
    have h4 : ∑ s ∈ GDSpec.trainPts (b := b) k ∅, (d : ℝ) = ((K : ℝ) - 1) * b * d := by
      rw [← sum_other k (d : ℝ)]
      unfold GDSpec.trainPts
      rw [sum_filter]
      refine sum_congr rfl fun q _ => ?_
      by_cases h : q.1 = k
      · rw [ite_eq_right (fun h' => h'.1 h), ite_eq_left h.symm]
      · rw [ite_eq_left ⟨h, notMem_empty q⟩, ite_eq_right (fun h' => h h'.symm)]
    rw [h4]
    field_simp
  simp only [h2]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end

theorem lin_inst (K : ℕ) (hK : 2 ≤ K) : ∃ κ : ConstP, ∃ _hK : κ.K = K, κ.T = 1 ∧ ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ 1 * ((K : ℝ) * b) →
    ∀ (P : Measure (Sq d)) [IsProbabilityMeasure P], SubGx 2 P → LHypP (linSpec d κ.K b) P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp := by
  obtain ⟨C₁, c₁, h1, hS⟩ := tg_uniform_bound (fun (_ : Bool) (e : Rd 1 0) => e.fst 0) (fun _ => tg_temperate_fst 0) 3
  obtain ⟨C₂, c₂, h2, hG⟩ := tg_uniform_bound (fun (_ : Bool) (_ : Rd 1 0) => -linE) (fun _ => Function.HasTemperateGrowth.const _) 3
  choose Cd hCd1 hCd using fun q => subG_dir 1 0 2 two_pos q
  choose Co hCo1 hCo using fun q => subG_op 1 0 1 2 one_pos two_pos q
  let κ : ConstP :=
    { K := K
      T := 1
      c := c₁ + c₂
      A := 1
      C₀ := 1
      C := max C₁ C₂
      Cp := fun q => max (Cd q) (Co q)
      two_le_K := hK
      one_le_A := le_rfl
      one_le_C₀ := le_rfl
      one_le_C := h1.trans (le_max_left _ _)
      one_le_Cp := fun q => (hCd1 q).trans (le_max_left _ _) }
  refine ⟨κ, rfl, rfl, fun b d hb hd P _ hP => ?_⟩
  have hdir := fun (r : ℕ) (ϑ : Par d 1 0) => subGx_dir (hCd r) hP ϑ
  have hop := fun r : ℕ => subGx_op (K := K) (b := b) (hCo r) (by omega) (by omega) hd hP
  have hone : ∀ e : Rd 1 0, 1 ≤ 1 + ‖e‖ := fun e => by linarith [norm_nonneg e]
  have hite : ∀ t τ : ℕ, |if τ = t then (1 : ℝ) else 0| ≤ 1 := fun t τ => by split_ifs <;> simp
  exact
    { init_le := fun k => by show ‖(0 : Par d 1 0)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
      α_le := fun t _ τ _ => hite t τ
      β_le := fun t _ τ _ => hite t τ
      γ_le := fun t _ τ _ => hite t τ
      wt_le := fun k t _ s => by show |(1 : ℝ)| ≤ 1; rw [abs_one]
      grad_smooth := fun _ z => contDiff_const
      grad_le := fun _ _ z e i hi => (hG true e i hi).trans (mul_le_mul (le_max_right _ _)
        (pow_le_pow_right₀ (hone e) (Nat.le_add_left _ _)) (by positivity) (by positivity))
      score_smooth := fun z => (tg_temperate_fst (m := 1) (H := 0) 0).1.of_le (by norm_cast)
      score_le := fun z e i hi => (hS true e i hi).trans (mul_le_mul (le_max_left _ _)
        (pow_le_pow_right₀ (hone e) (Nat.le_add_right _ _)) (by positivity) (by positivity))
      dir_int := fun r ϑ => (hdir r ϑ).1
      dir_mom := fun r ϑ => (hdir r ϑ).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      op_int := fun r => (hop r).1
      op_mom := fun r => (hop r).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) }

/-- Instance of the second witness: `d = n = K b`, `x ~ N(0, I_n)`. -/
noncomputable def linInst (κ : ConstP) {b : ℕ} (hb : 2 ≤ b) (P : Measure (Sq (κ.K * b))) [IsProbabilityMeasure P]
    (hyp : LHypP (linSpec (κ.K * b) κ.K b) P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) : LInstP.{0} κ where
  b := b
  two_le_b := hb
  Z := Sq (κ.K * b)
  Θ := Par (κ.K * b) 1 0
  E := Rd 1 0
  P := P
  S := linSpec (κ.K * b) κ.K b
  hyp := hyp

theorem audit_nonzero_correction (K : ℕ) (hK : 2 ≤ K) : ∃ κ : ConstP, κ.K = K ∧ ∃ I : ∀ b : ℕ, 2 ≤ b → LInstP.{0} κ,
    (∀ b hb, (I b hb).b = b ∧ (I b hb).cv.Cn (I b hb).P = (K : ℝ) / ((K : ℝ) - 1) ∧ (I b hb).cv.Dn (I b hb).P = (K : ℝ) / ((K : ℝ) - 1) ∧
      (I b hb).cv.s2 (I b hb).P = 2 * ((K : ℝ) / ((K : ℝ) - 1))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ b hb, ∀ h : ℕ, 1 ≤ h → h ≤ b →
      srcMean h (fun a => ∫ x, |(I b hb).Chat h a x - (K : ℝ) / ((K : ℝ) - 1)| ∂(I b hb).law)
          + srcMean h (fun a => signMean fun ξ => ∫ x, |(I b hb).ChatRad h a ξ x - (K : ℝ) / ((K : ℝ) - 1)| ∂(I b hb).law)
        ≤ C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b))) ∧
    (∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ b hb, N ≤ b →
      BarsOK (I b hb).cv (I b hb).P ((I b hb).S.dfold κ.T) τ z α η) := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := lin_inst K hK
  subst hKκ
  have hd : ∀ b : ℕ, ((κ.K * b : ℕ) : ℝ) ≤ 1 * ((κ.K : ℝ) * b) := fun b => by push_cast; linarith
  have hPr : ∀ b : ℕ, IsProbabilityMeasure (auditLaw (0 : EuclideanSpace ℝ (Fin (κ.K * b)))) := fun b => isProb_audit _
  have hy := fun (b : ℕ) (hb : 2 ≤ b) => hyp b (κ.K * b) hb (hd b) (auditLaw 0) (subGx_of_gauss (audit_fst 0))
  have hKr : (2 : ℝ) ≤ κ.K := by exact_mod_cast hK
  have hv : ∀ b : ℕ, 2 ≤ b → ((κ.K * b : ℕ) : ℝ) / (((κ.K : ℝ) - 1) * b) = (κ.K : ℝ) / ((κ.K : ℝ) - 1) := by
    intro b hb
    have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
    push_cast
    have h3 : (κ.K : ℝ) - 1 ≠ 0 := by linarith
    have h4 : (b : ℝ) ≠ 0 := by linarith
    field_simp
  have hC : ∀ b hb, (linInst κ hb (auditLaw 0) (hy b hb)).cv.Cn (linInst κ hb (auditLaw 0) (hy b hb)).P = (κ.K : ℝ) / ((κ.K : ℝ) - 1) := by
    intro b hb
    rw [← hv b hb, ← lin_Cn (d := κ.K * b) (P := auditLaw (0 : EuclideanSpace ℝ (Fin (κ.K * b)))) (audit_fst 0) hK (by omega : 1 ≤ b)]
    show ((linSpec (κ.K * b) κ.K b).toCV κ.T).Cn (auditLaw 0) = _
    rw [hTκ]
  have hD : ∀ b hb, (linInst κ hb (auditLaw 0) (hy b hb)).cv.Dn (linInst κ hb (auditLaw 0) (hy b hb)).P = (κ.K : ℝ) / ((κ.K : ℝ) - 1) := by
    intro b hb
    rw [← hv b hb, ← lin_Dn (d := κ.K * b) (P := auditLaw (0 : EuclideanSpace ℝ (Fin (κ.K * b)))) (audit_fst 0) hK (by omega : 1 ≤ b)]
    show ((linSpec (κ.K * b) κ.K b).toCV κ.T).Dn (auditLaw 0) = _
    rw [hTκ]
  have hs : ∀ b hb, (linInst κ hb (auditLaw 0) (hy b hb)).cv.s2 (linInst κ hb (auditLaw 0) (hy b hb)).P = 2 * ((κ.K : ℝ) / ((κ.K : ℝ) - 1)) := by
    intro b hb
    rw [(multistep_history_unbounded_decomp (linInst κ hb (auditLaw 0) (hy b hb))).1, hC b hb, hD b hb]; ring
  refine ⟨κ, rfl, fun b hb => linInst κ hb (auditLaw 0) (hy b hb), fun b hb => ⟨rfl, hC b hb, hD b hb, hs b hb⟩, fun ε hε => ?_, fun z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, hC0, h1⟩ := (trace_reading_history_rad_unbounded.{0} κ).1 ε hε
    refine ⟨C, hC0, fun b hb h hh1 hh2 => ?_⟩
    have h2 := (h1 (linInst κ hb (auditLaw 0) (hy b hb)) h hh1 hh2).1
    rw [hC b hb] at h2
    exact h2
  · obtain ⟨N, hN⟩ := LInstP.bars_ok.{0} κ (σ := 1) one_pos hz hτ hη
    refine ⟨N, fun b hb hNb => hN (linInst κ hb (auditLaw 0) (hy b hb)) hNb ?_⟩
    rw [hs b hb]
    have h3 : (0 : ℝ) < (κ.K : ℝ) - 1 := by linarith
    have h4 : 1 ≤ (κ.K : ℝ) / ((κ.K : ℝ) - 1) := by rw [le_div_iff₀ h3]; linarith
    linarith

end CVNet
