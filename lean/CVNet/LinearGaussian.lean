import CVNet.Unbounded.WitnessCorrection
import CVNet.Transformer.TokenReadout
import CVNet.SourceWindow
/-! # The linear Gaussian learner: the between-fold correction is a constant, `K/(K-1)`

`linGauss d K b`: samples `x ∈ ℝ^d`, parameter `θ ∈ ℝ^d`, model `f_θ(x) = ⟨θ, x⟩`, training loss `-f_θ(x)`, full-batch gradient descent, one step, step size `1`, start `θ = 0`,
score `f_θ(x)`. So the model of fold `k` is `θ_k = L⁻¹ ∑_{s ∈ S_k} x_s`, `L = (K-1) b` (`linGauss_theta`).

`linear_gaussian_correction`: with `d = n = K b` and `x ~ N(0, I_n)`, for every `b ≥ 2`

  `C_n = K/(K-1)`,  `D_n = K/(K-1)`,  `s² = 2K/(K-1)`,

the reading error of one training run and both intervals follow from the general theorem. The learner, the dimension, the law and the three values are all in the statement. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- The linear learner. Model `f_θ(x) = ⟨θ, x⟩`; training loss `-f_θ(x)`, whose derivative in the value `f_θ(x)` is `-1`; one step of full-batch gradient descent with step size `1`
from `θ = 0`; the score of a test point is `f_θ(x)`. -/
noncomputable def linGauss (d K b : ℕ) : LSpec (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ℝ K b where
  read x := innerSL ℝ x
  grad _ _ _ := -1
  score _ e := e
  init _ := 0
  α t τ := if τ = t then 1 else 0
  β t τ := if τ = t then 1 else 0
  γ t τ := if τ = t then 1 else 0
  wt _ _ _ := 1
  meas_read ϑ := by
    have h : (fun z : EuclideanSpace ℝ (Fin d) => (innerSL ℝ z) ϑ) = fun z => inner ℝ z ϑ := by
      funext z; exact innerSL_apply_apply ℝ z ϑ
    rw [h]
    fun_prop
  meas_grad _ := measurable_const
  meas_score := measurable_snd

section moments
variable {d : ℕ}

/-- The inner product of two independent standard Gaussian vectors has second moment `d`. -/
theorem gauss_pair_sq {K b : ℕ} {p q : Pt K b} (hpq : p ≠ q) :
    Integrable (fun x : Pt K b → EuclideanSpace ℝ (Fin d) => (inner ℝ (x p) (x q) : ℝ) ^ 2)
        (sampleLaw K b (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
      ∫ x : Pt K b → EuclideanSpace ℝ (Fin d), (inner ℝ (x p) (x q) : ℝ) ^ 2 ∂sampleLaw K b (stdGaussian (EuclideanSpace ℝ (Fin d))) = d := by
  set P := stdGaussian (EuclideanSpace ℝ (Fin d)) with hPdef
  have hev : ∀ r : Pt K b, MeasurePreserving (Function.eval r) (sampleLaw K b P) P := fun r => measurePreserving_eval (fun _ : Pt K b => P) r
  have i4 : ∀ r : Pt K b, Integrable (fun x : Pt K b → EuclideanSpace ℝ (Fin d) => ‖x r‖ ^ 4) (sampleLaw K b P) := fun r =>
    (hev r).integrable_comp_of_integrable (sg_pow 4)
  have hm : Measurable fun x : Pt K b → EuclideanSpace ℝ (Fin d) => (inner ℝ (x p) (x q) : ℝ) ^ 2 :=
    ((measurable_pi_apply p).inner (measurable_pi_apply q)).pow_const 2
  have hint : Integrable (fun x : Pt K b → EuclideanSpace ℝ (Fin d) => (inner ℝ (x p) (x q) : ℝ) ^ 2) (sampleLaw K b P) := by
    refine ((i4 p).add (i4 q)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h2 := abs_real_inner_le_norm (x p) (x q)
    have h3 : (inner ℝ (x p) (x q) : ℝ) ^ 2 ≤ (‖x p‖ * ‖x q‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    show _ ≤ ‖x p‖ ^ 4 + ‖x q‖ ^ 4
    nlinarith [sq_nonneg (‖x p‖ ^ 2 - ‖x q‖ ^ 2), sq_nonneg (‖x p‖ ^ 2), sq_nonneg (‖x q‖ ^ 2)]
  refine ⟨hint, ?_⟩
  rw [integral_resample_int P p hint]
  have h5 : ∀ x : Pt K b → EuclideanSpace ℝ (Fin d), ∫ z, (inner ℝ (Function.update x p z p) (Function.update x p z q) : ℝ) ^ 2 ∂P = ‖x q‖ ^ 2 := fun x => by
    simp only [Function.update_self, Function.update_of_ne hpq.symm]
    exact (sg_inner _).2
  simp only [h5]
  have h7 : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2) ((sampleLaw K b P).map (Function.eval q)) :=
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2).aestronglyMeasurable
  have h8 := integral_map (hev q).measurable.aemeasurable h7
  rw [(hev q).map_eq, hPdef, sg_norm_sq] at h8
  exact h8.symm

/-- The inner product of two independent standard Gaussian vectors has mean `0`. -/
theorem gauss_pair_zero {K b : ℕ} {p q : Pt K b} (hpq : p ≠ q) :
    Integrable (fun x : Pt K b → EuclideanSpace ℝ (Fin d) => (inner ℝ (x p) (x q) : ℝ))
        (sampleLaw K b (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
      ∫ x : Pt K b → EuclideanSpace ℝ (Fin d), (inner ℝ (x p) (x q) : ℝ) ∂sampleLaw K b (stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := by
  set P := stdGaussian (EuclideanSpace ℝ (Fin d)) with hPdef
  have hm : Measurable fun x : Pt K b → EuclideanSpace ℝ (Fin d) => (inner ℝ (x p) (x q) : ℝ) :=
    (measurable_pi_apply p).inner (measurable_pi_apply q)
  have hint : Integrable (fun x : Pt K b → EuclideanSpace ℝ (Fin d) => (inner ℝ (x p) (x q) : ℝ)) (sampleLaw K b P) := by
    refine ((integrable_const (1 : ℝ)).add (gauss_pair_sq hpq).1).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    show |(inner ℝ (x p) (x q) : ℝ)| ≤ 1 + (inner ℝ (x p) (x q) : ℝ) ^ 2
    rw [← sq_abs (inner ℝ (x p) (x q) : ℝ)]
    nlinarith [sq_nonneg (|(inner ℝ (x p) (x q) : ℝ)| - 1), abs_nonneg (inner ℝ (x p) (x q) : ℝ)]
  refine ⟨hint, ?_⟩
  rw [integral_resample_int P p hint]
  have h5 : ∀ x : Pt K b → EuclideanSpace ℝ (Fin d), ∫ z, (inner ℝ (Function.update x p z p) (Function.update x p z q) : ℝ) ∂P = 0 := fun x => by
    simp only [Function.update_self, Function.update_of_ne hpq.symm]
    exact (sg_inner _).1
  simp only [h5, integral_zero]

theorem gauss_one_sq {K b : ℕ} (r : Pt K b) :
    Integrable (fun x : Pt K b → EuclideanSpace ℝ (Fin d) => (inner ℝ (x r) (x r) : ℝ))
        (sampleLaw K b (stdGaussian (EuclideanSpace ℝ (Fin d)))) ∧
      ∫ x : Pt K b → EuclideanSpace ℝ (Fin d), (inner ℝ (x r) (x r) : ℝ) ∂sampleLaw K b (stdGaussian (EuclideanSpace ℝ (Fin d))) = d := by
  set P := stdGaussian (EuclideanSpace ℝ (Fin d)) with hPdef
  have hev : MeasurePreserving (Function.eval r) (sampleLaw K b P) P := measurePreserving_eval (fun _ : Pt K b => P) r
  simp only [real_inner_self_eq_norm_sq]
  refine ⟨hev.integrable_comp_of_integrable (sg_pow 2), ?_⟩
  have h7 : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2) ((sampleLaw K b P).map (Function.eval r)) :=
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ 2).aestronglyMeasurable
  have h8 := integral_map hev.measurable.aemeasurable h7
  rw [hev.map_eq, hPdef, sg_norm_sq] at h8
  exact h8.symm

end moments

section learner
variable {d K b : ℕ}

/-- **The trained model**: after the single step, the model of fold `k` trained without the points `B` is `θ = L⁻¹ ∑_{s ∈ S_k ∖ B} x_s`. -/
theorem linGauss_theta (x : Pt K b → EuclideanSpace ℝ (Fin d)) (k : Fin K) (B : Finset (Pt K b)) :
    (linGauss d K b).theta x k B 1 = (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B, x s := by
  have h := LSpec.theta_gd (linGauss d K b) 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) x k B 0
  have h1 : ∀ s, (linGauss d K b).pgrad 0 (x s) ((linGauss d K b).theta x k B 0) = -x s := fun s => by
    refine ext_inner_right ℝ fun v => ?_
    show inner ℝ (ContinuousLinearMap.adjoint (innerSL ℝ (x s)) (-1 : ℝ)) v = inner ℝ (-x s) v
    rw [ContinuousLinearMap.adjoint_inner_left, inner_neg_left, innerSL_apply_apply]
    simp
  have h2 : (linGauss d K b).theta x k B 0 = 0 := (linGauss d K b).theta_zero x k B
  simp only [h1] at h
  rw [h2, sum_neg_distrib, smul_neg, one_smul, zero_sub, neg_neg] at h
  exact h

/-- The score of the trained model at a new point `ζ`: `L⁻¹ ∑_{s ∈ S_k ∖ B} ⟨ζ, x_s⟩`. -/
theorem linGauss_phi (x : Pt K b → EuclideanSpace ℝ (Fin d)) (k : Fin K) (B : Finset (Pt K b)) (ζ : EuclideanSpace ℝ (Fin d)) :
    ((linGauss d K b).toCV 1).φ x k B ζ = (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k B, inner ℝ ζ (x s) := by
  show (innerSL ℝ ζ) ((linGauss d K b).theta x k B 1) = _
  rw [linGauss_theta, innerSL_apply_apply, inner_smul_right, inner_sum]

theorem linGauss_risk (x : Pt K b → EuclideanSpace ℝ (Fin d)) (k : Fin K) (B : Finset (Pt K b)) :
    ((linGauss d K b).toCV 1).risk (stdGaussian (EuclideanSpace ℝ (Fin d))) x k B = 0 := by
  unfold CVArray.risk
  simp only [linGauss_phi]
  have hi : ∀ w : EuclideanSpace ℝ (Fin d), Integrable (fun z : EuclideanSpace ℝ (Fin d) => (inner ℝ z w : ℝ)) (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun w => by
    refine ((sg_pow 1).mul_const ‖w‖).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [pow_one]; exact abs_real_inner_le_norm y w
  rw [integral_const_mul, integral_finsetSum _ fun s _ => hi _]
  simp only [(sg_inner _).1, sum_const_zero, mul_zero]

/-- The deletion difference: `Δ_{pq} = L⁻¹ ⟨x_p, x_q⟩`. -/
theorem linGauss_dJ (x : Pt K b → EuclideanSpace ℝ (Fin d)) {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    ((linGauss d K b).toCV 1).dJ (stdGaussian (EuclideanSpace ℝ (Fin d))) x p q ∅ = (((K : ℝ) - 1) * b)⁻¹ * inner ℝ (x p) (x q) := by
  unfold CVArray.dJ CVArray.J CVArray.loss
  rw [linGauss_risk, linGauss_risk, linGauss_phi, linGauss_phi]
  have h1 : GDSpec.trainPts p.1 (insert q ∅) = (GDSpec.trainPts (b := b) p.1 ∅).erase q := by
    ext s
    simp only [GDSpec.trainPts, mem_filter, mem_univ, true_and, mem_erase, insert_empty_eq, mem_singleton, notMem_empty, not_false_eq_true, and_true]
    tauto
  have h2 : q ∈ GDSpec.trainPts (b := b) p.1 ∅ := by
    simp only [GDSpec.trainPts, mem_filter, mem_univ, true_and, notMem_empty, not_false_eq_true, and_true]
    exact fun h => hpq h.symm
  rw [h1, ← add_sum_erase _ (fun s => (inner ℝ (x p) (x s) : ℝ)) h2]
  ring

/-- **The expected between-fold correction is `C_n = d/L`.** -/
theorem linGauss_Cn (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ((linGauss d K b).toCV 1).Cn (stdGaussian (EuclideanSpace ℝ (Fin d))) = d / (((K : ℝ) - 1) * b) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : (0 : ℝ) < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  set L : ℝ := ((K : ℝ) - 1) * b with hLdef
  set P := stdGaussian (EuclideanSpace ℝ (Fin d)) with hPdef
  unfold CVArray.Cn Qform
  have h1 : ∀ (x : Pt K b → EuclideanSpace ℝ (Fin d)) (p q : Pt K b), (if p.1 = q.1 then (0 : ℝ) else
      (if p.1 = q.1 then 0 else ((linGauss d K b).toCV 1).dJ P x p q ∅) * (if q.1 = p.1 then 0 else ((linGauss d K b).toCV 1).dJ P x q p ∅))
      = if p.1 = q.1 then 0 else L⁻¹ ^ 2 * (inner ℝ (x p) (x q)) ^ 2 := fun x p q => by
    by_cases h : p.1 = q.1
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right (fun h' => h h'.symm), linGauss_dJ x h, linGauss_dJ x (fun h' => h h'.symm),
        real_inner_comm (x p) (x q)]
      ring
  simp only [h1]
  have hi : ∀ p q : Pt K b, Integrable (fun x : Pt K b → EuclideanSpace ℝ (Fin d) => if p.1 = q.1 then (0 : ℝ) else L⁻¹ ^ 2 * (inner ℝ (x p) (x q)) ^ 2) (sampleLaw K b P) ∧
      ∫ x : Pt K b → EuclideanSpace ℝ (Fin d), (if p.1 = q.1 then (0 : ℝ) else L⁻¹ ^ 2 * (inner ℝ (x p) (x q)) ^ 2) ∂sampleLaw K b P
        = if p.1 = q.1 then 0 else L⁻¹ ^ 2 * d := fun p q => by
    by_cases h : p.1 = q.1
    · simp only [ite_eq_left h]; exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    · simp only [ite_eq_right h]
      have h2 := gauss_pair_sq (d := d) (p := p) (q := q) fun h' => h (by rw [h'])
      exact ⟨h2.1.const_mul _, by rw [integral_const_mul, h2.2]⟩
  rw [integral_div, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hi p q).1]
  have h3 : ∀ p : Pt K b, ∫ x : Pt K b → EuclideanSpace ℝ (Fin d), ∑ q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else L⁻¹ ^ 2 * (inner ℝ (x p) (x q)) ^ 2) ∂sampleLaw K b P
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

/-- The variance of the score of fold `k`'s model on a new point is `‖θ_k‖²`. -/
theorem linGauss_condVar (x : Pt K b → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    ((linGauss d K b).toCV 1).condVar (stdGaussian (EuclideanSpace ℝ (Fin d))) x k ∅
      = (((K : ℝ) - 1) * b)⁻¹ ^ 2 * ∑ s ∈ GDSpec.trainPts k ∅, ∑ t ∈ GDSpec.trainPts k ∅, (inner ℝ (x s) (x t) : ℝ) := by
  unfold CVArray.condVar
  have h1 : ∀ ζ : EuclideanSpace ℝ (Fin d), (((linGauss d K b).toCV 1).φ x k ∅ ζ - ((linGauss d K b).toCV 1).risk (stdGaussian (EuclideanSpace ℝ (Fin d))) x k ∅) ^ 2
      = (((K : ℝ) - 1) * b)⁻¹ ^ 2 * (inner ℝ ζ (∑ s ∈ GDSpec.trainPts k ∅, x s) : ℝ) ^ 2 := fun ζ => by
    rw [linGauss_risk, sub_zero, linGauss_phi, inner_sum, mul_pow]
  simp only [h1]
  rw [integral_const_mul, (sg_inner _).2, ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]

/-- **The expected within-fold variance is `D_n = d/L`, equal to `C_n`.** -/
theorem linGauss_Dn (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ((linGauss d K b).toCV 1).Dn (stdGaussian (EuclideanSpace ℝ (Fin d))) = d / (((K : ℝ) - 1) * b) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : (0 : ℝ) < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  set P := stdGaussian (EuclideanSpace ℝ (Fin d)) with hPdef
  unfold CVArray.Dn
  have h1 : ∀ s t : Pt K b, Integrable (fun x : Pt K b → EuclideanSpace ℝ (Fin d) => (inner ℝ (x s) (x t) : ℝ)) (sampleLaw K b P) ∧
      ∫ x : Pt K b → EuclideanSpace ℝ (Fin d), (inner ℝ (x s) (x t) : ℝ) ∂sampleLaw K b P = if s = t then (d : ℝ) else 0 := fun s t => by
    by_cases h : s = t
    · subst h; rw [ite_eq_left rfl]; exact gauss_one_sq s
    · rw [ite_eq_right h]; exact gauss_pair_zero h
  have h2 : ∀ k : Fin K, ∫ x, ((linGauss d K b).toCV 1).condVar P x k ∅ ∂sampleLaw K b P = d / (((K : ℝ) - 1) * b) := fun k => by
    simp only [hPdef, linGauss_condVar]
    rw [integral_const_mul, integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (h1 s t).1]
    have h3 : ∀ s ∈ GDSpec.trainPts (b := b) k ∅, ∫ x : Pt K b → EuclideanSpace ℝ (Fin d), ∑ t ∈ GDSpec.trainPts k ∅, (inner ℝ (x s) (x t) : ℝ) ∂sampleLaw K b P = d := fun s hs => by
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

end learner

/-! ## The learner satisfies the assumptions of the general theorem -/

/-- One token per sample: the sample itself. -/
def selfTok {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Tok 1 d := fun _ => x

theorem measurable_selfTok {d : ℕ} : Measurable (selfTok (d := d)) := by
  unfold selfTok
  fun_prop

theorem selfTok_subG (d : ℕ) : TokSubG 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) (selfTok (d := d)) := by
  intro p u hu
  have h1 := nd_gaussFeat_subG d (C₁ := 2) two_pos u hu
  have h2 : gaussFeat d (2 / 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    unfold gaussFeat
    have h3 : (fun x : EuclideanSpace ℝ (Fin d) => (2 / 2 : ℝ) • x) = id := by funext x; simp
    rw [h3, Measure.map_id]
  rw [h2] at h1
  exact h1

theorem linGauss_stack_le {d K b : ℕ} (x : Pt K b → EuclideanSpace ℝ (Fin d)) :
    stackNorm (linGauss d K b).read x ≤ tokOp (selfTok (d := d)) 0 x := by
  have h0 : 0 ≤ tokOp (selfTok (d := d)) 0 x := stackNorm_nonneg _ _
  refine feat_stackNorm_le _ _ fun ϑ hϑ => ?_
  have h1 := tokOp_sum_le (selfTok (d := d)) 0 x ϑ
  have h2 : ∑ s, ‖(linGauss d K b).read (x s) ϑ‖ ^ 2 = ∑ s, (inner ℝ (x s) ϑ : ℝ) ^ 2 := sum_congr rfl fun s _ => by
    show ‖(innerSL ℝ (x s)) ϑ‖ ^ 2 = _
    rw [innerSL_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [h2]
  refine Real.sqrt_le_iff.2 ⟨h0, ?_⟩
  refine le_trans h1 ?_
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hϑ)

/-- The linear learner with `x ~ N(0, I_d)`, `d ≤ K b`, satisfies the assumptions of the general theorem; the constants depend on `K` only. -/
theorem linGauss_inst (K : ℕ) (hK : 2 ≤ K) : ∃ κ : ConstP, ∃ _hK : κ.K = K, κ.T = 1 ∧ ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ 1 * ((K : ℝ) * b) →
    LHypP (linGauss d κ.K b) (stdGaussian (EuclideanSpace ℝ (Fin d))) κ.T κ.A κ.C₀ κ.C κ.c κ.Cp := by
  choose Cd hCd1 hCd using fun q => tok_inner_moment 2 two_pos q
  choose Co hCo1 hCo using fun q => subG_op 1 0 1 2 one_pos two_pos q
  let κ : ConstP :=
    { K := K
      T := 1
      c := 1
      A := 1
      C₀ := 1
      C := 1
      Cp := fun q => max (Cd q) (Co q)
      two_le_K := hK
      one_le_A := le_rfl
      one_le_C₀ := le_rfl
      one_le_C := le_rfl
      one_le_Cp := fun q => (hCd1 q).trans (le_max_left _ _) }
  refine ⟨κ, rfl, rfl, fun b d hb hd => ?_⟩
  set P := stdGaussian (EuclideanSpace ℝ (Fin d)) with hPdef
  have hite : ∀ t τ : ℕ, |if τ = t then (1 : ℝ) else 0| ≤ 1 := fun t τ => by split_ifs <;> simp
  have hread : ∀ (z ϑ : EuclideanSpace ℝ (Fin d)), ‖(linGauss d K b).read z ϑ‖ = |(inner ℝ (selfTok z 0) ϑ : ℝ)| := fun z ϑ => by
    show ‖(innerSL ℝ z) ϑ‖ = _
    rw [innerSL_apply_apply, Real.norm_eq_abs]
    rfl
  have hdir := fun (r : ℕ) (ϑ : EuclideanSpace ℝ (Fin d)) => hCd r P (selfTok (d := d)) measurable_selfTok (selfTok_subG d) 0 ϑ
  have hm := measurable_asSmp (measurable_selfTok (d := d)) 0
  have hpr : IsProbabilityMeasure (P.map (asSmp (selfTok (d := d)) 0)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hmp : MeasurePreserving (fun (x : Pt K b → EuclideanSpace ℝ (Fin d)) s => asSmp (selfTok (d := d)) 0 (x s)) (sampleLaw K b P)
      (sampleLaw K b (P.map (asSmp (selfTok (d := d)) 0))) := measurePreserving_pi _ _ fun _ => ⟨hm, rfl⟩
  have hop : ∀ r : ℕ, Integrable (fun x : Pt K b → EuclideanSpace ℝ (Fin d) => tokOp (selfTok (d := d)) 0 x ^ r) (sampleLaw K b P) ∧
      ∫ x, tokOp (selfTok (d := d)) 0 x ^ r ∂sampleLaw K b P ≤ Co r * √((K : ℝ) * b) ^ r := fun r => by
    obtain ⟨h1, h2⟩ := hCo r K b d (P.map (asSmp (selfTok (d := d)) 0)) (by omega) (by omega) hd ((selfTok_subG d).subG measurable_selfTok 0)
    refine ⟨(hmp.integrable_comp h1.aestronglyMeasurable).2 h1, ?_⟩
    have h3 := integral_map (μ := sampleLaw K b P) hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact h1.aestronglyMeasurable)
    rw [hmp.map_eq] at h3
    exact h3.symm.trans_le h2
  have hmeas : Measurable fun x : Pt K b → EuclideanSpace ℝ (Fin d) => stackNorm (linGauss d K b).read x :=
    feat_measurable_stackNorm _ fun ϑ => ((linGauss d K b).meas_read ϑ).norm
  have hle : ∀ (r : ℕ) (x : Pt K b → EuclideanSpace ℝ (Fin d)), stackNorm (linGauss d K b).read x ^ r ≤ tokOp (selfTok (d := d)) 0 x ^ r := fun r x =>
    pow_le_pow_left₀ (stackNorm_nonneg _ _) (linGauss_stack_le x) r
  have hopi : ∀ r : ℕ, Integrable (fun x : Pt K b → EuclideanSpace ℝ (Fin d) => stackNorm (linGauss d K b).read x ^ r) (sampleLaw K b P) := fun r => by
    refine (hop r).1.mono' (hmeas.pow_const r).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (stackNorm_nonneg _ _) r)]
    exact hle r x
  exact
    { init_le := fun k => by show ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ 1; rw [norm_zero]; exact zero_le_one
      α_le := fun t _ τ _ => hite t τ
      β_le := fun t _ τ _ => hite t τ
      γ_le := fun t _ τ _ => hite t τ
      wt_le := fun k t _ s => by show |(1 : ℝ)| ≤ 1; rw [abs_one]
      grad_smooth := fun _ z => contDiff_const
      grad_le := fun _ _ z e i _ => by
        show ‖iteratedFDeriv ℝ i (fun _ : ℝ => (-1 : ℝ)) e‖ ≤ 1 * (1 + ‖e‖) ^ 1
        have he : 0 ≤ ‖e‖ := norm_nonneg e
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h
          rw [norm_iteratedFDeriv_zero, norm_neg, norm_one]
          linarith
        · rw [iteratedFDeriv_const_of_ne (by omega)]
          simp only [Pi.zero_apply, norm_zero]
          linarith
      score_smooth := fun z => contDiff_id
      score_le := fun z e i _ => by
        show ‖iteratedFDeriv ℝ i (fun e : ℝ => e) e‖ ≤ 1 * (1 + ‖e‖) ^ 1
        have he : 0 ≤ ‖e‖ := norm_nonneg e
        match i with
        | 0 => rw [norm_iteratedFDeriv_zero]; linarith
        | 1 =>
          rw [norm_iteratedFDeriv_one]
          have h1 : fderiv ℝ (fun e : ℝ => e) e = ContinuousLinearMap.id ℝ ℝ := (hasFDerivAt_id e).fderiv
          rw [h1]
          have h2 : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          linarith
        | (n + 2) =>
          have h1 : iteratedFDeriv ℝ (n + 2) (fun e : ℝ => e) e = 0 := by
            have h3 : ‖iteratedFDeriv ℝ (n + 1) (fderiv ℝ (fun e : ℝ => e)) e‖ = ‖iteratedFDeriv ℝ (n + 2) (fun e : ℝ => e) e‖ := norm_iteratedFDeriv_fderiv
            have h4 : fderiv ℝ (fun e : ℝ => e) = fun _ => ContinuousLinearMap.id ℝ ℝ := by funext y; exact (hasFDerivAt_id y).fderiv
            rw [h4, iteratedFDeriv_const_of_ne (by omega)] at h3
            simp only [Pi.zero_apply, norm_zero] at h3
            exact norm_eq_zero.1 h3.symm
          rw [h1, norm_zero]
          linarith
      dir_int := fun r ϑ => (hdir r ϑ).1.congr (ae_of_all _ fun z => by show _ = ‖(linGauss d K b).read z ϑ‖ ^ r; rw [hread])
      dir_mom := fun r ϑ => by
        have h1 : ∫ z, ‖(linGauss d K b).read z ϑ‖ ^ r ∂P = ∫ z, |(inner ℝ (selfTok z 0) ϑ : ℝ)| ^ r ∂P :=
          integral_congr_ae (ae_of_all _ fun z => by show ‖(linGauss d K b).read z ϑ‖ ^ r = _; rw [hread])
        exact h1.trans_le ((hdir r ϑ).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      op_int := hopi
      op_mom := fun r => (integral_mono (hopi r) (hop r).1 (hle r)).trans
        ((hop r).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) }

/-- **The linear Gaussian learner: the between-fold correction is the constant `K/(K-1)`, half of the true variance.**
Fix `K ≥ 2`. The learner is `linGauss n K b` with `n = K b`: samples `x ~ N(0, I_n)` in dimension `d = n`, model `⟨θ, x⟩`, one full-batch gradient step with step size `1` from `θ = 0`
on the training loss `-⟨θ, x⟩`, so `θ_k = ((K-1) b)⁻¹ ∑_{s ∈ S_k} x_s`; the score is `⟨θ, x⟩`.

* For every `b ≥ 2`: `C_n = K/(K-1)`, `D_n = K/(K-1)` and `s² = 2K/(K-1)`.
* For every `ε > 0` there is `C` such that for all `b ≥ 2` and `1 ≤ h ≤ b` both readings of one training run (`ReadRad`) err by at most
  `C n^ε (h/n + h^{-1/2} + n^{-1/2})`; all integrands are integrable.
* For every level `α`, tolerance `η` and `0 < τ < 1/2`, for all large `b` the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` contains an integer and the four conclusions `BarsOK` hold. -/
theorem linear_gaussian_correction (K : ℕ) (hK : 2 ≤ K) :
    (∀ b : ℕ, 2 ≤ b →
      (∀ (x : Pt K b → EuclideanSpace ℝ (Fin (K * b))) (k : Fin K),
        (linGauss (K * b) K b).theta x k ∅ 1 = (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k ∅, x s) ∧
      ((linGauss (K * b) K b).toCV 1).Cn (stdGaussian (EuclideanSpace ℝ (Fin (K * b)))) = (K : ℝ) / ((K : ℝ) - 1) ∧
      ((linGauss (K * b) K b).toCV 1).Dn (stdGaussian (EuclideanSpace ℝ (Fin (K * b)))) = (K : ℝ) / ((K : ℝ) - 1) ∧
      ((linGauss (K * b) K b).toCV 1).s2 (stdGaussian (EuclideanSpace ℝ (Fin (K * b)))) = 2 * (K : ℝ) / ((K : ℝ) - 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 2 ≤ b → ∀ h : ℕ, 1 ≤ h → h ≤ b →
      ReadRad ((linGauss (K * b) K b).toCV 1) (stdGaussian (EuclideanSpace ℝ (Fin (K * b)))) ((linGauss (K * b) K b).dfold 1) h
        (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)))) ∧
    (∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → τ < 1 / 2 → ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      BarsOK ((linGauss (K * b) K b).toCV 1) (stdGaussian (EuclideanSpace ℝ (Fin (K * b)))) ((linGauss (K * b) K b).dfold 1) τ z α η) := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := linGauss_inst K hK
  subst hKκ
  have hd : ∀ b : ℕ, ((κ.K * b : ℕ) : ℝ) ≤ 1 * ((κ.K : ℝ) * b) := fun b => by push_cast; linarith
  let I : ∀ b : ℕ, 2 ≤ b → LInstP.{0} κ := fun b hb =>
    { b := b
      two_le_b := hb
      Z := EuclideanSpace ℝ (Fin (κ.K * b))
      Θ := EuclideanSpace ℝ (Fin (κ.K * b))
      E := ℝ
      P := stdGaussian (EuclideanSpace ℝ (Fin (κ.K * b)))
      S := linGauss (κ.K * b) κ.K b
      hyp := hyp b (κ.K * b) hb (hd b) }
  have hKr : (2 : ℝ) ≤ κ.K := by exact_mod_cast hK
  have hv : ∀ b : ℕ, 2 ≤ b → ((κ.K * b : ℕ) : ℝ) / (((κ.K : ℝ) - 1) * b) = (κ.K : ℝ) / ((κ.K : ℝ) - 1) := by
    intro b hb
    have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
    push_cast
    have h3 : (κ.K : ℝ) - 1 ≠ 0 := by linarith
    have h4 : (b : ℝ) ≠ 0 := by linarith
    field_simp
  have hC : ∀ b : ℕ, 2 ≤ b → ((linGauss (κ.K * b) κ.K b).toCV 1).Cn (stdGaussian (EuclideanSpace ℝ (Fin (κ.K * b)))) = (κ.K : ℝ) / ((κ.K : ℝ) - 1) :=
    fun b hb => (linGauss_Cn hK (by omega : 1 ≤ b)).trans (hv b hb)
  have hD : ∀ b : ℕ, 2 ≤ b → ((linGauss (κ.K * b) κ.K b).toCV 1).Dn (stdGaussian (EuclideanSpace ℝ (Fin (κ.K * b)))) = (κ.K : ℝ) / ((κ.K : ℝ) - 1) :=
    fun b hb => (linGauss_Dn hK (by omega : 1 ≤ b)).trans (hv b hb)
  have hcv : ∀ (b : ℕ) (hb : 2 ≤ b), (I b hb).cv = (linGauss (κ.K * b) κ.K b).toCV 1 := fun b hb => by
    show (linGauss (κ.K * b) κ.K b).toCV κ.T = _
    rw [hTκ]
  have hs : ∀ b : ℕ, 2 ≤ b → ((linGauss (κ.K * b) κ.K b).toCV 1).s2 (stdGaussian (EuclideanSpace ℝ (Fin (κ.K * b)))) = 2 * (κ.K : ℝ) / ((κ.K : ℝ) - 1) := by
    intro b hb
    have h := (multistep_history_unbounded_decomp (I b hb)).1
    rw [hcv b hb] at h
    refine h.trans ?_
    show ((linGauss (κ.K * b) κ.K b).toCV 1).Dn (stdGaussian _) + ((linGauss (κ.K * b) κ.K b).toCV 1).Cn (stdGaussian _) = _
    rw [hC b hb, hD b hb]
    ring
  refine ⟨fun b hb => ⟨fun x k => linGauss_theta x k ∅, hC b hb, hD b hb, hs b hb⟩, fun ε hε => ?_, fun z α hz τ hτ hτ2 η hη => ?_⟩
  · obtain ⟨C, hC0, h1⟩ := LInstP.readRad.{0} κ hε
    refine ⟨C, hC0, fun b hb h hh1 hh2 => ?_⟩
    have h2 := h1 (I b hb) h hh1 hh2
    rw [hcv b hb] at h2
    have h3 : (I b hb).S.dfold κ.T = (linGauss (κ.K * b) κ.K b).dfold 1 := by
      show (linGauss (κ.K * b) κ.K b).dfold κ.T = _
      rw [hTκ]
    rw [h3] at h2
    exact h2
  · obtain ⟨N, hN⟩ := LInstP.bars_ok.{0} κ (σ := 1) one_pos hz hτ hη
    obtain ⟨N', hN'⟩ := source_window_nonempty hτ hτ2
    refine ⟨max 2 (max N N'), fun b hb => ?_⟩
    have hb2 : 2 ≤ b := (le_max_left _ _).trans hb
    refine ⟨hN' b (((le_max_right _ _).trans (le_max_right _ _)).trans hb), ?_⟩
    have h2 := hN (I b hb2) (((le_max_left _ _).trans (le_max_right _ _)).trans hb)
    have h3 : (I b hb2).S.dfold κ.T = (linGauss (κ.K * b) κ.K b).dfold 1 := by
      show (linGauss (κ.K * b) κ.K b).dfold κ.T = _
      rw [hTκ]
    rw [hcv b hb2, h3] at h2
    refine h2 ?_
    show (1 : ℝ) ^ 2 ≤ ((linGauss (κ.K * b) κ.K b).toCV 1).s2 (stdGaussian _)
    rw [hs b hb2]
    have h3 : (0 : ℝ) < (κ.K : ℝ) - 1 := by linarith
    rw [le_div_iff₀ h3]
    linarith

end CVNet
