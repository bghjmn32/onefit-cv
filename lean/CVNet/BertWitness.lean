import CVNet.BiasOnly
import CVNet.BertMini
/-! # The hypotheses of the BERT-Mini theorem are satisfiable, by training runs with non-zero step sizes

Two classes. The input is the classification token repeated `N` times, the label is `0` with probability `3/4`. All trained parameters start at zero except the two output biases, which start near
`(log 3) / 2` and `- (log 3) / 2`. The pooled output is then zero, the gradient of the cross-entropy moves only the two output biases, in opposite directions, and mini-batch SGD can be followed exactly:
for all step sizes up to `1 / (320 (T + 1))` and all batches the expected cross-validated score stays below the chance level by at least `1/20`, in cross-entropy and in the Brier score, for every sample size.

* `ceLoss_two`, `brierC_two`: with two classes both losses are functions of the difference of the two scores;
* `tfLogit_bias_only`: value and derivative of the scores where the classifier matrix and the pooling layer vanish;
* `bert_mini_nonvacuous`: the witness. -/

open MeasureTheory Finset Function

namespace CVNet

/-! ## Two classes -/

theorem exp_add_exp_two (u v : ℝ) : Real.exp u + Real.exp v = Real.exp v * (1 + Real.exp (u - v)) := by
  rw [mul_add, mul_one, ← Real.exp_add, add_sub_cancel, add_comm]

/-- Cross-entropy of two classes is the logistic loss of the difference of the scores. -/
theorem ceLoss_two (y : Fin 2) (g : Fin 2 → ℝ) : ceLoss y g = logis (decide (y = 0)) (g 0 - g 1) := by
  have h2 : Real.log (Real.exp (g 0) + Real.exp (g 1)) = g 1 + Real.log (1 + Real.exp (g 0 - g 1)) := by
    rw [exp_add_exp_two, Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
  unfold ceLoss lse logis lab
  rw [Fin.sum_univ_two, h2]
  fin_cases y
  · simp; ring
  · simp

/-- The Brier score of two classes, as a function of the difference of the scores. -/
theorem brierC_two (y : Fin 2) (g : Fin 2 → ℝ) : brierC y g = 2 * logisSlope (decide (y = 0)) (g 0 - g 1) ^ 2 := by
  have h0 : (0 : ℝ) < 1 + Real.exp (g 0 - g 1) := by positivity
  have p1 : smax univ g 1 = 1 - Real.exp (g 0 - g 1) / (1 + Real.exp (g 0 - g 1)) := by
    unfold smax
    rw [ite_eq_left (mem_univ _), Fin.sum_univ_two, exp_add_exp_two]
    have h1 := (Real.exp_pos (g 1)).ne'
    field_simp
    ring
  have p0 : smax univ g 0 = Real.exp (g 0 - g 1) / (1 + Real.exp (g 0 - g 1)) := by
    have h1 := tok_sum_smax (s := (univ : Finset (Fin 2))) ⟨0, mem_univ _⟩ g
    rw [Fin.sum_univ_two, p1] at h1
    linarith
  unfold brierC logisSlope lab
  rw [Fin.sum_univ_two, p0, p1]
  fin_cases y
  · simp; ring
  · simp; ring

theorem logisSlope_sub_le (y : Bool) {f f₀ : ℝ} (h : f₀ ≤ f) : |logisSlope y f - logisSlope y f₀| ≤ f - f₀ := by
  have h1 := Real.exp_pos f
  have h2 := Real.exp_pos f₀
  have h3 : Real.exp f₀ ≤ Real.exp f := Real.exp_le_exp.2 h
  have e : logisSlope y f - logisSlope y f₀ = (Real.exp f - Real.exp f₀) / ((1 + Real.exp f) * (1 + Real.exp f₀)) := by
    unfold logisSlope
    field_simp
    ring
  have h4 : Real.exp f - Real.exp f₀ ≤ Real.exp f * (f - f₀) := by
    have h5 := Real.add_one_le_exp (f₀ - f)
    have h6 : Real.exp f₀ = Real.exp f * Real.exp (f₀ - f) := by rw [← Real.exp_add]; congr 1; ring
    rw [h6]
    nlinarith
  rw [e, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_iff₀ (by positivity)]
  have h7 : 0 ≤ f - f₀ := by linarith
  nlinarith [mul_nonneg h7 h1.le, mul_nonneg h7 h2.le, mul_nonneg h7 (mul_pos h1 h2).le]

theorem abs_logisSlope_sub_le (y : Bool) (f f₀ : ℝ) : |logisSlope y f - logisSlope y f₀| ≤ |f - f₀| := by
  rcases le_total f₀ f with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact logisSlope_sub_le y h
  · rw [abs_sub_comm, abs_sub_comm f, abs_of_nonneg (sub_nonneg.2 h)]
    exact logisSlope_sub_le y h

/-- With two classes, both scores change by at most four times the change of the difference of the class scores. -/
theorem score_two_le (ce : Bool) (y : Fin 2) {g g₀ : Fin 2 → ℝ} {δ : ℝ} (h : |(g 0 - g 1) - (g₀ 0 - g₀ 1)| ≤ δ) :
    (if ce then ceLoss y g else brierC y g) ≤ (if ce then ceLoss y g₀ else brierC y g₀) + 4 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  cases ce
  · simp only [Bool.false_eq_true, ite_false, brierC_two]
    have h1 := abs_le.1 ((abs_logisSlope_sub_le (decide (y = 0)) (g 0 - g 1) (g₀ 0 - g₀ 1)).trans h)
    have h2 := abs_le.1 (abs_logisSlope_le (decide (y = 0)) (g 0 - g 1))
    have h3 := abs_le.1 (abs_logisSlope_le (decide (y = 0)) (g₀ 0 - g₀ 1))
    generalize logisSlope (decide (y = 0)) (g 0 - g 1) = a at h1 h2 ⊢
    generalize logisSlope (decide (y = 0)) (g₀ 0 - g₀ 1) = a₀ at h1 h3 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 h1.2) (by linarith [h2.1, h3.1] : 0 ≤ 2 + (a + a₀)), mul_nonneg (by linarith [h1.1] : 0 ≤ δ + (a - a₀)) (by linarith [h2.2, h3.2] : 0 ≤ 2 - (a + a₀))]
  · simp only [ite_true, ceLoss_two]
    have h1 := logis_le_add (decide (y = 0)) h
    linarith

/-- Gradient of the two-class cross-entropy when the derivative of the difference of the scores is the inner product with `e`. -/
theorem gradient_ceLoss_two {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {L : Θ → Fin 2 → ℝ} {l : Fin 2 → Θ →L[ℝ] ℝ} {θ e : Θ}
    (h : ∀ a, HasFDerivAt (fun θ => L θ a) (l a) θ) (he : ∀ δ, l 0 δ - l 1 δ = inner ℝ e δ) (y : Fin 2) :
    gradient (fun θ => ceLoss y (L θ)) θ = logisSlope (decide (y = 0)) (L θ 0 - L θ 1) • e := by
  have e1 : (fun θ => ceLoss y (L θ)) = fun θ => logis (decide (y = 0)) (L θ 0 - L θ 1) := funext fun θ => ceLoss_two y _
  rw [e1]
  exact gradient_along (N := fun θ => L θ 0 - L θ 1) ((h 0).fun_sub (h 1)) rfl (hasDerivAt_logis _ _) he

/-! ## Transformers: only the output biases matter when the classifier matrix and the pooling layer vanish -/

section tf
variable {c : TfCfg} (f : FtPlan (TfIx c)) (w₀ : EuclideanSpace ℝ (TfIx c))

theorem differentiable_tfWt (ix : TfIx c) : Differentiable ℝ fun θ : TfTrain c f => f.wt (fun ix => w₀ ix) (fun j => θ.snd j) ix :=
  (tok_temperate_wt f (E := TfTrain c f) (w := fun ix _ => w₀ ix) (u := fun j θ => θ.snd j) (fun _ => HasTemperateGrowth.const _)
    (fun j => ((EuclideanSpace.proj j : EuclideanSpace ℝ f.Ix →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin c.m × Fin 0)) (EuclideanSpace ℝ f.Ix))).hasTemperateGrowth) ix).1.differentiable (by norm_num)

theorem differentiable_tfTop_wt (s : TfSide c) (i : Fin c.m) :
    Differentiable ℝ fun θ : TfTrain c f => tfTop c s (f.wt (fun ix => w₀ ix) fun j => θ.snd j) (fun _ _ => 0) i :=
  (tok_temperate_tfTop (E := TfTrain c f) (par := fun ix θ => f.wt (fun ix => w₀ ix) (fun j => θ.snd j) ix)
    (fun ix => tok_temperate_wt f (E := TfTrain c f) (w := fun ix _ => w₀ ix) (u := fun j θ => θ.snd j) (fun _ => HasTemperateGrowth.const _)
      (fun j => ((EuclideanSpace.proj j : EuclideanSpace ℝ f.Ix →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin c.m × Fin 0)) (EuclideanSpace ℝ f.Ix))).hasTemperateGrowth) ix)
    s (x := fun _ _ _ => 0) (fun _ _ => HasTemperateGrowth.const _) i).1.differentiable (by norm_num)

theorem tfTop_of_pool_zero (hc : c.pool = true) (s : TfSide c) {par : TfIx c → ℝ} (x : Fin c.N → Fin c.m → ℝ) (h1 : ∀ i j, par (.poolW i j) = 0) (h2 : ∀ i, par (.poolB i) = 0)
    (i : Fin c.m) : tfTop c s par x i = 0 := by
  simp only [tfTop, hc, ite_true, h1, h2, zero_mul, sum_const_zero, add_zero, Real.tanh_zero]

/-- At a parameter `θ` for which classifier matrix and pooling layer vanish, the scores are the output biases, and the derivative of the scores is the derivative `L` of the output biases. -/
theorem tfLogit_bias_only (hc : c.pool = true) {L : Fin c.C → (TfTrain c f →L[ℝ] ℝ)} (hL : ∀ (θ : TfTrain c f) a, f.wt (fun ix => w₀ ix) (fun j => θ.snd j) (.headB a) = L a θ)
    {θ : TfTrain c f} (hW : ∀ a i, f.wt (fun ix => w₀ ix) (fun j => θ.snd j) (.headW a i) = 0) (h1 : ∀ i j, f.wt (fun ix => w₀ ix) (fun j => θ.snd j) (.poolW i j) = 0)
    (h2 : ∀ i, f.wt (fun ix => w₀ ix) (fun j => θ.snd j) (.poolB i) = 0) (s : TfSide c) (a : Fin c.C) :
    tfLogit c f w₀ θ s a = L a θ ∧ HasFDerivAt (fun θ => tfLogit c f w₀ θ s a) (L a) θ := by
  have hT := tfTop_of_pool_zero hc s (par := f.wt (fun ix => w₀ ix) fun j => θ.snd j) (fun _ _ => 0) h1 h2
  constructor
  · unfold tfLogit tfOut
    simp only [hW, zero_mul, sum_const_zero, zero_add, hL]
  · have hb : HasFDerivAt (fun θ : TfTrain c f => f.wt (fun ix => w₀ ix) (fun j => θ.snd j) (.headB a)) (L a) θ := by
      have e : (fun θ : TfTrain c f => f.wt (fun ix => w₀ ix) (fun j => θ.snd j) (.headB a)) = fun θ => L a θ := funext fun θ => hL θ a
      rw [e]
      exact (L a).hasFDerivAt
    exact hasFDerivAt_bias_only univ (W := fun i (θ : TfTrain c f) => f.wt (fun ix => w₀ ix) (fun j => θ.snd j) (.headW a i))
      (T := fun i (θ : TfTrain c f) => tfTop c s (f.wt (fun ix => w₀ ix) fun j => θ.snd j) (fun _ _ => 0) i)
      (fun i => differentiable_tfWt f w₀ _ θ) (fun i => differentiable_tfTop_wt f w₀ s i θ) (hW a) hT hb

variable {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ} (w₁ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R)

/-- The training gradient of the Transformer is the gradient of the cross-entropy in the trainable parameters. -/
theorem tfVocab_pgrad (q : THP 0 (Fin c.m) f.Ix K b) (t : ℕ) (z : TfSide c × Fin c.C) (θ : TfTrain c f) :
    (tfVocab c f hR ce w₁ q).pgrad t z θ = gradient (fun θ => ceLoss z.2 (tfLogit c f w₁ θ z.1)) θ := by
  have h1 : HasGradientAt (fun θ : TfTrain c f => (tfNetE c f R hR ce).loss w₁ z (trdL (0 : Tok c.N 0) θ)) ((tfVocab c f hR ce w₁ q).pgrad t z θ) θ :=
    tg_hasGradientAt_comp (trdL (0 : Tok c.N 0)) θ (((tfNetE c f R hR ce).loss_temp.1 (w₁, z)).differentiable (by norm_num) _)
  have h2 : (fun θ : TfTrain c f => (tfNetE c f R hR ce).loss w₁ z (trdL (0 : Tok c.N 0) θ)) = fun θ => ceLoss z.2 (tfLogit c f w₁ θ z.1) := by
    funext θ
    have h3 : (tfNetE c f R hR ce).loss w₁ z (trdL (0 : Tok c.N 0) θ) = ceLoss z.2 fun a => tfFun c f z.1 a ((w₁ : EuclideanSpace ℝ (TfIx c)), trdL (0 : Tok c.N 0) θ) := by
      cases ce <;> rfl
    rw [h3]
    simp only [tfFun_vocab]
  rw [h2] at h1
  exact h1.gradient.symm

/-- One step of mini-batch SGD without momentum and weight decay. -/
theorem tfVocab_plain_sgd (init : Fin K → TfTrain c f) (lr : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)) (hL : ((K : ℝ) - 1) * b ≠ 0)
    (x : Pt K b → TfSide c × Fin c.C) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (tfVocab c f hR ce w₁ (THP.sgd init lr (fun _ => 0) (fun _ => 0) B)).theta x k D (t + 1) = (tfVocab c f hR ce w₁ (THP.sgd init lr (fun _ => 0) (fun _ => 0) B)).theta x k D t
      - lr t • (((B k t).card : ℝ)⁻¹ • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t,
          (tfVocab c f hR ce w₁ (THP.sgd init lr (fun _ => 0) (fun _ => 0) B)).pgrad t (x s) ((tfVocab c f hR ce w₁ (THP.sgd init lr (fun _ => 0) (fun _ => 0) B)).theta x k D t)) := by
  have h := (tfVocab c f hR ce w₁ (THP.sgd init lr (fun _ => 0) (fun _ => 0) B)).theta_sgd lr (fun _ => 0) (fun _ => 0) B (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) hL x k D t
  rw [zero_smul, zero_smul, add_zero, add_zero] at h
  exact h

end tf

/-! ## Moving two coordinates in opposite directions -/

section pair

open Classical in
/-- The vector with entry `1` at `i`, entry `-1` at `j`, and zeros elsewhere. -/
noncomputable def pairVec {I : Type*} [Fintype I] (i j : I) : EuclideanSpace ℝ I := EuclideanSpace.single i 1 - EuclideanSpace.single j 1

theorem pairVec_left {I : Type*} [Fintype I] {i j : I} (h : i ≠ j) : pairVec i j i = 1 := by
  classical
  unfold pairVec
  rw [PiLp.sub_apply, PiLp.single_apply, PiLp.single_apply, ite_eq_left rfl, ite_eq_right h, sub_zero]

theorem pairVec_right {I : Type*} [Fintype I] {i j : I} (h : i ≠ j) : pairVec i j j = -1 := by
  classical
  unfold pairVec
  rw [PiLp.sub_apply, PiLp.single_apply, PiLp.single_apply, ite_eq_right h.symm, ite_eq_left rfl, zero_sub]

theorem pairVec_other {I : Type*} [Fintype I] {i j k : I} (h1 : k ≠ i) (h2 : k ≠ j) : pairVec i j k = 0 := by
  classical
  unfold pairVec
  rw [PiLp.sub_apply, PiLp.single_apply, PiLp.single_apply, ite_eq_right h1, ite_eq_right h2, sub_zero]

theorem norm_pairVec_le {I : Type*} [Fintype I] (i j : I) : ‖pairVec i j‖ ≤ 2 := by
  classical
  unfold pairVec
  refine (norm_sub_le _ _).trans ?_
  rw [PiLp.norm_single, PiLp.norm_single, norm_one]
  norm_num

theorem inner_pairVec {I : Type*} [Fintype I] (i j : I) (x : EuclideanSpace ℝ I) : inner ℝ (pairVec i j) x = x i - x j := by
  classical
  unfold pairVec
  rw [inner_sub_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp

variable {c : TfCfg} {f : FtPlan (TfIx c)}

/-- The trained coordinate `j`, as a linear functional of the trained parameters. -/
noncomputable def trainCoord (c : TfCfg) (f : FtPlan (TfIx c)) (j : f.Ix) : TfTrain c f →L[ℝ] ℝ :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ f.Ix →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin c.m × Fin 0)) (EuclideanSpace ℝ f.Ix))

/-- The direction in which the trained coordinates `i` and `j` move by `1` and `-1`. -/
noncomputable def trainPair (c : TfCfg) (f : FtPlan (TfIx c)) (i j : f.Ix) : TfTrain c f := WithLp.toLp 2 (0, pairVec i j)

theorem trainPair_snd (i j k : f.Ix) (v : ℝ) : (v • trainPair c f i j).snd k = v * pairVec i j k := rfl

theorem trainCoord_pair (i j k : f.Ix) (v : ℝ) : trainCoord c f k (v • trainPair c f i j) = v * pairVec i j k := rfl

theorem norm_trainPair_le (i j : f.Ix) : ‖trainPair c f i j‖ ≤ 2 := by
  have h1 : ‖trainPair c f i j‖ = ‖pairVec i j‖ := WithLp.norm_toLp_snd ..
  rw [h1]
  exact norm_pairVec_le i j

theorem trainPair_inner (i j : f.Ix) (δ : TfTrain c f) : trainCoord c f i δ - trainCoord c f j δ = inner ℝ (trainPair c f i j) δ := by
  have h1 : inner ℝ (trainPair c f i j) δ = inner ℝ (0 : EuclideanSpace ℝ (Fin c.m × Fin 0)) δ.fst + inner ℝ (pairVec i j) δ.snd := WithLp.prod_inner_apply _ _
  rw [h1, inner_zero_left, zero_add, inner_pairVec]
  rfl

theorem isProbabilityMeasure_coinLaw {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] (s : X) : IsProbabilityMeasure (coinLaw s) := inferInstance

end pair

/-! ## Two classes, training on a line -/

section line
variable {X Θ E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem two_class_score_nonneg (ce : Bool) (y : Fin 2) (g : Fin 2 → ℝ) : 0 ≤ if ce then ceLoss y g else brierC y g := by
  cases ce
  · simp only [Bool.false_eq_true, ite_false, brierC_two]; positivity
  · simp only [ite_true, ceLoss_two]; exact logis_nonneg _ _

/-- A two-class training procedure that moves on the line `ℝ e`, where the scores at the point `v • e` differ by `2 v` for every input. With labels `0` of probability `3/4`, initial values with `2 v` near `log 3` and small steps, the
expected cross-validated score is below the chance level by at least `1/20`, for every sample size. -/
theorem two_class_line_score (ce : Bool) (S : LSpec (X × Fin 2) Θ E K b) {lr : ℕ → ℝ} {B : Fin K → ℕ → Finset (Pt K b)}
    (hstep : ∀ x k D t, S.theta x k D (t + 1) = S.theta x k D t - lr t • (((B k t).card : ℝ)⁻¹ • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, S.pgrad t (x s) (S.theta x k D t)))
    {e : Θ} (hpg : ∀ t z v, S.pgrad t z (v • e) = logisSlope (decide (z.2 = 0)) (2 * v) • e) {G : Θ → X → Fin 2 → ℝ}
    (hloss : ∀ s y θ, S.loss (s, y) θ = if ce then ceLoss y (G θ s) else brierC y (G θ s)) (hG : ∀ v s, G (v • e) s 0 - G (v • e) s 1 = 2 * v) (hK : 2 ≤ K) (hb : 1 ≤ b)
    {T : ℕ} (hi : ∀ k, ∃ v : ℝ, |2 * v - Real.log 3| ≤ 1 / 160 ∧ S.init k = v • e) (hlr : ∀ t < T, |lr t| ≤ 1 / (320 * (T + 1))) (s₀ : X) :
    ∫ x, (S.toCV T).Rhat x ∂sampleLaw K b (coinLaw s₀) ≤ chance 2 ce - 1 / 20 := by
  have hT : (0 : ℝ) < 320 * (T + 1) := by positivity
  have key : ∀ x k, ∃ v, S.theta x k ∅ T = v • e ∧ |2 * v - Real.log 3| ≤ 1 / 80 := fun x k => by
    obtain ⟨v₀, h0, h1⟩ := hi k
    obtain ⟨v, h2, h3⟩ := S.theta_line hstep (e := e) (g := fun z v => logisSlope (decide (z.2 = 0)) (2 * v)) hpg (fun z v => abs_logisSlope_le _ _) hlr x k ∅ h1 T le_rfl
    refine ⟨v, h2, ?_⟩
    have h4 : (T : ℝ) * (1 / (320 * (T + 1))) ≤ 1 / 320 := by
      rw [mul_one_div, div_le_div_iff₀ hT (by norm_num)]
      linarith
    have h5 := abs_le.1 (h3.trans h4)
    have h6 := abs_le.1 h0
    exact abs_le.2 ⟨by linarith [h5.1, h6.1], by linarith [h5.2, h6.2]⟩
  have hφ : ∀ x k ζ, (S.toCV T).φ x k ∅ ζ = if ce then ceLoss ζ.2 (G (S.theta x k ∅ T) ζ.1) else brierC ζ.2 (G (S.theta x k ∅ T) ζ.1) := fun x k ζ => hloss ζ.1 ζ.2 _
  refine (integral_Rhat_le (S.toCV T) (coinLaw s₀) (by omega) (by omega)
    (integrable_coinLaw s₀ fun z => (if ce then ceLoss z.2 ![Real.log 3, 0] else brierC z.2 ![Real.log 3, 0]) + 4 * (1 / 80)) (fun x k ζ => ?_) fun x k ζ => ?_).trans ?_
  · rw [hφ]; exact two_class_score_nonneg ce _ _
  · obtain ⟨v, h2, h3⟩ := key x k
    rw [hφ, h2]
    refine score_two_le ce ζ.2 (g₀ := ![Real.log 3, 0]) ?_
    have e0 : (![Real.log 3, 0] : Fin 2 → ℝ) 0 - (![Real.log 3, 0] : Fin 2 → ℝ) 1 = Real.log 3 := sub_zero _
    rw [e0, hG]
    exact h3
  · rw [integral_coinLaw]
    have h5 := coin_score_le ce (g := ![Real.log 3, 0]) rfl rfl
    show 3 / 4 * ((if ce then ceLoss 0 ![Real.log 3, 0] else brierC 0 ![Real.log 3, 0]) + 4 * (1 / 80)) + 1 / 4 * ((if ce then ceLoss 1 ![Real.log 3, 0] else brierC 1 ![Real.log 3, 0]) + 4 * (1 / 80)) ≤ _
    linarith

end line

/-! ## The witness for BERT-Mini -/

section bert
variable {N : ℕ}

/-- The index of the bias of class `a` among the trained parameters. -/
def bertBiasIx (N : ℕ) (a : Fin 2) : (bertMiniPlan N 2).Ix := .inr (.inr (.inl (.headB a)))

theorem bertBiasIx_ne : bertBiasIx N 0 ≠ bertBiasIx N 1 := fun h => by
  have h1 := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
  injection h1 with h2
  exact absurd h2 (by decide)

/-- The direction in which the output biases move: `1` on the bias of class `0`, `-1` on the bias of class `1`, zero on every other trained parameter. -/
noncomputable def bertBias (N : ℕ) : TfTrain (bertMini N 2) (bertMiniPlan N 2) := trainPair (bertMini N 2) (bertMiniPlan N 2) (bertBiasIx N 0) (bertBiasIx N 1)

/-- The bias of class `a`, as a linear functional of the trained parameters. -/
noncomputable def bertBiasProj (N : ℕ) (a : Fin 2) : TfTrain (bertMini N 2) (bertMiniPlan N 2) →L[ℝ] ℝ := trainCoord (bertMini N 2) (bertMiniPlan N 2) (bertBiasIx N a)

theorem norm_bertBias_le : ‖bertBias N‖ ≤ 2 := norm_trainPair_le _ _

theorem bertBias_inner (δ : TfTrain (bertMini N 2) (bertMiniPlan N 2)) : bertBiasProj N 0 δ - bertBiasProj N 1 δ = inner ℝ (bertBias N) δ := trainPair_inner _ _ δ

/-- On the line through `bertBias` every weight outside the output biases is zero, if it is a trained coordinate of its own. -/
theorem bertBias_wt (v : ℝ) (ix : TfIx (bertMini N 2)) (h1 : ∀ p i, ix ≠ .pos p i) (h2 : ∀ l a j, ix ≠ .blk l (.ff 1 a j)) (h3 : ∀ l a, ix ≠ .blk l (.ffB 1 a))
    (h4 : ∀ a, ix ≠ .headB a) :
    (bertMiniPlan N 2).wt (fun ix => (bertMiniBase N 2 : EuclideanSpace ℝ (TfIx (bertMini N 2))) ix) (fun j => (v • bertBias N).snd j) ix = 0 := by
  have h5 : ∀ a : Fin 2, (Sum.inr (Sum.inr (Sum.inl ix)) : (bertMiniPlan N 2).Ix) ≠ bertBiasIx N a := fun a h => h4 a (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))
  refine (bertMini_wt_rest (fun j => (v • bertBias N).snd j) ix h1 h2 h3).trans ((trainPair_snd _ _ _ v).trans ?_)
  rw [pairVec_other (h5 0) (h5 1), mul_zero]

/-- On this line the scores are `(v, -v)` for every input, and their derivatives are those of the output biases. -/
theorem bert_logit_line (v : ℝ) (s : TfSide (bertMini N 2)) (a : Fin 2) :
    tfLogit (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) (v • bertBias N) s a = bertBiasProj N a (v • bertBias N) ∧
      HasFDerivAt (fun θ => tfLogit (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) θ s a) (bertBiasProj N a) (v • bertBias N) :=
  tfLogit_bias_only (bertMiniPlan N 2) (bertMiniBase N 2 : EuclideanSpace ℝ (TfIx (bertMini N 2))) rfl (L := fun a => bertBiasProj N a)
    (fun θ a => bertMini_wt_rest (fun j => θ.snd j) (.headB a) (by intros; simp) (by intros; simp) (by intros; simp))
    (fun a i => bertBias_wt v _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp))
    (fun i j => bertBias_wt v _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp))
    (fun i => bertBias_wt v _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)) s a

theorem bert_logit_diff (v : ℝ) (s : TfSide (bertMini N 2)) :
    tfLogit (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) (v • bertBias N) s (0 : Fin 2)
      - tfLogit (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) (v • bertBias N) s (1 : Fin 2) = 2 * v := by
  have h0 : bertBiasProj N 0 (v • bertBias N) = v * 1 := (trainCoord_pair _ _ _ v).trans (congrArg (v * ·) (pairVec_left bertBiasIx_ne))
  have h1 : bertBiasProj N 1 (v • bertBias N) = v * -1 := (trainCoord_pair _ _ _ v).trans (congrArg (v * ·) (pairVec_right bertBiasIx_ne))
  rw [(bert_logit_line v s 0).1, (bert_logit_line v s 1).1, h0, h1]
  ring

/-- On this line the training gradient of every observation points along the line. -/
theorem bert_pgrad_line (ce : Bool) {K b : ℕ} (q : THP 0 (Fin (bertMini N 2).m) (bertMiniPlan N 2).Ix K b) (t : ℕ) (z : TfSide (bertMini N 2) × Fin 2) (v : ℝ) :
    (tfVocab (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) q).pgrad t z (v • bertBias N)
      = logisSlope (decide (z.2 = 0)) (2 * v) • bertBias N := by
  rw [← bert_logit_diff v z.1]
  exact (tfVocab_pgrad (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) q t z _).trans
    (gradient_ceLoss_two (L := fun θ => tfLogit (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) θ z.1) (l := fun a => bertBiasProj N a) (fun a => (bert_logit_line v z.1 a).2) bertBias_inner z.2)

end bert

/-- **The hypotheses of `bert_mini_minibatch_sgd` are satisfiable, by training runs with non-zero step sizes.** For every length `N ≥ 1` and every classification token there is a law of (input, label) with label noise `1/4` on
BERT inputs such that: for every `K ≥ 2`, `b ≥ 1`, `T`, every choice of batches, all initial values whose only nonzero entries are the two output biases `(v, -v)` with `|2 v - log 3| ≤ 1/160` (they may differ from fold to fold and be
drawn at random), and all step sizes up to `1 / (320 (T + 1))`, the initial values have norm at most `2` and the expected cross-validated score is below the chance level by at least `1/20`, uniformly in the sample size. -/
theorem bert_mini_nonvacuous (N : ℕ) (hN : 0 < N) (cls : Fin 30522) (ce : Bool) :
    ∃ P : Measure (TfSide (bertMini N 2) × Fin 2), IsProbabilityMeasure P ∧ NoisyClass (1 / 4) P ∧ (∀ᵐ z ∂P, ClsInput (c := bertMini N 2) cls z.1) ∧
      ∀ (K b T : ℕ), 2 ≤ K → 1 ≤ b → ∀ (init : Fin K → TfTrain (bertMini N 2) (bertMiniPlan N 2)) (lr : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)),
        (∀ k, ∃ v : ℝ, |2 * v - Real.log 3| ≤ 1 / 160 ∧ init k = v • bertBias N) → (∀ t < T, |lr t| ≤ 1 / (320 * (T + 1))) →
          (∀ k, ‖init k‖ ≤ 2) ∧
          ∫ x, ((tfVocab (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) (THP.sgd init lr (fun _ => 0) (fun _ => 0) B)).toCV T).Rhat x ∂sampleLaw K b P
            ≤ chance 2 ce - 1 / 20 := by
  let sd : TfSide (bertMini N 2) := (fun _ => cls, fun _ q => decide (q.1 < N), (⟨0, hN⟩ : Fin N))
  have hsd : ClsInput (c := bertMini N 2) cls sd := ⟨rfl, rfl, N, hN, fun _ _ => rfl⟩
  have iP : IsProbabilityMeasure (coinLaw sd) := isProbabilityMeasure_coinLaw sd
  have hlog0 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlog : Real.log 3 ≤ 3 / 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    linarith
  refine ⟨coinLaw sd, iP, coinLaw_noisy sd, ae_coinLaw hsd, fun K b T hK hb init lr B hi hlr => ⟨fun k => ?_, ?_⟩⟩
  · obtain ⟨v, h1, h2⟩ := hi k
    have h3 := abs_le.1 h1
    have h4 : |v| ≤ 1 := abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
    rw [h2, norm_smul, Real.norm_eq_abs]
    have h5 := norm_bertBias_le (N := N)
    nlinarith [abs_nonneg v, norm_nonneg (bertBias N)]
  · have hL : ((K : ℝ) - 1) * b ≠ 0 := by
      have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
    exact two_class_line_score (X := TfSide (bertMini N 2)) ce
      (tfVocab (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) (THP.sgd init lr (fun _ => 0) (fun _ => 0) B))
      (tfVocab_plain_sgd (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) init lr B hL)
      (bert_pgrad_line (N := N) ce (THP.sgd init lr (fun _ => 0) (fun _ => 0) B))
      (G := fun θ s => tfLogit (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) θ s)
      (tfVocab_loss (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) (THP.sgd init lr (fun _ => 0) (fun _ => 0) B))
      bert_logit_diff hK hb hi hlr sd

end CVNet
