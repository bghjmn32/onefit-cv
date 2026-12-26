import CVNet.SgdBatches
/-! # The weights during training, and laws used as witnesses

* `tfWeights`: the full table of weights with which the network of fold `k` computes after `t` training steps, i.e. the frozen base combined with the current trainable parameters;
* `integral_Rhat_of_const`: the expected cross-validated score of a model whose loss at a new point does not depend on the training sample;
* `coinLaw s`: the input is `s`, the label is `0` with probability `3/4` and `1` with probability `1/4`; it satisfies `NoisyClass (1/4)`, and the scores `(log 3, 0)` beat the chance level by
  `1/10` in cross-entropy and in the Brier score. -/

open MeasureTheory Finset Function

namespace CVNet

section weights
variable (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ}

/-- The weights used by the network of fold `k` after `t` training steps, trained without the points in `D`: base `w₀` combined with the trainable parameters `θ_t` by the plan `f`. -/
noncomputable def tfWeights (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : THP 0 (Fin c.m) f.Ix K b) (x : Pt K b → TfSide c × Fin c.C)
    (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) : TfIx c → ℝ :=
  f.wt (fun ix => (w₀ : EuclideanSpace ℝ (TfIx c)) ix) fun j => ((tfVocab c f hR ce w₀ q).theta x k D t).snd j

/-- The class scores of the model after `t` steps are the network evaluated at the weights `tfWeights`. -/
theorem tfLogit_eq_tfWeights (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : THP 0 (Fin c.m) f.Ix K b) (x : Pt K b → TfSide c × Fin c.C)
    (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) (s : TfSide c) (a : Fin c.C) :
    tfLogit c f w₀ ((tfVocab c f hR ce w₀ q).theta x k D t) s a = tfOut c s (tfWeights c f hR ce w₀ q x k D t) (fun _ _ => 0) a := rfl

end weights

/-- In a pre-norm network, blocks whose output matrices and output biases vanish pass the state through unchanged. -/
theorem tfState_of_silent {c : TfCfg} (hpre : c.pre = true) (mask : Fin c.N → Finset (Fin c.N)) {par : TfIx c → ℝ}
    (h1 : ∀ l i h j, par (.blk l (.out i h j)) = 0) (h2 : ∀ l i, par (.blk l (.outB i)) = 0)
    (h3 : ∀ l i u, par (.blk l (.ffO i u)) = 0) (h4 : ∀ l i, par (.blk l (.ffOB i)) = 0) (x : Fin c.N → Fin c.m → ℝ) (l : ℕ) :
    tfState c mask par x l = x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    by_cases hl : l < c.L
    · simp only [tfState, hl, dite_true, ih]
      funext p i
      simp only [blk, hpre, ite_true, blkAtt, blkFF, h1, h2, h3, h4, zero_mul, sum_const_zero, add_zero]
    · simp only [tfState, hl, dite_false, ih]

/-- Scores of a pre-norm RMSNorm network without pooling whose blocks write nothing into the stream: the final state is the normalised embedding of the token that is read. `f` may adapt the query, key and
value matrices, which then have no effect. -/
theorem tfLogit_of_silent {c : TfCfg} (f : FtPlan (TfIx c)) (w₀ : EuclideanSpace ℝ (TfIx c)) (hpre : c.pre = true) (hpool : c.pool = false) (hrms : c.rms = true)
    (hf : ∀ (u : f.Ix → ℝ) (ix : TfIx c), (∀ l a h i j, ix ≠ .blk l (.qkv a h i j)) → f.wt (fun ix => w₀ ix) u ix = w₀ ix)
    (h1 : ∀ l i h j, w₀ (.blk l (.out i h j)) = 0) (h2 : ∀ l i, w₀ (.blk l (.outB i)) = 0)
    (h3 : ∀ l i u, w₀ (.blk l (.ffO i u)) = 0) (h4 : ∀ l i, w₀ (.blk l (.ffOB i)) = 0) (h5 : ∀ p i, w₀ (.pos p i) = 0)
    (θ : TfTrain c f) (s : TfSide c) (a : Fin c.C) :
    tfLogit c f w₀ θ s a = (∑ i, w₀ (.headW a i) * (w₀ (.gain i) * rmsNorm c.δ (fun j => w₀ (.emb (s.1 s.2.2) j)) i + w₀ (.shift i))) + w₀ (.headB a) := by
  have g1 := hf fun j => θ.snd j
  unfold tfLogit
  generalize f.wt (fun ix => w₀ ix) (fun j => θ.snd j) = par at g1 ⊢
  have p1 : ∀ l i h j, par (.blk l (.out i h j)) = 0 := fun l i h j => (g1 _ (by intros; simp)).trans (h1 l i h j)
  have p2 : ∀ l i, par (.blk l (.outB i)) = 0 := fun l i => (g1 _ (by intros; simp)).trans (h2 l i)
  have p3 : ∀ l i u, par (.blk l (.ffO i u)) = 0 := fun l i u => (g1 _ (by intros; simp)).trans (h3 l i u)
  have p4 : ∀ l i, par (.blk l (.ffOB i)) = 0 := fun l i => (g1 _ (by intros; simp)).trans (h4 l i)
  have p5 : ∀ p i, par (.pos p i) = 0 := fun p i => (g1 _ (by intros; simp)).trans (h5 p i)
  have p6 : ∀ v i, par (.emb v i) = w₀ (.emb v i) := fun v i => g1 _ (by intros; simp)
  have p7 : ∀ i, par (.gain i) = w₀ (.gain i) := fun i => g1 _ (by intros; simp)
  have p8 : ∀ i, par (.shift i) = w₀ (.shift i) := fun i => g1 _ (by intros; simp)
  have p9 : ∀ a i, par (.headW a i) = w₀ (.headW a i) := fun a i => g1 _ (by intros; simp)
  have p10 : ∀ a, par (.headB a) = w₀ (.headB a) := fun a => g1 _ (by intros; simp)
  have e0 : tfIn c s par (fun _ _ => 0) s.2.2 = fun j => w₀ (.emb (s.1 s.2.2) j) := funext fun j => by
    simp only [tfIn, hpre, ite_true, p5, p6, zero_add, add_zero]
  have e : ∀ i, tfTop c s par (fun _ _ => 0) i = w₀ (.gain i) * rmsNorm c.δ (fun j => w₀ (.emb (s.1 s.2.2) j)) i + w₀ (.shift i) := fun i => by
    simp only [tfTop, hpre, hpool, ite_true, Bool.false_eq_true, ite_false]
    rw [tfState_of_silent hpre _ p1 p2 p3 p4, e0]
    simp only [tfNorm, hrms, ite_true, p7, p8]
  unfold tfOut
  simp only [e, p9, p10]

/-- With gate matrix `0` and gate bias `1` the feed-forward layer of the block is the plain two-layer network. -/
theorem blkFF_ungated (c : BlkCfg) {par : BlkIx c → ℝ} (h1 : ∀ u j, par (.ff 1 u j) = 0) (h2 : ∀ u, par (.ffB 1 u) = 1) (x : Fin c.m → ℝ) (i : Fin c.m) :
    blkFF c par x i = (∑ u, par (.ffO i u) * c.act ((∑ j, par (.ff 0 u j) * x j) + par (.ffB 0 u))) + par (.ffOB i) := by
  unfold blkFF
  simp only [h1, h2, zero_mul, sum_const_zero, zero_add, mul_one]

/-- If the loss at a new point does not depend on the training sample, the expected cross-validated score is the expected loss. -/
theorem integral_Rhat_of_const {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] (hK : K ≠ 0) (hb : b ≠ 0)
    {ℓ : Z → ℝ} (hℓ : Integrable ℓ P) (h : ∀ x k ζ, A.φ x k ∅ ζ = ℓ ζ) : ∫ x, A.Rhat x ∂sampleLaw K b P = ∫ ζ, ℓ ζ ∂P := by
  have e1 : ∀ x : Pt K b → Z, A.Rhat x = (∑ p, ℓ (x p)) / ((K : ℝ) * b) := fun x => by
    unfold CVArray.Rhat CVArray.loss
    simp only [h]
  have e2 : ∀ p : Pt K b, ∫ x, ℓ (x p) ∂sampleLaw K b P = ∫ ζ, ℓ ζ ∂P := fun p =>
    integral_comp_eval (μ := fun _ : Pt K b => P) (i := p) (f := ℓ) hℓ.aestronglyMeasurable
  have e3 : ∀ p : Pt K b, Integrable (fun x : Pt K b → Z => ℓ (x p)) (sampleLaw K b P) := fun p =>
    integrable_comp_eval (μ := fun _ : Pt K b => P) (i := p) hℓ
  simp only [e1]
  rw [integral_div, integral_finsetSum _ fun p _ => e3 p]
  simp only [e2, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  field_simp

/-- With vocabulary inputs the sample space is finite: every real function of the sample is integrable and every event is measurable. In particular all expectations in
`BarsOK` and `ReadRad` are expectations of integrable functions. -/
theorem tfSample_integrable (c : TfCfg) {K b : ℕ} (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P] :
    (∀ g : (Pt K b → TfSide c × Fin c.C) → ℝ, Integrable g (sampleLaw K b P)) ∧ ∀ s : Set (Pt K b → TfSide c × Fin c.C), MeasurableSet s :=
  ⟨fun _ => Integrable.of_finite, fun s => (Set.toFinite s).measurableSet⟩

section coin
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The input is `s`; the label is `0` with probability `3/4` and `1` with probability `1/4`. -/
noncomputable def coinLaw (s : X) : Measure (X × Fin 2) :=
  ENNReal.ofReal (3 / 4) • Measure.dirac (s, 0) + ENNReal.ofReal (1 / 4) • Measure.dirac (s, 1)

instance (s : X) : IsProbabilityMeasure (coinLaw s) := ⟨by
  unfold coinLaw
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

theorem integrable_coinLaw (s : X) (f : X × Fin 2 → ℝ) : Integrable f (coinLaw s) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

theorem integral_coinLaw (s : X) (f : X × Fin 2 → ℝ) : ∫ z, f z ∂coinLaw s = 3 / 4 * f (s, 0) + 1 / 4 * f (s, 1) := by
  unfold coinLaw
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, smul_eq_mul]

/-- A property of the input `s` holds almost surely under `coinLaw s`. -/
theorem ae_coinLaw {s : X} {p : X → Prop} (h : p s) : ∀ᵐ z ∂coinLaw s, p z.1 := by
  unfold coinLaw
  have h1 : ∀ y : Fin 2, ∀ᵐ z ∂Measure.dirac (s, y), p z.1 := fun y => by
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 h
  rw [ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (h1 0) _, Measure.ae_smul_measure (h1 1) _⟩

/-- Label noise `γ = 1/4`. -/
theorem coinLaw_noisy (s : X) : NoisyClass (1 / 4) (coinLaw s) := by
  refine ⟨fun _ a => if a = 0 then 3 / 4 else 1 / 4, ⟨fun a => measurable_const, fun _ a => ?_, fun _ a => ?_, fun a h _ => ?_⟩, ae_of_all _ fun _ a => ?_⟩
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · rw [integral_coinLaw, integral_coinLaw]
    fin_cases a <;> simp <;> ring
  · show (1 / 4 : ℝ) ≤ if a = 0 then 3 / 4 else 1 / 4
    split_ifs <;> norm_num

end coin

/-- The scores `(log 3, 0)` against labels with probabilities `(3/4, 1/4)` beat the chance level by `1/10`, in cross-entropy and in the Brier score. -/
theorem coin_score_le (ce : Bool) {g : Fin 2 → ℝ} (h0 : g 0 = Real.log 3) (h1 : g 1 = 0) :
    3 / 4 * (if ce then ceLoss 0 g else brierC 0 g) + 1 / 4 * (if ce then ceLoss 1 g else brierC 1 g) ≤ chance 2 ce - 1 / 10 := by
  have e3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
  cases ce
  · have s0 : smax univ g 0 = 3 / 4 := by
      unfold smax
      rw [ite_eq_left (mem_univ _), Fin.sum_univ_two, h0, h1, e3, Real.exp_zero]; norm_num
    have s1 : smax univ g 1 = 1 / 4 := by
      unfold smax
      rw [ite_eq_left (mem_univ _), Fin.sum_univ_two, h0, h1, e3, Real.exp_zero]; norm_num
    simp only [Bool.false_eq_true, ite_false, brierC, chance, Fin.sum_univ_two, s0, s1]
    norm_num
  · have l0 : lse univ g = Real.log 4 := by
      unfold lse
      rw [Fin.sum_univ_two, h0, h1, e3, Real.exp_zero]; norm_num
    simp only [ite_true, ceLoss, chance, l0, h0, h1, Nat.cast_ofNat]
    have l4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have k1 : Real.log ((27 / 16 : ℝ) ^ 5) = 5 * (3 * Real.log 3 - 4 * Real.log 2) := by
      rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ 3 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Real.log_pow]
      norm_num
    have k2 : (2 : ℝ) ≤ Real.log ((27 / 16 : ℝ) ^ 5) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h5 := Real.exp_one_lt_d9
      have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h6]
      have h7 := Real.exp_pos 1
      nlinarith
    rw [k1] at k2
    rw [l4]
    linarith

end CVNet
