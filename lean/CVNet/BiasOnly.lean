import CVNet.SeedNetworks
import CVNet.TransformerWeights
import CVNet.Unbounded.WitnessCrossEntropy
/-! # Training runs that satisfy the hypotheses: only the output bias moves

If all weights except the output bias are zero, the features in front of the output layer vanish, so the gradient of the loss has only the component of the output bias. Mini-batch SGD
therefore stays on a line, and the loss can be followed exactly. This gives, for tanh networks of every depth, training runs with positive step sizes that satisfy all
hypotheses of the interval theorems, uniformly in the sample size.

* `hasFDerivAt_bias_only`, `LSpec.theta_line`: the two general facts;
* `integral_Rhat_le`: a bound for the expected cross-validated score;
* `tanh_network_nonvacuous_crossEntropy`: the witness for `tanh_network_random_seed` and `two_layer_tanh_random_seed`. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- In an output layer `∑ i, W i θ * T i θ + b θ`, at a point where the weights `W i` and the features `T i` vanish, only the bias `b` contributes to the derivative. -/
theorem hasFDerivAt_bias_only {Θ ι : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (s : Finset ι) {W T : ι → Θ → ℝ} {b : Θ → ℝ} {θ : Θ} {b' : Θ →L[ℝ] ℝ}
    (hW : ∀ i, DifferentiableAt ℝ (W i) θ) (hT : ∀ i, DifferentiableAt ℝ (T i) θ) (W0 : ∀ i, W i θ = 0) (T0 : ∀ i, T i θ = 0) (hb : HasFDerivAt b b' θ) :
    HasFDerivAt (fun θ => (∑ i ∈ s, W i θ * T i θ) + b θ) b' θ := by
  have h1 : ∀ i ∈ s, HasFDerivAt (fun θ => W i θ * T i θ) (0 : Θ →L[ℝ] ℝ) θ := fun i _ => by
    have h := (hW i).hasFDerivAt.fun_mul (hT i).hasFDerivAt
    rw [W0, T0, zero_smul, zero_smul, add_zero] at h
    exact h
  have h2 := (HasFDerivAt.fun_sum h1).fun_add hb
  rw [sum_const_zero, zero_add] at h2
  exact h2

theorem differentiableAt_comp_clm {Θ E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (R : Θ →L[ℝ] E) (θ : Θ)
    (hf : Differentiable ℝ f) : DifferentiableAt ℝ (fun θ => f (R θ)) θ := (hf (R θ)).comp θ R.differentiableAt

/-- Gradient of `φ ∘ N` when the derivative of `N` at `θ` is the inner product with `e`. -/
theorem gradient_along {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {N : Θ → ℝ} {φ : ℝ → ℝ} {p : Θ →L[ℝ] ℝ} {θ e : Θ} {v c : ℝ}
    (hN : HasFDerivAt N p θ) (hv : N θ = v) (hφ : HasDerivAt φ c v) (he : ∀ δ, p δ = inner ℝ e δ) : gradient (fun θ => φ (N θ)) θ = c • e := by
  subst hv
  have h2 : HasFDerivAt (fun θ => φ (N θ)) (c • p) θ := hφ.comp_hasFDerivAt θ hN
  refine ext_inner_right ℝ fun δ => ?_
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply, h2.fderiv, real_inner_smul_left, ← he]
  rfl

section line
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- If on the line `ℝ e` every training gradient points along `e` with slope at most `1`, then mini-batch SGD started on the line stays on it and moves by at most `a` per step, `a` being a bound of the step sizes. -/
theorem LSpec.theta_line (S : LSpec Z Θ E K b) {lr : ℕ → ℝ} {B : Fin K → ℕ → Finset (Pt K b)}
    (hstep : ∀ x k D t, S.theta x k D (t + 1) = S.theta x k D t - lr t • (((B k t).card : ℝ)⁻¹ • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, S.pgrad t (x s) (S.theta x k D t)))
    {e : Θ} {g : Z → ℝ → ℝ} (hg : ∀ t z v, S.pgrad t z (v • e) = g z v • e) (h1 : ∀ z v, |g z v| ≤ 1) {a : ℝ} {T : ℕ} (ha : ∀ t < T, |lr t| ≤ a)
    (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) {v₀ : ℝ} (h0 : S.init k = v₀ • e) (t : ℕ) (ht : t ≤ T) : ∃ v, S.theta x k D t = v • e ∧ |v - v₀| ≤ t * a := by
  induction t with
  | zero => exact ⟨v₀, by rw [LSpec.theta_zero, h0], by simp⟩
  | succ t ih =>
    obtain ⟨v, hv, hd⟩ := ih (by omega)
    set m : ℝ := ((B k t).card : ℝ)⁻¹ * ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, g (x s) v with hm
    have hm1 : |m| ≤ 1 := by
      have h2 : |∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, g (x s) v| ≤ (B k t).card := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ => h1 (x s) v).trans ?_)
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_le_card fun s hs => (mem_filter.1 hs).2
      rw [hm, abs_mul, abs_inv, Nat.abs_cast]
      rcases Nat.eq_zero_or_pos (B k t).card with h3 | h3
      · rw [h3]; simp
      · have h4 : (0 : ℝ) < (B k t).card := by exact_mod_cast h3
        rw [inv_mul_le_iff₀ h4, mul_one]
        exact h2
    refine ⟨v - lr t * m, ?_, ?_⟩
    · rw [hstep, hv]
      simp only [hg]
      rw [← sum_smul, smul_smul, smul_smul, ← sub_smul, hm, mul_assoc]
    · have h5 : |lr t * m| ≤ a := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) hm1).trans (ha t (by omega))
      have h6 : v - lr t * m - v₀ = (v - v₀) - lr t * m := by ring
      rw [h6]
      refine (abs_sub _ _).trans ?_
      push_cast
      linarith

end line

section score
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

theorem integrable_sample_mean (P : Measure Z) [IsProbabilityMeasure P] {ℓ : Z → ℝ} (hℓ : Integrable ℓ P) :
    Integrable (fun x : Pt K b → Z => (∑ p, ℓ (x p)) / ((K : ℝ) * b)) (sampleLaw K b P) :=
  (integrable_finsetSum _ fun p _ => integrable_comp_eval (μ := fun _ : Pt K b => P) (i := p) hℓ).div_const _

theorem integral_sample_mean (P : Measure Z) [IsProbabilityMeasure P] (hK : K ≠ 0) (hb : b ≠ 0) {ℓ : Z → ℝ} (hℓ : Integrable ℓ P) :
    ∫ x : Pt K b → Z, (∑ p, ℓ (x p)) / ((K : ℝ) * b) ∂sampleLaw K b P = ∫ ζ, ℓ ζ ∂P := by
  have e2 : ∀ p : Pt K b, ∫ x, ℓ (x p) ∂sampleLaw K b P = ∫ ζ, ℓ ζ ∂P := fun p =>
    integral_comp_eval (μ := fun _ : Pt K b => P) (i := p) (f := ℓ) hℓ.aestronglyMeasurable
  have e3 : ∀ p : Pt K b, Integrable (fun x : Pt K b → Z => ℓ (x p)) (sampleLaw K b P) := fun p =>
    integrable_comp_eval (μ := fun _ : Pt K b => P) (i := p) hℓ
  rw [integral_div, integral_finsetSum _ fun p _ => e3 p]
  simp only [e2, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  field_simp

/-- If the loss of every trained model at every point `ζ` is at most `ℓ ζ`, the expected cross-validated score is at most the mean of `ℓ`. -/
theorem integral_Rhat_le (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] (hK : K ≠ 0) (hb : b ≠ 0) {ℓ : Z → ℝ} (hℓ : Integrable ℓ P)
    (h0 : ∀ x k ζ, 0 ≤ A.φ x k ∅ ζ) (h : ∀ x k ζ, A.φ x k ∅ ζ ≤ ℓ ζ) : ∫ x, A.Rhat x ∂sampleLaw K b P ≤ ∫ ζ, ℓ ζ ∂P := by
  rw [← integral_sample_mean P hK hb hℓ]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (integrable_sample_mean P hℓ) (ae_of_all _ fun x => ?_)
  · exact div_nonneg (sum_nonneg fun p _ => h0 x p.1 (x p)) (by positivity)
  · exact div_le_div_of_nonneg_right (sum_le_sum fun p _ => h x p.1 (x p)) (by positivity)

end score

/-! ## Tanh networks -/

section net
variable {d m H K b : ℕ}

theorem biasInit_eq_smul (d m H : ℕ) (v : ℝ) : biasInit d m H v = v • biasInit d m H 1 := by
  unfold biasInit
  rw [← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  have h : (EuclideanSpace.single (.inr (.inr (.inr ()))) v : Up m H) = v • EuclideanSpace.single (.inr (.inr (.inr ()))) (1 : ℝ) := by
    ext i
    simp [PiLp.single_apply]
  rw [h]

/-- With zero weights and zero hidden biases, all hidden units are zero. -/
theorem hid_biasInit (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) (l : ℕ) (i : Fin m) : hid (rdL d m H x (biasInit d m H v)) l i = 0 := by
  have h1 : (rdL d m H x (biasInit d m H v)).snd = EuclideanSpace.single (.inr (.inr (.inr ()))) v := rfl
  have h2 : ∀ l i, bias (rdL d m H x (biasInit d m H v)).snd l i = 0 := fun l i => by
    unfold bias
    rw [h1]
    split_ifs <;> simp
  have h3 : (rdL d m H x (biasInit d m H v)).fst i = 0 := by
    rw [rdL_fst]
    exact sum_eq_zero fun j _ => zero_mul _
  induction l generalizing i with
  | zero =>
    show Real.tanh ((rdL d m H x (biasInit d m H v)).fst i + bias (rdL d m H x (biasInit d m H v)).snd 0 i) = 0
    rw [h2, h3, add_zero, Real.tanh_zero]
  | succ l ih =>
    show Real.tanh ((∑ j, wmat (rdL d m H x (biasInit d m H v)).snd l i j * hid (rdL d m H x (biasInit d m H v)) l j) + bias (rdL d m H x (biasInit d m H v)).snd (l + 1) i) = 0
    rw [h2, add_zero, sum_eq_zero, Real.tanh_zero]
    intro j _
    rw [ih j, mul_zero]
    rw [rdL_fst]
    exact sum_eq_zero fun j _ => zero_mul _

/-- The output bias, as a linear functional of the parameter. -/
noncomputable def biasProj (d m H : ℕ) : Par d m H →L[ℝ] ℝ :=
  (EuclideanSpace.proj (.inr (.inr (.inr ()))) : Up m H →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m × Fin d)) (Up m H))

theorem hasFDerivAt_netOut_biasInit (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) :
    HasFDerivAt (fun θ : Par d m H => netOut (rdL d m H x θ)) (biasProj d m H) (biasInit d m H v) := by
  have hb : HasFDerivAt (fun θ : Par d m H => (rdL d m H x θ).snd (.inr (.inr (.inr ())))) (biasProj d m H) (biasInit d m H v) := (biasProj d m H).hasFDerivAt
  have hw : ∀ i : Fin m, (rdL d m H x (biasInit d m H v)).snd (.inr (.inr (.inl i))) = 0 := fun i => by
    show (EuclideanSpace.single (.inr (.inr (.inr ()))) v : Up m H) (.inr (.inr (.inl i))) = 0
    simp
  exact hasFDerivAt_bias_only univ (W := fun (i : Fin m) (θ : Par d m H) => (rdL d m H x θ).snd (.inr (.inr (.inl i)))) (T := fun (i : Fin m) (θ : Par d m H) => hid (rdL d m H x θ) H i)
    (fun i => differentiableAt_comp_clm (f := fun e : Rd m H => e.snd (.inr (.inr (.inl i)))) (rdL d m H x) _ ((tg_temperate_snd (m := m) (H := H) (.inr (.inr (.inl i)))).1.differentiable (by norm_num)))
    (fun i => differentiableAt_comp_clm (f := fun e : Rd m H => hid e H i) (rdL d m H x) _ ((tg_temperate_hid (m := m) (H := H) H i).1.differentiable (by norm_num)))
    hw (fun i => hid_biasInit x v H i) hb

/-- Slope of the logistic loss. -/
noncomputable def logisSlope (y : Bool) (f : ℝ) : ℝ := Real.exp f / (1 + Real.exp f) - lab y

theorem hasDerivAt_logis (y : Bool) (f : ℝ) : HasDerivAt (logis y) (logisSlope y f) f := by
  have h1 : HasDerivAt (fun f => Real.log (1 + Real.exp f)) (Real.exp f / (1 + Real.exp f)) f :=
    ((Real.hasDerivAt_exp f).const_add 1).log (by positivity)
  have h2 : HasDerivAt (fun f => lab y * f) (lab y) f := by simpa using (hasDerivAt_id f).const_mul (lab y)
  exact h1.sub h2

theorem abs_logisSlope_le (y : Bool) (f : ℝ) : |logisSlope y f| ≤ 1 := by
  have h1 := Real.exp_pos f
  have h2 : 0 ≤ Real.exp f / (1 + Real.exp f) := by positivity
  have h3 : Real.exp f / (1 + Real.exp f) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  unfold logisSlope lab
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

theorem biasProj_eq_inner (δ : Par d m H) : biasProj d m H δ = inner ℝ (biasInit d m H 1) δ := by
  unfold biasInit
  rw [WithLp.prod_inner_apply]
  show δ.snd (.inr (.inr (.inr ()))) = inner ℝ (0 : EuclideanSpace ℝ (Fin m × Fin d)) δ.fst + inner ℝ (EuclideanSpace.single (.inr (.inr (.inr ()))) (1 : ℝ)) δ.snd
  rw [inner_zero_left, zero_add, EuclideanSpace.inner_single_left]
  simp

/-- At a parameter whose only nonzero entry is the output bias, the gradient of the training loss has only this entry. -/
theorem netCE_pgrad_biasInit (q : HistHP d m H K b) (t : ℕ) (z : Smp d) (v : ℝ) : (netCE q).pgrad t z (v • biasInit d m H 1) = logisSlope z.2 v • biasInit d m H 1 := by
  rw [← biasInit_eq_smul]
  have h0 : (netCE q).pgrad t z (biasInit d m H v) = gradient (fun θ => logis z.2 (netOut (rdL d m H z.1 θ))) (biasInit d m H v) := netHist_pgrad q t z _
  rw [h0]
  exact gradient_along (N := fun θ : Par d m H => netOut (rdL d m H z.1 θ)) (φ := logis z.2) (hasFDerivAt_netOut_biasInit z.1 v) (nd_netOut_biasInit d m H v z.1) (hasDerivAt_logis z.2 v) biasProj_eq_inner

/-- The logistic loss changes by at most twice the change of the output. -/
theorem logis_le_add (y : Bool) {f f₀ δ : ℝ} (h : |f - f₀| ≤ δ) : logis y f ≤ logis y f₀ + 2 * δ := by
  have h1 := abs_le.1 h
  have h2 : Real.log (1 + Real.exp f) ≤ Real.log (1 + Real.exp f₀) + δ := by
    have h3 : 1 + Real.exp f ≤ (1 + Real.exp f₀) * Real.exp δ := by
      have h4 : Real.exp f ≤ Real.exp f₀ * Real.exp δ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have h5 : 1 ≤ Real.exp δ := Real.one_le_exp (by linarith)
      linarith
    refine (Real.log_le_log (by positivity) h3).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  unfold logis lab
  split_ifs <;> linarith

/-- Integral of a function of the label, for features with law `μ` and labels that are `true` with probability `3/4`, independently of the features. -/
theorem integral_coin_teacher (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (f : Bool → ℝ) :
    Integrable (fun z : Smp d => f z.2) (teacherLaw μ (fun _ => true) (1 / 4)) ∧ ∫ z, f z.2 ∂teacherLaw μ (fun _ => true) (1 / 4) = 3 / 4 * f true + 1 / 4 * f false := by
  have h1 := nd_isProb_flip (ρ := 1 / 4) (by norm_num) (by norm_num)
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × Bool => ((p.1, xor true p.2) : Smp d) := nd_measurable_teacher (y₀ := fun _ => true) measurable_const
  have hf : Measurable fun z : Smp d => f z.2 := (measurable_of_countable f).comp measurable_snd
  have hP := nd_isProb_teacher μ (y₀ := fun _ => true) measurable_const (ρ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨Integrable.of_bound hf.aestronglyMeasurable (|f true| + |f false|) (ae_of_all _ fun z => ?_), ?_⟩
  · rw [Real.norm_eq_abs]
    rcases z.2 with _ | _
    · linarith [abs_nonneg (f true)]
    · linarith [abs_nonneg (f false)]
  · unfold teacherLaw
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    have h2 : ∫ p, f (xor true p.2) ∂μ.prod (flipLaw (1 / 4)) = ∫ e, f (xor true e) ∂flipLaw (1 / 4) := by
      have h3 := integral_map (μ := μ.prod (flipLaw (1 / 4))) (φ := Prod.snd) measurable_snd.aemeasurable (f := fun e => f (xor true e)) (measurable_of_countable _).aestronglyMeasurable
      rw [Measure.map_snd_prod, measure_univ, one_smul] at h3
      exact h3.symm
    refine h2.trans ?_
    rw [nd_integral_flip (by norm_num) (by norm_num)]
    simp only [Bool.xor_true, Bool.xor_false, Bool.not_true]
    norm_num
    ring

theorem coin_logis_le : 3 / 4 * logis true (Real.log 3) + 1 / 4 * logis false (Real.log 3) ≤ Real.log 2 - 1 / 10 := by
  have h := coin_score_le true (g := ![Real.log 3, 0]) rfl rfl
  have e : ∀ y : Fin 2, ceLoss y ![Real.log 3, 0] = Real.log 4 - ![Real.log 3, 0] y := fun y => by
    unfold ceLoss lse
    rw [Fin.sum_univ_two]
    show Real.log (Real.exp (Real.log 3) + Real.exp 0) - _ = _
    rw [Real.exp_log (by norm_num), Real.exp_zero]
    norm_num
  simp only [ite_true, e, chance, Nat.cast_ofNat] at h
  unfold logis lab
  rw [Real.exp_log (by norm_num), show (1 : ℝ) + 3 = 4 by norm_num]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have e0 : (![Real.log 3, 0] : Fin 2 → ℝ) 0 = Real.log 3 := rfl
  have e1 : (![Real.log 3, 0] : Fin 2 → ℝ) 1 = 0 := rfl
  rw [e0, e1] at h
  linarith

/-- **The hypotheses of the random-seed theorems for tanh networks are satisfiable, by training runs with non-zero step sizes.** Features `N(0, I_d)`, labels `+1` with probability `3/4` independently of the features (`teacherLaw`: the label `true`, flipped with probability `1/4`). For every depth and
width, every `K ≥ 2`, `b ≥ 1`, `T`, every choice of batches, every initial value whose only nonzero entry is an output bias within `1/80` of `log 3` (it may differ from fold to fold and be drawn at random), and all step sizes up to
`1 / (80 (T + 1))`: the initial values have norm at most `2` and the expected cross-validated cross-entropy is at most `log 2 - 1/20`. So every seed is a good seed, uniformly in the sample size. -/
theorem tanh_network_nonvacuous_crossEntropy (d m H : ℕ) :
    ∃ P : Measure (Smp d), P = teacherLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) (fun _ => true) (1 / 4) ∧ IsProbabilityMeasure P ∧
      P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d)) ∧ SubG 2 P ∧ NoisyLabel (3 / 16) P ∧
      ∀ (K b T : ℕ), 2 ≤ K → 1 ≤ b → ∀ (init : Fin K → Par d m H) (lr : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)),
        (∀ k, ∃ v : ℝ, |v - Real.log 3| ≤ 1 / 80 ∧ init k = biasInit d m H v) → (∀ t < T, |lr t| ≤ 1 / (80 * (T + 1))) →
          (∀ k, ‖init k‖ ≤ 2) ∧ ∫ x, ((netCE (HistHP.sgd init lr (fun _ => 0) (fun _ => 0) B)).toCV T).Rhat x ∂sampleLaw K b P ≤ Real.log 2 - 1 / 20 := by
  have hr0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hr1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hc : Measurable fun _ : EuclideanSpace ℝ (Fin d) => true := measurable_const
  have hP := nd_isProb_teacher (stdGaussian (EuclideanSpace ℝ (Fin d))) hc hr0 hr1
  have hfst : (teacherLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) (fun _ => true) (1 / 4)).map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    have := nd_isProb_flip hr0 hr1
    unfold teacherLaw
    rw [Measure.map_map measurable_fst (nd_measurable_teacher hc)]
    show Measure.map Prod.fst _ = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  refine ⟨_, rfl, hP, hfst, subG_of_gauss hfst, ?_, fun K b T hK hb init lr B hi hlr => ⟨fun k => ?_, ?_⟩⟩
  · have h := nd_noisyLabel_teacher (stdGaussian (EuclideanSpace ℝ (Fin d))) hc hr0 hr1
    norm_num at h ⊢
    exact h
  · obtain ⟨v, h1, h2⟩ := hi k
    have h3 := abs_le.1 h1
    have h4 : Real.log 3 ≤ 3 / 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h5 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num)
      linarith
    have h6 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    rw [h2, nd_norm_biasInit]
    exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · have hL : ((K : ℝ) - 1) * b ≠ 0 := by
      have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
    set S := netCE (HistHP.sgd init lr (fun _ => 0) (fun _ => 0) B) with hS
    have hstep : ∀ x k D t, S.theta x k D (t + 1) = S.theta x k D t - lr t • (((B k t).card : ℝ)⁻¹ • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, S.pgrad t (x s) (S.theta x k D t)) := fun x k D t => by
      have h := S.theta_sgd lr (fun _ => 0) (fun _ => 0) B (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hL x k D t
      rw [zero_smul, zero_smul, add_zero, add_zero] at h
      exact h
    have hT : (0 : ℝ) < 80 * (T + 1) := by positivity
    have key : ∀ x k, ∃ v, S.theta x k ∅ T = biasInit d m H v ∧ |v - Real.log 3| ≤ 1 / 40 := fun x k => by
      obtain ⟨v₀, h0, h1⟩ := hi k
      obtain ⟨v, h2, h3⟩ := S.theta_line hstep (e := biasInit d m H 1) (g := fun z v => logisSlope z.2 v) (fun t z v => netCE_pgrad_biasInit _ t z v) (fun z v => abs_logisSlope_le _ _)
        hlr x k ∅ (h1.trans (biasInit_eq_smul d m H v₀)) T le_rfl
      refine ⟨v, h2.trans (biasInit_eq_smul d m H v).symm, ?_⟩
      have h4 : (T : ℝ) * (1 / (80 * (T + 1))) ≤ 1 / 80 := by
        rw [mul_one_div, div_le_div_iff₀ hT (by norm_num)]
        linarith
      have h5 : v - Real.log 3 = (v - v₀) + (v₀ - Real.log 3) := by ring
      rw [h5]
      refine (abs_add_le _ _).trans ?_
      linarith
    have hφ : ∀ x k ζ, (S.toCV T).φ x k ∅ ζ = logis ζ.2 (netOut (rdL d m H ζ.1 (S.theta x k ∅ T))) := fun x k ζ => rfl
    obtain ⟨i1, i2⟩ := integral_coin_teacher (stdGaussian (EuclideanSpace ℝ (Fin d))) fun y => logis y (Real.log 3) + 2 * (1 / 40)
    refine (integral_Rhat_le (S.toCV T) _ (by omega) (by omega) i1 (fun x k ζ => ?_) fun x k ζ => ?_).trans ?_
    · rw [hφ]; exact logis_nonneg _ _
    · obtain ⟨v, h2, h3⟩ := key x k
      rw [hφ, h2, nd_netOut_biasInit]
      exact logis_le_add _ h3
    · rw [i2]
      have := coin_logis_le
      linarith

end net

end CVNet
