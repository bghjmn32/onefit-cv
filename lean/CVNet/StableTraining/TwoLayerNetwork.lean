import CVNet.StableTraining.BoundedDerivatives
import CVNet.StableTraining.LogisticHead
import CVNet.StableTraining.SubGaussianFeatures
/-! # Two-layer `tanh` networks with all weights trained: definitions and smoothness

The network is `f(x) = ∑ i, v_i tanh ⟨w_i, x⟩` with `m` hidden units; hidden weights and output weights are trained together by
gradient descent on the logistic loss. The sample enters through the readout `(W x, v)`, which has dimension `2 m`. The
training gradient and the score have bounded derivatives as long as the output weights are bounded; `twoGrad c` and
`twoOut c` replace each output weight `v_i` by `c v_i`, so that the bounds hold everywhere when `c` is a cutoff. The network
itself is the case `c = id`. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace CVNet

/-- All weights of the network: the hidden weights `w_i ∈ ℝ^d`, `i < m`, and the output weights `v ∈ ℝ^m`. -/
abbrev TwoPar (d m : ℕ) := EuclideanSpace ℝ ((Fin m × Fin d) ⊕ Fin m)
/-- Readout: the hidden inputs `⟨w_i, x⟩` and the output weights. -/
abbrev TwoRd (m : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin m)

variable {d m : ℕ}

/-- The readout map `(W, v) ↦ (W x, v)`, as a linear map. -/
noncomputable def twoReadL (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) : TwoPar d m →ₗ[ℝ] TwoRd m where
  toFun θ := WithLp.toLp 2 (Sum.elim (fun i => ∑ j, θ (.inl (i, j)) * x j) fun i => θ (.inr i))
  map_add' θ θ' := by ext i; cases i <;> simp [add_mul, Finset.sum_add_distrib]
  map_smul' c θ := by ext i; cases i <;> simp [Finset.mul_sum, mul_assoc]

/-- The readout map `(W, v) ↦ (W x, v)`. -/
noncomputable def twoRead (d m : ℕ) (x : EuclideanSpace ℝ (Fin d)) : TwoPar d m →L[ℝ] TwoRd m :=
  LinearMap.toContinuousLinearMap (twoReadL d m x)

theorem twoRead_inl (x : EuclideanSpace ℝ (Fin d)) (θ : TwoPar d m) (i : Fin m) :
    twoRead d m x θ (.inl i) = ∑ j, θ (.inl (i, j)) * x j := rfl
theorem twoRead_inr (x : EuclideanSpace ℝ (Fin d)) (θ : TwoPar d m) (i : Fin m) : twoRead d m x θ (.inr i) = θ (.inr i) := rfl

/-- Weights `w_i` of the hidden unit `i`. -/
noncomputable def hiddenRow (θ : TwoPar d m) (i : Fin m) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j => θ (.inl (i, j))

theorem twoRead_inl_inner (x : EuclideanSpace ℝ (Fin d)) (θ : TwoPar d m) (i : Fin m) :
    twoRead d m x θ (.inl i) = inner ℝ x (hiddenRow θ i) := by
  rw [twoRead_inl, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [hiddenRow]

theorem norm_sq_twoPar (θ : TwoPar d m) : ‖θ‖ ^ 2 = ∑ i, ‖hiddenRow θ i‖ ^ 2 + ∑ i, θ (.inr i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

theorem norm_sq_twoRead (x : EuclideanSpace ℝ (Fin d)) (θ : TwoPar d m) :
    ‖twoRead d m x θ‖ ^ 2 = ∑ i, (inner ℝ x (hiddenRow θ i) : ℝ) ^ 2 + ∑ i, θ (.inr i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, twoRead_inl_inner]
  · exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, twoRead_inr]

/-- The adjoint of the readout copies the gradient of the output weights. -/
theorem adjoint_twoRead_inr (x : EuclideanSpace ℝ (Fin d)) (g : TwoRd m) (i : Fin m) :
    (ContinuousLinearMap.adjoint (twoRead d m x)) g (.inr i) = g (.inr i) := by
  have h1 : twoRead d m x (EuclideanSpace.single (.inr i) (1 : ℝ)) = EuclideanSpace.single (.inr i) (1 : ℝ) := by
    ext j
    cases j with
    | inl j => rw [twoRead_inl]; simp
    | inr j => rw [twoRead_inr]; simp
  have h2 := ContinuousLinearMap.adjoint_inner_right (twoRead d m x) (EuclideanSpace.single (.inr i) (1 : ℝ)) g
  rw [h1, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at h2
  simpa using h2

/-- Output of the network at the readout `e = (u, v)`, with `v_i` replaced by `c v_i`. -/
noncomputable def twoOut (c : ℝ → ℝ) (e : TwoRd m) : ℝ := ∑ i, c (e (.inr i)) * Real.tanh (e (.inl i))

/-- Gradient of the logistic loss of the network with respect to the readout, with `v_i` replaced by `c v_i`. -/
noncomputable def twoGrad (c : ℝ → ℝ) (y : Bool) (e : TwoRd m) : TwoRd m :=
  WithLp.toLp 2 (Sum.elim (fun i => logisGrad y (twoOut c e) * (c (e (.inr i)) * (1 - Real.tanh (e (.inl i)) ^ 2)))
    fun i => logisGrad y (twoOut c e) * Real.tanh (e (.inl i)))

/-- For `c = id` this is the network `∑ i, v_i tanh ⟨w_i, x⟩`. -/
theorem twoOut_id (x : EuclideanSpace ℝ (Fin d)) (θ : TwoPar d m) :
    twoOut id (twoRead d m x θ) = ∑ i, θ (.inr i) * Real.tanh (∑ j, θ (.inl (i, j)) * x j) := rfl

/-- **`twoGrad id` is the gradient of the logistic loss of the network** with respect to the readout. -/
theorem hasGradientAt_twoGrad (y : Bool) (e : TwoRd m) : HasGradientAt (fun e : TwoRd m => logis y (twoOut id e)) (twoGrad id y e) e := by
  have hp : ∀ j : Fin m ⊕ Fin m, HasFDerivAt (fun e : TwoRd m => e j) (EuclideanSpace.proj j : TwoRd m →L[ℝ] ℝ) e := fun j =>
    (EuclideanSpace.proj j : TwoRd m →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun e : TwoRd m => twoOut id e) (∑ i, (e (.inr i) • ((1 - Real.tanh (e (.inl i)) ^ 2) •
      (EuclideanSpace.proj (.inl i) : TwoRd m →L[ℝ] ℝ)) + Real.tanh (e (.inl i)) • (EuclideanSpace.proj (.inr i) : TwoRd m →L[ℝ] ℝ))) e := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    exact (hp (.inr i)).mul ((tg_hasDerivAt_tanh _).comp_hasFDerivAt e (hp (.inl i)))
  have h2 := (hasDerivAt_logisHead y (twoOut id e)).comp_hasFDerivAt e h1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h2.congr_fderiv ?_
  ext w
  symm
  have hpr : ∀ j : Fin m ⊕ Fin m, (EuclideanSpace.proj j : TwoRd m →L[ℝ] ℝ) w = w j := fun _ => rfl
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [twoGrad, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial, _root_.smul_apply, _root_.sum_apply, _root_.add_apply,
    smul_eq_mul, hpr, id]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem twoOut_congr {c : ℝ → ℝ} {e : TwoRd m} (h : ∀ i, c (e (.inr i)) = e (.inr i)) : twoOut c e = twoOut id e := by
  unfold twoOut; simp only [h, id]
theorem twoGrad_congr {c : ℝ → ℝ} {e : TwoRd m} (h : ∀ i, c (e (.inr i)) = e (.inr i)) (y : Bool) : twoGrad c y e = twoGrad id y e := by
  unfold twoGrad; simp only [twoOut_congr h, h, id]

theorem boundedC3_logisGrad (y : Bool) : BoundedC3 (logisGrad y) := by
  rw [logisGrad_eq_poly]; exact ⟨contDiff_poly_sigmoid _, exists_bound_poly_sigmoid _⟩
theorem boundedC3_costBrier (cost : ℝ) (y : Bool) : BoundedC3 (costBrier cost y) := by
  rw [costBrier_eq_poly]; exact ⟨contDiff_poly_sigmoid _, exists_bound_poly_sigmoid _⟩

section smooth
variable {c : ℝ → ℝ} (hc : BoundedC3 c)

theorem boundedC3_hidden (i : Fin m) : BoundedC3 fun e : TwoRd m => Real.tanh (e (.inl i)) :=
  boundedC3_tanh.comp_clm (EuclideanSpace.proj (.inl i) : TwoRd m →L[ℝ] ℝ)

include hc

theorem boundedC3_outer (i : Fin m) : BoundedC3 fun e : TwoRd m => c (e (.inr i)) :=
  hc.comp_clm (EuclideanSpace.proj (.inr i) : TwoRd m →L[ℝ] ℝ)

theorem boundedC3_twoOut : BoundedC3 fun e : TwoRd m => twoOut c e :=
  BoundedC3.sum _ fun i _ => (boundedC3_outer hc i).mul (boundedC3_hidden i)

theorem boundedC3_twoGrad (y : Bool) : BoundedC3 (twoGrad (m := m) c y) := by
  have h1 : BoundedC3 fun e : TwoRd m => logisGrad y (twoOut c e) := (boundedC3_logisGrad y).comp (boundedC3_twoOut hc)
  refine BoundedC3.of_coords fun i => ?_
  cases i with
  | inl i => exact h1.mul ((boundedC3_outer hc i).mul ((BoundedC3.const (1 : ℝ)).sub (boundedC3_hidden i).pow_two))
  | inr i => exact h1.mul (boundedC3_hidden i)

theorem boundedC3_twoScore (cost : ℝ) (y : Bool) : BoundedC3 fun e : TwoRd m => costBrier cost y (twoOut c e) :=
  (boundedC3_costBrier cost y).comp (boundedC3_twoOut hc)

/-- One constant bounds the training gradients and the scores of both labels, with their derivatives. -/
theorem exists_two_bound (m : ℕ) (cost : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (y : Bool) (e : TwoRd m), ∀ i ≤ 3,
    ‖iteratedFDeriv ℝ i (twoGrad c y) e‖ ≤ A ∧ ‖iteratedFDeriv ℝ i (fun e : TwoRd m => costBrier cost y (twoOut c e)) e‖ ≤ A := by
  choose C hC1 hC using fun y : Bool => (boundedC3_twoGrad (m := m) hc y).exists_ge
  choose D hD1 hD using fun y : Bool => (boundedC3_twoScore (m := m) hc cost y).exists_ge
  have p : ∀ y, 0 ≤ C y ∧ 0 ≤ D y := fun y => ⟨by linarith [hC1 y], by linarith [hD1 y]⟩
  have h : ∀ y, C y ≤ C true + C false ∧ D y ≤ D true + D false := by
    intro y
    cases y <;> constructor <;> linarith [(p true).1, (p false).1, (p true).2, (p false).2]
  refine ⟨C true + C false + (D true + D false), by linarith [(p true).1, (p false).1, (p true).2, (p false).2],
    fun y e i hi => ⟨?_, ?_⟩⟩
  · linarith [hC y i hi e, (h y).1, (p true).2, (p false).2]
  · linarith [hD y i hi e, (h y).2, (p true).1, (p false).1]

end smooth

/-- The gradient with respect to an output weight is at most one in absolute value. -/
theorem abs_twoGrad_inr_le (c : ℝ → ℝ) (y : Bool) (e : TwoRd m) (i : Fin m) : |twoGrad c y e (.inr i)| ≤ 1 := by
  show |logisGrad y (twoOut c e) * Real.tanh (e (.inl i))| ≤ 1
  rw [abs_mul]
  have h1 : |logisGrad y (twoOut c e)| ≤ 1 := by
    have h2 := Real.sigmoid_nonneg (twoOut c e)
    have h3 := Real.sigmoid_le_one (twoOut c e)
    unfold logisGrad
    rw [abs_le]
    cases y <;> simp only [lab, ite_true, Bool.false_eq_true, ite_false] <;> constructor <;> linarith
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (Real.abs_tanh_lt_one _).le

section data
variable {K b : ℕ}

/-- **Directional tails of the readout** for sub-Gaussian features. -/
theorem SubG.subGaussianReading_twoRead {C₁ : ℝ} (hC₁ : 0 < C₁) {P : Measure (Smp d)} [IsProbabilityMeasure P] (hP : SubG C₁ P)
    (m : ℕ) : SubGaussianReading (fun z : Smp d => twoRead d m z.1) P (((m : ℝ) + 1) * max 2 (C₁ ^ 2)) := by
  intro a u hu
  set C := max 2 (C₁ ^ 2) with hC
  have hC2 : 2 ≤ C := le_max_left _ _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set D := ((m : ℝ) + 1) * C with hD
  have hCD : C ≤ D := le_mul_of_one_le_left (by linarith) (by linarith)
  have hexp : Real.exp (-(u ^ 2 / C)) ≤ Real.exp (-(u ^ 2 / D)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg u) (by linarith) hCD))
  rcases lt_or_ge u 1 with h1 | h1
  · refine measureReal_le_one.trans ?_
    have h2 : u ^ 2 / D ≤ 1 / 2 := by
      have h3 : u ^ 2 ≤ 1 := pow_le_one₀ hu h1.le
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 := Real.add_one_le_exp (-(u ^ 2 / D))
    have h5 : 1 / 2 ≤ Real.exp (-(u ^ 2 / D)) := by linarith
    calc (1 : ℝ) ≤ D * (1 / 2) := by linarith
      _ ≤ D * Real.exp (-(u ^ 2 / D)) := mul_le_mul_of_nonneg_left h5 (by linarith)
  · have hsub : {z : Smp d | u * ‖a‖ < ‖twoRead d m z.1 a‖}
        ⊆ ⋃ i ∈ (univ : Finset (Fin m)), {z | u * ‖hiddenRow a i‖ < ‖feat_dot d z (hiddenRow a i)‖} := by
      intro z hz
      by_contra hcon
      simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, exists_prop, true_and, not_exists, not_lt] at hcon
      have h5 : 0 ≤ u * ‖a‖ := by positivity
      suffices h6 : ‖twoRead d m z.1 a‖ ≤ u * ‖a‖ from absurd hz (not_lt.2 h6)
      refine le_of_sq_le_sq ?_ h5
      rw [norm_sq_twoRead, mul_pow, norm_sq_twoPar, mul_add, Finset.mul_sum]
      have h3 : 0 ≤ ∑ i, a (.inr i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (le_mul_of_one_le_left h3 (one_le_pow₀ h1))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hcon i) 2
      rwa [feat_dot_apply, Real.norm_eq_abs, sq_abs, mul_pow] at h2
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ => hP.subGaussianReading hC₁ (hiddenRow a i) u hu).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hC, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hexp (Real.exp_pos _).le (by linarith)

/-- **The data matrix of the readout** has operator norm at most `max (2 C₁ √(2 C₀ + 2)) 1 √n` outside an event of probability at
most `8! / n⁸`. -/
theorem SubG.prob_stack_twoRead_gt_le {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) {P : Measure (Smp d)} [IsProbabilityMeasure P]
    (hP : SubG C₁ P) (hn : 0 < (K : ℝ) * b) (hd : (d : ℝ) ≤ C₀ * ((K : ℝ) * b)) (m : ℕ) :
    (sampleLaw K b P).real {x | ¬ ∀ θ : TwoPar d m,
        ∑ p, ‖twoRead d m (x p).1 θ‖ ^ 2 ≤ max (stackConst C₀ C₁) 1 ^ 2 * ((K : ℝ) * b) * ‖θ‖ ^ 2}
      ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 := by
  refine (measureReal_mono fun x hx => ?_).trans (hP.prob_stack_gt_le (K := K) (b := b) hC₀ hC₁ hn hd)
  intro h
  refine hx fun θ => ?_
  have h0 : 0 ≤ stackConst C₀ C₁ := by unfold stackConst; positivity
  have h1 : stackConst C₀ C₁ ^ 2 ≤ max (stackConst C₀ C₁) 1 ^ 2 := pow_le_pow_left₀ h0 (le_max_left _ _) 2
  have h2 : 1 ≤ max (stackConst C₀ C₁) 1 ^ 2 := one_le_pow₀ (le_max_right _ _)
  simp only [norm_sq_twoRead]
  rw [Finset.sum_add_distrib, Finset.sum_comm, norm_sq_twoPar, mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
  · have h3 := h (hiddenRow θ i)
    simp only [feat_dot_apply, Real.norm_eq_abs, sq_abs] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hn.le) (sq_nonneg _))
  · have h4 : ∀ c : ℝ, ∑ _p : Pt K b, c = (K : ℝ) * b * c := by
      intro c; simp [Pt]
    rw [h4]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact le_mul_of_one_le_left hn.le h2

end data

/-- A family of continuous functions indexed by the label is jointly measurable in the sample and the argument. -/
theorem measurable_label_map {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (g : Bool → X → Y) (hg : ∀ y, Continuous (g y)) :
    Measurable (Function.uncurry fun (z : Smp d) (e : X) => g z.2 e) := by
  have h : Measurable (Function.uncurry g) := measurable_from_prod_countable_right fun y => (hg y).measurable
  exact h.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem continuous_twoOut {c : ℝ → ℝ} (hc : Continuous c) : Continuous fun e : TwoRd m => twoOut c e := by
  unfold twoOut
  have ht : Continuous Real.tanh := boundedC3_tanh.smooth.continuous
  exact continuous_finsetSum _ fun i _ => (hc.comp (EuclideanSpace.proj (Sum.inr i) : TwoRd m →L[ℝ] ℝ).continuous).mul
    (ht.comp (EuclideanSpace.proj (Sum.inl i) : TwoRd m →L[ℝ] ℝ).continuous)

theorem continuous_twoGrad {c : ℝ → ℝ} (hc : Continuous c) (y : Bool) : Continuous (twoGrad (m := m) c y) := by
  have ht : Continuous Real.tanh := boundedC3_tanh.smooth.continuous
  have h1 : Continuous fun e : TwoRd m => logisGrad y (twoOut c e) := (continuous_logisGrad y).comp (continuous_twoOut hc)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  cases i with
  | inl i => exact h1.mul ((hc.comp (EuclideanSpace.proj (Sum.inr i) : TwoRd m →L[ℝ] ℝ).continuous).mul
      (continuous_const.sub ((ht.comp (EuclideanSpace.proj (Sum.inl i) : TwoRd m →L[ℝ] ℝ).continuous).pow 2)))
  | inr i => exact h1.mul (ht.comp (EuclideanSpace.proj (Sum.inl i) : TwoRd m →L[ℝ] ℝ).continuous)

theorem measurable_twoRead (θ : TwoPar d m) : Measurable fun z : Smp d => twoRead d m z.1 θ := by
  have h : Continuous fun x : EuclideanSpace ℝ (Fin d) => twoRead d m x θ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    cases i with
    | inl i => exact continuous_finsetSum _ fun j _ => continuous_const.mul (PiLp.continuous_apply 2 _ j)
    | inr i => exact continuous_const
  exact h.measurable.comp measurable_fst

/-- Training settings: initial weights of the folds, decay factors, step sizes, sample weights (batches). None of them depends on
the data. -/
structure TwoSchedule (d m K b : ℕ) where
  init : Fin K → TwoPar d m
  keep : ℕ → ℝ
  lr : ℕ → ℝ
  wt : Fin K → ℕ → Pt K b → ℝ

/-- Gradient descent for the network with cutoff `c` of the output weights, on the logistic loss, evaluated by the
cost-weighted Brier score. -/
noncomputable def twoLayer {K b : ℕ} (c : ℝ → ℝ) (hc : Continuous c) (q : TwoSchedule d m K b) (cost : ℝ) :
    GDSpec (Smp d) (TwoPar d m) (TwoRd m) K b where
  read z := twoRead d m z.1
  grad z := twoGrad c z.2
  score z e := costBrier cost z.2 (twoOut c e)
  init := q.init
  keep := q.keep
  mom _ := 0
  lr := q.lr
  ext _ := 0
  wt := q.wt
  meas_read := measurable_twoRead
  meas_grad := measurable_label_map (twoGrad c) (continuous_twoGrad hc)
  meas_score := measurable_label_map (fun y e => costBrier cost y (twoOut c e))
    fun y => (continuous_costBrier cost y).comp (continuous_twoOut hc)

/-- **The two-layer network with all weights trained**: gradient descent on the logistic loss of `∑ i, v_i tanh ⟨w_i, x⟩`. -/
noncomputable def twoLayerNet {K b : ℕ} (q : TwoSchedule d m K b) (cost : ℝ) : GDSpec (Smp d) (TwoPar d m) (TwoRd m) K b :=
  twoLayer id continuous_id q cost

end CVNet
