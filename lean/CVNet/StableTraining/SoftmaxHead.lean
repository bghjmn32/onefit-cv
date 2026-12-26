import CVNet.StableTraining.SoftmaxDerivatives
import CVNet.StableTraining.StableTrainingWidth
import CVNet.StableTraining.SubGaussianFeatures
import CVNet.StableTraining.TwoPassRates
/-! # Example: ridge-penalised softmax regression with several classes, for every law with sub-Gaussian features

A linear classifier with `C` classes is fitted to frozen features by gradient descent on the cross-entropy with weight decay, from any
initial value, with any schedule of small step sizes and any batch schedule with bounded weights, for any number of steps, and is
evaluated by the multiclass Brier score. The features are sub-Gaussian in dimension up to a multiple of the sample size; the
labels may depend on them in any way. The only hypothesis left is that the true variance is bounded below. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- A sample: a feature vector in `ℝ^d` and one of `C` labels. -/
abbrev ClassSample (d C : ℕ) := EuclideanSpace ℝ (Fin d) × Fin C
/-- Weights of the `C` logits. -/
abbrev ClassPar (d C : ℕ) := EuclideanSpace ℝ (Fin C × Fin d)

variable {d C : ℕ}

/-- The logits `θ ↦ (⟨θ_a, x⟩)_a`, as a linear map. -/
noncomputable def classReadL (d C : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ClassPar d C →ₗ[ℝ] Logits C where
  toFun θ := WithLp.toLp 2 fun a => ∑ j, θ (a, j) * x j
  map_add' θ θ' := by ext a; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c θ := by ext a; simp [Finset.mul_sum, mul_assoc]

/-- The logits `θ ↦ (⟨θ_a, x⟩)_a`. -/
noncomputable def classRead (d C : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ClassPar d C →L[ℝ] Logits C :=
  LinearMap.toContinuousLinearMap (classReadL d C x)

/-- Weights of the logit of class `a`. -/
noncomputable def classRow (θ : ClassPar d C) (a : Fin C) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j => θ (a, j)

theorem classRead_apply (x : EuclideanSpace ℝ (Fin d)) (θ : ClassPar d C) (a : Fin C) :
    classRead d C x θ a = inner ℝ x (classRow θ a) := by
  show ∑ j, θ (a, j) * x j = _
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [classRow]

theorem norm_sq_classPar (θ : ClassPar d C) : ‖θ‖ ^ 2 = ∑ a, ‖classRow θ a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem norm_sq_classRead (x : EuclideanSpace ℝ (Fin d)) (θ : ClassPar d C) :
    ‖classRead d C x θ‖ ^ 2 = ∑ a, (inner ℝ x (classRow θ a) : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs, classRead_apply]

theorem measurable_classRead (θ : ClassPar d C) : Measurable fun z : ClassSample d C => classRead d C z.1 θ := by
  have h : Continuous fun x : EuclideanSpace ℝ (Fin d) => classRead d C x θ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (PiLp.continuous_apply 2 _ j))
  exact h.measurable.comp measurable_fst

/-- Sub-Gaussian features: `E exp(⟨x, u⟩² / C₁²) ≤ 2` for `‖u‖ ≤ 1`. The mean need not be zero, the coordinates need not be
independent, and nothing is asked of the labels. -/
def SubGFeatures (C₁ : ℝ) (P : Measure (ClassSample d C)) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 → ∫⁻ z, ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2)) ∂P ≤ 2

/-- The features with a constant label. -/
def forgetLabel (z : ClassSample d C) : Smp d := (z.1, true)

theorem measurable_forgetLabel : Measurable (forgetLabel (d := d) (C := C)) := measurable_fst.prodMk measurable_const

theorem SubGFeatures.subG {C₁ : ℝ} {P : Measure (ClassSample d C)} (hP : SubGFeatures C₁ P) : SubG C₁ (P.map forgetLabel) := by
  intro u hu
  rw [lintegral_map ?_ measurable_forgetLabel]
  · exact hP u hu
  · exact (Real.measurable_exp.comp (((feat_meas_inner u).pow_const 2).div_const _)).ennreal_ofReal

/-- Pulling an event back along a measurable map does not increase its outer probability. -/
theorem measureReal_preimage_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [IsFiniteMeasure μ] {f : X → Y}
    (hf : Measurable f) (s : Set Y) : μ.real (f ⁻¹' s) ≤ (μ.map f).real s :=
  ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hf.aemeasurable s)

/-- **Directional tails of the logits** for sub-Gaussian features. -/
theorem SubGFeatures.subGaussianReading {C₁ : ℝ} (hC₁ : 0 < C₁) {P : Measure (ClassSample d C)} [IsProbabilityMeasure P]
    (hP : SubGFeatures C₁ P) :
    SubGaussianReading (fun z : ClassSample d C => classRead d C z.1) P (((C : ℝ) + 1) * max 2 (C₁ ^ 2)) := by
  have : IsProbabilityMeasure (P.map (forgetLabel (d := d) (C := C))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_forgetLabel.aemeasurable).mpr inferInstance
  intro θ u hu
  set M := max 2 (C₁ ^ 2) with hM
  have hM2 : 2 ≤ M := le_max_left _ _
  have hm : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  set D := ((C : ℝ) + 1) * M with hD
  have hMD : M ≤ D := le_mul_of_one_le_left (by linarith) (by linarith)
  have hexp : Real.exp (-(u ^ 2 / M)) ≤ Real.exp (-(u ^ 2 / D)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg u) (by linarith) hMD))
  have hsub : {z : ClassSample d C | u * ‖θ‖ < ‖classRead d C z.1 θ‖}
      ⊆ ⋃ a ∈ (univ : Finset (Fin C)), forgetLabel ⁻¹' {z | u * ‖classRow θ a‖ < ‖feat_dot d z (classRow θ a)‖} := by
    intro z hz
    by_contra hcon
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_preimage, Set.mem_ofPred_eq, exists_prop, true_and, not_exists, not_lt] at hcon
    suffices h6 : ‖classRead d C z.1 θ‖ ≤ u * ‖θ‖ from absurd hz (not_lt.2 h6)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_classRead, mul_pow, norm_sq_classPar, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hcon a) 2
    rwa [feat_dot_apply, Real.norm_eq_abs, sq_abs, mul_pow] at h2
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun a _ => (measureReal_preimage_le P measurable_forgetLabel _).trans
    (hP.subG.subGaussianReading hC₁ (classRow θ a) u hu)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hM, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hexp (Real.exp_pos _).le (by linarith)

section data
variable {K b : ℕ}

/-- **The data matrix of the logits** has operator norm at most `2 C₁ √(2 C₀ + 2) √n` outside an event of probability at most
`8! / n⁸`. -/
theorem SubGFeatures.prob_stack_gt_le {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) {P : Measure (ClassSample d C)}
    [IsProbabilityMeasure P] (hP : SubGFeatures C₁ P) (hn : 0 < (K : ℝ) * b) (hd : (d : ℝ) ≤ C₀ * ((K : ℝ) * b)) :
    (sampleLaw K b P).real {x | ¬ ∀ θ : ClassPar d C,
        ∑ p, ‖classRead d C (x p).1 θ‖ ^ 2 ≤ stackConst C₀ C₁ ^ 2 * ((K : ℝ) * b) * ‖θ‖ ^ 2}
      ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 := by
  have : IsProbabilityMeasure (P.map (forgetLabel (d := d) (C := C))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_forgetLabel.aemeasurable).mpr inferInstance
  let g : (Pt K b → ClassSample d C) → (Pt K b → Smp d) := fun x p => forgetLabel (x p)
  have hg : Measurable g := measurable_pi_iff.2 fun p => measurable_forgetLabel.comp (measurable_pi_apply p)
  have hmap : (sampleLaw K b P).map g = sampleLaw K b (P.map forgetLabel) := by
    unfold sampleLaw
    exact Measure.pi_map_pi (μ := fun _ : Pt K b => P) (f := fun _ => forgetLabel) fun _ => measurable_forgetLabel.aemeasurable
  have h1 := hP.subG.prob_stack_gt_le (K := K) (b := b) hC₀ hC₁ hn hd
  rw [← hmap] at h1
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_preimage_le (sampleLaw K b P) hg _).trans h1)
  intro x hx h
  refine hx fun θ => ?_
  simp only [norm_sq_classRead]
  rw [Finset.sum_comm, norm_sq_classPar, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h3 := h (classRow θ a)
  simp only [feat_dot_apply, Real.norm_eq_abs, sq_abs] at h3
  exact h3

end data

theorem measurable_class_map {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (g : Fin C → X → Y) (hg : ∀ y, Continuous (g y)) :
    Measurable (Function.uncurry fun (z : ClassSample d C) (e : X) => g z.2 e) := by
  have h : Measurable (Function.uncurry g) := measurable_from_prod_countable_right fun y => (hg y).measurable
  exact h.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

/-- Training settings of the linear classifier: initial values, step sizes, sample weights (batches). None of them depends on the
data. -/
structure ClassSchedule (d C K b : ℕ) where
  init : Fin K → ClassPar d C
  lr : ℕ → ℝ
  wt : Fin K → ℕ → Pt K b → ℝ

variable {K b : ℕ}

/-- **Ridge-penalised softmax regression**: gradient descent on `L⁻¹ ∑_s wt_s ceLoss(y_s, (⟨θ_a, x_s⟩)_a) + (lam / 2) ‖θ‖²`, evaluated
by the multiclass Brier score. -/
noncomputable def softmaxHead (q : ClassSchedule d C K b) (lam : ℝ) : GDSpec (ClassSample d C) (ClassPar d C) (Logits C) K b where
  read z := classRead d C z.1
  grad z := softGrad z.2
  score z := softScore z.2
  init := q.init
  keep t := 1 - q.lr t * lam
  mom _ := 0
  lr := q.lr
  ext _ := 0
  wt := q.wt
  meas_read := measurable_classRead
  meas_grad := measurable_class_map softGrad fun y => (boundedC3_softGrad y).smooth.continuous
  meas_score := measurable_class_map softScore fun y => (boundedC3_softScore y).smooth.continuous

/-- **Every hypothesis of the general theorems except the lower bound of the true variance holds** for ridge-penalised softmax
regression on sub-Gaussian features, whatever the labels. -/
theorem softmaxHead_hypotheses (C : ℕ) (C₀ C₁ lam W : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hlam : 0 < lam) :
    ∃ A ϱ η₀ : ℝ, 0 < η₀ ∧
      ∀ (K b d : ℕ) (P : Measure (ClassSample d C)) [IsProbabilityMeasure P] (q : ClassSchedule d C K b) (T : ℕ), 2 ≤ K → 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → SubGFeatures C₁ P → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) →
        (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) →
          (softmaxHead q lam).StableTraining P T A ϱ (((C : ℝ) + 1) * max 2 (C₁ ^ 2)) (Nat.factorial 8 : ℝ) (max 1 (1 / lam)) C ∧
          (sampleLaw K b P).real {x | ¬ ∀ k, (softmaxHead q lam).StableSteps T (max 1 (1 / lam)) x k}
            ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 := by
  obtain ⟨A₀, hA0, hA₀⟩ := exists_softmax_bound C
  set A := max A₀ W with hA
  set ϱ := stackConst C₀ C₁ with hϱ
  have hstep : 0 < lam + 2 * A ^ 2 * ϱ ^ 2 := by positivity
  refine ⟨A, ϱ, (lam + 2 * A ^ 2 * ϱ ^ 2)⁻¹, inv_pos.2 hstep, ?_⟩
  intro K b d P _ q T hK hb hd hP hlr hwt
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hplain : (softmaxHead q lam).PlainGD A :=
    { mom_zero := fun _ => rfl
      ext_zero := fun _ => rfl
      lr_nonneg := fun t => (hlr t).1
      wt_le := fun k t s => by
        show |q.wt k t s| ≤ _
        rw [abs_of_nonneg (hwt k t s).1]; exact (hwt k t s).2.trans (le_max_right _ _)
      grad_smooth := fun z => (boundedC3_softGrad z.2).smooth
      grad_le := fun z e i hi => (hA₀ z.2 e i hi).1.trans (le_max_left _ _)
      score_smooth := fun z => (boundedC3_softScore z.2).smooth
      score_le := fun z e i hi => (hA₀ z.2 e i hi).2.trans (le_max_left _ _) }
  have hcd : (softmaxHead q lam).ConvexDecay T A ϱ lam :=
    { lam_pos := hlam
      keep_eq := fun _ _ => rfl
      wt_nonneg := fun k t s => (hwt k t s).1
      symm := fun z e u v => by
        show (inner ℝ (fderiv ℝ (softGrad z.2) e u) v : ℝ) = inner ℝ u (fderiv ℝ (softGrad z.2) e v)
        rw [fderiv_softGrad]; exact softDeriv_symm _ u v
      psd := fun z e u => by
        have : Nonempty (Fin C) := ⟨z.2⟩
        show 0 ≤ (inner ℝ (fderiv ℝ (softGrad z.2) e u) u : ℝ)
        rw [fderiv_softGrad]; exact softDeriv_psd (softProb_nonneg e) (sum_softProb e) u
      step := fun t _ => by
        have := mul_le_mul_of_nonneg_right (hlr t).2 hstep.le
        rwa [inv_mul_cancel₀ hstep.ne'] at this }
  have hst : (sampleLaw K b P).real {x | ¬ (softmaxHead q lam).BoundedStack ϱ x} ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 :=
    hP.prob_stack_gt_le hC₀ hC₁ hn hd
  have hsub : {x : Pt K b → ClassSample d C | ¬ ∀ k, (softmaxHead q lam).StableSteps T (max 1 (1 / lam)) x k}
      ⊆ {x | ¬ (softmaxHead q lam).BoundedStack ϱ x} := fun x hx hx' => hx fun k => hcd.stableSteps hplain hK hx' k
  exact ⟨hcd.stableTraining hplain hK (by simp) (hP.subGaussianReading hC₁) hst, (measureReal_mono hsub).trans hst⟩

/-- **Softmax regression with a ridge penalty: coverage for any number of steps and any law with sub-Gaussian features.** `n = K b`
samples; features in dimension `d ≤ C₀ n`; any joint law of features and labels; any initial value, any step sizes in `[0, η₀]`,
any nonnegative sample weights at most `W`, weight decay `lam > 0`. If the true variance is at least `c₀`, the intervals with
retraining and without retraining have coverage error at most `M (log (e n (T + 1)))¹² / √n`. -/
theorem softmax_head_interval (K : ℕ) (hK : 2 ≤ K) (C : ℕ) (C₀ C₁ lam W c₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hlam : 0 < lam)
    (hc₀ : 0 < c₀) : ∃ M η₀ : ℝ, 0 ≤ M ∧ 0 < η₀ ∧
      ∀ (b d : ℕ) (P : Measure (ClassSample d C)) [IsProbabilityMeasure P] (q : ClassSchedule d C K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → SubGFeatures C₁ P → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) →
        (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) → c₀ ≤ ((softmaxHead q lam).toCV T).s2 P → ∀ z α : ℝ, IsTwoSided z α →
          |((softmaxHead q lam).toCV T).cover P z - (1 - α)|
              ≤ M * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) ∧
            |(sampleLaw K b P).real
                {x | |√((K : ℝ) * b) * (((softmaxHead q lam).toCV T).Rhat x - ((softmaxHead q lam).toCV T).Rbar P x)|
                  ≤ z * √((softmaxHead q lam).tangentVhat T x)} - (1 - α)|
              ≤ M * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨A, ϱ, η₀, hη, H₁⟩ := softmaxHead_hypotheses C C₀ C₁ lam W hC₀ hC₁ hlam
  obtain ⟨M₁, hM₁, H₂⟩ := stable_training_interval.{0, 0, 0} K hK A ϱ (((C : ℝ) + 1) * max 2 (C₁ ^ 2)) (Nat.factorial 8 : ℝ) c₀ C hc₀
  obtain ⟨M₂, hM₂, H₃⟩ := stable_training_interval_without_retraining.{0, 0, 0} K hK A ϱ (((C : ℝ) + 1) * max 2 (C₁ ^ 2))
    (Nat.factorial 8 : ℝ) c₀ C hc₀
  refine ⟨(M₁ + M₂) * max 1 (1 / lam) ^ 44, η₀, by positivity, hη, ?_⟩
  intro b d P _ q T hb hd hP hlr hwt hs2 z α hz
  obtain ⟨hS, -⟩ := H₁ K b d P q T hK hb hd hP hlr hwt
  have hlog := zero_le_one.trans (one_le_log_size hK hb T).1
  have e : ∀ M', M' ≤ M₁ + M₂ → M' * max 1 (1 / lam) ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b)
      ≤ (M₁ + M₂) * max 1 (1 / lam) ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := fun M' h => by
    gcongr
  exact ⟨(H₂ (ClassSample d C) (ClassPar d C) (Logits C) P b (softmaxHead q lam) T _ hb hS hs2 z α hz).trans (e M₁ (by linarith)),
    (H₃ (ClassSample d C) (ClassPar d C) (Logits C) P b (softmaxHead q lam) T _ hb hS hs2 z α hz).trans (e M₂ (by linarith))⟩

/-- **The same with one forward and one reverse linear pass per fold**: a single round of `h ≈ n^{1/3}` signed sources per fold. -/
theorem softmax_head_one_round_interval (K : ℕ) (hK : 2 ≤ K) (C : ℕ) (C₀ C₁ lam W c₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hlam : 0 < lam) (hc₀ : 0 < c₀) : ∃ M η₀ : ℝ, 0 ≤ M ∧ 0 < η₀ ∧
      ∀ (b d : ℕ) (P : Measure (ClassSample d C)) [IsProbabilityMeasure P] (q : ClassSchedule d C K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → SubGFeatures C₁ P → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) →
        (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) → c₀ ≤ ((softmaxHead q lam).toCV T).s2 P →
        ∀ h : ℕ, ((K : ℝ) * b) ^ ((1 : ℝ) / 3) ≤ h → (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ ((1 : ℝ) / 3) → h ≤ b →
        ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b P).prod (Round.lawR K b h 1)).real
              {p | |√((K : ℝ) * b) * (((softmaxHead q lam).toCV T).Rhat p.1 - ((softmaxHead q lam).toCV T).Rbar P p.1)|
                ≤ z * √((softmaxHead q lam).twoPassVhat T h p.1 p.2)} - (1 - α)|
            ≤ M * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((K : ℝ) * b) ^ ((1 : ℝ) / 3) := by
  obtain ⟨A, ϱ, η₀, hη, H₁⟩ := softmaxHead_hypotheses C C₀ C₁ lam W hC₀ hC₁ hlam
  obtain ⟨M, hM, H₂⟩ := stable_training_one_round_interval.{0, 0, 0} K hK A ϱ (((C : ℝ) + 1) * max 2 (C₁ ^ 2)) (Nat.factorial 8 : ℝ)
    c₀ C hc₀
  refine ⟨M * max 1 (1 / lam) ^ 88, η₀, by positivity, hη, ?_⟩
  intro b d P _ q T hb hd hP hlr hwt hs2 h h1 h2 hhb z α hz
  obtain ⟨hS, hst⟩ := H₁ K b d P q T hK hb hd hP hlr hwt
  exact H₂ (ClassSample d C) (ClassPar d C) (Logits C) P b (softmaxHead q lam) T _ hb hS hst hs2 h h1 h2 hhb z α hz

/-- **The same example: the intervals have the right width**, for any number of steps, with and without retraining. -/
theorem softmax_head_width (K : ℕ) (hK : 2 ≤ K) (C : ℕ) (C₀ C₁ lam W c₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hlam : 0 < lam)
    (hc₀ : 0 < c₀) : ∃ M η₀ : ℝ, 0 ≤ M ∧ 0 < η₀ ∧
      ∀ (b d : ℕ) (P : Measure (ClassSample d C)) [IsProbabilityMeasure P] (q : ClassSchedule d C K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → SubGFeatures C₁ P → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) →
        (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) → c₀ ≤ ((softmaxHead q lam).toCV T).s2 P → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          (sampleLaw K b P).real
              {x | ¬ |√(((softmaxHead q lam).toCV T).Vhat x) - √(((softmaxHead q lam).toCV T).s2 P)|
                ≤ ε * √(((softmaxHead q lam).toCV T).s2 P)}
              ≤ M * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / (ε ^ 2 * ((K : ℝ) * b)) ∧
            (sampleLaw K b P).real
              {x | ¬ |√((softmaxHead q lam).tangentVhat T x) - √(((softmaxHead q lam).toCV T).s2 P)|
                ≤ ε * √(((softmaxHead q lam).toCV T).s2 P)}
              ≤ M * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / (ε ^ 2 * ((K : ℝ) * b)) := by
  obtain ⟨A, ϱ, η₀, hη, H₁⟩ := softmaxHead_hypotheses C C₀ C₁ lam W hC₀ hC₁ hlam
  obtain ⟨M, hM, H₂⟩ := stable_training_width.{0, 0, 0} K hK A ϱ (((C : ℝ) + 1) * max 2 (C₁ ^ 2)) (Nat.factorial 8 : ℝ) c₀ C hc₀
  refine ⟨M * max 1 (1 / lam) ^ 44, η₀, by positivity, hη, ?_⟩
  intro b d P _ q T hb hd hP hlr hwt hs2 ε hε hε1
  obtain ⟨hS, -⟩ := H₁ K b d P q T hK hb hd hP hlr hwt
  exact H₂ (ClassSample d C) (ClassPar d C) (Logits C) P b (softmaxHead q lam) T _ hb hS hs2 ε hε hε1

end CVNet
