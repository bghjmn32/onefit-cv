import CVNet.StableTraining.ConvexTraining
import CVNet.DataMoments.EpsilonNet
import CVNet.NetDef
/-! # Ridge-penalised logistic regression on frozen features: the training rule

A linear head is fitted to frozen features by gradient descent on the logistic loss with weight decay
`lam`. It is evaluated by a cost-weighted Brier score, in which an error on a positive counts `cost`
times an error on a negative. The rule satisfies the smoothness and convexity hypotheses of the general
theorem. -/

open MeasureTheory ProbabilityTheory Finset Module
open scoped ENNReal

namespace CVNet

section smooth

/-- Derivatives of a polynomial in the sigmoid are polynomials in the sigmoid. -/
theorem iteratedDeriv_poly_sigmoid (q : Polynomial ℝ) (n : ℕ) :
    ∃ p : Polynomial ℝ, iteratedDeriv n (fun x => q.eval (Real.sigmoid x)) = fun x => p.eval (Real.sigmoid x) := by
  induction n with
  | zero => exact ⟨q, by simp [iteratedDeriv_zero]⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Polynomial.derivative p * (Polynomial.X * (1 - Polynomial.X)), ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext x
    have h : HasDerivAt (fun x => p.eval (Real.sigmoid x))
        ((Polynomial.derivative p).eval (Real.sigmoid x) * (Real.sigmoid x * (1 - Real.sigmoid x))) x :=
      (p.hasDerivAt (Real.sigmoid x)).comp x (Real.hasDerivAt_sigmoid x)
    rw [h.deriv]
    simp

theorem contDiff_poly_sigmoid (q : Polynomial ℝ) : ContDiff ℝ 3 fun x => q.eval (Real.sigmoid x) := by
  have h := Polynomial.contDiff_aeval (𝕜 := ℝ) q 3
  simp only [Polynomial.coe_aeval_eq_eval] at h
  exact h.comp (contDiff_sigmoid.of_le le_top)

/-- Derivatives up to order three of a polynomial in the sigmoid are bounded. -/
theorem exists_bound_poly_sigmoid (q : Polynomial ℝ) :
    ∃ C : ℝ, ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i (fun x => q.eval (Real.sigmoid x)) x‖ ≤ C := by
  have h : ∀ i : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i (fun x => q.eval (Real.sigmoid x)) x‖ ≤ C := by
    intro i
    obtain ⟨p, hp⟩ := iteratedDeriv_poly_sigmoid q i
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn p.continuous.continuousOn
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp]
    exact hC _ ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
  choose C hC using h
  refine ⟨∑ i ∈ range 4, |C i|, fun i hi x => (hC i x).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))

/-- Gradient of the logistic loss with respect to the logit: `σ(e) - y`. -/
noncomputable def logisGrad (y : Bool) (e : ℝ) : ℝ := Real.sigmoid e - lab y

/-- It is the derivative of the logistic loss `log (1 + exp e) - y e`. -/
theorem hasDerivAt_logisHead (y : Bool) (e : ℝ) : HasDerivAt (logis y) (logisGrad y e) e := by
  have h : HasDerivAt (logis y) (Real.sigmoid e - lab y * 1) e :=
    (tg_hasDerivAt_softplus e).sub ((hasDerivAt_id e).const_mul (lab y))
  rwa [mul_one] at h

/-- Cost-weighted Brier score: squared error of the predicted probability; errors on the label `1` are
multiplied by `cost`. For `cost = 1` it is the Brier score. -/
noncomputable def costBrier (cost : ℝ) (y : Bool) (e : ℝ) : ℝ :=
  (if y then cost else 1) * (Real.sigmoid e - lab y) ^ 2

theorem costBrier_one (y : Bool) : costBrier 1 y = brier y := by
  funext e; simp [costBrier, brier, Real.sigmoid_def]

theorem logisGrad_eq_poly (y : Bool) :
    logisGrad y = fun e => (Polynomial.X - Polynomial.C (lab y)).eval (Real.sigmoid e) := by
  funext e; simp [logisGrad]

theorem costBrier_eq_poly (cost : ℝ) (y : Bool) :
    costBrier cost y = fun e => (Polynomial.C (if y then cost else 1) * (Polynomial.X - Polynomial.C (lab y)) ^ 2).eval (Real.sigmoid e) := by
  funext e; simp [costBrier]

/-- One constant bounds the derivatives up to order three of the training gradients and of the scores. -/
theorem exists_logistic_bound (cost : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (y : Bool) (e : ℝ), ∀ i ≤ 3,
    ‖iteratedFDeriv ℝ i (logisGrad y) e‖ ≤ A ∧ ‖iteratedFDeriv ℝ i (costBrier cost y) e‖ ≤ A := by
  choose C hC using fun y : Bool => exists_bound_poly_sigmoid (Polynomial.X - Polynomial.C (lab y))
  choose D hD using fun y : Bool =>
    exists_bound_poly_sigmoid (Polynomial.C (if y then cost else 1) * (Polynomial.X - Polynomial.C (lab y)) ^ 2)
  have h : ∀ y, |C y| ≤ |C true| + |C false| ∧ |D y| ≤ |D true| + |D false| := by
    intro y
    cases y <;> constructor <;> simp
  refine ⟨|C true| + |C false| + (|D true| + |D false|), by positivity, fun y e i hi => ⟨?_, ?_⟩⟩
  · rw [logisGrad_eq_poly]
    have h1 := (hC y i hi e).trans ((le_abs_self _).trans (h y).1)
    have h2 : 0 ≤ |D true| + |D false| := by positivity
    linarith
  · rw [costBrier_eq_poly]
    have h1 := (hD y i hi e).trans ((le_abs_self _).trans (h y).2)
    have h2 : 0 ≤ |C true| + |C false| := by positivity
    linarith

end smooth

/-- Training settings of a linear head: initial values, step sizes, sample weights (batches). None of
them depends on the data. -/
structure HeadSchedule (d K b : ℕ) where
  init : Fin K → EuclideanSpace ℝ (Fin d)
  lr : ℕ → ℝ
  wt : Fin K → ℕ → Pt K b → ℝ

section head
variable {d K b : ℕ}

theorem measurable_label_fun (g : Bool → ℝ → ℝ) (hg : ∀ y, Continuous (g y)) :
    Measurable (Function.uncurry fun (z : Smp d) (e : ℝ) => g z.2 e) := by
  have h : Measurable (Function.uncurry g) := measurable_from_prod_countable_right fun y => (hg y).measurable
  exact h.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem continuous_logisGrad (y : Bool) : Continuous (logisGrad y) := by
  rw [logisGrad_eq_poly]; exact (contDiff_poly_sigmoid _).continuous

theorem continuous_costBrier (cost : ℝ) (y : Bool) : Continuous (costBrier cost y) := by
  rw [costBrier_eq_poly]; exact (contDiff_poly_sigmoid _).continuous

/-- **Ridge-penalised logistic regression head**: gradient descent on
`L⁻¹ ∑_s wt_s logis(y_s, ⟨x_s, θ⟩) + (lam / 2) ‖θ‖²`, evaluated by the cost-weighted Brier score. -/
noncomputable def logisticHead (q : HeadSchedule d K b) (lam cost : ℝ) : GDSpec (Smp d) (EuclideanSpace ℝ (Fin d)) ℝ K b where
  read := feat_dot d
  grad z := logisGrad z.2
  score z := costBrier cost z.2
  init := q.init
  keep t := 1 - q.lr t * lam
  mom _ := 0
  lr := q.lr
  ext _ := 0
  wt := q.wt
  meas_read u := by simp only [feat_dot_apply]; exact feat_meas_inner u
  meas_grad := measurable_label_fun logisGrad continuous_logisGrad
  meas_score := measurable_label_fun (costBrier cost) (continuous_costBrier cost)

variable {q : HeadSchedule d K b} {lam cost : ℝ}

theorem logisticHead_plainGD {A₀ W : ℝ} (hA₀ : ∀ (y : Bool) (e : ℝ), ∀ i ≤ 3,
      ‖iteratedFDeriv ℝ i (logisGrad y) e‖ ≤ A₀ ∧ ‖iteratedFDeriv ℝ i (costBrier cost y) e‖ ≤ A₀)
    (hlr : ∀ t, 0 ≤ q.lr t) (hwt : ∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) :
    (logisticHead q lam cost).PlainGD (max A₀ W) where
  mom_zero _ := rfl
  ext_zero _ := rfl
  lr_nonneg := hlr
  wt_le k t s := by
    show |q.wt k t s| ≤ _
    rw [abs_of_nonneg (hwt k t s).1]; exact (hwt k t s).2.trans (le_max_right _ _)
  grad_smooth z := by
    show ContDiff ℝ 3 (logisGrad z.2)
    rw [logisGrad_eq_poly]; exact contDiff_poly_sigmoid _
  grad_le z e i hi := (hA₀ z.2 e i hi).1.trans (le_max_left _ _)
  score_smooth z := by
    show ContDiff ℝ 3 (costBrier cost z.2)
    rw [costBrier_eq_poly]; exact contDiff_poly_sigmoid _
  score_le z e i hi := (hA₀ z.2 e i hi).2.trans (le_max_left _ _)

theorem fderiv_logisGrad (y : Bool) (e u : ℝ) :
    fderiv ℝ (logisGrad y) e u = u * (Real.sigmoid e * (1 - Real.sigmoid e)) := by
  have h : HasDerivAt (logisGrad y) (Real.sigmoid e * (1 - Real.sigmoid e)) e :=
    (Real.hasDerivAt_sigmoid e).sub_const (lab y)
  rw [h.hasFDerivAt.fderiv]
  simp

theorem logisticHead_convexDecay {T : ℕ} {A ϱ : ℝ} (hlam : 0 < lam) (hlr : ∀ t, q.lr t * (lam + 2 * A ^ 2 * ϱ ^ 2) ≤ 1)
    (hwt : ∀ k t s, 0 ≤ q.wt k t s) : (logisticHead q lam cost).ConvexDecay T A ϱ lam where
  lam_pos := hlam
  keep_eq _ _ := rfl
  wt_nonneg := hwt
  symm z e u v := by
    show (inner ℝ (fderiv ℝ (logisGrad z.2) e u) v : ℝ) = inner ℝ u (fderiv ℝ (logisGrad z.2) e v)
    rw [fderiv_logisGrad, fderiv_logisGrad]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  psd z e u := by
    show 0 ≤ (inner ℝ (fderiv ℝ (logisGrad z.2) e u) u : ℝ)
    rw [fderiv_logisGrad]
    simp only [RCLike.inner_apply, conj_trivial]
    have h1 := Real.sigmoid_nonneg e
    have h2 := Real.sigmoid_le_one e
    have h3 : 0 ≤ Real.sigmoid e * (1 - Real.sigmoid e) := mul_nonneg h1 (by linarith)
    nlinarith [mul_nonneg h3 (mul_self_nonneg u)]
  step t _ := hlr t

end head

end CVNet
