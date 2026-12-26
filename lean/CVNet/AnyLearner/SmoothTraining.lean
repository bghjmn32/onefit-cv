import CVNet.AnyLearner.PointwiseStable
/-! # Any smooth model trained by finitely many large-batch steps

The parameter lives in an arbitrary separable normed space. At step `t` it moves by a weighted sum, over the
training points, of a per-example update `update t θ z` (for gradient descent: minus the step size times the gradient
of the loss at `z`), with weights of order `1 / n`. On a ball around the initial point that the iterates cannot leave,
the updates and the scores are bounded and smooth. Nothing else is required: neither a linear readout nor a bound on
the dimension. The deletion differences of first and second order are then at most `c / n` and `c / n²`, where `c` is an
explicit function of the smoothness constants and of the number of steps, so the interface holds with `ℓ = c √log(e n)`.

The constants are fixed before the space. They must not grow with the dimension, which holds for features of bounded
norm. If the features have norm of order `√n`, as in a proportional design with `d` of order `n`, one deletion moves a
loss by order `1 / √n`, and the general interface has to be used instead. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v

/-- `T` large-batch steps from a fixed initial point, and a score. `w / n` bounds the weight of a training point at a
step, `g` the per-example updates, `β` and `γ` their first and second differences; `A₀, L₁, L₂` do the same for the
scores. All bounds are required on the ball of radius `T w g` around the initial point only. -/
structure SmoothTraining (E : Type v) (Z : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace Z] (K b T : ℕ) (w g β γ A₀ L₁ L₂ : ℝ) where
  init : E
  /-- weight of training point `p` at step `t` in the model of fold `k` -/
  weight : ℕ → Fin K → Pt K b → ℝ
  update : ℕ → E → Z → E
  score : E → Z → ℝ
  measurable_update : ∀ t, Measurable fun q : E × Z => update t q.1 q.2
  measurable_score : Measurable fun q : E × Z => score q.1 q.2
  weight_le : ∀ t k p, |weight t k p| ≤ w / ((K : ℝ) * b)
  update_le : ∀ t, ∀ θ ∈ Metric.closedBall init (T * (w * g)), ∀ z, ‖update t θ z‖ ≤ g
  update_lip : ∀ t, ∀ θ₁ ∈ Metric.closedBall init (T * (w * g)), ∀ θ₂ ∈ Metric.closedBall init (T * (w * g)), ∀ z,
    ‖update t θ₁ z - update t θ₂ z‖ ≤ β * ‖θ₁ - θ₂‖
  update_second : ∀ t, ∀ θ₁ ∈ Metric.closedBall init (T * (w * g)), ∀ θ₂ ∈ Metric.closedBall init (T * (w * g)),
    ∀ θ₃ ∈ Metric.closedBall init (T * (w * g)), ∀ θ₄ ∈ Metric.closedBall init (T * (w * g)), ∀ z,
    ‖update t θ₁ z - update t θ₂ z - update t θ₃ z + update t θ₄ z‖
      ≤ β * ‖θ₁ - θ₂ - θ₃ + θ₄‖ + γ * (‖θ₁ - θ₂‖ + ‖θ₃ - θ₄‖) * ‖θ₂ - θ₄‖
  score_le : ∀ θ ∈ Metric.closedBall init (T * (w * g)), ∀ ζ, |score θ ζ| ≤ A₀
  score_lip : ∀ θ₁ ∈ Metric.closedBall init (T * (w * g)), ∀ θ₂ ∈ Metric.closedBall init (T * (w * g)), ∀ ζ,
    |score θ₁ ζ - score θ₂ ζ| ≤ L₁ * ‖θ₁ - θ₂‖
  score_second : ∀ θ₁ ∈ Metric.closedBall init (T * (w * g)), ∀ θ₂ ∈ Metric.closedBall init (T * (w * g)),
    ∀ θ₃ ∈ Metric.closedBall init (T * (w * g)), ∀ θ₄ ∈ Metric.closedBall init (T * (w * g)), ∀ ζ,
    |score θ₁ ζ - score θ₂ ζ - score θ₃ ζ + score θ₄ ζ|
      ≤ L₁ * ‖θ₁ - θ₂ - θ₃ + θ₄‖ + L₂ * (‖θ₁ - θ₂‖ + ‖θ₃ - θ₄‖) * ‖θ₂ - θ₄‖

/-- **A bounded and Lipschitz derivative gives the second-difference bound** required of updates and scores. -/
theorem norm_second_difference_le {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F} {D : Set E} (hD : Convex ℝ D)
    {β γ : ℝ} (hγ : 0 ≤ γ) (hf : ∀ θ ∈ D, HasFDerivAt f (f' θ) θ) (hβ : ∀ θ ∈ D, ‖f' θ‖ ≤ β)
    (hL : ∀ θ ∈ D, ∀ θ' ∈ D, ‖f' θ - f' θ'‖ ≤ γ * ‖θ - θ'‖) {a b c d : E} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (hd : d ∈ D) :
    ‖f a - f b - f c + f d‖ ≤ β * ‖a - b - c + d‖ + γ * (‖a - b‖ + ‖c - d‖) * ‖b - d‖ := by
  set p : ℝ → E := fun s => c + s • (a - c) with hp
  set q : ℝ → E := fun s => d + s • (b - d) with hq
  have mem : ∀ {u v : E}, u ∈ D → v ∈ D → ∀ s ∈ Set.Icc (0 : ℝ) 1, v + s • (u - v) ∈ D := fun hu hv s hs =>
    hD.add_smul_sub_mem hv hu hs
  have dp : ∀ (u v : E) (s : ℝ), HasDerivAt (fun s : ℝ => v + s • (u - v)) (u - v) s := by
    intro u v s
    simpa using ((hasDerivAt_id s).smul_const (u - v)).const_add v
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => f (p s) - f (q s))
      (f' (p s) (a - c) - f' (q s) (b - d)) (Set.Icc 0 1) s := fun s hs =>
    (((hf _ (mem ha hc s hs)).comp_hasDerivAt s (dp a c s)).sub
      ((hf _ (mem hb hd s hs)).comp_hasDerivAt s (dp b d s))).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖f' (p s) (a - c) - f' (q s) (b - d)‖
      ≤ β * ‖a - b - c + d‖ + γ * (‖a - b‖ + ‖c - d‖) * ‖b - d‖ := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have e1 : f' (p s) (a - c) - f' (q s) (b - d) = f' (p s) (a - b - c + d) + (f' (p s) - f' (q s)) (b - d) := by
      have e0 : (f' (p s) - f' (q s)) (b - d) = f' (p s) (b - d) - f' (q s) (b - d) := rfl
      rw [e0, show a - b - c + d = (a - c) - (b - d) by abel, map_sub (f' (p s)) (a - c) (b - d)]; abel
    have e2 : p s - q s = (1 - s) • (c - d) + s • (a - b) := by
      simp only [hp, hq, sub_smul, one_smul, smul_sub]; abel
    have h1 : ‖p s - q s‖ ≤ ‖a - b‖ + ‖c - d‖ := by
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - s), Real.norm_of_nonneg hs.1]
      nlinarith [norm_nonneg (a - b), norm_nonneg (c - d), hs.1, hs.2.le]
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((f' (p s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hβ _ (mem ha hc s hs')) (norm_nonneg _))
    · refine ((f' (p s) - f' (q s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (hL _ (mem ha hc s hs') _ (mem hb hd s hs')).trans (mul_le_mul_of_nonneg_left h1 hγ)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbound
  have e : f a - f b - f c + f d = (f (p 1) - f (q 1)) - (f (p 0) - f (q 0)) := by
    simp only [hp, hq, one_smul, zero_smul, add_zero, add_sub_cancel]; abel
  rw [e]; exact h

/-- **Smooth training from derivatives.** It is enough that, on the ball, the per-example updates and the scores have
derivatives that are bounded (by `β` and `L₁`) and Lipschitz (with constants `γ` and `L₂`). For gradient descent
`dU` is minus the step size times the Hessian of the per-example loss, so `β` bounds the Hessian and `γ` its Lipschitz
constant, both times the step size. -/
def SmoothTraining.ofDeriv {E : Type v} {Z : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace Z] {K b T : ℕ} {w g β γ A₀ L₁ L₂ : ℝ} (hγ : 0 ≤ γ) (hL₂ : 0 ≤ L₂) (init : E)
    (weight : ℕ → Fin K → Pt K b → ℝ) (update : ℕ → E → Z → E) (score : E → Z → ℝ) (dU : ℕ → E → Z → E →L[ℝ] E)
    (dS : E → Z → E →L[ℝ] ℝ) (measurable_update : ∀ t, Measurable fun q : E × Z => update t q.1 q.2)
    (measurable_score : Measurable fun q : E × Z => score q.1 q.2)
    (weight_le : ∀ t k p, |weight t k p| ≤ w / ((K : ℝ) * b))
    (update_le : ∀ t, ∀ θ ∈ Metric.closedBall init (T * (w * g)), ∀ z, ‖update t θ z‖ ≤ g)
    (score_le : ∀ θ ∈ Metric.closedBall init (T * (w * g)), ∀ ζ, |score θ ζ| ≤ A₀)
    (hU : ∀ t, ∀ θ ∈ Metric.closedBall init (T * (w * g)), ∀ z, HasFDerivAt (fun θ => update t θ z) (dU t θ z) θ)
    (hUβ : ∀ t, ∀ θ ∈ Metric.closedBall init (T * (w * g)), ∀ z, ‖dU t θ z‖ ≤ β)
    (hUγ : ∀ t, ∀ θ ∈ Metric.closedBall init (T * (w * g)), ∀ θ' ∈ Metric.closedBall init (T * (w * g)), ∀ z,
      ‖dU t θ z - dU t θ' z‖ ≤ γ * ‖θ - θ'‖)
    (hS : ∀ θ ∈ Metric.closedBall init (T * (w * g)), ∀ ζ, HasFDerivAt (fun θ => score θ ζ) (dS θ ζ) θ)
    (hS₁ : ∀ θ ∈ Metric.closedBall init (T * (w * g)), ∀ ζ, ‖dS θ ζ‖ ≤ L₁)
    (hS₂ : ∀ θ ∈ Metric.closedBall init (T * (w * g)), ∀ θ' ∈ Metric.closedBall init (T * (w * g)), ∀ ζ,
      ‖dS θ ζ - dS θ' ζ‖ ≤ L₂ * ‖θ - θ'‖) :
    SmoothTraining E Z K b T w g β γ A₀ L₁ L₂ where
  init := init
  weight := weight
  update := update
  score := score
  measurable_update := measurable_update
  measurable_score := measurable_score
  weight_le := weight_le
  update_le := update_le
  update_lip t θ₁ h₁ θ₂ h₂ z := (convex_closedBall init (T * (w * g))).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun θ hθ => (hU t θ hθ z).hasFDerivWithinAt) (fun θ hθ => hUβ t θ hθ z) h₂ h₁
  update_second t θ₁ h₁ θ₂ h₂ θ₃ h₃ θ₄ h₄ z := norm_second_difference_le (convex_closedBall init (T * (w * g))) hγ
    (fun θ hθ => hU t θ hθ z) (fun θ hθ => hUβ t θ hθ z) (fun θ hθ θ' hθ' => hUγ t θ hθ θ' hθ' z) h₁ h₂ h₃ h₄
  score_le := score_le
  score_lip θ₁ h₁ θ₂ h₂ ζ := by
    rw [← Real.norm_eq_abs]
    exact (convex_closedBall init (T * (w * g))).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun θ hθ => (hS θ hθ ζ).hasFDerivWithinAt) (fun θ hθ => hS₁ θ hθ ζ) h₂ h₁
  score_second θ₁ h₁ θ₂ h₂ θ₃ h₃ θ₄ h₄ ζ := by
    rw [← Real.norm_eq_abs]
    exact norm_second_difference_le (convex_closedBall init (T * (w * g))) hL₂
      (fun θ hθ => hS θ hθ ζ) (fun θ hθ => hS₁ θ hθ ζ) (fun θ hθ θ' hθ' => hS₂ θ hθ θ' hθ' ζ) h₁ h₂ h₃ h₄

namespace SmoothTraining
variable {E : Type v} {Z : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace Z] {K b T : ℕ} {w g β γ A₀ L₁ L₂ : ℝ}

/-- The training points of fold `k` when the points of `B` are deleted. -/
def trainSet (k : Fin K) (B : Finset (Pt K b)) : Finset (Pt K b) := univ.filter fun p => p.1 ≠ k ∧ p ∉ B

theorem trainSet_insert (k : Fin K) (B : Finset (Pt K b)) (j : Pt K b) :
    trainSet k (insert j B) = (trainSet k B).erase j := by
  ext p; simp only [trainSet, mem_filter, mem_univ, true_and, mem_erase, mem_insert]; tauto

variable (S : SmoothTraining E Z K b T w g β γ A₀ L₁ L₂)

/-- The iterates of the model of fold `k` when the points of `B` are deleted. The weights are not renormalized. -/
noncomputable def traj (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) : ℕ → E
  | 0 => S.init
  | t + 1 => traj x k B t + ∑ p ∈ trainSet k B, S.weight t k p • S.update t (traj x k B t) (x p)

theorem traj_congr (k : Fin K) (B B' : Finset (Pt K b)) (x x' : Pt K b → Z)
    (hB : ∀ p : Pt K b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) (hx : ∀ p : Pt K b, p.1 ≠ k → p ∉ B → x p = x' p) (t : ℕ) :
    S.traj x k B t = S.traj x' k B' t := by
  have e : trainSet k B = trainSet k B' := by
    refine Finset.filter_congr fun p _ => ?_
    constructor
    · exact fun hp => ⟨hp.1, fun hq => hp.2 ((hB p hp.1).mpr hq)⟩
    · exact fun hp => ⟨hp.1, fun hq => hp.2 ((hB p hp.1).mp hq)⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [traj]
    rw [ih, ← e]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [trainSet, mem_filter, mem_univ, true_and] at hp
    rw [hx p hp.1 hp.2]

theorem measurable_traj [BorelSpace E] [SecondCountableTopology E] (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    Measurable fun x => S.traj x k B t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [traj]
    refine ih.add (Finset.measurable_sum _ fun p _ => ?_)
    exact ((S.measurable_update t).comp (ih.prodMk (measurable_pi_apply p))).const_smul _

/-- `K`-fold cross-validation of the training rule. -/
noncomputable def learner [BorelSpace E] [SecondCountableTopology E] : CVArray Z K b where
  φ x k B ζ := S.score (S.traj x k B T) ζ
  reads k B B' x x' hB hx := by
    funext ζ
    rw [S.traj_congr k B B' x x' hB hx T]
  meas k B := S.measurable_score.comp (((S.measurable_traj k B T).comp measurable_fst).prodMk measurable_snd)

include S in
/-- A weighted sum over training points. -/
theorem norm_weighted_sum_le (hn : 0 < (K : ℝ) * b) (hw : 0 ≤ w) (t : ℕ) (k : Fin K) (s : Finset (Pt K b))
    (f : Pt K b → E) {V : ℝ} (hV : 0 ≤ V) (h : ∀ p ∈ s, ‖f p‖ ≤ V) :
    ‖∑ p ∈ s, S.weight t k p • f p‖ ≤ w * V := by
  have h1 : ∀ p ∈ s, ‖S.weight t k p • f p‖ ≤ w / ((K : ℝ) * b) * V := fun p hp => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (S.weight_le t k p) (h p hp) (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
  rw [nsmul_eq_mul]
  have h2 : (s.card : ℝ) ≤ (K : ℝ) * b := by
    have h3 : (s.card : ℝ) ≤ (Fintype.card (Pt K b) : ℝ) := by exact_mod_cast Finset.card_le_univ s
    rwa [NormalApprox.card_pt] at h3
  calc (s.card : ℝ) * (w / ((K : ℝ) * b) * V) ≤ ((K : ℝ) * b) * (w / ((K : ℝ) * b) * V) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = w * V := by
        have hn' := hn.ne'
        generalize (K : ℝ) * b = n at hn' ⊢
        field_simp

/-- The iterates stay in the ball. -/
theorem traj_mem (hn : 0 < (K : ℝ) * b) (hw : 0 ≤ w) (hg : 0 ≤ g) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b))
    {t : ℕ} (ht : t ≤ T) : S.traj x k B t ∈ Metric.closedBall S.init (T * (w * g)) := by
  have hwg : 0 ≤ w * g := mul_nonneg hw hg
  have key : ∀ t ≤ T, ‖S.traj x k B t - S.init‖ ≤ t * (w * g) := by
    intro t
    induction t with
    | zero => intro _; simp [traj]
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have hmem : S.traj x k B t ∈ Metric.closedBall S.init (T * (w * g)) := by
        rw [mem_closedBall_iff_norm]
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ hwg)
        exact_mod_cast (by omega : t ≤ T)
      have h2 := S.norm_weighted_sum_le hn hw t k (trainSet k B) (fun p => S.update t (S.traj x k B t) (x p)) hg
        fun p _ => S.update_le t _ hmem (x p)
      simp only [traj]
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
      push_cast; ring
  rw [mem_closedBall_iff_norm]
  refine (key t ht).trans (mul_le_mul_of_nonneg_right ?_ hwg)
  exact_mod_cast ht

/-- Growth of the first-order deletion differences, in units of `1 / n`. -/
noncomputable def firstGrowth (w g β : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 + w * β) * firstGrowth w g β t + w * g

/-- Growth of the second-order deletion differences, in units of `1 / n²`. -/
noncomputable def secondGrowth (w g β γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 + w * β) * secondGrowth w g β γ t + 2 * w * γ * firstGrowth w g β t ^ 2 + 2 * w * β * firstGrowth w g β t

theorem firstGrowth_nonneg (hw : 0 ≤ w) (hg : 0 ≤ g) (hβ : 0 ≤ β) (t : ℕ) : 0 ≤ firstGrowth w g β t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => simp only [firstGrowth]; positivity

theorem secondGrowth_nonneg (hw : 0 ≤ w) (hg : 0 ≤ g) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (t : ℕ) :
    0 ≤ secondGrowth w g β γ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have := firstGrowth_nonneg hw hg hβ t
    simp only [secondGrowth]; positivity

/-- **First-order deletion differences of the iterates.** -/
theorem norm_traj_sub_le (hn : 0 < (K : ℝ) * b) (hw : 0 ≤ w) (hg : 0 ≤ g) (hβ : 0 ≤ β) (x : Pt K b → Z) (k : Fin K)
    (B : Finset (Pt K b)) (j : Pt K b) : ∀ t ≤ T,
    ‖S.traj x k B t - S.traj x k (insert j B) t‖ ≤ firstGrowth w g β t / ((K : ℝ) * b) := by
  intro t
  induction t with
  | zero => intro _; simp [traj, firstGrowth]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have m1 := S.traj_mem hn hw hg x k B (by omega : t ≤ T)
    have m2 := S.traj_mem hn hw hg x k (insert j B) (by omega : t ≤ T)
    set θ := S.traj x k B t with hθ
    set θ' := S.traj x k (insert j B) t with hθ'
    set n : ℝ := (K : ℝ) * b with hnd
    set d := firstGrowth w g β t with hd
    have hd0 : 0 ≤ d := firstGrowth_nonneg hw hg hβ t
    -- the extra term of the larger training set
    obtain ⟨e, he, hsum⟩ : ∃ e : E, ‖e‖ ≤ w / n * g ∧ ∑ p ∈ trainSet k B, S.weight t k p • S.update t θ (x p)
        = e + ∑ p ∈ (trainSet k B).erase j, S.weight t k p • S.update t θ (x p) := by
      by_cases hj : j ∈ trainSet k B
      · refine ⟨S.weight t k j • S.update t θ (x j), ?_, (Finset.add_sum_erase _ _ hj).symm⟩
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (S.weight_le t k j) (S.update_le t θ m1 (x j)) (norm_nonneg _) (by positivity)
      · exact ⟨0, by rw [norm_zero]; positivity, by rw [Finset.erase_eq_of_notMem hj, zero_add]⟩
    have h2 := S.norm_weighted_sum_le hn hw t k ((trainSet k B).erase j)
      (fun p => S.update t θ (x p) - S.update t θ' (x p)) (V := β * (d / n)) (by positivity) fun p _ =>
        (S.update_lip t θ m1 θ' m2 (x p)).trans (mul_le_mul_of_nonneg_left h1 hβ)
    have e1 : S.traj x k B (t + 1) - S.traj x k (insert j B) (t + 1)
        = (θ - θ') + e + ∑ p ∈ (trainSet k B).erase j, S.weight t k p • (S.update t θ (x p) - S.update t θ' (x p)) := by
      simp only [traj, trainSet_insert, ← hθ, ← hθ', hsum, smul_sub, Finset.sum_sub_distrib]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 he)) h2).trans (le_of_eq ?_))
    simp only [firstGrowth, ← hd]; field_simp; ring

/-- **Second-order deletion differences of the iterates.** -/
theorem norm_traj_second_le (hn : 0 < (K : ℝ) * b) (hw : 0 ≤ w) (hg : 0 ≤ g) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (x : Pt K b → Z) (k : Fin K) {q r : Pt K b} (hq : q.1 ≠ k) (hr : r.1 ≠ k) (hrq : r ≠ q) : ∀ t ≤ T,
    ‖S.traj x k ∅ t - S.traj x k {q} t - S.traj x k {r} t + S.traj x k {r, q} t‖
      ≤ secondGrowth w g β γ t / ((K : ℝ) * b) ^ 2 := by
  intro t
  induction t with
  | zero => intro _; simp [traj, secondGrowth]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have ht' : t ≤ T := by omega
    have m1 := S.traj_mem hn hw hg x k ∅ ht'
    have m2 := S.traj_mem hn hw hg x k {q} ht'
    have m3 := S.traj_mem hn hw hg x k {r} ht'
    have m4 := S.traj_mem hn hw hg x k {r, q} ht'
    have d12 := S.norm_traj_sub_le hn hw hg hβ x k ∅ q t ht'
    have d13 := S.norm_traj_sub_le hn hw hg hβ x k ∅ r t ht'
    have d34 := S.norm_traj_sub_le hn hw hg hβ x k {r} q t ht'
    have d24 := S.norm_traj_sub_le hn hw hg hβ x k {q} r t ht'
    rw [Finset.pair_comm q r] at d34
    have s2 : trainSet k {q} = (trainSet k ∅).erase q := trainSet_insert k ∅ q
    have s3 : trainSet k {r} = (trainSet k ∅).erase r := trainSet_insert k ∅ r
    have s4 : trainSet k {r, q} = ((trainSet k ∅).erase q).erase r := by
      rw [← s2]; exact trainSet_insert k {q} r
    have hq' : q ∈ trainSet k ∅ := by simp [trainSet, hq]
    have hr' : r ∈ trainSet k ∅ := by simp [trainSet, hr]
    have hqr : q ∈ (trainSet k ∅).erase r := Finset.mem_erase.mpr ⟨hrq.symm, hq'⟩
    have hrq' : r ∈ (trainSet k ∅).erase q := Finset.mem_erase.mpr ⟨hrq, hr'⟩
    set θ₁ := S.traj x k ∅ t with e1
    set θ₂ := S.traj x k {q} t with e2
    set θ₃ := S.traj x k {r} t with e3
    set θ₄ := S.traj x k {r, q} t with e4
    set n : ℝ := (K : ℝ) * b with hnd
    set d := firstGrowth w g β t with hd
    set c := secondGrowth w g β γ t with hc
    have hd0 : 0 ≤ d := firstGrowth_nonneg hw hg hβ t
    have hc0 : 0 ≤ c := secondGrowth_nonneg hw hg hβ hγ t
    have d12' : ‖θ₁ - θ₂‖ ≤ d / n := d12
    have d13' : ‖θ₁ - θ₃‖ ≤ d / n := d13
    set s₀ := ((trainSet k ∅).erase q).erase r with hs₀
    -- the four sums over the training sets, reduced to the common part
    have q1 : ∀ θ : E, ∑ p ∈ trainSet k ∅, S.weight t k p • S.update t θ (x p)
        = S.weight t k q • S.update t θ (x q) + (S.weight t k r • S.update t θ (x r)
          + ∑ p ∈ s₀, S.weight t k p • S.update t θ (x p)) := fun θ =>
      ((Finset.add_sum_erase (trainSet k ∅) (fun p => S.weight t k p • S.update t θ (x p)) hq').symm).trans
        (congrArg (S.weight t k q • S.update t θ (x q) + ·)
          (Finset.add_sum_erase ((trainSet k ∅).erase q) (fun p => S.weight t k p • S.update t θ (x p)) hrq').symm)
    have q2 : ∀ θ : E, ∑ p ∈ (trainSet k ∅).erase q, S.weight t k p • S.update t θ (x p)
        = S.weight t k r • S.update t θ (x r) + ∑ p ∈ s₀, S.weight t k p • S.update t θ (x p) := fun θ =>
      (Finset.add_sum_erase ((trainSet k ∅).erase q) (fun p => S.weight t k p • S.update t θ (x p)) hrq').symm
    have q3 : ∀ θ : E, ∑ p ∈ (trainSet k ∅).erase r, S.weight t k p • S.update t θ (x p)
        = S.weight t k q • S.update t θ (x q) + ∑ p ∈ s₀, S.weight t k p • S.update t θ (x p) := fun θ => by
      rw [hs₀, Finset.erase_right_comm]
      exact (Finset.add_sum_erase ((trainSet k ∅).erase r) (fun p => S.weight t k p • S.update t θ (x p)) hqr).symm
    have expand : S.traj x k ∅ (t + 1) - S.traj x k {q} (t + 1) - S.traj x k {r} (t + 1) + S.traj x k {r, q} (t + 1)
        = (θ₁ - θ₂ - θ₃ + θ₄)
          + ∑ p ∈ s₀, S.weight t k p • (S.update t θ₁ (x p) - S.update t θ₂ (x p) - S.update t θ₃ (x p) + S.update t θ₄ (x p))
          + S.weight t k q • (S.update t θ₁ (x q) - S.update t θ₃ (x q))
          + S.weight t k r • (S.update t θ₁ (x r) - S.update t θ₂ (x r)) := by
      simp only [traj, s2, s3, s4, ← e1, ← e2, ← e3, ← e4, q1, q2, q3, smul_sub, smul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      abel
    have b1 := S.norm_weighted_sum_le hn hw t k s₀
      (fun p => S.update t θ₁ (x p) - S.update t θ₂ (x p) - S.update t θ₃ (x p) + S.update t θ₄ (x p))
      (V := β * (c / n ^ 2) + γ * (d / n + d / n) * (d / n)) (by positivity) fun p _ => by
        refine (S.update_second t θ₁ m1 θ₂ m2 θ₃ m3 θ₄ m4 (x p)).trans ?_
        gcongr
    have b2 : ‖S.weight t k q • (S.update t θ₁ (x q) - S.update t θ₃ (x q))‖ ≤ w / n * (β * (d / n)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (S.weight_le t k q) ((S.update_lip t θ₁ m1 θ₃ m3 (x q)).trans (mul_le_mul_of_nonneg_left d13' hβ))
        (norm_nonneg _) (by positivity)
    have b3 : ‖S.weight t k r • (S.update t θ₁ (x r) - S.update t θ₂ (x r))‖ ≤ w / n * (β * (d / n)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (S.weight_le t k r) ((S.update_lip t θ₁ m1 θ₂ m2 (x r)).trans (mul_le_mul_of_nonneg_left d12' hβ))
        (norm_nonneg _) (by positivity)
    rw [expand]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 b1)) b2)) b3).trans (le_of_eq ?_))
    simp only [secondGrowth, ← hd, ← hc]; field_simp; ring

/-- Constant of the pointwise deletion differences of the losses. -/
noncomputable def diffConst (T : ℕ) (w g β γ L₁ L₂ : ℝ) : ℝ :=
  max 1 (max (L₁ * firstGrowth w g β T) (L₁ * secondGrowth w g β γ T + 2 * L₂ * firstGrowth w g β T ^ 2))

theorem one_le_diffConst (T : ℕ) (w g β γ L₁ L₂ : ℝ) : 1 ≤ diffConst T w g β γ L₁ L₂ := le_max_left _ _

variable [BorelSpace E] [SecondCountableTopology E] {P : Measure Z} {c₀ : ℝ}

omit [BorelSpace E] [SecondCountableTopology E] in
/-- The losses of the trained models are bounded. -/
theorem abs_score_le (hn : 0 < (K : ℝ) * b) (hw : 0 ≤ w) (hg : 0 ≤ g) (x : Pt K b → Z) (k : Fin K)
    (B : Finset (Pt K b)) (ζ : Z) : |S.score (S.traj x k B T) ζ| ≤ A₀ :=
  S.score_le _ (S.traj_mem hn hw hg x k B le_rfl) ζ

/-- One deletion moves every loss by `O(1 / n)`. -/
theorem abs_loss_sub_le (hn : 0 < (K : ℝ) * b) (hw : 0 ≤ w) (hg : 0 ≤ g) (hβ : 0 ≤ β) (h1 : 0 ≤ L₁)
    (x : Pt K b → Z) (p j : Pt K b) (B : Finset (Pt K b)) :
    |S.learner.loss x p B - S.learner.loss x p (insert j B)| ≤ diffConst T w g β γ L₁ L₂ / ((K : ℝ) * b) := by
  have h3 := S.norm_traj_sub_le hn hw hg hβ x p.1 B j T le_rfl
  refine (S.score_lip _ (S.traj_mem hn hw hg x p.1 B le_rfl) _ (S.traj_mem hn hw hg x p.1 (insert j B) le_rfl) (x p)).trans ?_
  refine (mul_le_mul_of_nonneg_left h3 h1).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hn.le

/-- The second-order deletion differences of the losses are `O(1 / n²)`. -/
theorem abs_del2_le (hn : 0 < (K : ℝ) * b) (hw : 0 ≤ w) (hg : 0 ≤ g) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : 0 ≤ L₁)
    (h2 : 0 ≤ L₂) (x : Pt K b → Z) {p q r : Pt K b} (hq : q.1 ≠ p.1) (hr : r.1 ≠ p.1) (hrq : r ≠ q) :
    |S.learner.del2 x p q r| ≤ diffConst T w g β γ L₁ L₂ / ((K : ℝ) * b) ^ 2 := by
  have hd0 := firstGrowth_nonneg hw hg hβ T
  have m := fun B => S.traj_mem hn hw hg x p.1 B le_rfl
  have d12 := S.norm_traj_sub_le hn hw hg hβ x p.1 ∅ q T le_rfl
  have d34 := S.norm_traj_sub_le hn hw hg hβ x p.1 {r} q T le_rfl
  have d24 := S.norm_traj_sub_le hn hw hg hβ x p.1 {q} r T le_rfl
  rw [Finset.pair_comm q r] at d34
  have h3 := S.norm_traj_second_le hn hw hg hβ hγ x p.1 hq hr hrq T le_rfl
  refine (S.score_second _ (m ∅) _ (m {q}) _ (m {r}) _ (m {r, q}) (x p)).trans ?_
  set d := firstGrowth w g β T
  set n : ℝ := (K : ℝ) * b
  have h4 : L₁ * ‖S.traj x p.1 ∅ T - S.traj x p.1 {q} T - S.traj x p.1 {r} T + S.traj x p.1 {r, q} T‖
      + L₂ * (‖S.traj x p.1 ∅ T - S.traj x p.1 {q} T‖ + ‖S.traj x p.1 {r} T - S.traj x p.1 {r, q} T‖)
        * ‖S.traj x p.1 {q} T - S.traj x p.1 {r, q} T‖
      ≤ L₁ * (secondGrowth w g β γ T / n ^ 2) + L₂ * (d / n + d / n) * (d / n) := by
    gcongr
    exact d12
  refine h4.trans ?_
  have e : L₁ * (secondGrowth w g β γ T / n ^ 2) + L₂ * (d / n + d / n) * (d / n)
      = (L₁ * secondGrowth w g β γ T + 2 * L₂ * d ^ 2) / n ^ 2 := by field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

/-- **Smooth training satisfies the interface**, with no exceptional event and `ℓ` of order `√log(e n)`. -/
noncomputable def deletionTables (hK : 2 ≤ K) (hb : 2 ≤ b) (hw : 0 ≤ w) (hg : 0 ≤ g) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h1 : 0 ≤ L₁) (h2 : 0 ≤ L₂) (nondeg : c₀ ≤ S.learner.s2 P) :
    S.learner.DeletionTables P A₀ c₀ 0 (diffConst T w g β γ L₁ L₂ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) :=
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  CVArray.DeletionTables.ofPointwise hK hb (one_le_diffConst T w g β γ L₁ L₂)
    (fun x k B ζ => S.abs_score_le hn hw hg x k B ζ) (fun x p j B _ _ => S.abs_loss_sub_le hn hw hg hβ h1 x p j B)
    (fun x _ _ _ hq hr hrq => S.abs_del2_le hn hw hg hβ hγ h1 h2 x hq hr hrq) nondeg

end SmoothTraining

/-- **Coverage for every smooth model trained by `T` large-batch steps, in every dimension.** The constant depends on
the number of folds, the number of steps, the smoothness constants and the lower bound `c₀` only: not on the model, on
the dimension of its parameter, on the data law, or on `n`. The only condition on the data law is that the loss of the
trained model, at a new point, has variance at least `c₀` on average over the training data. -/
theorem smooth_training_coverage (K T : ℕ) (hK : 2 ≤ K) (w g β γ A₀ L₁ L₂ c₀ : ℝ) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : 0 ≤ L₁) (h2 : 0 ≤ L₂) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
      [SecondCountableTopology E] (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (S : SmoothTraining E Z K b T w g β γ A₀ L₁ L₂), 2 ≤ b → c₀ ≤ S.learner.Dn P → ∀ z α : ℝ, IsTwoSided z α →
        |(sampleLaw K b P).real {x | S.learner.Rbar P x ∈ S.learner.ci z x} - (1 - α)|
          ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 2 / √((K : ℝ) * b) := by
  obtain ⟨C, hC0, hC⟩ := pointwise_stable_coverage.{u} K hK A₀ c₀ _ hc (SmoothTraining.one_le_diffConst T w g β γ L₁ L₂)
  refine ⟨C, hC0, ?_⟩
  intro E _ _ _ _ _ Z _ P _ b S hb hD z α hz
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  exact hC Z P b S.learner hb (fun x k B ζ => S.abs_score_le hn hw hg x k B ζ)
    (fun x p j B _ _ => S.abs_loss_sub_le hn hw hg hβ h1 x p j B)
    (fun x _ _ _ hq hr hrq => S.abs_del2_le hn hw hg hβ hγ h1 h2 x hq hr hrq) hD z α hz

end CVNet
