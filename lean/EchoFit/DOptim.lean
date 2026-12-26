import CVNet.OptimizerBars
import EchoFit.DSmooth
/-! # Training with a smooth optimizer keeps its deletion tables bounded after any number of deletions

A model with a fixed finite-dimensional parameter space is trained for `T` steps by an optimizer with internal state, for example
momentum or AdamW. The register stores the initial parameters and the average gradient of every step; along training it receives
one new entry per step. On the register, training is therefore a recursion that adds a weighted sum with one term per training
point. The register stays in a ball whose radius is fixed before the data are seen. After multiplication by a smooth cutoff of this
ball the recursion is an instance of `SmoothTraining` with the same iterates, and `smoothTablesUpTo` applies. -/

open MeasureTheory ProbabilityTheory Finset Function CVNet
open scoped ContDiff

namespace EchoFit
namespace BlkD

section calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A smooth cutoff.** It equals one on the ball of radius `R`; its product with a smooth map has bounded derivatives on the whole
space, with a bound that only looks at the map on a slightly larger ball. -/
theorem exists_cutoff [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (R : ℝ) : ∃ (χ : E → ℝ) (Q : ℝ), 0 ≤ Q ∧ ContDiff ℝ 3 χ ∧
    (∀ r, ‖r‖ ≤ R → χ r = 1) ∧ ∀ (f : E → F) (V : ℝ), ContDiff ℝ 3 f →
      (∀ r, ‖r‖ ≤ |R| + 2 → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f r‖ ≤ V) →
        ∀ r, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun r => χ r • f r) r‖ ≤ Q * V := by
  let χ : ContDiffBump (0 : E) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hc : ContDiff ℝ 3 χ := χ.contDiff
  have hcs : HasCompactSupport χ := χ.hasCompactSupport
  have hb : ∀ i : ℕ, i ≤ 3 → ∃ C, ∀ r, ‖iteratedFDeriv ℝ i χ r‖ ≤ C := fun i hi =>
    (hc.continuous_iteratedFDeriv (by exact_mod_cast hi)).bounded_above_of_compact_support (hcs.iteratedFDeriv i)
  choose! C hC using hb
  have hQ0 : 0 ≤ |C 0| + |C 1| + |C 2| + |C 3| := by positivity
  have hQ : ∀ i ≤ 3, ∀ r, ‖iteratedFDeriv ℝ i χ r‖ ≤ |C 0| + |C 1| + |C 2| + |C 3| := by
    intro i hi r
    have h := (hC i hi r).trans (le_abs_self _)
    have h0 := abs_nonneg (C 0)
    have h1 := abs_nonneg (C 1)
    have h2 := abs_nonneg (C 2)
    have h3 := abs_nonneg (C 3)
    interval_cases i <;> linarith
  set Q₀ := |C 0| + |C 1| + |C 2| + |C 3| with hQd
  refine ⟨χ, 8 * Q₀, by positivity, hc, fun r hr => χ.one_of_mem_closedBall ?_, fun f V hf hV r i hi => ?_⟩
  · rw [mem_closedBall_zero_iff]
    show ‖r‖ ≤ |R| + 1
    linarith [le_abs_self R]
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0 (by rw [norm_zero]; positivity) 0 (by norm_num))
  refine (norm_iteratedFDeriv_smul_le hc hf r (by exact_mod_cast hi)).trans ?_
  have h1 : ∀ j ∈ range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ r‖ * ‖iteratedFDeriv ℝ (i - j) f r‖
      ≤ (i.choose j : ℝ) * (Q₀ * V) := by
    intro j hj
    have hj' : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    by_cases hr : ‖r‖ ≤ |R| + 2
    · exact mul_le_mul (hQ j (hj'.trans hi) r) (hV r hr _ (by omega)) (norm_nonneg _) hQ0
    · have h0 : iteratedFDeriv ℝ j χ r = 0 := by
        by_contra hne
        have h2 := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := χ) j (mem_support.mpr hne)
        rw [χ.tsupport_eq, mem_closedBall_zero_iff] at h2
        exact hr h2
      rw [h0, norm_zero, zero_mul]
      positivity
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
  have h2 : ((2 ^ i : ℕ) : ℝ) ≤ 8 := by interval_cases i <;> norm_num
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- Bounded second derivatives on a convex set make the first derivative Lipschitz there. -/
theorem fderiv_sub_le [NormedSpace ℝ E] {f : E → F} (hf : ContDiff ℝ 3 f) {D : Set E} (hD : Convex ℝ D) {Q : ℝ}
    (hQ : ∀ r ∈ D, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f r‖ ≤ Q) {a b : E} (ha : a ∈ D) (hb : b ∈ D) :
    ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ Q * ‖a - b‖ :=
  hD.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun r _ => ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) r)
    (fun r hr => (grp_norms f (hQ r hr)).2.2) hb ha

end calculus

/-- The radius of the register after `t` steps when every step adds at most `w C (1 + radius) ^ c`. -/
noncomputable def regRad (C w r₀ : ℝ) (c : ℕ) : ℕ → ℝ
  | 0 => r₀
  | t + 1 => regRad C w r₀ c t + w * (C * (1 + regRad C w r₀ c t) ^ c)

theorem regRad_nonneg {C w r₀ : ℝ} (c : ℕ) (hC : 0 ≤ C) (hw : 0 ≤ w) (h0 : 0 ≤ r₀) (t : ℕ) : 0 ≤ regRad C w r₀ c t := by
  induction t with
  | zero => exact h0
  | succ t ih => unfold regRad; positivity

theorem regRad_mono {C w r₀ : ℝ} (c : ℕ) (hC : 0 ≤ C) (hw : 0 ≤ w) (h0 : 0 ≤ r₀) : Monotone (regRad C w r₀ c) :=
  monotone_nat_of_le_succ fun t => by
    have h := regRad_nonneg c hC hw h0 t
    show _ ≤ regRad C w r₀ c t + w * (C * (1 + regRad C w r₀ c t) ^ c)
    have h2 : 0 ≤ w * (C * (1 + regRad C w r₀ c t) ^ c) := by positivity
    linarith

section generic
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Z] {K b T : ℕ} {w g A₀ : ℝ}

/-- Smooth training from terms and scores with bounded derivatives up to order three. -/
noncomputable def smoothOfC3 (hg : 0 ≤ g) (hA : 0 ≤ A₀) (init : E) (W : ℕ → Fin K → Pt K b → ℝ) (u : ℕ → Z → E → E) (sc : Z → E → ℝ)
    (mu : ∀ t, Measurable (uncurry (u t))) (ms : Measurable (uncurry sc)) (hW : ∀ t k p, |W t k p| ≤ w / ((K : ℝ) * b))
    (hu : ∀ t z, ContDiff ℝ 3 (u t z)) (hub : ∀ t z r, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (u t z) r‖ ≤ g)
    (hs : ∀ z, ContDiff ℝ 3 (sc z))
    (hsb : ∀ z, ∀ r ∈ Metric.closedBall init (T * (w * g)), ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (sc z) r‖ ≤ A₀) :
    SmoothTraining E Z K b T w g g g A₀ A₀ A₀ :=
  SmoothTraining.ofDeriv hg hA init W (fun t r z => u t z r) (fun r z => sc z r) (fun t r z => fderiv ℝ (u t z) r)
    (fun r z => fderiv ℝ (sc z) r) (fun t => (mu t).comp (measurable_snd.prodMk measurable_fst))
    (ms.comp (measurable_snd.prodMk measurable_fst)) hW (fun t r _ z => (grp_norms _ (hub t z r)).1)
    (fun r hr z => by rw [← Real.norm_eq_abs]; exact (grp_norms _ (hsb z r hr)).1)
    (fun t r _ z => ((hu t z).differentiable (by norm_num) r).hasFDerivAt) (fun t r _ z => (grp_norms _ (hub t z r)).2.1)
    (fun t r _ r' _ z => fderiv_sub_le (hu t z) convex_univ (fun r _ => hub t z r) (Set.mem_univ _) (Set.mem_univ _))
    (fun r _ z => ((hs z).differentiable (by norm_num) r).hasFDerivAt) (fun r hr z => (grp_norms _ (hsb z r hr)).2.1)
    (fun r hr r' hr' z => fderiv_sub_le (hs z) (convex_closedBall _ _) (fun r hr => hsb z r hr) hr hr')

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Without the cutoff the iterates are the same.** If a recursion adds the terms `G` and starts in the ball of radius `r₀`, it
stays where the cutoff equals one, hence it is the recursion with the terms `χ • G`. -/
theorem traj_eq_of_recursion (S : SmoothTraining E Z K b T w g g g A₀ A₀ A₀) (hn : 0 < (K : ℝ) * b) (hw : 0 ≤ w) {C r₀ : ℝ} {c : ℕ}
    (hC : 0 ≤ C) (h0 : 0 ≤ r₀) {G : ℕ → Z → E → E} (hG : ∀ t z r, ‖G t z r‖ ≤ C * (1 + ‖r‖) ^ c) {χ : E → ℝ}
    (hχ : ∀ r, ‖r‖ ≤ regRad C w r₀ c T → χ r = 1) (hS : ∀ t z r, S.update t r z = χ r • G t z r) (hi : ‖S.init‖ ≤ r₀)
    (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (X : ℕ → E) (hX0 : X 0 = S.init)
    (hX : ∀ t < T, X (t + 1) = X t + ∑ p ∈ SmoothTraining.trainSet k D, S.weight t k p • G t (x p) (X t)) (t : ℕ) (ht : t ≤ T) :
    S.traj x k D t = X t ∧ ‖X t‖ ≤ regRad C w r₀ c t := by
  induction t with
  | zero => exact ⟨hX0.symm, by rw [hX0]; exact hi⟩
  | succ t ih =>
    obtain ⟨i1, i2⟩ := ih (Nat.le_of_succ_le ht)
    have hρ0 := regRad_nonneg c hC hw h0 t
    have hχr : χ (X t) = 1 := hχ _ (i2.trans (regRad_mono c hC hw h0 (Nat.le_of_succ_le ht)))
    constructor
    · rw [hX t ht]
      show S.traj x k D t + ∑ p ∈ SmoothTraining.trainSet k D, S.weight t k p • S.update t (S.traj x k D t) (x p) = _
      rw [i1]
      simp only [hS, hχr, one_smul]
    · rw [hX t ht]
      refine (norm_add_le _ _).trans (add_le_add i2 ?_)
      refine S.norm_weighted_sum_le hn hw t k _ _ (by positivity) fun p _ => (hG t (x p) _).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) c) hC

end generic
end BlkD

section optimizer
variable {Z Θ Λ : Type} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*}

namespace BlkD
variable {K b T : ℕ} (U : TrainSetup Z Θ V K b)

/-- The term that a training point with value `z` adds to the register at step `t`, up to the weight. -/
noncomputable def regTerm (T : ℕ) (t : ℕ) (z : Z) (r : Reg T Θ) : Reg T Θ :=
  -Reg.put (T := T) (t + 1) (gradient (U.loss z) (U.opt.param (U.opt.regState r t)))

/-- The weights of the register recursion: averaging over the batch. -/
noncomputable def regWeight (T : ℕ) (t : ℕ) (k : Fin K) (p : Pt K b) : ℝ :=
  if t < T ∧ p ∈ U.batch k t then -((U.batch k t).card : ℝ)⁻¹ else 0

omit [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace Z] in
theorem regTerm_of_not_lt {t : ℕ} (ht : ¬ t < T) (z : Z) : regTerm U T t z = fun _ => 0 := by
  have h1 : (Reg.put (t + 1) : Θ →L[ℝ] Reg T Θ) = 0 := Reg.put_of_lt (by omega)
  funext r
  unfold regTerm
  rw [h1]
  simp

variable {U}

omit [BorelSpace Θ] in
theorem regTerm_contDiff (hU : U.Regular T) (t : ℕ) (z : Z) : ContDiff ℝ 3 (regTerm U T t z) := by
  by_cases ht : t < T
  · have hgs : ContDiff ℝ ∞ (gradient (U.loss z)) :=
      ((InnerProductSpace.toDual ℝ Θ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp
        (contDiff_infty_iff_fderiv.1 (hU.loss_smooth z)).2
    have h1 : ContDiff ℝ ∞ (regTerm U T t z) :=
      ((-Reg.put (T := T) (Θ := Θ) (t + 1)).contDiff).comp (hgs.comp (U.opt.param.contDiff.comp (hU.state_smooth t ht.le)))
    exact_mod_cast contDiff_infty.1 h1 3
  · rw [regTerm_of_not_lt U ht z]
    exact contDiff_const

omit [MeasurableSpace Z] [MeasurableSpace Θ] [BorelSpace Θ] in
theorem regTerm_bound {C : ℝ} {c : ℕ} (hC : 0 ≤ C)
    (hg : ∀ t < T, ∀ z r, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (regTerm U T t z) r‖ ≤ C * (1 + ‖r‖) ^ c) (t : ℕ) (z : Z) (r : Reg T Θ) (i : ℕ)
    (hi : i ≤ 3) : ‖iteratedFDeriv ℝ i (regTerm U T t z) r‖ ≤ C * (1 + ‖r‖) ^ c := by
  by_cases ht : t < T
  · exact hg t ht z r i hi
  · rw [regTerm_of_not_lt U ht z]
    have h1 : iteratedFDeriv ℝ i (fun _ : Reg T Θ => (0 : Reg T Θ)) r = 0 := by simp
    rw [h1, norm_zero]
    positivity

omit [MeasurableSpace Z] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] in
theorem regWeight_le {ρ : ℝ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hB : TrainBatches K b T ρ U.batch) (t : ℕ) (k : Fin K) (p : Pt K b) :
    |regWeight U T t k p| ≤ 2 * |ρ| / ((K : ℝ) * b) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : 0 < (K : ℝ) * b := by positivity
  unfold regWeight
  by_cases hp : t < T ∧ p ∈ U.batch k t
  · have hc : (0 : ℝ) < (U.batch k t).card := by exact_mod_cast card_pos.mpr ⟨p, hp.2⟩
    have h2 := hB.size k t hp.1
    have h3 : ρ * (U.batch k t).card ≤ |ρ| * (U.batch k t).card := mul_le_mul_of_nonneg_right (le_abs_self _) hc.le
    rw [ite_eq_left hp, abs_neg, abs_of_pos (inv_pos.mpr hc), inv_eq_one_div, div_le_div_iff₀ hc hn, one_mul]
    nlinarith
  · rw [ite_eq_right hp, abs_zero]
    positivity

/-- One step of training on the register, as a weighted sum with one term per training point. -/
theorem register_step (hU : U.Regular T) (hL : ((K : ℝ) - 1) * b ≠ 0) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) {t : ℕ}
    (ht : t < T) : (U.spec hU).theta x k D (t + 1) = (U.spec hU).theta x k D t
      + ∑ p ∈ SmoothTraining.trainSet k D, regWeight U T t k p • regTerm U T t (x p) ((U.spec hU).theta x k D t) := by
  rw [TrainSetup.spec_theta_succ hU hL x k D t]
  congr 1
  unfold TrainSetup.batchGrad
  rw [map_smul, map_sum, smul_sum, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold regWeight regTerm
  by_cases hp : p ∈ U.batch k t
  · rw [ite_eq_left (⟨ht, hp⟩ : t < T ∧ p ∈ U.batch k t), ite_eq_left hp, neg_smul_neg]
  · rw [ite_eq_right (fun h => hp h.2 : ¬ (t < T ∧ p ∈ U.batch k t)), ite_eq_right hp, zero_smul]

/-- The register recursion of a training set-up is an instance of smooth training, with constants fixed before the set-up. -/
theorem exists_smoothTraining (Z Θ V : Type _) [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] (K T : ℕ) (hK : 2 ≤ K) (ρ C₀ : ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (c : ℕ) : ∃ w g A₀ : ℝ, 0 ≤ w ∧ 0 ≤ g ∧ 0 ≤ A₀ ∧ ∀ (b : ℕ), 1 ≤ b → ∀ (U : TrainSetup Z Θ V K b) (hU : U.Regular T) (θ₀ : Θ),
      (∀ k, U.init k = θ₀) → ‖θ₀‖ ≤ C₀ → TrainBatches K b T ρ U.batch →
      (∀ t < T, ∀ z r, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (regTerm U T t z) r‖ ≤ C * (1 + ‖r‖) ^ c) →
      (∀ z r, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun r : Reg T Θ => U.score z (U.opt.param (U.opt.regState r T))) r‖
        ≤ C * (1 + ‖r‖) ^ c) →
        ∃ S : SmoothTraining (Reg T Θ) Z K b T w g g g A₀ A₀ A₀, S.learner = U.cv T hU := by
  set w : ℝ := 2 * |ρ| with hwd
  have hw : 0 ≤ w := by positivity
  set r₀ : ℝ := ‖(Reg.put 0 : Θ →L[ℝ] Reg T Θ)‖ * |C₀| with hr₀
  have hr0 : 0 ≤ r₀ := by positivity
  set R : ℝ := regRad C w r₀ c T with hR
  obtain ⟨χ, Q, hQ, hχ, hχ1, hχb⟩ := exists_cutoff (E := Reg T Θ) (F := Reg T Θ) R
  set g : ℝ := Q * (C * (1 + (|R| + 2)) ^ c) with hgd
  have hg0 : 0 ≤ g := by positivity
  set R' : ℝ := r₀ + T * (w * g) with hR'
  have hR0 : 0 ≤ R' := by positivity
  set A₀ : ℝ := C * (1 + R') ^ c with hA
  have hA0 : 0 ≤ A₀ := by positivity
  refine ⟨w, g, A₀, hw, hg0, hA0, fun b hb U hU θ₀ hi' hθ hB hg' hs' => ?_⟩
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL0 : 0 < ((K : ℝ) - 1) * b := by nlinarith
  have hinit : ‖(Reg.put 0 θ₀ : Reg T Θ)‖ ≤ r₀ := (Reg.put 0 : Θ →L[ℝ] Reg T Θ).le_opNorm_of_le (hθ.trans (le_abs_self _))
  have hGb := regTerm_bound (U := U) hC0 hg'
  have hss : ∀ z, ContDiff ℝ 3 fun r : Reg T Θ => U.score z (U.opt.param (U.opt.regState r T)) := fun z => by
    have h1 := (hU.score_smooth z).comp (U.opt.param.contDiff.comp (hU.state_smooth T le_rfl))
    exact_mod_cast contDiff_infty.1 h1 3
  have hball : ∀ r ∈ Metric.closedBall (Reg.put 0 θ₀ : Reg T Θ) (T * (w * g)), ‖r‖ ≤ R' := fun r hr => by
    have h1 := norm_le_insert' r (Reg.put 0 θ₀ : Reg T Θ)
    have h2 := mem_closedBall_iff_norm.mp hr
    linarith
  let S : SmoothTraining (Reg T Θ) Z K b T w g g g A₀ A₀ A₀ :=
    smoothOfC3 hg0 hA0 (Reg.put 0 θ₀) (regWeight U T) (fun t z r => χ r • regTerm U T t z r)
      (fun z r => U.score z (U.opt.param (U.opt.regState r T)))
      (fun t => (hχ.continuous.measurable.comp measurable_snd).smul ((U.spec hU).meas_grad t)) (U.spec hU).meas_score
      (regWeight_le hK hb hB) (fun t z => hχ.smul (regTerm_contDiff hU t z))
      (fun t z => hχb _ _ (regTerm_contDiff hU t z) fun r hr i hi => (hGb t z r i hi).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) c) hC0)) hss
      (fun z r hr i hi => (hs' z r i hi).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith [hball r hr]) c) hC0))
  have key : ∀ (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)), S.traj x k D T = (U.spec hU).theta x k D T := fun x k D =>
    (traj_eq_of_recursion S (by positivity) hw hC0 hr0 (fun t z r => (grp_norms _ (hGb t z r)).1) hχ1 (fun _ _ _ => rfl) hinit
      x k D (fun t => (U.spec hU).theta x k D t) (by
        rw [LSpec.theta_zero]
        show (Reg.put 0 (U.init k) : Reg T Θ) = Reg.put 0 θ₀
        rw [hi' k])
      (fun t ht => register_step hU hL0.ne' x k D ht) T le_rfl).1
  refine ⟨S, CVArray.ext_phi fun x k D ζ => ?_⟩
  show U.score ζ (U.opt.param (U.opt.regState (S.traj x k D T) T)) = U.phi T x k D ζ
  rw [key x k D]
  exact congrFun (congrFun (congrFun (congrFun (TrainSetup.spec_phi hU hL0.ne') x) k) D) ζ

end BlkD

/-- **Training with a smooth optimizer is smooth training on the register of gradients.** The constants depend on the model, the
optimizer family, the numbers of folds and steps, the batch fraction and the bound on the initial parameters. They do not depend
on the fold size, the sample law, the frozen quantities, the hyperparameters or the batches. -/
theorem optimizer_smoothTraining (M : ParamModel Z Θ Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) {K : ℕ}
    (hK : 2 ≤ K) (ρ C₀ : ℝ) : ∃ w g A₀ : ℝ, 0 ≤ w ∧ 0 ≤ g ∧ 0 ≤ A₀ ∧ ∀ (b : ℕ), 1 ≤ b → ∀ (l : Λ) (h : H) (θ₀ : Θ)
      (B : Fin K → ℕ → Finset (Pt K b)), ‖θ₀‖ ≤ C₀ → TrainBatches K b T ρ B →
        ∃ S : SmoothTraining (Reg T Θ) Z K b T w g g g A₀ A₀ A₀,
          S.learner = (M.setup l (O h) (fun _ => θ₀) B).cv T (M.regular l hO h (fun _ => θ₀) B) := by
  obtain ⟨C, c, hC, hg, hs⟩ := smooth_optimizer_const M hO
  obtain ⟨w, g, A₀, h1, h2, h3, H'⟩ := BlkD.exists_smoothTraining Z Θ V K T hK ρ C₀ (by linarith : 0 ≤ C) c
  exact ⟨w, g, A₀, h1, h2, h3, fun b hb l h θ₀ B hθ hB =>
    H' b hb (M.setup l (O h) (fun _ => θ₀) B) (M.regular l hO h (fun _ => θ₀) B) θ₀ (fun _ => rfl) hθ hB (hg l h) (hs l h)⟩

omit [BorelSpace Θ] in
/-- The model of fold `k` only sees the initial parameters of fold `k`. -/
theorem BlkD.setup_phi_init (M : ParamModel Z Θ Λ) (l : Λ) (O : Optimizer Θ V) {K b : ℕ} (init : Fin K → Θ)
    (B : Fin K → ℕ → Finset (Pt K b)) (T : ℕ) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (ζ : Z) :
    (M.setup l O init B).phi T x k D ζ = (M.setup l O (fun _ => init k) B).phi T x k D ζ := by
  have h : ∀ t, (M.setup l O init B).state x k D t = (M.setup l O (fun _ => init k) B).state x k D t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [TrainSetup.state_succ, TrainSetup.state_succ]
      unfold TrainSetup.theta
      rw [ih]
      rfl
  unfold TrainSetup.phi TrainSetup.theta
  rw [h]
  rfl

/-- **The interface of the two-fit theorem holds for every smooth optimizer and every number of deletions**, with no exceptional
event and `ℓ` of order `√log (e n)`. Every fold may have its own initial parameters and its own batches. -/
theorem tablesUpTo_of_optimizer (M : ParamModel Z Θ Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) {K : ℕ}
    (hK : 2 ≤ K) (ρ C₀ : ℝ) : ∃ A₀ D : ℝ, 1 ≤ D ∧ ∀ (b : ℕ), 2 ≤ b → ∀ (l : Λ) (h : H) (init : Fin K → Θ)
      (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B → ∀ (P : Measure Z) (c₀ : ℝ) (m : ℕ),
        c₀ ≤ ((M.setup l (O h) init B).cv T (M.regular l hO h init B)).s2 P →
          Nonempty (DeletionTablesUpTo ((M.setup l (O h) init B).cv T (M.regular l hO h init B)) P A₀ c₀ 0
            (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) m) := by
  obtain ⟨w, g, A₀, hw, hg, hA, H'⟩ := optimizer_smoothTraining M hO hK ρ C₀
  refine ⟨A₀, SmoothTraining.diffConst T w g g g A₀ A₀, SmoothTraining.one_le_diffConst T w g g g A₀ A₀,
    fun b hb l h init B hi hB P c₀ m hs2 => ?_⟩
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  choose S hS using fun k => H' b (by omega) l h (init k) B (hi k) hB
  have hφ : ∀ x k D ζ, ((M.setup l (O h) init B).cv T (M.regular l hO h init B)).φ x k D ζ = (S k).learner.φ x k D ζ :=
    fun x k D ζ => by
      rw [hS k]
      exact BlkD.setup_phi_init M l (O h) init B T x k D ζ
  have hloss : ∀ x p D, ((M.setup l (O h) init B).cv T (M.regular l hO h init B)).loss x p D = (S p.1).learner.loss x p D :=
    fun x p D => hφ x p.1 D (x p)
  refine ⟨DeletionTablesUpTo.ofPointwise m hK hb (SmoothTraining.one_le_diffConst T w g g g A₀ A₀) (fun x k D ζ => ?_)
    (fun x p j D _ _ => ?_) (fun x p q r D hq hr hrq _ => ?_) hs2⟩
  · rw [hφ]
    exact (S k).abs_score_le hn hw hg x k D ζ
  · rw [hloss, hloss]
    exact (S p.1).abs_loss_sub_le hn hw hg hg hA x p j D
  · rw [hloss, hloss, hloss, hloss]
    exact BlkD.abs_second_le (S p.1) hn hw hg hg hg hA hA x hq hr hrq D

omit [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] in
/-- The batches are chosen by the same rule in every fold: relabelling the folds relabels the batches. -/
def SameBatches {K b : ℕ} (B : Fin K → ℕ → Finset (Pt K b)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin K)) (k : Fin K) (t : ℕ) (p : Pt K b), (σ p.1, p.2) ∈ B (σ k) t ↔ p ∈ B k t

/-- Batches that contain, at step `t`, the same positions `I t` of every training fold. -/
theorem sameBatches_positions {K b : ℕ} (I : ℕ → Finset (Fin b)) :
    SameBatches fun (k : Fin K) t => univ.filter fun p : Pt K b => p.1 ≠ k ∧ p.2 ∈ I t := fun σ k t p => by
  simp only [mem_filter, mem_univ, true_and, ne_eq, σ.injective.eq_iff]

/-- Full batches. -/
theorem sameBatches_full {K b : ℕ} : SameBatches fun (k : Fin K) (_ : ℕ) => GDSpec.trainPts (b := b) k ∅ := fun σ k _ p => by
  simp only [GDSpec.trainPts, mem_filter, mem_univ, true_and, ne_eq, σ.injective.eq_iff, notMem_empty, not_false_eq_true, and_true]

/-- **Equal pairs of folds**, for every optimizer, when all folds start from the same point and use batches of the same form. -/
theorem optimizer_equalPairs {K b T : ℕ} (U : TrainSetup Z Θ V K b) (hU : U.Regular T) (h0 : ∀ k k', U.init k = U.init k')
    (hB : SameBatches U.batch) (P : Measure Z) [hP : IsProbabilityMeasure P] : EqualPairs (U.cv T hU) P := by
  refine equalPairs_of_foldSymmetric _ P fun σ x k ζ => ?_
  have hc : ∀ t, U.batch (σ k) t = (U.batch k t).map (BlkD.relabel b σ).toEmbedding := fun t => by
    ext p
    rw [Finset.mem_map_equiv]
    have h1 := hB σ k t (σ.symm p.1, p.2)
    simp only [Equiv.apply_symm_apply] at h1
    exact h1
  have hf : ∀ t, (GDSpec.trainPts (σ k) ∅).filter (fun p => p ∈ U.batch (σ k) t)
      = ((GDSpec.trainPts k ∅).filter fun p => p ∈ U.batch k t).map (BlkD.relabel b σ).toEmbedding := fun t => by
    ext p
    rw [hc t]
    simp only [GDSpec.trainPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, Finset.notMem_empty,
      not_false_eq_true, and_true]
    exact and_congr (not_congr (Equiv.symm_apply_eq σ).symm) Iff.rfl
  have e : ∀ t θ, U.batchGrad (fun p => x (σ p.1, p.2)) k ∅ t θ = U.batchGrad x (σ k) ∅ t θ := fun t θ => by
    unfold TrainSetup.batchGrad
    rw [hf t, sum_map, hc t, card_map]
    rfl
  have h : ∀ t, U.state (fun p => x (σ p.1, p.2)) k ∅ t = U.state x (σ k) ∅ t := by
    intro t
    induction t with
    | zero =>
      show U.opt.start (U.init k) = U.opt.start (U.init (σ k))
      rw [h0 k (σ k)]
    | succ t ih =>
      rw [TrainSetup.state_succ, TrainSetup.state_succ, e]
      unfold TrainSetup.theta
      rw [ih]
  show U.score ζ (U.opt.param (U.state (fun p => x (σ p.1, p.2)) k ∅ T)) = U.score ζ (U.opt.param (U.state x (σ k) ∅ T))
  rw [h]

end optimizer

end EchoFit
