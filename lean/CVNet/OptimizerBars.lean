import CVNet.OptimizerRegister
import CVNet.Unbounded.Response
/-! # Error bars for `K`-fold cross-validation of models trained by any smooth optimizer

`ParamModel`: a model whose parameters live in a fixed finite-dimensional space; loss and score of a sample are smooth in the parameters, with derivatives of polynomial growth
uniformly in the sample and in the exogenous quantities (frozen weights).

* `smooth_optimizer_bars`: for every smooth family of optimizers (`SmoothFamily`), a fixed number of steps and batches that are a fixed fraction of the training set, all four
  conclusions `BarsOK`: both ways of reading the variance from one training run, and deletion retraining, give intervals of asymptotically correct coverage and width.
* `smooth_optimizer_error`: the bounds on the error of the variance estimates, without a lower bound on the true variance. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

namespace TrainSetup

section cv
variable {Z Θ V : Type*} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {K b : ℕ} (U : TrainSetup Z Θ V K b) {T : ℕ}

omit [MeasurableSpace Z] [MeasurableSpace Θ] [BorelSpace Θ] in
/-- The trained model depends only on the training points that are left. -/
theorem state_reads {k : Fin K} {D D' : Finset (Pt K b)} {x x' : Pt K b → Z} (h1 : ∀ p : Pt K b, p.1 ≠ k → (p ∈ D ↔ p ∈ D'))
    (h2 : ∀ p : Pt K b, p.1 ≠ k → p ∉ D → x p = x' p) (t : ℕ) : U.state x k D t = U.state x' k D' t := by
  have e1 : GDSpec.trainPts k D = GDSpec.trainPts k D' := by
    ext p
    simp only [GDSpec.trainPts, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ((h1 p h.1).2 h')⟩, fun h => ⟨h.1, fun h' => h.2 ((h1 p h.1).1 h')⟩⟩
  have e2 : ∀ t θ, U.batchGrad x k D t θ = U.batchGrad x' k D' t θ := fun t θ => by
    unfold batchGrad
    rw [← e1]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have h3 := (mem_filter.1 (mem_filter.1 hp).1).2
    rw [h2 p h3.1 h3.2]
  induction t with
  | zero => rfl
  | succ t ih => rw [state_succ, state_succ, e2, ih]; unfold theta; rw [ih]

/-- **The `K`-fold procedure** of the training set-up `U` with `T` steps: `φ x k D ζ` is the score at `ζ` of the model of fold `k` trained without the points `D`. -/
noncomputable def cv (T : ℕ) (h : U.Regular T) : CVArray Z K b where
  φ := U.phi T
  reads k D D' x x' h1 h2 := by
    funext ζ
    unfold phi theta
    rw [U.state_reads h1 h2 T]
  meas k D := by
    by_cases hL : ((K : ℝ) - 1) * b = 0
    · rcases isEmpty_or_nonempty ((Pt K b → Z) × Z) with he | ⟨⟨x₀, _⟩⟩
      · exact measurable_of_empty _
      · have h3 : ∀ p : Pt K b, p.1 = k := fun p => by
          by_contra hp
          have hK : 2 ≤ K := by
            have h4 := p.1.isLt
            have h5 := k.isLt
            have h6 : p.1.1 ≠ k.1 := fun h => hp (Fin.ext h)
            omega
          have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact p.2.elim0
          have h7 : (2 : ℝ) ≤ K := by exact_mod_cast hK
          have h8 : (1 : ℝ) ≤ b := by exact_mod_cast hb
          nlinarith
        have h4 : (fun q : (Pt K b → Z) × Z => U.phi T q.1 k D q.2) = fun q => uncurry U.score (q.2, U.theta x₀ k D T) := by
          funext q
          show U.score q.2 (U.theta q.1 k D T) = U.score q.2 (U.theta x₀ k D T)
          unfold theta
          rw [U.state_reads (D' := D) (x' := x₀) (fun p hp => absurd (h3 p) hp) (fun p hp => absurd (h3 p) hp) T]
        rw [h4]
        exact h.meas_score.comp (measurable_snd.prodMk measurable_const)
    · have h1 := ((U.spec h).toCV T).meas k D
      have h2 : ((U.spec h).toCV T).φ = U.phi T := spec_phi h hL
      rw [h2] at h1
      exact h1

theorem cv_eq_spec (h : U.Regular T) (hL : ((K : ℝ) - 1) * b ≠ 0) : U.cv T h = (U.spec h).toCV T :=
  CVArray.ext_phi fun x k D ζ => (congrFun (congrFun (congrFun (congrFun (spec_phi h hL) x) k) D) ζ).symm

omit [MeasurableSpace Z] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] in
/-- The stacked identity read-out has norm at most `√(K b)`. -/
theorem stackNorm_id_le (x : Pt K b → Z) : stackNorm (fun _ : Z => ContinuousLinearMap.id ℝ (Reg T Θ)) x ≤ √((K : ℝ) * b) := by
  refine feat_stackNorm_le _ x fun ϑ hϑ => Real.sqrt_le_sqrt ?_
  have h1 : ‖ϑ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hϑ
  have h2 : ∑ _p : Pt K b, ‖(ContinuousLinearMap.id ℝ (Reg T Θ)) ϑ‖ ^ 2 = ((K : ℝ) * b) * ‖ϑ‖ ^ 2 := by
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rfl
  rw [h2]
  exact mul_le_of_le_one_right (by positivity) h1

/-- The register form satisfies the hypotheses of the interval theorem for linear history methods. -/
theorem spec_hyp {U : TrainSetup Z Θ V K b} (h : U.Regular T) (P : Measure Z) [IsProbabilityMeasure P] {A C₀ C : ℝ} {c : ℕ} (hA : 1 ≤ A)
    (h0 : ∀ k, ‖(Reg.put 0 (U.init k) : Reg T Θ)‖ ≤ C₀) (hw : ∀ k, ∀ t < T, ((K : ℝ) - 1) * b ≤ A * (U.batch k t).card)
    (hg : ∀ t < T, ∀ z r, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun r : Reg T Θ => -Reg.put (T := T) (t + 1) (gradient (U.loss z) (U.opt.param (U.opt.regState r t)))) r‖
      ≤ C * (1 + ‖r‖) ^ c)
    (hs : ∀ z r, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun r : Reg T Θ => U.score z (U.opt.param (U.opt.regState r T))) r‖ ≤ C * (1 + ‖r‖) ^ c) :
    LHypP (U.spec h) P T A C₀ C c fun _ => 1 := by
  have hA0 : (0 : ℝ) ≤ A := zero_le_one.trans hA
  have hone : ∀ t τ : ℕ, |(if τ = t then (1 : ℝ) else 0)| ≤ A := fun t τ => by
    split_ifs
    · rw [abs_one]; exact hA
    · rw [abs_zero]; exact hA0
  have hgs : ∀ z, ContDiff ℝ ∞ (gradient (U.loss z)) := fun z =>
    ((InnerProductSpace.toDual ℝ Θ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp (contDiff_infty_iff_fderiv.1 (h.loss_smooth z)).2
  have hst : ∀ x : Pt K b → Z, stackNorm (U.spec h).read x = stackNorm (fun _ : Z => ContinuousLinearMap.id ℝ (Reg T Θ)) x := fun x => rfl
  have hsc : ∀ x y : Pt K b → Z, stackNorm (U.spec h).read x = stackNorm (U.spec h).read y := fun x y => rfl
  exact
    { init_le := h0
      α_le := fun t _ τ _ => hone t τ
      β_le := fun t _ τ _ => hone t τ
      γ_le := fun t _ τ _ => hone t τ
      wt_le := fun k t ht p => by
        show |(if p ∈ U.batch k t then ((K : ℝ) - 1) * b / (U.batch k t).card else 0)| ≤ A
        split_ifs with hp
        · have hc : (0 : ℝ) < (U.batch k t).card := by exact_mod_cast card_pos.mpr ⟨p, hp⟩
          have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast k.pos
          have h1 : 0 ≤ ((K : ℝ) - 1) * b := mul_nonneg (by linarith) (Nat.cast_nonneg _)
          rw [abs_of_nonneg (div_nonneg h1 hc.le)]
          exact (div_le_iff₀ hc).mpr (hw k t ht)
        · rw [abs_zero]; exact hA0
      grad_smooth := fun t z => by
        by_cases ht : t < T
        · have h1 : ContDiff ℝ ∞ fun r : Reg T Θ => -Reg.put (T := T) (t + 1) (gradient (U.loss z) (U.opt.param (U.opt.regState r t))) :=
            ((-Reg.put (T := T) (Θ := Θ) (t + 1)).contDiff).comp ((hgs z).comp (U.opt.param.contDiff.comp (h.state_smooth t ht.le)))
          exact_mod_cast contDiff_infty.1 h1 3
        · have h1 : (Reg.put (t + 1) : Θ →L[ℝ] Reg T Θ) = 0 := Reg.put_of_lt (by omega)
          have h2 : (U.spec h).grad t z = fun _ => 0 := by
            funext r
            show -Reg.put (T := T) (t + 1) _ = _
            rw [h1]
            simp
          rw [h2]
          exact contDiff_const
      grad_le := hg
      score_smooth := fun z => by
        have h1 : ContDiff ℝ ∞ fun r : Reg T Θ => U.score z (U.opt.param (U.opt.regState r T)) :=
          (h.score_smooth z).comp (U.opt.param.contDiff.comp (h.state_smooth T le_rfl))
        exact_mod_cast contDiff_infty.1 h1 3
      score_le := hs
      dir_int := fun q ϑ => integrable_const (‖ϑ‖ ^ q)
      dir_mom := fun q ϑ => by
        have h1 : ∫ _z : Z, ‖ϑ‖ ^ q ∂P = 1 * ‖ϑ‖ ^ q := by simp
        exact h1.le
      op_int := fun q => by
        rcases isEmpty_or_nonempty (Pt K b → Z) with he | ⟨⟨x₀⟩⟩
        · exact Integrable.of_isEmpty
        · have h1 : (fun x : Pt K b → Z => stackNorm (U.spec h).read x ^ q) = fun _ => stackNorm (U.spec h).read x₀ ^ q := by
            funext x
            rw [hsc x x₀]
          rw [h1]
          exact integrable_const _
      op_mom := fun q => by
        have h1 : ∀ x : Pt K b → Z, stackNorm (U.spec h).read x ^ q ≤ √((K : ℝ) * b) ^ q := fun x =>
          pow_le_pow_left₀ (stackNorm_nonneg _ x) ((hst x).le.trans (stackNorm_id_le x)) q
        rw [one_mul]
        calc ∫ x, stackNorm (U.spec h).read x ^ q ∂sampleLaw K b P ≤ ∫ _x, √((K : ℝ) * b) ^ q ∂sampleLaw K b P := by
              rcases isEmpty_or_nonempty (Pt K b → Z) with he | ⟨⟨x₀⟩⟩
              · simp [Measure.eq_zero_of_isEmpty]
              · have h2 : (fun x : Pt K b → Z => stackNorm (U.spec h).read x ^ q) = fun _ => stackNorm (U.spec h).read x₀ ^ q := by
                  funext x
                  rw [hsc x x₀]
                refine integral_mono (by rw [h2]; exact integrable_const _) (integrable_const _) h1
          _ = √((K : ℝ) * b) ^ q := by simp }

end cv

end TrainSetup

/-! ## Models and the general theorem -/

/-- **A model with parameters in a fixed finite-dimensional space `Θ`.** `loss l z θ` is the training loss and `score l z θ` the evaluation score of the sample `z` at the parameters `θ`;
`l : Λ` are exogenous quantities that do not depend on the data, for example frozen weights. Both are smooth in `θ`, with derivatives of every order bounded by a polynomial in `‖θ‖`,
uniformly in the sample and in `l`. Token sequences over a finite vocabulary and inputs from a bounded set are covered. -/
structure ParamModel (Z Θ Λ : Type*) [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [MeasurableSpace Θ] where
  loss : Λ → Z → Θ → ℝ
  score : Λ → Z → Θ → ℝ
  loss_temp : UTemp fun q : Λ × Z => loss q.1 q.2
  score_temp : UTemp fun q : Λ × Z => score q.1 q.2
  meas_grad : ∀ l, Measurable (uncurry fun z => gradient (loss l z))
  meas_score : ∀ l, Measurable (uncurry (score l))

/-- Samples with finitely or countably many values (token sequences, masks, labels): measurability is automatic. -/
noncomputable def ParamModel.ofCountable {Z Θ Λ : Type*} [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [CompleteSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] (loss score : Λ → Z → Θ → ℝ) (h1 : UTemp fun q : Λ × Z => loss q.1 q.2)
    (h2 : UTemp fun q : Λ × Z => score q.1 q.2) : ParamModel Z Θ Λ where
  loss := loss
  score := score
  loss_temp := h1
  score_temp := h2
  meas_grad l := tok_measurable_side measurable_id (fun z => gradient (loss l z)) fun z => (h1.gradient.1 (l, z)).continuous
  meas_score l := tok_measurable_side measurable_id (score l) fun z => (h2.1 (l, z)).continuous

section main
variable {Z Θ Λ : Type} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*}

/-- `K`-fold training of the model `M`, exogenous quantities `l`, optimizer `O`, initial parameters `init k`, batches `B k t`. -/
def ParamModel.setup (M : ParamModel Z Θ Λ) (l : Λ) (O : Optimizer Θ V) {K b : ℕ} (init : Fin K → Θ) (B : Fin K → ℕ → Finset (Pt K b)) : TrainSetup Z Θ V K b where
  loss := M.loss l
  score := M.score l
  opt := O
  init := init
  batch := B

omit [BorelSpace Θ] in
theorem ParamModel.regular (M : ParamModel Z Θ Λ) (l : Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) (h : H) {K b : ℕ} (init : Fin K → Θ)
    (B : Fin K → ℕ → Finset (Pt K b)) : (M.setup l (O h) init B).Regular T where
  loss_smooth z := M.loss_temp.1 (l, z)
  score_smooth z := M.score_temp.1 (l, z)
  meas_grad := M.meas_grad l
  meas_score := M.meas_score l
  state_smooth t ht := (hO.state_temp t ht).1 h
  step_diff := hO.step_diff h

omit [MeasurableSpace Θ] [BorelSpace Θ] [FiniteDimensional ℝ Θ] in
/-- The parameters after `t` steps are a uniformly temperate function of the register. -/
theorem SmoothFamily.param_temp {T : ℕ} {O : H → Optimizer Θ V} (hO : SmoothFamily T O) {t : ℕ} (ht : t ≤ T) :
    UTemp fun (h : H) (r : Reg T Θ) => (O h).param ((O h).regState r t) := by
  obtain ⟨C, hC⟩ := hO.param_bdd
  have h1 : (fun p : (V →L[ℝ] Θ) × V => p.1 p.2).HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ (V →L[ℝ] Θ)).bilinear_hasTemperateGrowth (ContinuousLinearMap.fst ℝ (V →L[ℝ] Θ) V).hasTemperateGrowth
      (ContinuousLinearMap.snd ℝ (V →L[ℝ] Θ) V).hasTemperateGrowth
  exact UTemp.comp_left h1 ((UTemp.const_bdd hC).prodMk (hO.state_temp t ht))

omit [BorelSpace Θ] in
/-- Uniform constants for the register form of a model trained by a smooth family of optimizers. -/
theorem smooth_optimizer_const (M : ParamModel Z Θ Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) : ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧
    (∀ (l : Λ) (h : H), ∀ t < T, ∀ (z : Z) (r : Reg T Θ), ∀ i ≤ 3,
      ‖iteratedFDeriv ℝ i (fun r : Reg T Θ => -Reg.put (T := T) (t + 1) (gradient (M.loss l z) ((O h).param ((O h).regState r t)))) r‖ ≤ C * (1 + ‖r‖) ^ c) ∧
    (∀ (l : Λ) (h : H) (z : Z) (r : Reg T Θ), ∀ i ≤ 3,
      ‖iteratedFDeriv ℝ i (fun r : Reg T Θ => M.score l z ((O h).param ((O h).regState r T))) r‖ ≤ C * (1 + ‖r‖) ^ c) := by
  have h1 : UTemp fun (q : ((Λ × Z) × H) × Fin T) (r : Reg T Θ) =>
      -Reg.put (T := T) ((q.2 : ℕ) + 1) (gradient (M.loss q.1.1.1 q.1.1.2) ((O q.1.2).param ((O q.1.2).regState r q.2))) :=
    UTemp.prod_finite (f := fun (q : (Λ × Z) × H) (t : Fin T) (r : Reg T Θ) =>
        -Reg.put (T := T) ((t : ℕ) + 1) (gradient (M.loss q.1.1 q.1.2) ((O q.2).param ((O q.2).regState r t)))) fun t =>
      ((M.loss_temp.gradient.comp_prod (hO.param_temp t.isLt.le)).clm (-Reg.put (T := T) (Θ := Θ) ((t : ℕ) + 1)))
  have h2 : UTemp fun (q : (Λ × Z) × H) (r : Reg T Θ) => M.score q.1.1 q.1.2 ((O q.2).param ((O q.2).regState r T)) :=
    M.score_temp.comp_prod (hO.param_temp le_rfl)
  obtain ⟨C₁, c₁, h1C, b1⟩ := h1.unif 3
  obtain ⟨C₂, c₂, h2C, b2⟩ := h2.unif 3
  have mono : ∀ {C C' : ℝ} {c c' : ℕ} (r : ℝ), 1 ≤ C → C ≤ C' → c ≤ c' → 0 ≤ r → C * (1 + r) ^ c ≤ C' * (1 + r) ^ c' := by
    intro C C' c c' r hC hCC hcc hr
    exact mul_le_mul hCC (pow_le_pow_right₀ (by linarith) hcc) (by positivity) (by linarith)
  exact ⟨max C₁ C₂, max c₁ c₂, h1C.trans (le_max_left _ _),
    fun l h t ht z r i hi => (b1 (((l, z), h), ⟨t, ht⟩) r i hi).trans (mono ‖r‖ h1C (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)),
    fun l h z r i hi => (b2 ((l, z), h) r i hi).trans (mono ‖r‖ h2C (le_max_right _ _) (le_max_right _ _) (norm_nonneg _))⟩

/-- The table of constants: it depends on the number of folds and steps, the batch fraction, the bound on the initial parameters, and the constants of the model and the optimizer family. -/
noncomputable def optConst (K T : ℕ) (hK : 2 ≤ K) (A C₀ C : ℝ) (hC : 1 ≤ C) (c : ℕ) : ConstP where
  K := K
  T := T
  c := c
  A := max A 1
  C₀ := max C₀ 1
  C := C
  Cp := fun _ => 1
  two_le_K := hK
  one_le_A := le_max_right _ _
  one_le_C₀ := le_max_right _ _
  one_le_C := hC
  one_le_Cp := fun _ => le_rfl

/-- The register form as an instance of the interval theorem. -/
noncomputable def ParamModel.inst (M : ParamModel Z Θ Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) {K : ℕ} (hK : 2 ≤ K) {ρ C₀ C : ℝ} {c : ℕ} (hC : 1 ≤ C)
    (hg : ∀ (l : Λ) (h : H), ∀ t < T, ∀ (z : Z) (r : Reg T Θ), ∀ i ≤ 3,
      ‖iteratedFDeriv ℝ i (fun r : Reg T Θ => -Reg.put (T := T) (t + 1) (gradient (M.loss l z) ((O h).param ((O h).regState r t)))) r‖ ≤ C * (1 + ‖r‖) ^ c)
    (hs : ∀ (l : Λ) (h : H) (z : Z) (r : Reg T Θ), ∀ i ≤ 3,
      ‖iteratedFDeriv ℝ i (fun r : Reg T Θ => M.score l z ((O h).param ((O h).regState r T))) r‖ ≤ C * (1 + ‖r‖) ^ c)
    {b : ℕ} (hb : 2 ≤ b) (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (h : H) (init : Fin K → Θ) (B : Fin K → ℕ → Finset (Pt K b)) (hi : ∀ k, ‖init k‖ ≤ C₀)
    (hB : TrainBatches K b T ρ B) : LInstP.{0} (optConst K T hK ρ (‖(Reg.put 0 : Θ →L[ℝ] Reg T Θ)‖ * C₀) C hC c) where
  b := b
  two_le_b := hb
  Z := Z
  Θ := Reg T Θ
  E := Reg T Θ
  P := P
  S := (M.setup l (O h) init B).spec (M.regular l hO h init B)
  hyp := TrainSetup.spec_hyp (M.regular l hO h init B) P (le_max_right _ _)
    (fun k => ((Reg.put 0 : Θ →L[ℝ] Reg T Θ).le_opNorm_of_le (hi k)).trans (le_max_left _ _))
    (fun k t ht => (hB.size k t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))) (hg l h) (hs l h)

/-- **Error bars for models trained by any smooth optimizer.** Fix the model `M` (parameters in a finite-dimensional space, fixed), a smooth family of optimizers `O h`, the number of folds
`K ≥ 2`, the number of steps `T`, the batch fraction `1/ρ` and a bound `C₀`. For every tolerance `η` there is `n₀` such that, for all fold sizes `b ≥ n₀`, all sample laws `P`, all
exogenous quantities `l`, all optimizers of the family, all initial parameters with `‖init k‖ ≤ C₀` and all batch schedules (nonempty sets of training points, at least the fraction
`1/ρ` of the training set): if the true variance satisfies `σ² ≤ s²`, the four conclusions `BarsOK` hold for the `K`-fold procedure `cv` and for the table of readings `table`, which is
computed from the saved run by differentiating the optimizer's own update. -/
theorem smooth_optimizer_bars (M : ParamModel Z Θ Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) {K : ℕ} (hK : 2 ≤ K) (ρ C₀ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (h : H) (init : Fin K → Θ) (B : Fin K → ℕ → Finset (Pt K b)),
      (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
        σ ^ 2 ≤ ((M.setup l (O h) init B).cv T (M.regular l hO h init B)).s2 P →
          BarsOK ((M.setup l (O h) init B).cv T (M.regular l hO h init B)) P ((M.setup l (O h) init B).table T) τ z α η := by
  obtain ⟨C, c, hC, hg, hs⟩ := smooth_optimizer_const M hO
  obtain ⟨n₀, hn⟩ := LInstP.bars_ok.{0} (optConst K T hK ρ (‖(Reg.put 0 : Θ →L[ℝ] Reg T Θ)‖ * C₀) C hC c) hσ hz hτ hη
  refine ⟨max n₀ 2, fun b hb P _ l h init B hi hB hs2 => ?_⟩
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  have hL : ((K : ℝ) - 1) * b ≠ 0 := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    nlinarith
  have key := hn (M.inst hO hK hC hg hs hb2 P l h init B hi hB) ((le_max_left _ _).trans hb)
  rw [TrainSetup.cv_eq_spec _ _ hL, ← TrainSetup.spec_dfold (M.regular l hO h init B) hL]
  rw [TrainSetup.cv_eq_spec _ _ hL] at hs2
  exact key hs2

/-- **Errors of the variance estimates, no lower bound on the true variance.** For every `ε > 0` there is a constant `C`, the same for all sample laws, all
optimizers of the family, all initial parameters with `‖init k‖ ≤ C₀` and all batch schedules, such that for all `b ≥ 2`: the estimate `V̂` from deletion retraining is integrable and
`E|V̂ - s²| ≤ C n^{-1/2+ε}`, and for `1 ≤ m ≤ b` source points per fold the readings from one training run have mean absolute error at most `C n^ε (m/n + m^{-1/2} + n^{-1/2})`. -/
theorem smooth_optimizer_error (M : ParamModel Z Θ Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) {K : ℕ} (hK : 2 ≤ K) (ρ C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 2 ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (h : H) (init : Fin K → Θ) (B : Fin K → ℕ → Finset (Pt K b)),
      (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
        (Integrable (fun x => ((M.setup l (O h) init B).cv T (M.regular l hO h init B)).Vhat x) (sampleLaw K b P) ∧
          ∫ x, |((M.setup l (O h) init B).cv T (M.regular l hO h init B)).Vhat x - ((M.setup l (O h) init B).cv T (M.regular l hO h init B)).s2 P| ∂sampleLaw K b P
            ≤ C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ b → ReadRad ((M.setup l (O h) init B).cv T (M.regular l hO h init B)) P ((M.setup l (O h) init B).table T) m
          (C * ((K : ℝ) * b) ^ ε * ((m : ℝ) / ((K : ℝ) * b) + 1 / √(m : ℝ) + 1 / √((K : ℝ) * b))) := by
  obtain ⟨C, c, hC, hg, hs⟩ := smooth_optimizer_const M hO
  obtain ⟨C', hC0, h1⟩ := (trace_reading_history_rad_response.{0} (optConst K T hK ρ (‖(Reg.put 0 : Θ →L[ℝ] Reg T Θ)‖ * C₀) C hC c)).1 ε hε
  refine ⟨C', hC0, fun b hb2 P _ l h init B hi hB => ?_⟩
  have hL : ((K : ℝ) - 1) * b ≠ 0 := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    nlinarith
  have key := h1 (M.inst hO hK hC hg hs hb2 P l h init B hi hB).toR
  rw [TrainSetup.cv_eq_spec _ _ hL, ← TrainSetup.spec_dfold (M.regular l hO h init B) hL]
  exact ⟨⟨key.1.1, key.1.2⟩, key.2⟩

end main

end CVNet
