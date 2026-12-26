import CVNet.NoiseReduction
/-! # Error bars for training with dropout or random augmentation, with any smooth optimizer

* `NoisyModel`: a model whose training loss depends on the fold and on the step; the evaluation score does not;
* `noisy_training_bars`: the interval theorem for every smooth optimizer; `noisy_training_error`: the error bounds of the variance estimates;
* `NoisyModel.ofNoise`: a sample holds an observation and its noise, one draw for every fold and step; the score does not see the noise, so the target is the expected score of the trained models without noise. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

/-- **A model whose training loss depends on the fold and on the step.** The parameters live in `ℝ^ι`, fixed. `loss l k t z θ` is the training loss of the sample `z` in fold `k` at step `t < T`, `score l z θ` the
evaluation score; `l : Λ` are exogenous quantities, for example frozen weights. All of them are smooth in `θ`, with derivatives of every order bounded by a polynomial in `‖θ‖`, uniformly in the sample and in `l`. -/
structure NoisyModel (Z ι Λ : Type*) [MeasurableSpace Z] [Fintype ι] (K T : ℕ) where
  loss : Λ → Fin K → ℕ → Z → EuclideanSpace ℝ ι → ℝ
  score : Λ → Z → EuclideanSpace ℝ ι → ℝ
  loss_temp : ∀ k, ∀ t < T, UTemp fun q : Λ × Z => loss q.1 k t q.2
  score_temp : UTemp fun q : Λ × Z => score q.1 q.2
  meas_loss : ∀ l k, ∀ t < T, Measurable (uncurry (loss l k t))
  meas_grad : ∀ l k, ∀ t < T, Measurable (uncurry fun z => gradient (loss l k t z))
  meas_score : ∀ l, Measurable (uncurry (score l))

section model
variable {Z ι Λ : Type} [MeasurableSpace Z] [Fintype ι] {K T : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*}

/-- `K`-fold training of the model `M`, exogenous quantities `l`, optimizer `O`, initial parameters `init k`, batches `B k t`. -/
def NoisyModel.setup (M : NoisyModel Z ι Λ K T) (l : Λ) (O : Optimizer (EuclideanSpace ℝ ι) V) {b : ℕ} (init : Fin K → EuclideanSpace ℝ ι) (B : Fin K → ℕ → Finset (Pt K b)) :
    NoisySetup Z (EuclideanSpace ℝ ι) V K b where
  loss := M.loss l
  score := M.score l
  opt := O
  init := init
  batch := B

/-- The model with a clock as second parameter group. -/
noncomputable def NoisyModel.ext (M : NoisyModel Z ι Λ K T) : ParamModel Z (EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T))) Λ where
  loss l z := clockLoss fun q => M.loss l q.1 q.2 z
  score l z ϑ := M.score l z (group₁ ϑ)
  loss_temp := by
    refine UTemp.sum univ (f := fun (q : Fin K × Fin T) (a : Λ × Z) (ϑ : EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T))) => group₂ ϑ q * M.loss a.1 q.1 q.2 a.2 (group₁ ϑ)) fun q _ => ?_
    exact ((UTemp.of_temperate (Λ := Λ × Z) (group₂ : EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)) →L[ℝ] Clock K T).hasTemperateGrowth).coord q).mul
      ((M.loss_temp q.1 q.2 q.2.isLt).comp (UTemp.of_temperate (group₁ : EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)) →L[ℝ] EuclideanSpace ℝ ι).hasTemperateGrowth))
  score_temp := M.score_temp.comp (UTemp.of_temperate (group₁ : EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)) →L[ℝ] EuclideanSpace ℝ ι).hasTemperateGrowth)
  meas_grad l := by
    have h1 : (uncurry fun z => gradient (clockLoss fun q : Fin K × Fin T => M.loss l q.1 q.2 z))
        = fun p : Z × EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)) => extend₁ (∑ q, group₂ p.2 q • gradient (M.loss l q.1 q.2 p.1) (group₁ p.2)) + extend₂ (WithLp.toLp 2 fun q => M.loss l q.1 q.2 p.1 (group₁ p.2)) :=
      funext fun p => gradient_clockLoss (ℓ := fun q : Fin K × Fin T => M.loss l q.1 q.2 p.1) (fun q => ((M.loss_temp q.1 q.2 q.2.isLt).1 (l, p.1)).differentiable (by simp)) p.2
    rw [h1]
    have m1 : Measurable fun p : Z × EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)) => (p.1, (group₁ p.2 : EuclideanSpace ℝ ι)) :=
      measurable_fst.prodMk ((group₁ : EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)) →L[ℝ] EuclideanSpace ℝ ι).continuous.measurable.comp measurable_snd)
    have m2 : ∀ q : Fin K × Fin T, Measurable fun p : Z × EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)) => (group₂ p.2 : Clock K T) q := fun q =>
      ((EuclideanSpace.proj q : Clock K T →L[ℝ] ℝ).comp (group₂ : EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)) →L[ℝ] Clock K T)).continuous.measurable.comp measurable_snd
    refine (extend₁.continuous.measurable.comp (Finset.measurable_fun_sum _ fun q _ => (m2 q).smul ((M.meas_grad l q.1 q.2 q.2.isLt).comp m1))).add (extend₂.continuous.measurable.comp ?_)
    have m3 : Measurable fun (p : Z × EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T))) (q : Fin K × Fin T) => M.loss l q.1 q.2 p.1 (group₁ p.2) :=
      Measurable.of_eval fun q => (M.meas_loss l q.1 q.2 q.2.isLt).comp m1
    exact (PiLp.continuous_toLp 2 fun _ : Fin K × Fin T => ℝ).measurable.comp m3
  meas_score l := (M.meas_score l).comp (measurable_fst.prodMk ((group₁ : EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)) →L[ℝ] EuclideanSpace ℝ ι).continuous.measurable.comp measurable_snd))

theorem NoisyModel.smooth (M : NoisyModel Z ι Λ K T) (l : Λ) {O : H → Optimizer (EuclideanSpace ℝ ι) V} (hO : SmoothFamily T O) (h : H) {b : ℕ} (init : Fin K → EuclideanSpace ℝ ι)
    (B : Fin K → ℕ → Finset (Pt K b)) : (M.setup l (O h) init B).Smooth T where
  loss_smooth k t ht z := (M.loss_temp k t ht).1 (l, z)
  score_smooth z := M.score_temp.1 (l, z)
  step_diff := hO.step_diff h

/-- The optimizers of the family next to the clock. -/
theorem SmoothFamily.withClock {O : H → Optimizer (EuclideanSpace ℝ ι) V} (hO : SmoothFamily T O) (K : ℕ) : SmoothFamily T fun h : H × Unit => (O h.1).groups (clock K T) :=
  hO.groups (clock_smooth K T)

theorem NoisyModel.ext_regular (M : NoisyModel Z ι Λ K T) (l : Λ) {O : H → Optimizer (EuclideanSpace ℝ ι) V} (hO : SmoothFamily T O) (h : H) {b : ℕ} (init : Fin K → EuclideanSpace ℝ ι)
    (B : Fin K → ℕ → Finset (Pt K b)) : ((M.setup l (O h) init B).ext T).Regular T :=
  M.ext.regular l (hO.withClock K) (h, ()) (fun k => joinGroups (init k, tick K T k 0)) B

/-- **The `K`-fold procedure**: `φ x k D ζ` is the score, without noise, at `ζ` of the model of fold `k` trained with noise and without the points `D`. -/
noncomputable def NoisyModel.cv (M : NoisyModel Z ι Λ K T) (l : Λ) {O : H → Optimizer (EuclideanSpace ℝ ι) V} (hO : SmoothFamily T O) (h : H) {b : ℕ} (init : Fin K → EuclideanSpace ℝ ι)
    (B : Fin K → ℕ → Finset (Pt K b)) : CVArray Z K b where
  φ := (M.setup l (O h) init B).phi T
  reads := by
    rw [← NoisySetup.ext_phi (M.smooth l hO h init B)]
    exact (((M.setup l (O h) init B).ext T).cv T (M.ext_regular l hO h init B)).reads
  meas := by
    rw [← NoisySetup.ext_phi (M.smooth l hO h init B)]
    exact (((M.setup l (O h) init B).ext T).cv T (M.ext_regular l hO h init B)).meas

theorem NoisyModel.cv_eq_ext (M : NoisyModel Z ι Λ K T) (l : Λ) {O : H → Optimizer (EuclideanSpace ℝ ι) V} (hO : SmoothFamily T O) (h : H) {b : ℕ} (init : Fin K → EuclideanSpace ℝ ι)
    (B : Fin K → ℕ → Finset (Pt K b)) : M.cv l hO h init B = ((M.setup l (O h) init B).ext T).cv T (M.ext_regular l hO h init B) :=
  CVArray.ext_phi fun x k D ζ => (congrFun (congrFun (congrFun (congrFun (NoisySetup.ext_phi (M.smooth l hO h init B)) x) k) D) ζ).symm

/-- Bound for the initial parameters next to the clock. -/
theorem norm_joinGroups_tick_le {C₀ : ℝ} {θ : EuclideanSpace ℝ ι} (hθ : ‖θ‖ ≤ C₀) (k : Fin K) (t : ℕ) :
    ‖joinGroups (θ, tick K T k t)‖ ≤ ‖(joinGroups : EuclideanSpace ℝ ι × Clock K T →L[ℝ] EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)))‖ * max C₀ 1 :=
  (joinGroups : EuclideanSpace ℝ ι × Clock K T →L[ℝ] EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T))).le_opNorm_of_le ((Prod.norm_def _).le.trans (max_le_max hθ (norm_tick_le k t)))

/-- **Error bars for training with dropout or random augmentation, any smooth optimizer.** Fix a model whose training loss depends on fold and step (`NoisyModel`), a smooth family of optimizers `O h`, the number of folds
`K ≥ 2`, the number of steps `T`, the batch fraction `1/ρ` and a bound `C₀`. For every tolerance `η` there is `n₀` such that, for all fold sizes `b ≥ n₀`, all sample laws `P`, all exogenous quantities `l`, all optimizers
of the family, all initial parameters with `‖init k‖ ≤ C₀` and all batch schedules (nonempty sets of training points, at least the fraction `1/ρ` of the training set): if the true variance satisfies `σ² ≤ s²`, the four
conclusions `BarsOK` hold for the `K`-fold procedure `cv` and for the table of readings `table`, which is computed from the saved run with the noise of that run. -/
theorem noisy_training_bars (M : NoisyModel Z ι Λ K T) {O : H → Optimizer (EuclideanSpace ℝ ι) V} (hO : SmoothFamily T O) (hK : 2 ≤ K) (ρ C₀ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (h : H) (init : Fin K → EuclideanSpace ℝ ι) (B : Fin K → ℕ → Finset (Pt K b)),
      (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B → σ ^ 2 ≤ (M.cv l hO h init B).s2 P → BarsOK (M.cv l hO h init B) P ((M.setup l (O h) init B).table T) τ z α η := by
  obtain ⟨n₀, hn⟩ := smooth_optimizer_bars M.ext (hO.withClock K) hK ρ (‖(joinGroups : EuclideanSpace ℝ ι × Clock K T →L[ℝ] EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)))‖ * max C₀ 1) hσ hz hτ hη
  refine ⟨n₀, fun b hb P _ l h init B hi hB hs => ?_⟩
  rw [M.cv_eq_ext l hO h init B] at hs ⊢
  rw [← NoisySetup.ext_table (M.smooth l hO h init B)]
  exact hn b hb P l (h, ()) (fun k => joinGroups (init k, tick K T k 0)) B (fun k => norm_joinGroups_tick_le (hi k) k 0) hB hs

/-- **Errors of the variance estimates for training with dropout or random augmentation, no lower bound on the true variance.** For every `ε > 0` there is a constant `C`, the same for all
sample laws, all optimizers of the family, all initial parameters with `‖init k‖ ≤ C₀` and all batch schedules, such that for all `b ≥ 2`: the estimate `V̂` from deletion retraining is integrable and
`E|V̂ - s²| ≤ C n^{-1/2+ε}`, and for `1 ≤ m ≤ b` source points per fold the readings from one training run have mean absolute error at most `C n^ε (m/n + m^{-1/2} + n^{-1/2})`. -/
theorem noisy_training_error (M : NoisyModel Z ι Λ K T) {O : H → Optimizer (EuclideanSpace ℝ ι) V} (hO : SmoothFamily T O) (hK : 2 ≤ K) (ρ C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 2 ≤ b → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (h : H) (init : Fin K → EuclideanSpace ℝ ι) (B : Fin K → ℕ → Finset (Pt K b)),
      (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
        (Integrable (fun x => (M.cv l hO h init B).Vhat x) (sampleLaw K b P) ∧ ∫ x, |(M.cv l hO h init B).Vhat x - (M.cv l hO h init B).s2 P| ∂sampleLaw K b P ≤ C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ b → ReadRad (M.cv l hO h init B) P ((M.setup l (O h) init B).table T) m
          (C * ((K : ℝ) * b) ^ ε * ((m : ℝ) / ((K : ℝ) * b) + 1 / √(m : ℝ) + 1 / √((K : ℝ) * b))) := by
  obtain ⟨C, hC0, hC⟩ := smooth_optimizer_error M.ext (hO.withClock K) hK ρ (‖(joinGroups : EuclideanSpace ℝ ι × Clock K T →L[ℝ] EuclideanSpace ℝ (ι ⊕ (Fin K × Fin T)))‖ * max C₀ 1) hε
  refine ⟨C, hC0, fun b hb P _ l h init B hi hB => ?_⟩
  rw [M.cv_eq_ext l hO h init B, ← NoisySetup.ext_table (M.smooth l hO h init B)]
  exact hC b hb P l (h, ()) (fun k => joinGroups (init k, tick K T k 0)) B (fun k => norm_joinGroups_tick_le (hi k) k 0) hB

/-! ## Samples that carry their noise -/

/-- **Dropout and random augmentation.** `loss l m x θ` is the training loss of the observation `x` under the noise `m : N` (a dropout mask, the random choices of an augmentation), `score l x θ` the evaluation score without
noise. A sample `z` holds the observation `obs z` and the noise `noise z k t` used in fold `k` at step `t`. Samples take finitely or countably many values, the noise finitely many. -/
noncomputable def NoisyModel.ofNoise {X N : Type} [Countable Z] [MeasurableSingletonClass Z] [Finite N] (obs : Z → X) (noise : Z → Fin K → Fin T → N)
    (loss : Λ → N → X → EuclideanSpace ℝ ι → ℝ) (score : Λ → X → EuclideanSpace ℝ ι → ℝ) (h1 : ∀ m, UTemp fun q : Λ × X => loss q.1 m q.2) (h2 : UTemp fun q : Λ × X => score q.1 q.2) :
    NoisyModel Z ι Λ K T where
  loss l k t z := if h : t < T then loss l (noise z k ⟨t, h⟩) (obs z) else fun _ => 0
  score l z := score l (obs z)
  loss_temp k t ht := by
    simp only [ht, dite_true]
    exact (UTemp.prod_finite (f := fun (q : Λ × X) (m : N) => loss q.1 m q.2) h1).reindex fun q : Λ × Z => ((q.1, obs q.2), noise q.2 k ⟨t, ht⟩)
  score_temp := h2.reindex fun q : Λ × Z => (q.1, obs q.2)
  meas_loss l k t ht := tok_measurable_side measurable_id (fun z : Z => if h : t < T then loss l (noise z k ⟨t, h⟩) (obs z) else fun _ => 0) fun z => by
    simp only [ht, dite_true]
    exact ((h1 _).1 (l, obs z)).continuous
  meas_grad l k t ht := tok_measurable_side measurable_id (fun z : Z => gradient (if h : t < T then loss l (noise z k ⟨t, h⟩) (obs z) else fun _ => 0)) fun z => by
    simp only [ht, dite_true]
    exact ((h1 _).gradient.1 (l, obs z)).continuous
  meas_score l := tok_measurable_side measurable_id (fun z : Z => score l (obs z)) fun z => (h2.1 (l, obs z)).continuous

end model

end CVNet
