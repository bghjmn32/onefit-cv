import CVNet.FineTuningRecipe
import CVNet.BertMiniAdamWExample
import CVNet.UniformBatches
/-! # The hypotheses of the theorem on the full fine-tuning recipe are satisfiable

BERT-Mini with two classes, all parameters trained with AdamW, clipping, noise in the training passes, random initial parameters near a checkpoint and random batches. The checkpoint predicts the class probabilities
`(3/4, 1/4)`, which are the true ones. For all learning rates up to some `r > 0` every seed is good: the expected cross-validated score is below the chance level by at least `1/20`.

* `NoisyModel.clipped_adamW_near_init`, `NoisyModel.clipped_adamW_keeps_score`: training with a small learning rate changes the scores little, uniformly in data, noise, batches and seeds;
* `bert_mini_recipe_example`: hence the conclusions of `transformer_fine_tuning_recipe`, with all seeds good;
* `bert_mini_recipe_uniform_batches`: the same with batches drawn uniformly at random, no hypothesis left;
* `bert_mini_dropout_example`: the usual settings: AdamW with `β₁ = 0.9`, `β₂ = 0.999`, weight decay `0.01`, clipping at `1`, dropout with rate `0.1`, uniformly drawn batches. -/

open MeasureTheory Finset Function

namespace CVNet
universe v

/-- The gradient fed to the optimizer is bounded by the largest gradient of a single sample. -/
theorem NoisySetup.norm_batchGrad_le {Z Θ V : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] {K b : ℕ} (U : NoisySetup Z Θ V K b)
    {G : ℝ} (hG : 0 ≤ G) {θ : Θ} (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) (h : ∀ z, ‖gradient (U.loss k t z) θ‖ ≤ G) : ‖U.batchGrad x k D t θ‖ ≤ G :=
  TrainSetup.norm_batchGrad_le (Z := Z) (V := V) { loss := U.loss k t, score := U.score, opt := U.opt, init := U.init, batch := U.batch } hG h x k D t

section near
variable {Z Λ ι : Type} [MeasurableSpace Z] [Fintype ι] {K T : ℕ}

/-- **Training with noise, clipping and AdamW with a small learning rate stays near the initial parameters**, uniformly in the data, the noise, the batches, the fold size, the clipping level and the other hyperparameters. -/
theorem NoisyModel.clipped_adamW_near_init (M : NoisyModel Z ι Λ K T) {ε : ℝ} (hε : 0 < ε) {A C₀ δ : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (b : ℕ) (l : Λ) (q : AdamWHP ι), q.Bdd T A → (∀ t < T, |q.lr t| ≤ r) → ∀ lvl : ℝ, 0 < lvl → ∀ (init : Fin K → EuclideanSpace ℝ ι) (B : Fin K → ℕ → Finset (Pt K b)),
      (∀ k, ‖init k‖ ≤ C₀) → ∀ (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)), ∀ t ≤ T, ‖(M.setup l ((adamW ε q).clip lvl) init B).theta x k D t - init k‖ ≤ δ := by
  have h1 : ∀ p : Fin K × Fin T, ∃ G : ℝ, 0 ≤ G ∧ ∀ (h : Λ × Z) (θ : EuclideanSpace ℝ ι), ‖θ‖ ≤ C₀ + δ → ‖gradient (M.loss h.1 p.1 p.2 h.2) θ‖ ≤ G := fun p =>
    (M.loss_temp p.1 p.2 p.2.isLt).gradient.bdd_on_ball (r := C₀ + δ) (by linarith)
  choose G hG hg using h1
  have hS : 0 ≤ ∑ p, G p := sum_nonneg fun p _ => hG p
  obtain ⟨r, hr, h⟩ := adamW_drift (ι := ι) hε T hA hC₀ hS hδ
  refine ⟨r, hr, fun b l q hq hlr lvl hlvl init B hi x k D => ?_⟩
  let U := M.setup l ((adamW ε q).clip lvl) init B
  refine h q hq hlr (init k) (U.state x k D) (fun t => clipVec lvl (U.batchGrad x k D t (U.theta x k D t))) (hi k) rfl (fun t _ => rfl) fun t ht hd => ?_
  have hθ : ‖U.theta x k D t‖ ≤ C₀ + δ := by
    have h4 := norm_add_le (init k) ((U.state x k D t).1 - init k)
    rw [add_sub_cancel] at h4
    exact h4.trans (add_le_add (hi k) hd)
  refine ((norm_clipVec_le hlvl _).trans (min_le_right _ _)).trans (U.norm_batchGrad_le hS x k D t fun z => ?_)
  exact (hg (k, ⟨t, ht⟩) (l, z) _ hθ).trans (single_le_sum (f := G) (fun p _ => hG p) (mem_univ (k, (⟨t, ht⟩ : Fin T))))

/-- **A small learning rate keeps the quality of the checkpoint.** If a checkpoint `θ₀` has expected score at most `s₀ - κ`, then for all learning rates at most `r` and all initial parameters within `r` of `θ₀` the
expected cross-validated score of the models trained with noise, clipping and AdamW is at most `s₀ - κ/2`. -/
theorem NoisyModel.clipped_adamW_keeps_score [Finite Z] [MeasurableSingletonClass Z] (M : NoisyModel Z ι Λ K T) {ε : ℝ} (hε : 0 < ε) {A C₀ κ c₀ : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ b : ℕ, K ≠ 0 → b ≠ 0 → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (q : AdamWHP ι) (hq : q.Bdd T A), (∀ t < T, |q.lr t| ≤ r) → ∀ (lvl : ℝ) (hl : c₀ ≤ lvl)
      (θ₀ : EuclideanSpace ℝ ι), ‖θ₀‖ ≤ C₀ → ∀ (init : Fin K → EuclideanSpace ℝ ι) (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k - θ₀‖ ≤ r) → ∀ s₀ : ℝ, ∫ ζ, M.score l ζ θ₀ ∂P ≤ s₀ - κ →
        ∫ x, (M.cv l ((adamW_smooth (ι := ι) hε T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) init B).Rhat x ∂sampleLaw K b P ≤ s₀ - κ / 2 := by
  obtain ⟨S, hS, hs⟩ := M.score_temp.lipschitz_on_ball (r := C₀ + 2) (by linarith)
  set δ : ℝ := min 1 (κ / 4 / (S + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hSδ : S * (δ + δ) ≤ κ / 2 := by
    have h1 : δ ≤ κ / 4 / (S + 1) := min_le_right _ _
    have h2 : S * (κ / 4 / (S + 1)) ≤ κ / 4 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    have h3 := (mul_le_mul_of_nonneg_left h1 hS).trans h2
    linarith
  obtain ⟨r, hr, hn⟩ := M.clipped_adamW_near_init hε hA (by linarith : (0 : ℝ) ≤ C₀ + 1) hδ0
  refine ⟨min r δ, lt_min hr hδ0, fun b hK hb P _ l q hq hlr lvl hl θ₀ hθ₀ init B hi s₀ h0 => ?_⟩
  have hi' : ∀ k, ‖init k‖ ≤ C₀ + 1 := fun k => by
    have h4 := norm_add_le θ₀ (init k - θ₀)
    rw [add_sub_cancel] at h4
    linarith [(hi k).trans (min_le_right r δ)]
  refine ((M.cv l ((adamW_smooth (ι := ι) hε T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) init B).expected_Rhat_le P hK hb (fun _ ζ => M.score l ζ θ₀) (κ := κ / 2) (fun x p => ?_) fun _ => h0).trans (by linarith)
  have h2 := hn b l q hq (fun t ht => (hlr t ht).trans (min_le_left _ _)) lvl (hc₀.trans_le hl) init B hi' x p.1 ∅ T le_rfl
  set θ : EuclideanSpace ℝ ι := (M.setup l ((adamW ε q).clip lvl) init B).theta x p.1 ∅ T with hθ
  have h3 : ‖θ - θ₀‖ ≤ δ + δ := by
    have h4 := norm_add_le (θ - init p.1) (init p.1 - θ₀)
    rw [sub_add_sub_cancel] at h4
    exact h4.trans (add_le_add h2 ((hi p.1).trans (min_le_right _ _)))
  have h5 : ‖θ‖ ≤ C₀ + 2 := by
    have h4 := norm_add_le θ₀ (θ - θ₀)
    rw [add_sub_cancel] at h4
    linarith
  have h6 := (le_abs_self _).trans ((hs (l, x p) θ₀ θ (by linarith) h5).trans ((mul_le_mul_of_nonneg_left h3 hS).trans hSδ))
  show M.score l (x p) θ ≤ _
  linarith

end near

/-- Every function on a finite sample space is bounded and measurable. -/
theorem bm_of_finite {X : Type*} [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X] (g : X → ℝ) : BM g := by
  refine ⟨measurable_of_countable g, ?_⟩
  obtain ⟨C, hC⟩ := (Set.finite_range fun x => |g x|).bddAbove
  exact ⟨C, fun x => hC ⟨x, rfl⟩⟩

/-- The expected value of a function of (input, label) does not change when independent noise is added to the sample. -/
theorem integral_withNoise {X W : Type*} [MeasurableSpace X] [MeasurableSpace W] {C : ℕ} (P : Measure (X × Fin C)) [IsProbabilityMeasure P] (μ : Measure W) [IsProbabilityMeasure μ] {g : X × Fin C → ℝ}
    (hg : BM g) : ∫ z, g (z.1.1, z.2) ∂withNoise P μ = ∫ z, g z ∂P := by
  have b1 : BM fun z : (X × W) × Fin C => g (z.1.1, z.2) := hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  unfold withNoise
  rw [integral_map measurable_withNoise.aemeasurable b1.1.aestronglyMeasurable]
  show ∫ z : (X × Fin C) × W, g z.1 ∂P.prod μ = _
  rw [integral_prod _ (hg.comp measurable_fst).integrable]
  simp

/-- **An example of the full recipe: every hypothesis holds and every seed is good.** BERT-Mini with two classes, all parameters trained. For every finite set of noise values with any factors `noise` on the network, damping
`ε > 0`, lower bound `c₀ > 0` of the clipping level, bound `A` of the schedules, batch fraction `1/ρ`, number of steps `T` and folds `K ≥ 2` there are a law `P` of (BERT input, label) with label noise `1/4`, a checkpoint `θ₀`
and `r > 0` such that for all large `b`, all laws of seed and noise, all AdamW hyperparameters with learning rates at most `r`, all clipping levels at least `c₀`, all random initial parameters within `r` of `θ₀` and all random
batches of training points with at least the fraction `1/ρ` of the training set, the conclusions `SeedBars` hold with all seeds good. -/
theorem bert_mini_recipe_example (N : ℕ) (hN : 0 < N) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {M' : Type} [MeasurableSpace M'] [Finite M'] [MeasurableSingletonClass M']
    (noise : M' → TfNoise (bertMini N 2) (bertMiniPlan N 2))
    {ε : ℝ} (hε : 0 < ε) {c₀ : ℝ} (hc₀ : 0 < c₀) {A : ℝ} (hA : 0 ≤ A) (ρ : ℝ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ (P : Measure (TfSide (bertMini N 2) × Fin 2)) (θ₀ : EuclideanSpace ℝ (bertMiniPlan N 2).Ix) (r : ℝ) (_ : IsProbabilityMeasure P), NoisyClass (1 / 4) P ∧ (∀ᵐ z ∂P, ClsInput (c := bertMini N 2) cls z.1) ∧ 0 < r ∧
      ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure (Fin K → Fin T → M')) [IsProbabilityMeasure μ]
        (q : AdamWHP (bertMiniPlan N 2).Ix) (hq : q.Bdd T A), (∀ t < T, |q.lr t| ≤ r) → ∀ (lvl : ℝ) (hl : c₀ ≤ lvl) (init : Ω → Fin K → EuclideanSpace ℝ (bertMiniPlan N 2).Ix)
        (B : Ω → Fin K → ℕ → Finset (Pt K b)), (∀ k, Measurable fun w => init w k) → (∀ w k, ‖init w k - θ₀‖ ≤ r) → SeedBatches K b T ρ B →
          let M := tfNoisyModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce K T noise
          SeedBars ν (fun w => M.cv (bertMiniBase N 2) ((adamW_smooth (ι := (bertMiniPlan N 2).Ix) hε T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) (init w) (B w)) (withNoise P μ)
            (fun w => (M.setup (bertMiniBase N 2) ((adamW ε q).clip lvl) (init w) (B w)).table T) Set.univ τ z α η := by
  let M := tfNoisyModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce K T noise
  obtain ⟨r₁, hr₁, h⟩ := M.clipped_adamW_keeps_score hε hA (zero_le_two : (0 : ℝ) ≤ 2) (κ := 1 / 10) (by norm_num) hc₀
  let P : Measure (TfSide (bertMini N 2) × Fin 2) := coinLaw (coinInput N hN cls)
  have iP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (coinLaw (coinInput N hN cls)))
  obtain ⟨n₀, hn⟩ := transformer_fine_tuning_recipe.{v} (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce K T hK noise hε hc₀ A ρ 3 (γ := 1 / 4) (κ₀ := 1 / 20) (by norm_num) (by norm_num) hz hτ hτ2 hη
  refine ⟨P, coinInit N, min r₁ 1, iP, coinLaw_noisy _, ae_coinLaw (coinInput_cls N hN cls), lt_min hr₁ one_pos, max n₀ 1,
    fun b hb {Ω} mΩ ν hν μ hμ q hq hlr lvl hl init B hm hi hB => ?_⟩
  have hI : SeedInit 3 init := ⟨hm, fun w k => by
    have h4 := norm_add_le (coinInit N) (init w k - coinInit N)
    rw [add_sub_cancel] at h4
    linarith [norm_coinInit_le N, (hi w k).trans (min_le_right r₁ 1)]⟩
  obtain ⟨-, h1⟩ := hn b ((le_max_left _ _).trans hb)
  have h2 := (@h1 Ω mΩ ν hν P iP μ hμ (coinLaw_noisy _) (bertMiniBase N 2) q hq lvl hl init B hI hB).2
  have iQ : IsProbabilityMeasure (withNoise P μ) := inferInstance
  have h0 : ∫ ζ, M.score (bertMiniBase N 2) ζ (coinInit N) ∂withNoise P μ ≤ chance 2 ce - 1 / 10 := by
    refine le_trans (le_of_eq ?_) (coinInit_beats_chance N hN cls ce)
    exact integral_withNoise P μ (g := fun z => (tfModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce).score (bertMiniBase N 2) z (coinInit N)) (bm_of_finite _)
  have e : {w | ∫ x, (M.cv (bertMiniBase N 2) ((adamW_smooth (ι := (bertMiniPlan N 2).Ix) hε T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) (init w) (B w)).Rhat x ∂sampleLaw K b (withNoise P μ) ≤ chance 2 ce - 1 / 20} = Set.univ :=
    Set.eq_univ_of_forall fun w => by
      have h3 := @h b (by omega) (by omega) (withNoise P μ) iQ (bertMiniBase N 2) q hq (fun t ht => (hlr t ht).trans (min_le_left _ _)) lvl hl (coinInit N) (norm_coinInit_le N) (init w) (B w)
        (fun k => (hi w k).trans (min_le_left _ _)) (chance 2 ce) h0
      exact h3.trans (by norm_num)
  rw [← e]
  exact h2

/-- **The same with batches drawn uniformly at random, no hypothesis left.** BERT-Mini with two classes, all parameters trained for `T` steps with AdamW (constant learning rate `r > 0`, weight decay `0.01`, `β₁ = 0.9`,
`β₂ = 0.999`) and clipping at the level `c₀`, from a checkpoint `θ₀`; at every step and in every fold the batch is a uniformly drawn set of `m` training points, `(K-1) b / ρ ≤ m ≤ (K-1) b`; the noise in the training passes has
any law `μ`. There are a law `P` of (input, label), `θ₀` and `r > 0` such that for all large `b` the conclusions `SeedBars` hold with all seeds good. -/
theorem bert_mini_recipe_uniform_batches (N : ℕ) (hN : 0 < N) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {M' : Type} [MeasurableSpace M'] [Finite M'] [MeasurableSingletonClass M']
    (noise : M' → TfNoise (bertMini N 2) (bertMiniPlan N 2))
    {ε : ℝ} (hε : 0 < ε) {c₀ : ℝ} (hc₀ : 0 < c₀) (ρ : ℝ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ (P : Measure (TfSide (bertMini N 2) × Fin 2)) (θ₀ : EuclideanSpace ℝ (bertMiniPlan N 2).Ix) (r : ℝ) (_ : IsProbabilityMeasure P) (hq : (standardAdamW (bertMiniPlan N 2).Ix r).Bdd T 1), 0 < r ∧
      ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ m : ℕ, (m : ℝ) ≤ ((K : ℝ) - 1) * b → ((K : ℝ) - 1) * b ≤ ρ * m → ∀ (μ : Measure (Fin K → Fin T → M')) [IsProbabilityMeasure μ],
        let M := tfNoisyModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce K T noise
        IsProbabilityMeasure (uniformDraw K b T m) ∧
        SeedBars (uniformDraw K b T m) (fun w => M.cv (bertMiniBase N 2) ((adamW_smooth (ι := (bertMiniPlan N 2).Ix) hε T 1).clip hc₀) (⟨standardAdamW _ r, hq⟩, ⟨c₀, le_rfl⟩) (fun _ => θ₀) w.batch) (withNoise P μ)
          (fun w => (M.setup (bertMiniBase N 2) ((adamW ε (standardAdamW _ r)).clip c₀) (fun _ => θ₀) w.batch).table T) Set.univ τ z α η := by
  obtain ⟨P, θ₀, r, iP, -, -, hr, n₀, h⟩ := bert_mini_recipe_example.{0} N hN cls ce K T hK noise hε hc₀ (A := 1) zero_le_one ρ hz hτ hτ2 hη
  have hr0 : 0 < min r 1 := lt_min hr one_pos
  refine ⟨P, θ₀, min r 1, iP, standardAdamW_bdd _ hr0 (min_le_right _ _) T, hr0, max n₀ 1, fun b hb m hm hρ μ hμ => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (le_max_right _ _).trans hb
  have hK1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hρ
      nlinarith
    · exact h0
  have hne : Nonempty (BatchDraw K b T m) := batchDraw_nonempty hm
  have iν : IsProbabilityMeasure (uniformDraw K b T m) := inferInstance
  refine ⟨iν, @h b ((le_max_left _ _).trans hb) (BatchDraw K b T m) _ (uniformDraw K b T m) iν μ hμ (standardAdamW _ (min r 1)) (standardAdamW_bdd _ hr0 (min_le_right _ _) T) (fun t _ => ?_) c₀ le_rfl
    (fun _ _ => θ₀) BatchDraw.batch (fun _ => measurable_const) (fun _ _ => ?_) (seedBatches_draw hm1 hρ)⟩
  · show |min r 1| ≤ r
    rw [abs_of_pos hr0]
    exact min_le_left _ _
  · rw [sub_self, norm_zero]
    exact hr.le

/-- The usual dropout of BERT: rate `0.1` for hidden states, attention probabilities and the pooled state; no LoRA path. -/
noncomputable def bertDropRates : DropRates where
  hidden := 1 / 10
  att := 1 / 10
  top := 1 / 10
  lora := 0

theorem bertDropRates_valid : bertDropRates.Valid where
  hidden := by unfold bertDropRates; norm_num
  att := by unfold bertDropRates; norm_num
  top := by unfold bertDropRates; norm_num
  lora := by unfold bertDropRates; norm_num

/-- **The recipe with its usual settings, no hypothesis left.** BERT-Mini with two classes, all parameters trained for `T` steps from a checkpoint `θ₀`: AdamW with constant learning rate `r > 0`, weight decay `0.01`, `β₁ = 0.9`,
`β₂ = 0.999`; clipping at the level `1`; dropout with rate `0.1` of the hidden states, the attention probabilities and the pooled state; at every step and in every fold a uniformly drawn batch of `m` training points,
`(K-1) b / ρ ≤ m ≤ (K-1) b`. There are a law `P` of (input, label), `θ₀` and `r > 0` such that for all large `b` the conclusions `SeedBars` hold, averaged over data, dropout and batches, with no bad seeds. -/
theorem bert_mini_dropout_example (N : ℕ) (hN : 0 < N) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ (P : Measure (TfSide (bertMini N 2) × Fin 2)) (θ₀ : EuclideanSpace ℝ (bertMiniPlan N 2).Ix) (r : ℝ) (_ : IsProbabilityMeasure P) (hq : (standardAdamW (bertMiniPlan N 2).Ix r).Bdd T 1), 0 < r ∧
      ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ m : ℕ, (m : ℝ) ≤ ((K : ℝ) - 1) * b → ((K : ℝ) - 1) * b ≤ ρ * m →
        let M := tfNoisyModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce K T (dropoutNoise (bertMini N 2) (bertMiniPlan N 2) bertDropRates)
        IsProbabilityMeasure (uniformDraw K b T m) ∧ IsProbabilityMeasure (dropoutLaw (bertMini N 2) (bertMiniPlan N 2) bertDropRates K T) ∧
        SeedBars (uniformDraw K b T m) (fun w => M.cv (bertMiniBase N 2) ((adamW_smooth (ι := (bertMiniPlan N 2).Ix) hε T 1).clip one_pos) (⟨standardAdamW _ r, hq⟩, ⟨1, le_rfl⟩) (fun _ => θ₀) w.batch)
          (withNoise P (dropoutLaw (bertMini N 2) (bertMiniPlan N 2) bertDropRates K T))
          (fun w => (M.setup (bertMiniBase N 2) ((adamW ε (standardAdamW _ r)).clip 1) (fun _ => θ₀) w.batch).table T) Set.univ τ z α η := by
  obtain ⟨P, θ₀, r, iP, hq, hr, n₀, h⟩ := bert_mini_recipe_uniform_batches N hN cls ce K T hK (dropoutNoise (bertMini N 2) (bertMiniPlan N 2) bertDropRates) hε one_pos ρ hz hτ hτ2 hη
  have iμ := isProbabilityMeasure_dropoutLaw (bertMini N 2) (bertMiniPlan N 2) bertDropRates_valid K T
  refine ⟨P, θ₀, r, iP, hq, hr, n₀, fun b hb m hm hρ => ?_⟩
  have h1 := @h b hb m hm hρ (dropoutLaw (bertMini N 2) (bertMiniPlan N 2) bertDropRates K T) iμ
  exact ⟨h1.1, iμ, h1.2⟩

end CVNet
