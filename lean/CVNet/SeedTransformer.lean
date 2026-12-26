import CVNet.SeedMeasurable
import CVNet.SgdBatches
import CVNet.Transformer.TokenNetworksUnbounded
/-! # Fine-tuning a Transformer with random initial values and random batches

No measurability assumption on the training procedure is left: the initial values of the trainable parameters are a bounded measurable function of the seed (`SeedInit`), the batches are a measurable
function of the seed (`SeedBatches`), and seed and data are independent. That losses and derivative tables are then jointly measurable in seed and data is proved (`tfVocab_seedMeas`).

* `transformer_random_seed`: coverage and width of all three intervals, averaged over initial values, batches and data;
* `transformer_random_seed_any_init`: the same for initial values with any law, for example Gaussian; a seed whose initial value is larger than `C₀` counts as a bad seed;
* `transformer_random_seed_error`: the error bounds, averaged in the same way. -/

open MeasureTheory Finset Function

namespace CVNet
universe v

/-- Random initial values: `init w k` is the initial value of fold `k` for the seed `w`. It is a measurable function of the seed, bounded by `C₀`. -/
structure SeedInit {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [MeasurableSpace V] {K : ℕ} (C₀ : ℝ) (init : Ω → Fin K → V) : Prop where
  meas : ∀ k, Measurable fun w => init w k
  bound : ∀ w k, ‖init w k‖ ≤ C₀

/-- Random batches: for every seed `w` the batches `B w k t` form a mini-batch schedule (`TrainBatches`: nonempty sets of training points of fold `k`, at least the fraction `1/ρ` of the training set), and for every set
`s` of observations the event `B w k t = s` is measurable. There are finitely many sets `s`, so this says that the batch is a random element. No independence between steps or folds is assumed. -/
structure SeedBatches {Ω : Type*} [MeasurableSpace Ω] (K b T : ℕ) (ρ : ℝ) (B : Ω → Fin K → ℕ → Finset (Pt K b)) : Prop where
  meas : ∀ k t s, MeasurableSet {w | B w k t = s}
  batches : ∀ w, TrainBatches K b T ρ (B w)

/-- A quantity computed from a random batch is a random variable. -/
theorem SeedBatches.measurable_comp {Ω : Type*} [MeasurableSpace Ω] {K b T : ℕ} {ρ : ℝ} {B : Ω → Fin K → ℕ → Finset (Pt K b)} (h : SeedBatches K b T ρ B) (k : Fin K) (t : ℕ)
    (g : Finset (Pt K b) → ℝ) : Measurable fun w => g (B w k t) := by
  classical
  have e : (fun w => g (B w k t)) = fun w => ∑ s : Finset (Pt K b), if B w k t = s then g s else 0 := by
    funext w
    rw [sum_ite_eq univ (B w k t) g, ite_eq_left (mem_univ _)]
  rw [e]
  exact Finset.measurable_fun_sum _ fun s _ => Measurable.ite (h.meas k t s) measurable_const measurable_const

section tf
variable (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ} {Ω : Type v} [MeasurableSpace Ω]

/-- The training procedures for the different seeds share the network and differ only in initial values and batch weights, which are measurable functions of the seed. -/
theorem tfVocab_seedTraining (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) {init : Ω → Fin K → TfTrain c f} (lr wd mom : ℕ → ℝ) {B : Ω → Fin K → ℕ → Finset (Pt K b)}
    {ρ : ℝ} {T : ℕ} (hi : ∀ k, Measurable fun w => init w k) (hB : SeedBatches K b T ρ B) :
    SeedTraining (tfVocab c f hR ce w₀ ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩) fun w => tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w)) where
  read _ := rfl
  grad _ := rfl
  score _ := rfl
  init := hi
  α _ _ := measurable_const
  β _ _ := measurable_const
  γ _ _ := measurable_const
  wt k t s := hB.measurable_comp k t fun S => if s ∈ S then ((K : ℝ) - 1) * b / S.card else 0

/-- **Fine-tuning a Transformer is jointly measurable in the seed and the data.** -/
theorem tfVocab_seedMeas (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) {init : Ω → Fin K → TfTrain c f} (lr wd mom : ℕ → ℝ) {B : Ω → Fin K → ℕ → Finset (Pt K b)}
    {ρ : ℝ} {T : ℕ} (hi : ∀ k, Measurable fun w => init w k) (hB : SeedBatches K b T ρ B) :
    SeedMeas (fun w => (tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).toCV T) (fun w => (tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).dfold T) := by
  refine (tfVocab_seedTraining c f hR ce w₀ lr wd mom hi hB).meas (fun t z => ?_) (fun z => ?_) T
  · exact ((tfNetE c f R hR ce).loss_temp.gradient.1 (w₀, z)).differentiable (by norm_num)
  · exact ((tfNetE c f R hR ce).score_temp.1 (w₀, z)).differentiable (by norm_num)

/-- **Error bars for fine-tuning a Transformer, with initial values of any law and batches drawn at random.** Architecture `c`, fine-tuning plan `f`, number of folds `K` and number of steps `T` are fixed, `0 < τ < 1/2`.
For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` of source counts contains an integer;
* let the seed `w` have any law `ν` on any measurable space and be independent of the data; let the initial values `init w` be a measurable function of the seed (any law, for example Gaussian) and the batches `B w` a random batch schedule; let `P` be
  a law of (input, label) with label noise at least `γ`, `w₀` a frozen weight vector with `‖w₀‖ ≤ R`, and `|lr t|, |wd t|, |mom t| ≤ A`. Then for every seed each step is the batch-average cross-entropy gradient plus weight decay plus
  momentum, and the conclusions `SeedBars` hold for the good seeds `G = {w | the initial values have norm ≤ C₀, and the expected cross-validated score with seed w is ≤ chance level - κ₀}`: over seed and data, the three intervals cover with
  probability within `η + P(w ∉ G)` of `1 - α`, and over the good seeds the mean of `|width / ideal width - 1|` is at most `η`. All events are measurable and all integrands are integrable. -/
theorem transformer_random_seed_any_init (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Ω → Fin K → TfTrain c f) (B : Ω → Fin K → ℕ → Finset (Pt K b)) (lr wd mom : ℕ → ℝ),
          (∀ k, Measurable fun w => init w k) → SeedBatches K b T ρ B → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
            (∀ w, TfSgdSteps c f hR ce w₀ (init w) lr wd mom (B w) T) ∧
            SeedBars ν (fun w => (tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).toCV T) P (fun w => (tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).dfold T)
              {w | (∀ k, ‖init w k‖ ≤ C₀) ∧
                ∫ x, ((tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).toCV T).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_minibatch_sgd c f hR ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hτ2 hη
  refine ⟨max n₀ 1, fun b hb => ⟨(hn b ((le_max_left _ _).trans hb)).1, fun {Ω} _ ν _ P _ hP w₀ init B lr wd mom hi hB h1 h2 h3 => ?_⟩⟩
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  have hm := tfVocab_seedMeas c f hR ce w₀ lr wd mom hi hB
  have hG : MeasurableSet {w | (∀ k, ‖init w k‖ ≤ C₀) ∧
      ∫ x, ((tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).toCV T).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀} := by
    have h4 : MeasurableSet {w | ∀ k, ‖init w k‖ ≤ C₀} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k => measurableSet_le (hi k).norm measurable_const
    exact h4.inter (hm.measurableSet_score P _)
  refine ⟨fun w => tfSgdSteps c f hR ce w₀ (init w) lr wd mom (B w) hK hb1 (hB.batches w),
    SeedBars.of_seeds hm (by omega) hb1 ν P hG hτ hz hη.le (fun w hw => ?_) (fun w _ => ?_) (fun w _ h' _ _ a _ => ⟨?_, fun ξ => ?_⟩) fun w hw => ?_⟩
  · exact lt_of_lt_of_le (by positivity) (tfVocab_s2_ge c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w)) T P (by omega) (by omega) hγ.le hP hκ.le hw.2)
  · exact Integrable.of_finite
  · exact Integrable.of_finite
  · exact Integrable.of_finite
  · exact ((hn b ((le_max_left _ _).trans hb)).2 P hP w₀ (init w) lr wd mom (B w) hw.1 h1 h2 h3 (hB.batches w)).2 hw.2

/-- **Error bars for fine-tuning a Transformer, with initial values and batches drawn at random.** Architecture `c`, fine-tuning plan `f`, number of folds `K` and number of steps `T` are fixed, `0 < τ < 1/2`.
For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` of source counts contains an integer;
* let the seed `w` have any law `ν` on any measurable space and be independent of the data; let the initial values `init w` be a bounded measurable function of the seed and the batches `B w` a random batch schedule; let `P` be
  a law of (input, label) with label noise at least `γ`, `w₀` a frozen weight vector with `‖w₀‖ ≤ R`, and `|lr t|, |wd t|, |mom t| ≤ A`. Then for every seed each step is the batch-average cross-entropy gradient plus weight decay plus
  momentum, and the conclusions `SeedBars` hold for the good seeds `G = {w | expected cross-validated score with seed w ≤ chance level - κ₀}`: over seed and data, the three intervals cover with probability within `η + P(w ∉ G)` of
  `1 - α`, and over the good seeds the mean of `|width / ideal width - 1|` is at most `η`. All events are measurable and all integrands are integrable. -/
theorem transformer_random_seed (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Ω → Fin K → TfTrain c f) (B : Ω → Fin K → ℕ → Finset (Pt K b)) (lr wd mom : ℕ → ℝ),
          SeedInit C₀ init → SeedBatches K b T ρ B → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
            (∀ w, TfSgdSteps c f hR ce w₀ (init w) lr wd mom (B w) T) ∧
            SeedBars ν (fun w => (tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).toCV T) P (fun w => (tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).dfold T)
              {w | ∫ x, ((tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).toCV T).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_random_seed_any_init.{v} c f hR ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ⟨(hn b hb).1, fun {Ω} _ ν _ P _ hP w₀ init B lr wd mom hi hB h1 h2 h3 => ?_⟩⟩
  have h := (hn b hb).2 ν P hP w₀ init B lr wd mom hi.meas hB h1 h2 h3
  simp only [hi.bound, implies_true, true_and] at h
  exact h

/-- **Error bounds with initial values and batches drawn at random, Transformer.** For every `ε > 0` there is a constant `C`, depending on the architecture, the fine-tuning plan, the kind of score (`ce`), `K`, `T`, the bounds `R, A, ρ, C₀` and `ε` only, such that
for every `b ≥ 2`, every law `P` of (input, label), every frozen weight vector `‖w₀‖ ≤ R`, every law of the seed, and averaged over initial values, batches and data: `E |V̂ - s²| ≤ C n ^ (-1/2 + ε)`, and for `1 ≤ h ≤ b`
both readings of a single training run have error at most `C n ^ ε (h / n + h ^ (-1/2) + n ^ (-1/2))`. No lower bound on the variance and no condition on the score is needed. -/
theorem transformer_random_seed_error (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 2 ≤ b → ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P]
      (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Ω → Fin K → TfTrain c f) (B : Ω → Fin K → ℕ → Finset (Pt K b)) (lr wd mom : ℕ → ℝ),
        SeedInit C₀ init → SeedBatches K b T ρ B → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
          SeedError ν P {()} (fun _ (q : Ω × (Pt K b → TfSide c × Fin c.C)) => ((tfVocab c f hR ce w₀ (THP.sgd (init q.1) lr wd mom (B q.1))).toCV T).Vhat q.2
            - ((tfVocab c f hR ce w₀ (THP.sgd (init q.1) lr wd mom (B q.1))).toCV T).s2 P) (C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
          ∀ h : ℕ, 1 ≤ h → h ≤ b → SeedRead ν (fun w => (tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).toCV T) P
            (fun w => (tfVocab c f hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).dfold T) h (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b))) := by
  obtain ⟨C, hC0, hC⟩ := tok_error (tfNetE c f R hR ce) K T hK (1 + A ^ 2 + 2 * A + ρ) C₀ 1 hC₀ one_pos hε
  refine ⟨C, hC0, fun b hb {Ω} _ ν _ P _ w₀ init B lr wd mom hi hB h1 h2 h3 => ?_⟩
  have hm := tfVocab_seedMeas c f hR ce w₀ lr wd mom hi.meas hB
  have hd : ((0 : ℕ) : ℝ) ≤ C₀ * ((K : ℝ) * b) := by rw [Nat.cast_zero]; positivity
  have hP : TokSubG 1 P fun _ : TfSide c × Fin c.C => (0 : Tok c.N 0) := by
    intro p u _
    simp
  have h := fun w => hC b 0 hb hd P (feat := fun _ : TfSide c × Fin c.C => (0 : Tok c.N 0)) measurable_const (side := fun z => z) measurable_id hP w₀ (THP.sgd (init w) lr wd mom (B w))
    (THP.sgd_bdd (init w) lr wd mom (B w) T hA hρ (hi.bound w) h1 h2 h3 (hB.batches w).size)
  refine ⟨SeedError.of_seeds ν P (singleton_nonempty _) (fun _ _ => hm.measurable_Vhat.sub ((hm.measurable_s2 P).comp measurable_fst)) (fun w _ _ => Integrable.of_finite) fun w => ?_,
    fun h' hh1 hh2 => SeedRead.of_seeds hm ν P hh2 fun w => (h w).2 h' hh1 hh2⟩
  rw [sum_singleton, card_singleton, Nat.cast_one, div_one]
  exact (h w).1

end tf

end CVNet
