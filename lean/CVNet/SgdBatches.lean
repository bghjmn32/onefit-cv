import CVNet.Transformer.VocabularyMinibatch
import CVNet.SourceWindow
/-! # Mini-batches that consist of training points, and the training step written out

`TrainBatches K b T ρ B` puts into the type what a mini-batch schedule of `K`-fold cross-validation is: at every step the batch of fold `k` is a nonempty set of
training points of fold `k` (points outside that fold), and it holds at least the fraction `1/ρ` of them.

* `TokNet.spec_sgd_batch`, `tfVocab_sgd_step_batch`: under this condition one step is exactly
  `θ_{t+1} = θ_t - lr_t (∇[average training loss of the batch](θ_t) + wd_t θ_t) + mom_t (θ_t - θ_{t-1})`;
* `transformer_minibatch_sgd`: the interval theorem for fine-tuning a Transformer with such batches; the window of source counts is nonempty, the step is as
  displayed, and the four conclusions `BarsOK` hold if the expected score is below the chance level by `κ₀`.

Training always minimises the cross-entropy. The switch `ce` chooses the score that is cross-validated: the cross-entropy for `ce = true`, the Brier score for `ce = false`; `chance C ce` is the expected score of the
uniform prediction over `C` classes, `log C` or `1 - 1/C`.

**What the decay acts on.** `θ` is the vector of trainable parameters of the fine-tuning plan `f`; the weights used by the network are `f.wt w₀ θ`.
For LoRA, `θ` holds the factors `A` and `B`, so the decay is the usual decay of the two factors. For an entry that is trained directly the weight is
`w₀ + θ`, so the decay pulls this weight towards its frozen part `w₀`: with `w₀ = 0` on that entry and the pretrained value put into `init`, this is the usual
decay of the weight itself towards zero (`BertMini` is written this way); with `init = 0` it is decay towards the pretrained value. -/

open MeasureTheory Finset Function

namespace CVNet

/-- The training points of fold `k` with nothing deleted are the points outside fold `k`. -/
theorem mem_trainPts_empty {K b : ℕ} {k : Fin K} {p : Pt K b} : p ∈ GDSpec.trainPts k ∅ ↔ p.1 ≠ k := by
  simp [GDSpec.trainPts]

theorem card_trainPts_empty {K b : ℕ} (k : Fin K) : ((GDSpec.trainPts k (∅ : Finset (Pt K b))).card : ℝ) = ((K : ℝ) - 1) * b := by
  have h1 : GDSpec.trainPts k (∅ : Finset (Pt K b)) = (univ.erase k) ×ˢ (univ : Finset (Fin b)) := by
    ext p
    simp [mem_trainPts_empty]
  have hK : 1 ≤ K := k.pos
  rw [h1, card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hK,
    Nat.cast_one]

/-- A mini-batch schedule for `K`-fold cross-validation, fixed before the data are seen: for every step `t < T` the batch `B k t` of fold `k`
is nonempty, consists of training points of fold `k`, and has at least `(K-1) b / ρ` elements (`(K-1) b` is the number of training points of a fold).
Such a schedule exists exactly when `ρ ≥ 1` (for `K ≥ 2`, `b ≥ 1`, `T ≥ 1`): `trainBatches_full`, `TrainBatches.one_le`. -/
structure TrainBatches (K b T : ℕ) (ρ : ℝ) (B : Fin K → ℕ → Finset (Pt K b)) : Prop where
  nonempty : ∀ k, ∀ t < T, (B k t).Nonempty
  subset : ∀ k, ∀ t < T, B k t ⊆ GDSpec.trainPts k ∅
  size : ∀ k, ∀ t < T, ((K : ℝ) - 1) * b ≤ ρ * (B k t).card

/-- Full-batch training is a schedule of this kind, with `ρ = 1`. -/
theorem trainBatches_full {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (T : ℕ) : TrainBatches K b T 1 fun k _ => GDSpec.trainPts k ∅ where
  nonempty k t _ := by
    have h1 : (0 : ℝ) < (GDSpec.trainPts k (∅ : Finset (Pt K b))).card := by
      rw [card_trainPts_empty]
      have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
    exact card_pos.1 (by exact_mod_cast h1)
  subset _ _ _ := Subset.rfl
  size k _ _ := by rw [card_trainPts_empty, one_mul]

/-- A larger `ρ` allows smaller batches. -/
theorem TrainBatches.mono {K b T : ℕ} {ρ ρ' : ℝ} {B : Fin K → ℕ → Finset (Pt K b)} (h : TrainBatches K b T ρ B) (hρ : ρ ≤ ρ') : TrainBatches K b T ρ' B where
  nonempty := h.nonempty
  subset := h.subset
  size k t ht := (h.size k t ht).trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))

/-- A batch of training points holds at most all of them, so the constant `ρ` of a schedule with at least one step is at least `1`. -/
theorem TrainBatches.one_le {K b T : ℕ} {ρ : ℝ} {B : Fin K → ℕ → Finset (Pt K b)} (h : TrainBatches K b T ρ B) (hK : 2 ≤ K) (hT : 1 ≤ T) : 1 ≤ ρ := by
  let k : Fin K := ⟨0, by omega⟩
  have h1 : (0 : ℝ) < (B k 0).card := by exact_mod_cast card_pos.2 (h.nonempty k 0 hT)
  have h2 : ((B k 0).card : ℝ) ≤ ((K : ℝ) - 1) * b := by
    rw [← card_trainPts_empty k]
    exact_mod_cast card_le_card (h.subset k 0 hT)
  by_contra h3
  have h4 := h.size k 0 hT
  have h5 : ρ * (B k 0).card < 1 * (B k 0).card := mul_lt_mul_of_pos_right (not_le.1 h3) h1
  linarith

/-- A batch of training points is not changed by restricting it to the training points. -/
theorem filter_trainPts_of_subset {K b : ℕ} {k : Fin K} {s : Finset (Pt K b)} (h : s ⊆ GDSpec.trainPts k ∅) :
    (GDSpec.trainPts k ∅).filter (fun p => p ∈ s) = s := by
  ext p
  rw [mem_filter]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨h h1, h1⟩⟩

section step
variable {d : ℕ} {μ ι : Type} [Fintype μ] [Fintype ι] {K b : ℕ}
  {N : ℕ} {S Λ : Type} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] {Z : Type} [MeasurableSpace Z]

/-- **One training step, any network of the class.** If the batch consists of training points of fold `k`, the step is the gradient of the average training loss
of the batch at the current parameters, plus weight decay `wd t • θ_t` on the trainable parameters, plus momentum. -/
theorem TokNet.spec_sgd_batch (net : TokNet N μ ι S Λ) (l : Λ) {feat : Z → Tok N d} (hf : Measurable feat) {side : Z → S}
    (hs : Measurable side) (init : Fin K → TPar d μ ι) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b))
    (hK : 2 ≤ K) (hb : 1 ≤ b) (x : Pt K b → Z) (k : Fin K) (t : ℕ) (hB : B k t ⊆ GDSpec.trainPts k ∅) :
    (net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k ∅ (t + 1) = (net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k ∅ t
      - lr t • (gradient (fun θ : TPar d μ ι => ((B k t).card : ℝ)⁻¹ * ∑ s ∈ B k t, net.loss l (side (x s)) (trdL (feat (x s)) θ))
            ((net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k ∅ t)
          + wd t • (net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k ∅ t)
      + mom t • ((net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k ∅ t
          - (net.spec l hf hs (THP.sgd init lr wd mom B)).theta x k ∅ (t - 1)) := by
  have hL : ((K : ℝ) - 1) * b ≠ 0 := by
    have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have h := net.spec_sgd l hf hs init lr wd mom B hL x k ∅ t
  rw [filter_trainPts_of_subset hB] at h
  exact h

end step

section tf
variable (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ}

/-- **One training step of the Transformer.** The batch `B k t` consists of training points of fold `k`. The step is exactly: gradient, with respect to the trainable
parameters, of the average cross-entropy over the batch; plus weight decay on the trainable parameters; plus momentum. -/
theorem tfVocab_sgd_step_batch (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Fin K → TfTrain c f) (lr wd mom : ℕ → ℝ)
    (B : Fin K → ℕ → Finset (Pt K b)) (hK : 2 ≤ K) (hb : 1 ≤ b) (x : Pt K b → TfSide c × Fin c.C) (k : Fin K) (t : ℕ)
    (hB : B k t ⊆ GDSpec.trainPts k ∅) :
    (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ (t + 1) = (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ t
      - lr t • (gradient (fun θ : TfTrain c f => ((B k t).card : ℝ)⁻¹ * ∑ s ∈ B k t, ceLoss (x s).2 (tfLogit c f w₀ θ (x s).1))
            ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ t)
          + wd t • (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ t)
      + mom t • ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ t
          - (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ (t - 1)) := by
  have hL : ((K : ℝ) - 1) * b ≠ 0 := by
    have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have h := tfVocab_sgd_step c f hR ce w₀ init lr wd mom B hL x k ∅ t
  rw [filter_trainPts_of_subset hB] at h
  exact h

/-- What the theorems of this file say about the training procedure `(w₀, init, lr, wd, mom, B)`, for samples `x`, folds `k` and steps `t < T`:
the step from `θ_t` to `θ_{t+1}` is the batch-average cross-entropy gradient, plus weight decay on the trainable parameters, plus momentum. -/
def TfSgdSteps (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Fin K → TfTrain c f) (lr wd mom : ℕ → ℝ)
    (B : Fin K → ℕ → Finset (Pt K b)) (T : ℕ) : Prop :=
  ∀ (x : Pt K b → TfSide c × Fin c.C) (k : Fin K),
    (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ 0 = init k ∧
    ∀ t < T,
      (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ (t + 1) = (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ t
        - lr t • (gradient (fun θ : TfTrain c f => ((B k t).card : ℝ)⁻¹ * ∑ s ∈ B k t, ceLoss (x s).2 (tfLogit c f w₀ θ (x s).1))
              ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ t)
            + wd t • (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ t)
        + mom t • ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ t
            - (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k ∅ (t - 1))

theorem tfSgdSteps (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Fin K → TfTrain c f) (lr wd mom : ℕ → ℝ)
    (B : Fin K → ℕ → Finset (Pt K b)) {T : ℕ} {ρ : ℝ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hB : TrainBatches K b T ρ B) :
    TfSgdSteps c f hR ce w₀ init lr wd mom B T := fun x k =>
  ⟨LSpec.theta_zero _ x k ∅, fun t ht => tfVocab_sgd_step_batch c f hR ce w₀ init lr wd mom B hK hb x k t (hB.subset k t ht)⟩

/-- **Error bars for fine-tuning a Transformer with mini-batch SGD, momentum and weight decay.** Architecture `c`, fine-tuning plan `f`, number of folds `K` and number of
steps `T` are fixed, and `0 < τ < 1/2`. For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` of source counts contains an integer;
* for every distribution `P` of (input, label) with label noise at least `γ` given the input, every frozen weight vector `‖w₀‖ ≤ R`, every schedule with
  `‖init k‖ ≤ C₀`, `|lr t|, |wd t|, |mom t| ≤ A`, and every batch schedule `TrainBatches K b T ρ B` (nonempty batches of training points, at least the fraction `1/ρ` of
  the training set), each training step is the batch-average cross-entropy gradient plus weight decay on the trainable parameters plus momentum;
* if moreover the expected cross-validated score is below the chance level by at least `κ₀`, the four conclusions `BarsOK` hold with tolerance `η`: both ways of
  reading the variance from one training run, and deletion retraining, give intervals whose coverage is within `η` of `1 - α` and whose width ratio is within `η` of `1`. -/
theorem transformer_minibatch_sgd (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Fin K → TfTrain c f) (lr wd mom : ℕ → ℝ)
          (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
            TrainBatches K b T ρ B →
              TfSgdSteps c f hR ce w₀ init lr wd mom B T ∧
              (∫ x, ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).toCV T).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀ →
                BarsOK ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).toCV T) P
                  ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).dfold T) τ z α η) := by
  obtain ⟨n₁, h₁⟩ := source_window_nonempty hτ hτ2
  obtain ⟨n₂, h₂⟩ := transformer_vocab_sgd c f hR ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hη
  refine ⟨max 1 (max n₁ n₂), fun b hb => ⟨h₁ b (((le_max_left _ _).trans (le_max_right _ _)).trans hb), fun P _ hP w₀ init lr wd mom B hi h1 h2 h3 hB =>
    ⟨tfSgdSteps c f hR ce w₀ init lr wd mom B hK ((le_max_left _ _).trans hb) hB, fun hbeat => ?_⟩⟩⟩
  exact h₂ b (((le_max_right _ _).trans (le_max_right _ _)).trans hb) P hP w₀ init lr wd mom B hi h1 h2 h3 hB.size hbeat

end tf

end CVNet
