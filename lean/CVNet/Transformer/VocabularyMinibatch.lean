import CVNet.Transformer.Vocabulary
import CVNet.Transformer.Minibatch
/-! # Fine-tuning a transformer by mini-batch momentum with weight decay -/

open MeasureTheory Finset Function

namespace CVNet

section sgd
variable (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ}

theorem tfVocab_sgd_step (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Fin K → TfTrain c f) (lr wd mom : ℕ → ℝ)
    (B : Fin K → ℕ → Finset (Pt K b)) (hL : ((K : ℝ) - 1) * b ≠ 0) (x : Pt K b → TfSide c × Fin c.C) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D (t + 1) = (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D t
      - lr t • (gradient (fun θ : TfTrain c f => ((B k t).card : ℝ)⁻¹ *
          ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, ceLoss (x s).2 (tfLogit c f w₀ θ (x s).1))
            ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D t)
          + wd t • (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D t)
      + mom t • ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D t
          - (tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).theta x k D (t - 1)) := by
  rw [tfVocab_theta]
  have h := (tfNet c f R hR).spec_sgd w₀ (feat := fun _ : TfSide c × Fin c.C => (0 : Tok c.N 0)) measurable_const (side := fun z => z)
    measurable_id init lr wd mom B hL x k D t
  have h2 : ∀ (θ : TfTrain c f) (s : Pt K b), (tfNet c f R hR).loss w₀ (x s) (trdL (0 : Tok c.N 0) θ)
      = ceLoss (x s).2 (tfLogit c f w₀ θ (x s).1) := by
    intro θ s
    have h3 : (tfNet c f R hR).loss w₀ (x s) (trdL (0 : Tok c.N 0) θ)
      = ceLoss (x s).2 fun a => tfFun c f (x s).1 a ((w₀ : EuclideanSpace ℝ (TfIx c)), trdL (0 : Tok c.N 0) θ) := rfl
    rw [h3]
    simp only [tfFun_vocab]
  simp only [h2] at h
  exact h

/-- Fine-tuning a transformer by mini-batch momentum gradient descent with weight decay, under
elementary conditions. The network structure `c`, the fine-tuning plan `f` (LoRA, partial
training or full fine-tuning), `K` and `T` are fixed. The law of the sample `(s, y)` is
arbitrary, except that given the input the conditional probability of every class is at least `γ
> 0`. The pre-trained weights are arbitrary with `‖w₀‖ ≤ R` and may vary with `n`; the initial
values of the folds have norm at most `C₀`; step sizes, weight decay and momentum coefficients
are at most `A` in absolute value (arbitrary warm-up and decay schedules); batches are fixed in
advance, independently of the data, and contain at least the fraction `1/ρ` of the training set.
Training uses the cross-entropy; the evaluation score is the cross-entropy or the multiclass
Brier score, and the expected cross-validation score is at least `κ₀` below chance level. For `b
≥ n₀` the four conclusions `BarsOK` hold, with `n₀` uniform in everything else. -/
theorem transformer_vocab_sgd (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (init : Fin K → TfTrain c f) (lr wd mom : ℕ → ℝ)
        (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
          (∀ k, ∀ t < T, ((K : ℝ) - 1) * b ≤ ρ * (B k t).card) →
            ∫ x, ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).toCV T).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀ →
              BarsOK ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).toCV T) P
                ((tfVocab c f hR ce w₀ (THP.sgd init lr wd mom B)).dfold T) τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_vocab_bars c f hR ce K T hK (1 + A ^ 2 + 2 * A + ρ) C₀ hC₀ hγ hκ hz hτ hη
  exact ⟨n₀, fun b hb P _ hL w₀ init lr wd mom B hi h1 h2 h3 hB hbeat =>
    hn b hb P hL w₀ (THP.sgd init lr wd mom B) (THP.sgd_bdd init lr wd mom B T hA hρ hi h1 h2 h3 hB) hbeat⟩

end sgd

end CVNet
