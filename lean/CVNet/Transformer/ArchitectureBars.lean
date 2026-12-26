import CVNet.Transformer.Architectures
import CVNet.Transformer.VocabularyMinibatch
/-! # Two published network structures: four conclusions for both scores -/

open MeasureTheory Finset Function

namespace CVNet

theorem bert_mini_bars (N C : ℕ) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A C₀ : ℝ) (hC₀ : 0 < C₀)
    {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (bertMini N C))) R)
        (q : THP 0 (Fin (bertMini N C).m) (bertPlan N C).Ix K b), q.Bdd T A C₀ →
          ∫ x, ((tfVocab (bertMini N C) (bertPlan N C) hR ce w₀ q).toCV T).Rhat x ∂sampleLaw K b P ≤ chance C ce - κ₀ →
            BarsOK ((tfVocab (bertMini N C) (bertPlan N C) hR ce w₀ q).toCV T) P
              ((tfVocab (bertMini N C) (bertPlan N C) hR ce w₀ q).dfold T) τ z α η :=
  transformer_vocab_bars (bertMini N C) (bertPlan N C) hR ce K T hK A C₀ hC₀ hγ hκ hz hτ hη

theorem qwen3_lora_bars (N C r : ℕ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A C₀ : ℝ) (hC₀ : 0 < C₀)
    {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R)
        (q : THP 0 (Fin (qwen3 N C).m) (qwenLora N C r s).Ix K b), q.Bdd T A C₀ →
          ∫ x, ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ q).toCV T).Rhat x ∂sampleLaw K b P ≤ chance C ce - κ₀ →
            BarsOK ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ q).toCV T) P
              ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ q).dfold T) τ z α η :=
  transformer_vocab_bars (qwen3 N C) (qwenLora N C r s) hR ce K T hK A C₀ hC₀ hγ hκ hz hτ hη

theorem bert_mini_sgd (N C : ℕ) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀)
    {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (bertMini N C))) R) (init : Fin K → TfTrain (bertMini N C) (bertPlan N C))
        (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)),
        (∀ k, ‖init k‖ ≤ C₀) → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
          (∀ k, ∀ t < T, ((K : ℝ) - 1) * b ≤ ρ * (B k t).card) →
            ∫ x, ((tfVocab (bertMini N C) (bertPlan N C) hR ce w₀ (THP.sgd init lr wd mom B)).toCV T).Rhat x ∂sampleLaw K b P ≤ chance C ce - κ₀ →
              BarsOK ((tfVocab (bertMini N C) (bertPlan N C) hR ce w₀ (THP.sgd init lr wd mom B)).toCV T) P
                ((tfVocab (bertMini N C) (bertPlan N C) hR ce w₀ (THP.sgd init lr wd mom B)).dfold T) τ z α η :=
  transformer_vocab_sgd (bertMini N C) (bertPlan N C) hR ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hη

theorem qwen3_lora_sgd (N C r : ℕ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀)
    {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R) (init : Fin K → TfTrain (qwen3 N C) (qwenLora N C r s))
        (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)),
        (∀ k, ‖init k‖ ≤ C₀) → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
          (∀ k, ∀ t < T, ((K : ℝ) - 1) * b ≤ ρ * (B k t).card) →
            ∫ x, ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd init lr wd mom B)).toCV T).Rhat x ∂sampleLaw K b P ≤ chance C ce - κ₀ →
              BarsOK ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd init lr wd mom B)).toCV T) P
                ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd init lr wd mom B)).dfold T) τ z α η :=
  transformer_vocab_sgd (qwen3 N C) (qwenLora N C r s) hR ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hη

end CVNet
