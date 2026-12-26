import CVNet.SeedTransformer
import CVNet.Qwen3Base
import CVNet.BertMini
/-! # Qwen3-0.6B with LoRA and BERT-Mini with full fine-tuning, initial values and batches drawn at random

* `qwen3_lora_random_seed`, `qwen3_lora_random_seed_any_init`: the shape of the released Qwen3-0.6B model (`IsQwen3Base`, kept by training: `Qwen3Shape`), causal inputs, LoRA on the query and value matrices;
* `bert_mini_random_seed`, `bert_mini_random_seed_any_init`: the ungated post-norm BERT-Mini network, every weight trained (`BertMiniShape`).

The first of each pair is for initial values bounded by `C₀`; the second is for initial values with any law, for example a classifier with Gaussian entries: a seed whose initial value is larger than `C₀` counts as a bad seed.

In both cases coverage and width of all three intervals are averaged over initial values, batches and data, and no measurability assumption on the training run is made. -/

open MeasureTheory Finset Function

namespace CVNet
universe v

/-- **Error bars for Qwen3-0.6B with LoRA, initial values of any law and batches drawn at random.** The setting is that of `qwen3_lora_minibatch_sgd`. The seed `w` has any law `ν` on any measurable space and is independent of the data; the initial
values of the LoRA factors are a measurable function of the seed (any law), the batches are a random batch schedule. For all large `b`: the window of source counts contains an integer; for every seed the weights keep the shape of the released model
at every step and every step is the batch-average cross-entropy gradient in the LoRA factors plus weight decay on these factors plus momentum; and the conclusions `SeedBars` hold with the good seeds
`{w | the initial values have norm ≤ C₀, and the expected cross-validated score with seed w is ≤ chance level - κ₀}`. -/
theorem qwen3_lora_random_seed_any_init (N C r : ℕ) (s : ℝ) (lab : Fin C ↪ Fin 151936) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P → (∀ᵐ z ∂P, CausalInput z.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R), IsQwen3Base lab (fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ix) →
          ∀ (init : Ω → Fin K → TfTrain (qwen3 N C) (qwenLora N C r s)) (B : Ω → Fin K → ℕ → Finset (Pt K b)) (lr wd mom : ℕ → ℝ),
            (∀ k, Measurable fun w => init w k) → SeedBatches K b T ρ B → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
              (∀ w, Qwen3Shape lab hR ce w₀ (THP.sgd (init w) lr wd mom (B w))) ∧
              (∀ w, TfSgdSteps (qwen3 N C) (qwenLora N C r s) hR ce w₀ (init w) lr wd mom (B w) T) ∧
              SeedBars ν (fun w => (tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).toCV T) P
                (fun w => (tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).dfold T)
                {w | (∀ k, ‖init w k‖ ≤ C₀) ∧ ∫ x, ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).toCV T).Rhat x ∂sampleLaw K b P ≤ chance C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_random_seed_any_init.{v} (qwen3 N C) (qwenLora N C r s) hR ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  refine ⟨h0, fun {Ω} mΩ ν hν P hPr hP _ w₀ hw init B lr wd mom hi hB h1 h2 h3 => ?_⟩
  exact ⟨fun w => qwen3_weights_during_training hR ce w₀ hw _, @h Ω mΩ ν hν P hPr hP w₀ init B lr wd mom hi hB h1 h2 h3⟩

/-- **Error bars for fine-tuning all parameters of BERT-Mini, initial values of any law and batches drawn at random.** The setting is that of `bert_mini_minibatch_sgd`. The seed `w` has any law `ν` on any measurable space and is independent of the data; the
initial values (pretrained checkpoint with a randomly drawn classifier, for example with Gaussian entries) are a measurable function of the seed, the batches are a random batch schedule. For all large `b`: the window of source counts contains an integer; for every seed
the network is the ungated BERT network whose weights are the trained parameters and every step is the batch-average cross-entropy gradient plus weight decay towards zero plus momentum; and the conclusions `SeedBars` hold with the good seeds
`{w | the initial values have norm ≤ C₀, and the expected cross-validated score with seed w is ≤ chance level - κ₀}`. -/
theorem bert_mini_random_seed_any_init (N C : ℕ) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
        (∀ᵐ z ∂P, ClsInput (c := bertMini N C) cls z.1) →
          ∀ (init : Ω → Fin K → TfTrain (bertMini N C) (bertMiniPlan N C)) (B : Ω → Fin K → ℕ → Finset (Pt K b)) (lr wd mom : ℕ → ℝ),
            (∀ k, Measurable fun w => init w k) → SeedBatches K b T ρ B → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
              (∀ w x k D t, BertMiniShape (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd (init w) lr wd mom (B w)) x k D t) ∧
              (∀ w, TfSgdSteps (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) (init w) lr wd mom (B w) T) ∧
              SeedBars ν (fun w => (tfVocab (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd (init w) lr wd mom (B w))).toCV T) P
                (fun w => (tfVocab (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd (init w) lr wd mom (B w))).dfold T)
                {w | (∀ k, ‖init w k‖ ≤ C₀) ∧ ∫ x, ((tfVocab (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd (init w) lr wd mom (B w))).toCV T).Rhat x ∂sampleLaw K b P
                  ≤ chance C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_random_seed_any_init.{v} (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  refine ⟨h0, fun {Ω} mΩ ν hν P hPr hP _ init B lr wd mom hi hB h1 h2 h3 => ?_⟩
  exact ⟨fun w x k D t => bertMini_weights_during_training ce _ x k D t, @h Ω mΩ ν hν P hPr hP (bertMiniBase N C) init B lr wd mom hi hB h1 h2 h3⟩

/-- **Error bars for Qwen3-0.6B with LoRA, initial values and batches drawn at random.** The setting is that of `qwen3_lora_minibatch_sgd`. The seed `w` has any law `ν` on any measurable space and is independent of the data; the initial values of the
LoRA factors are a measurable function of the seed bounded by `C₀`, the batches are a random batch schedule. For all large `b`: the window of source counts contains an integer; for every seed the weights keep the shape of the released model
at every step and every step is the batch-average cross-entropy gradient in the LoRA factors plus weight decay on these factors plus momentum; and the conclusions `SeedBars` hold with the good seeds
`{w | expected cross-validated score with seed w ≤ chance level - κ₀}`. -/
theorem qwen3_lora_random_seed (N C r : ℕ) (s : ℝ) (lab : Fin C ↪ Fin 151936) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P → (∀ᵐ z ∂P, CausalInput z.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R), IsQwen3Base lab (fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ix) →
          ∀ (init : Ω → Fin K → TfTrain (qwen3 N C) (qwenLora N C r s)) (B : Ω → Fin K → ℕ → Finset (Pt K b)) (lr wd mom : ℕ → ℝ),
            SeedInit C₀ init → SeedBatches K b T ρ B → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
              (∀ w, Qwen3Shape lab hR ce w₀ (THP.sgd (init w) lr wd mom (B w))) ∧
              (∀ w, TfSgdSteps (qwen3 N C) (qwenLora N C r s) hR ce w₀ (init w) lr wd mom (B w) T) ∧
              SeedBars ν (fun w => (tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).toCV T) P
                (fun w => (tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).dfold T)
                {w | ∫ x, ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd (init w) lr wd mom (B w))).toCV T).Rhat x ∂sampleLaw K b P ≤ chance C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_random_seed.{v} (qwen3 N C) (qwenLora N C r s) hR ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  refine ⟨h0, fun {Ω} mΩ ν hν P hPr hP _ w₀ hw init B lr wd mom hi hB h1 h2 h3 => ?_⟩
  exact ⟨fun w => qwen3_weights_during_training hR ce w₀ hw _, @h Ω mΩ ν hν P hPr hP w₀ init B lr wd mom hi hB h1 h2 h3⟩

/-- **Error bars for fine-tuning all parameters of BERT-Mini, initial values and batches drawn at random.** The setting is that of `bert_mini_minibatch_sgd`. The seed `w` has any law `ν` on any measurable space and is independent of the data; the
initial values (pretrained checkpoint with a randomly drawn classifier) are a measurable function of the seed bounded by `C₀`, the batches are a random batch schedule. For all large `b`: the window of source counts contains an integer; for every seed
the network is the ungated BERT network whose weights are the trained parameters and every step is the batch-average cross-entropy gradient plus weight decay towards zero plus momentum; and the conclusions `SeedBars` hold with the good seeds
`{w | expected cross-validated score with seed w ≤ chance level - κ₀}`. -/
theorem bert_mini_random_seed (N C : ℕ) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
        (∀ᵐ z ∂P, ClsInput (c := bertMini N C) cls z.1) →
          ∀ (init : Ω → Fin K → TfTrain (bertMini N C) (bertMiniPlan N C)) (B : Ω → Fin K → ℕ → Finset (Pt K b)) (lr wd mom : ℕ → ℝ),
            SeedInit C₀ init → SeedBatches K b T ρ B → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
              (∀ w x k D t, BertMiniShape (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd (init w) lr wd mom (B w)) x k D t) ∧
              (∀ w, TfSgdSteps (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) (init w) lr wd mom (B w) T) ∧
              SeedBars ν (fun w => (tfVocab (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd (init w) lr wd mom (B w))).toCV T) P
                (fun w => (tfVocab (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd (init w) lr wd mom (B w))).dfold T)
                {w | ∫ x, ((tfVocab (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd (init w) lr wd mom (B w))).toCV T).Rhat x ∂sampleLaw K b P
                  ≤ chance C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_random_seed.{v} (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  refine ⟨h0, fun {Ω} mΩ ν hν P hPr hP _ init B lr wd mom hi hB h1 h2 h3 => ?_⟩
  exact ⟨fun w x k D t => bertMini_weights_during_training ce _ x k D t, @h Ω mΩ ν hν P hPr hP (bertMiniBase N C) init B lr wd mom hi hB h1 h2 h3⟩

end CVNet
