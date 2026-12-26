import CVNet.FineTuningRecipe
import CVNet.BertMiniAdamW
import CVNet.Qwen3AdamW
/-! # BERT-Mini and Qwen3-0.6B with LoRA, fine-tuned with AdamW, clipping, dropout, random initial parameters and random batches

`transformer_fine_tuning_recipe` for the two released shapes, with the usual dropout (`dropoutNoise`, `dropoutLaw`): independent draws for every sample, fold, step and place.

* `bert_mini_fine_tuning_recipe`: all parameters trained; dropout of the embeddings, of the attention probabilities, of the outputs of the attention and feed-forward layers, of the pooled state;
* `qwen3_lora_fine_tuning_recipe`: LoRA on the query and value matrices; dropout of the input of the LoRA path, position by position. -/

open MeasureTheory Finset Function

namespace CVNet
universe v

/-- **Error bars for fine-tuning all parameters of BERT-Mini as it is run.** Fixed: length `N`, classes `C`, classification token `cls`, number of folds `K ≥ 2`, number of steps `T`, damping `ε > 0` (added as `ε²` under the
square root), lower bound `c₀ > 0` of the clipping level, dropout rates `r` in `[0, 1)`, `0 < τ < 1/2`. For all large `b`, uniformly in the law `P` of (BERT input, label) with label noise at least `γ`, the law `ν` of the seed, the
AdamW hyperparameters (`0 ≤ β₁, β₂ < 1`, `|lr t|, |wd t| ≤ A`, decay mask in `[-1, 1]`), the clipping level `lvl ≥ c₀`, the random initial parameters bounded by `C₀` (a checkpoint with a randomly drawn classifier) and the random
batches with at least the fraction `1/ρ` of the training set:

* at every step the network is the ungated BERT network whose weights are the trained parameters (`BertMiniWeights`);
* every step is AdamW applied to the clipped gradient of the batch-average cross-entropy of the network with dropout (`TfNoisySteps`);
* the conclusions `SeedBars` hold with the good seeds `{w | expected cross-validated score with seed w, computed without dropout, ≤ chance level - κ₀}`. -/
theorem bert_mini_fine_tuning_recipe (N C : ℕ) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) {c₀ : ℝ} (hc₀ : 0 < c₀) {r : DropRates} (hr : r.Valid) (A ρ C₀ : ℝ)
    {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
        (∀ᵐ z ∂P, ClsInput (c := bertMini N C) cls z.1) →
          ∀ (q : AdamWHP (bertMiniPlan N C).Ix) (hq : q.Bdd T A) (lvl : ℝ) (hl : c₀ ≤ lvl) (init : Ω → Fin K → EuclideanSpace ℝ (bertMiniPlan N C).Ix) (B : Ω → Fin K → ℕ → Finset (Pt K b)),
            SeedInit C₀ init → SeedBatches K b T ρ B →
              let drop := dropoutNoise (bertMini N C) (bertMiniPlan N C) r
              let M := tfNoisyModel (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce K T drop
              let O := (adamW ε q).clip lvl
              let U := fun w => M.setup (bertMiniBase N C) O (init w) (B w)
              let cv := fun w => M.cv (bertMiniBase N C) ((adamW_smooth (ι := (bertMiniPlan N C).Ix) hε T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) (init w) (B w)
              let P' := withNoise P (dropoutLaw (bertMini N C) (bertMiniPlan N C) r K T)
              (∀ w x k D t, BertMiniWeights (bertMiniW ((U w).theta x k D t)) ((U w).theta x k D t)) ∧
              (∀ w, TfNoisySteps (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (T := T) drop (bertMiniBase N C) O (init w) (B w)) ∧
              SeedBars ν cv P' (fun w => (U w).table T) {w | ∫ x, (cv w).Rhat x ∂sampleLaw K b P' ≤ chance C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_fine_tuning_recipe.{v} (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce K T hK (dropoutNoise (bertMini N C) (bertMiniPlan N C) r) hε hc₀ A ρ C₀ hγ hκ hz hτ hτ2 hη
  have iμ := isProbabilityMeasure_dropoutLaw (bertMini N C) (bertMiniPlan N C) hr K T
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  refine ⟨h0, fun {Ω} mΩ ν hν P hPr hP _ q hq lvl hl init B hi hB => ?_⟩
  have h' := @h Ω mΩ ν hν P hPr (dropoutLaw (bertMini N C) (bertMiniPlan N C) r K T) iμ hP (bertMiniBase N C) q hq lvl hl init B hi hB
  exact ⟨fun w x k D t => bertMiniWeights _, h'.1, h'.2⟩

/-- **Error bars for Qwen3-0.6B with LoRA as it is run.** Fixed: length `N`, classes `C`, label words `lab`, rank and scale of LoRA, bound `R` of the pretrained weights, number of folds `K ≥ 2`, number of steps `T`, damping `ε > 0`
(added as `ε²` under the square root), lower bound `c₀ > 0` of the clipping level, dropout rates `rt` in `[0, 1)` (LoRA dropout: `rt.lora`, the other rates may be zero), `0 < τ < 1/2`. The quantifiers are those of
`bert_mini_fine_tuning_recipe`; in addition the conclusion is uniform in the pretrained weights `w₀` of the shape of the released model (`IsQwen3Base`). -/
theorem qwen3_lora_fine_tuning_recipe (N C r : ℕ) (s : ℝ) (lab : Fin C ↪ Fin 151936) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {rt : DropRates} (hr : rt.Valid) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P → (∀ᵐ z ∂P, CausalInput z.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R), IsQwen3Base lab (fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ix) →
          ∀ (q : AdamWHP (qwenLora N C r s).Ix) (hq : q.Bdd T A) (lvl : ℝ) (hl : c₀ ≤ lvl) (init : Ω → Fin K → EuclideanSpace ℝ (qwenLora N C r s).Ix) (B : Ω → Fin K → ℕ → Finset (Pt K b)),
            SeedInit C₀ init → SeedBatches K b T ρ B →
              let drop := dropoutNoise (qwen3 N C) (qwenLora N C r s) rt
              let M := tfNoisyModel (qwen3 N C) (qwenLora N C r s) hR ce K T drop
              let O := (adamW ε q).clip lvl
              let U := fun w => M.setup w₀ O (init w) (B w)
              let cv := fun w => M.cv w₀ ((adamW_smooth (ι := (qwenLora N C r s).Ix) hε T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) (init w) (B w)
              let P' := withNoise P (dropoutLaw (qwen3 N C) (qwenLora N C r s) rt K T)
              (∀ w x k D t, Qwen3Weights lab (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ((U w).theta x k D t)) ∧
              (∀ w, TfNoisySteps (qwen3 N C) (qwenLora N C r s) hR ce (T := T) drop w₀ O (init w) (B w)) ∧
              SeedBars ν cv P' (fun w => (U w).table T) {w | ∫ x, (cv w).Rhat x ∂sampleLaw K b P' ≤ chance C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_fine_tuning_recipe.{v} (qwen3 N C) (qwenLora N C r s) hR ce K T hK (dropoutNoise (qwen3 N C) (qwenLora N C r s) rt) hε hc₀ A ρ C₀ hγ hκ hz hτ hτ2 hη
  have iμ := isProbabilityMeasure_dropoutLaw (qwen3 N C) (qwenLora N C r s) hr K T
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  refine ⟨h0, fun {Ω} mΩ ν hν P hPr hP _ w₀ hw q hq lvl hl init B hi hB => ?_⟩
  have h' := @h Ω mΩ ν hν P hPr (dropoutLaw (qwen3 N C) (qwenLora N C r s) rt K T) iμ hP w₀ q hq lvl hl init B hi hB
  exact ⟨fun w x k D t => qwen3Weights hw _, h'.1, h'.2⟩

end CVNet
