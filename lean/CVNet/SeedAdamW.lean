import CVNet.SeedOptimizer
import CVNet.BertMiniAdamW
import CVNet.Qwen3AdamW
/-! # Fine-tuning with AdamW, initial parameters and batches drawn at random

This is how the fine-tuning experiments are run: a classifier or LoRA factors drawn at random, batches drawn at random, AdamW. The seed `w` has any law `ν` on any measurable space and is independent of the data;
the initial trainable parameters are a bounded measurable function of the seed (`SeedInit`), the batches are a random batch schedule (`SeedBatches`). Coverage and width of all three intervals are averaged
over initial parameters, batches and data (`SeedBars`); no measurability assumption on the outcome of training is made.

* `transformer_random_seed_smooth_optimizer`: any architecture of the family, any fine-tuning plan, any smooth optimizer; `transformer_random_seed_adamw`: the same for AdamW;
* `bert_mini_random_seed_adamw`: BERT-Mini, all parameters trained; `qwen3_lora_random_seed_adamw`: Qwen3-0.6B with LoRA. -/

open MeasureTheory Finset Function

namespace CVNet
universe v

/-- **Error bars for fine-tuning a Transformer with any smooth optimizer, initial parameters and batches drawn at random.** The setting is that of `transformer_vocab_smooth_optimizer`. For all large `b`: the window
of source counts contains an integer; for every seed the training procedure is the optimizer applied to the batch-average cross-entropy; and the conclusions `SeedBars` hold with the good seeds
`G = {w | expected cross-validated score with seed w ≤ chance level - κ₀}`: over seed and data, the three intervals cover with probability within `η + P(w ∉ G)` of `1 - α`, and over the good seeds the mean of
`|width / ideal width - 1|` is at most `η`. -/
theorem transformer_random_seed_smooth_optimizer (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K T : ℕ) (hK : 2 ≤ K)
    {O : H → Optimizer (EuclideanSpace ℝ f.Ix) V} (hO : SmoothFamily T O) (ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (h : H) (init : Ω → Fin K → EuclideanSpace ℝ f.Ix) (B : Ω → Fin K → ℕ → Finset (Pt K b)),
          SeedInit C₀ init → SeedBatches K b T ρ B →
            (∀ w, TfOptimizerSteps c f hR ce w₀ (O h) (init w) (B w) T) ∧
            SeedBars ν (fun w => (tfSetup c f hR ce w₀ (O h) (init w) (B w)).cv T ((tfModel c f hR ce).regular w₀ hO h (init w) (B w))) P
              (fun w => (tfSetup c f hR ce w₀ (O h) (init w) (B w)).table T)
              {w | ∫ x, ((tfSetup c f hR ce w₀ (O h) (init w) (B w)).cv T ((tfModel c f hR ce).regular w₀ hO h (init w) (B w))).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_vocab_smooth_optimizer c f hR ce K T hK hO ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨max n₀ 1, fun b hb => ⟨(hn b ((le_max_left _ _).trans hb)).1, fun {Ω} _ ν _ P hPr hP w₀ h init B hi hB => ?_⟩⟩
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  have hL : ((K : ℝ) - 1) * b ≠ 0 := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    nlinarith
  have hall := (hn b ((le_max_left _ _).trans hb)).2
  have hw := fun w => @hall P hPr hP w₀ h (init w) (B w) (hi.bound w) (hB.batches w)
  have hm := (tfModel c f hR ce).seedMeas w₀ hO h hL hi hB
  refine ⟨fun w => (hw w).1, SeedBars.of_seeds hm (by omega) hb1 ν P (hm.measurableSet_score P _) hτ hz hη.le (fun w hG => ?_) (fun w _ => ?_) (fun w _ h' _ _ a _ => ⟨?_, fun ξ => ?_⟩)
    fun w hG => (hw w).2 hG⟩
  · exact lt_of_lt_of_le (by positivity) (tf_s2_ge c f hR ce w₀ (O h) (init w) (B w) ((tfModel c f hR ce).regular w₀ hO h (init w) (B w)) P (by omega) (by omega) hγ.le hP hκ.le hG)
  · exact Integrable.of_finite
  · exact Integrable.of_finite
  · exact Integrable.of_finite

/-- **Error bars for fine-tuning a Transformer with AdamW, initial parameters and batches drawn at random.** The setting is that of `transformer_vocab_adamw`: fixed number of steps `T`, fixed damping `ε > 0` added as `ε²`
under the square root, `0 ≤ β₁, β₂ < 1`, `|lr t|, |wd t| ≤ A`, batches of training points that hold at least the fraction `1/ρ` of the training set. For all large `b`: the window of source counts contains an
integer; for every seed the training procedure is AdamW on the batch-average cross-entropy (`TfAdamWSteps`); and the conclusions `SeedBars` hold with the good seeds
`{w | expected cross-validated score with seed w ≤ chance level - κ₀}`. -/
theorem transformer_random_seed_adamw (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : AdamWHP f.Ix) (hq : q.Bdd T A) (init : Ω → Fin K → EuclideanSpace ℝ f.Ix) (B : Ω → Fin K → ℕ → Finset (Pt K b)),
          SeedInit C₀ init → SeedBatches K b T ρ B →
            (∀ w, TfAdamWSteps c f hR ce w₀ ε q (init w) (B w) T) ∧
            SeedBars ν (fun w => (tfAdamW c f hR ce w₀ ε q (init w) (B w)).cv T (tfAdamW_regular c f hR ce w₀ hε hq (init w) (B w))) P (fun w => (tfAdamW c f hR ce w₀ ε q (init w) (B w)).table T)
              {w | ∫ x, ((tfAdamW c f hR ce w₀ ε q (init w) (B w)).cv T (tfAdamW_regular c f hR ce w₀ hε hq (init w) (B w))).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_random_seed_smooth_optimizer.{v} c f hR ce K T hK (adamW_smooth (ι := f.Ix) hε T A) ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  refine ⟨h0, fun {Ω} mΩ ν hν P hPr hP w₀ q hq init B hi hB => ⟨fun w => tfAdamWSteps c f hR ce w₀ ε q (init w) (B w) (hB.batches w).subset, ?_⟩⟩
  exact (@h Ω mΩ ν hν P hPr hP w₀ ⟨q, hq⟩ init B hi hB).2

/-- **Error bars for fine-tuning all parameters of BERT-Mini with AdamW, initial parameters and batches drawn at random.** The setting is that of `bert_mini_adamw`; the initial parameters are, for example, a pretrained
checkpoint with a randomly drawn classifier. For all large `b`: the window of source counts contains an integer; for every seed the network is, at every step, the ungated BERT network whose weights are the trained
parameters (`BertMiniWeights`), and the training is AdamW on the batch-average cross-entropy (`TfAdamWSteps`); and the conclusions `SeedBars` hold with the good seeds
`{w | expected cross-validated score with seed w ≤ chance level - κ₀}`. -/
theorem bert_mini_random_seed_adamw (N C : ℕ) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
        (∀ᵐ z ∂P, ClsInput (c := bertMini N C) cls z.1) →
          ∀ (q : AdamWHP (bertMiniPlan N C).Ix) (hq : q.Bdd T A) (init : Ω → Fin K → EuclideanSpace ℝ (bertMiniPlan N C).Ix) (B : Ω → Fin K → ℕ → Finset (Pt K b)),
            SeedInit C₀ init → SeedBatches K b T ρ B →
              let U := fun w => tfAdamW (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) ε q (init w) (B w)
              let cv := fun w => (U w).cv T (tfAdamW_regular (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) hε hq (init w) (B w))
              (∀ w x k D t, BertMiniWeights (bertMiniW ((U w).theta x k D t)) ((U w).theta x k D t)) ∧
              (∀ w, TfAdamWSteps (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) ε q (init w) (B w) T) ∧
              SeedBars ν cv P (fun w => (U w).table T) {w | ∫ x, (cv w).Rhat x ∂sampleLaw K b P ≤ chance C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_random_seed_adamw.{v} (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce K T hK hε A ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  refine ⟨h0, fun {Ω} mΩ ν hν P hPr hP _ q hq init B hi hB => ?_⟩
  have h' := @h Ω mΩ ν hν P hPr hP (bertMiniBase N C) q hq init B hi hB
  exact ⟨fun w x k D t => bertMiniWeights _, h'.1, h'.2⟩

/-- **Error bars for Qwen3-0.6B with LoRA trained with AdamW, initial factors and batches drawn at random.** The setting is that of `qwen3_lora_adamw`. For all large `b`: the window of source counts contains an integer;
for every seed the weights keep the shape of the released model at every step (`Qwen3Weights`), and the training is AdamW on the batch-average cross-entropy in the LoRA factors (`TfAdamWSteps`); and the
conclusions `SeedBars` hold with the good seeds `{w | expected cross-validated score with seed w ≤ chance level - κ₀}`. -/
theorem qwen3_lora_random_seed_adamw (N C r : ℕ) (s : ℝ) (lab : Fin C ↪ Fin 151936) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (A ρ C₀ : ℝ)
    {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P → (∀ᵐ z ∂P, CausalInput z.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R), IsQwen3Base lab (fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ix) →
          ∀ (q : AdamWHP (qwenLora N C r s).Ix) (hq : q.Bdd T A) (init : Ω → Fin K → EuclideanSpace ℝ (qwenLora N C r s).Ix) (B : Ω → Fin K → ℕ → Finset (Pt K b)),
            SeedInit C₀ init → SeedBatches K b T ρ B →
              let U := fun w => tfAdamW (qwen3 N C) (qwenLora N C r s) hR ce w₀ ε q (init w) (B w)
              let cv := fun w => (U w).cv T (tfAdamW_regular (qwen3 N C) (qwenLora N C r s) hR ce w₀ hε hq (init w) (B w))
              (∀ w x k D t, Qwen3Weights lab (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ((U w).theta x k D t)) ∧
              (∀ w, TfAdamWSteps (qwen3 N C) (qwenLora N C r s) hR ce w₀ ε q (init w) (B w) T) ∧
              SeedBars ν cv P (fun w => (U w).table T) {w | ∫ x, (cv w).Rhat x ∂sampleLaw K b P ≤ chance C ce - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := transformer_random_seed_adamw.{v} (qwen3 N C) (qwenLora N C r s) hR ce K T hK hε A ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  refine ⟨h0, fun {Ω} mΩ ν hν P hPr hP _ w₀ hw q hq init B hi hB => ?_⟩
  have h' := @h Ω mΩ ν hν P hPr hP w₀ q hq init B hi hB
  exact ⟨fun w x k D t => qwen3Weights hw _, h'.1, h'.2⟩

end CVNet
