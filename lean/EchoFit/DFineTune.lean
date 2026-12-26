import CVNet.BertMiniAdamWExample
import CVNet.Qwen3AdamW
import EchoFit.DUse
import EchoFit.DOptim
/-! # A few extra fits for Transformers fine-tuned with AdamW

The theorems on extra fits are applied to models trained by any smooth optimizer.
* `smooth_optimizer_few_fits`: every model with a fixed finite-dimensional parameter space, every smooth family of optimizers.
* `transformer_adamw_few_fits`: cross-entropy fine-tuning of a Transformer with AdamW.
* `bert_mini_few_fits`, `qwen3_lora_few_fits`: BERT-Mini with all parameters trained, Qwen3-0.6B with LoRA.
* `bert_mini_few_fits_instance`: a law, a checkpoint and a positive learning rate for which no hypothesis is left.

Every fold may start from its own initial parameters and use its own batches; then all pairs of folds are read. When the folds
start from the same point and use batches of the same form, one pair of folds is enough (`optimizer_equalPairs`). -/

open MeasureTheory ProbabilityTheory Finset Function CVNet

namespace EchoFit

section optimizer
variable {Z Θ Λ : Type} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*}

/-- **Any smooth optimizer: a few extra fits are enough.** Fix the model, the optimizer family, the numbers of folds and steps, the
batch fraction `1/ρ`, the bound `C₀` on the initial parameters and a lower bound `c₀ > 0` on the variance `s²`. The constants do
not depend on the fold size, the group size, the sample law, the frozen quantities, the hyperparameters, the initial points or
the batches. -/
theorem smooth_optimizer_few_fits (M : ParamModel Z Θ Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) {K : ℕ}
    (hK : 2 ≤ K) (a κ₀ ρ C₀ : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ D C₁ C₂ : ℝ, 1 ≤ D ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (b h : ℕ) (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (q : H) (init : Fin K → Θ) (B : Fin K → ℕ → Finset (Pt K b)),
        2 ≤ b → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
        (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
        c₀ ≤ ((M.setup l (O q) init B).cv T (M.regular l hO q init B)).s2 P →
          FewFits ((M.setup l (O q) init B).cv T (M.regular l hO q init B)) P h κ₀ C₁ C₂
            (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨A₀, D, hD, H'⟩ := tablesUpTo_of_optimizer M hO hK ρ C₀
  obtain ⟨C₁, C₂, e1, e2, H₂⟩ := fewFits_of_tables.{0} hK a A₀ c₀ 0 κ₀ hc₀
  refine ⟨D, C₁, C₂, hD, e1, e2, fun b h P _ l q init B hb hbig hsmall hi hB hs2 => ?_⟩
  obtain ⟨S⟩ := H' b hb l q init B hi hB P c₀ (2 * h) hs2
  exact H₂ Z P b h _ _ hb S hbig hsmall

end optimizer

/-- **Fine-tuning a Transformer with AdamW: a few extra fits are enough.** Fixed: architecture `c`, fine-tuning plan `f`, number of
folds `K ≥ 2`, number of steps `T`, damping `ε > 0`, bounds `R, A, C₀`, batch fraction `1/ρ`, label noise `γ > 0`, margin `μ > 0`.
There are constants such that for all `b ≥ 2`, all group sizes in the range, every law with label noise at least `γ`, all frozen
weights, AdamW hyperparameters, initial trainable parameters and batch schedules: if the expected cross-validated score is below
the chance level by at least `μ`, the guarantees `FewFits` hold. -/
theorem transformer_adamw_few_fits (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K)
    {ε : ℝ} (hε : 0 < ε) (a κ₀ A ρ C₀ : ℝ) {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) : ∃ D C₁ C₂ : ℝ, 1 ≤ D ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (b h : ℕ), 2 ≤ b → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : AdamWHP f.Ix) (hq : q.Bdd T A)
        (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
          ∫ x, ((tfAdamW c f hR ce w₀ ε q init B).cv T (tfAdamW_regular c f hR ce w₀ hε hq init B)).Rhat x ∂sampleLaw K b P
            ≤ chance c.C ce - μ →
              FewFits ((tfAdamW c f hR ce w₀ ε q init B).cv T (tfAdamW_regular c f hR ce w₀ hε hq init B)) P h κ₀ C₁ C₂
                (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨D, C₁, C₂, hD, e1, e2, H⟩ := smooth_optimizer_few_fits (tfModel c f hR ce) (adamW_smooth (ι := f.Ix) hε T A) hK a κ₀ ρ C₀
    (c₀ := γ * μ ^ 2) (by positivity)
  exact ⟨D, C₁, C₂, hD, e1, e2, fun b h hb hbig hsmall P _ hP w₀ q hq init B hi hB hbeat =>
    H b h P w₀ ⟨q, hq⟩ init B hb hbig hsmall hi hB (tf_s2_ge c f hR ce w₀ (adamW ε q) init B
      (tfAdamW_regular c f hR ce w₀ hε hq init B) P (by omega) (by omega) hγ.le hP hμ.le hbeat)⟩

/-- **BERT-Mini, all parameters fine-tuned with AdamW: a few extra fits are enough.** -/
theorem bert_mini_few_fits (N C : ℕ) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (a κ₀ A ρ C₀ : ℝ)
    {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) : ∃ D C₁ C₂ : ℝ, 1 ≤ D ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (b h : ℕ), 2 ≤ b → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      ∀ (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
        (∀ᵐ z ∂P, ClsInput (c := bertMini N C) cls z.1) →
        ∀ (q : AdamWHP (bertMiniPlan N C).Ix) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ (bertMiniPlan N C).Ix)
          (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
            let U := tfAdamW (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) ε q init B
            let cv := U.cv T (tfAdamW_regular (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) hε hq
              init B)
            (∀ x k D t, BertMiniWeights (bertMiniW (U.theta x k D t)) (U.theta x k D t)) ∧
            TfAdamWSteps (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) ε q init B T ∧
            (∫ x, cv.Rhat x ∂sampleLaw K b P ≤ chance C ce - μ →
              FewFits cv P h κ₀ C₁ C₂ (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b))))) := by
  obtain ⟨D, C₁, C₂, hD, e1, e2, H⟩ := transformer_adamw_few_fits (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce K T hK
    hε a κ₀ A ρ C₀ hγ hμ
  exact ⟨D, C₁, C₂, hD, e1, e2, fun b h hb hbig hsmall P hPr hP _ q hq init B hi hB => ⟨fun x k D t => bertMiniWeights _,
    tfAdamWSteps (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) ε q init B hB.subset,
    @H b h hb hbig hsmall P hPr hP (bertMiniBase N C) q hq init B hi hB⟩⟩

/-- **Qwen3-0.6B with LoRA factors trained with AdamW: a few extra fits are enough.** -/
theorem qwen3_lora_few_fits (N C r : ℕ) (s : ℝ) (lab : Fin C ↪ Fin 151936) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K)
    {ε : ℝ} (hε : 0 < ε) (a κ₀ A ρ C₀ : ℝ) {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) : ∃ D C₁ C₂ : ℝ, 1 ≤ D ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (b h : ℕ), 2 ≤ b → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      ∀ (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P → (∀ᵐ z ∂P, CausalInput z.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R),
          IsQwen3Base lab (fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ix) →
          ∀ (q : AdamWHP (qwenLora N C r s).Ix) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ (qwenLora N C r s).Ix)
            (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
              let U := tfAdamW (qwen3 N C) (qwenLora N C r s) hR ce w₀ ε q init B
              let cv := U.cv T (tfAdamW_regular (qwen3 N C) (qwenLora N C r s) hR ce w₀ hε hq init B)
              (∀ x k D t, Qwen3Weights lab (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) (U.theta x k D t)) ∧
              TfAdamWSteps (qwen3 N C) (qwenLora N C r s) hR ce w₀ ε q init B T ∧
              (∫ x, cv.Rhat x ∂sampleLaw K b P ≤ chance C ce - μ →
                FewFits cv P h κ₀ C₁ C₂ (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b))))) := by
  obtain ⟨D, C₁, C₂, hD, e1, e2, H⟩ := transformer_adamw_few_fits (qwen3 N C) (qwenLora N C r s) hR ce K T hK hε a κ₀ A ρ C₀ hγ hμ
  exact ⟨D, C₁, C₂, hD, e1, e2, fun b h hb hbig hsmall P hPr hP _ w₀ hw q hq init B hi hB => ⟨fun x k D t => qwen3Weights hw _,
    tfAdamWSteps (qwen3 N C) (qwenLora N C r s) hR ce w₀ ε q init B hB.subset,
    @H b h hb hbig hsmall P hPr hP w₀ q hq init B hi hB⟩⟩

/-- **An instance without any hypothesis left.** BERT-Mini with two classes, all parameters trained by full-batch AdamW for `T` steps
with a positive constant learning rate, weight decay `0.01`, `β₁ = 0.9`, `β₂ = 0.999`: there are a law of (input, label), a
checkpoint, a learning rate `r > 0` and constants such that for all fold sizes `b ≥ 2`, all group sizes in the range and every pair
of folds, two extra fits give the guarantee `Reads`. -/
theorem bert_mini_few_fits_instance (N : ℕ) (hN : 0 < N) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 < ε) (a κ₀ : ℝ) : ∃ (P : Measure (TfSide (bertMini N 2) × Fin 2)) (_ : IsProbabilityMeasure P)
      (θ₀ : EuclideanSpace ℝ (bertMiniPlan N 2).Ix) (r D C₁ : ℝ), 0 < r ∧ 1 ≤ D ∧ 0 ≤ C₁ ∧ ∀ (b h : ℕ), 2 ≤ b →
        30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
        let U := tfAdamW (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) ε (standardAdamW _ r)
          (fun _ => θ₀) (fun (k : Fin K) _ => GDSpec.trainPts (b := b) k ∅)
        ∃ hU : U.Regular T, ∀ k q : Fin K, k ≠ q →
          Reads (U.cv T hU) P (diceLaw b) (fun s => Chat (U.cv T hU) h k q s.1 s.2) κ₀ C₁
            ((D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ 5 * (1 / √(h : ℝ)))
            ((D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨P, init₀, r, iP, hn, hcls, hi, hr, h⟩ := bert_mini_adamw_nonvacuous N hN cls ce hε T (A := 1) zero_le_one
  have hr0 : 0 < min r 1 := lt_min hr one_pos
  have hq : (standardAdamW (bertMiniPlan N 2).Ix (min r 1)).Bdd T 1 := standardAdamW_bdd _ hr0 (min_le_right _ _) T
  obtain ⟨D, C₁, C₂, hD, e1, -, H⟩ := bert_mini_few_fits N 2 cls ce K T hK hε a κ₀ 1 1 2 (γ := 1 / 4) (μ := 1 / 20) (by norm_num)
    (by norm_num)
  refine ⟨P, iP, init₀, min r 1, D, C₁, hr0, hD, e1, fun b g hb hbig hsmall => ?_⟩
  have hU := tfAdamW_regular (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) hε hq
    (fun _ : Fin K => init₀) (fun (k : Fin K) _ => GDSpec.trainPts (b := b) k ∅)
  have h1 := H b g hb hbig hsmall P hn hcls (standardAdamW _ (min r 1)) hq (fun _ => init₀) (fun k _ => GDSpec.trainPts k ∅)
    (fun _ => hi) (trainBatches_full hK (by omega) T)
  refine ⟨hU, (h1.2.2 ?_).two (optimizer_equalPairs _ hU (fun _ _ => rfl) sameBatches_full P (hP := iP))⟩
  refine h K b (by omega) (by omega) (standardAdamW _ (min r 1)) hq (fun t _ => ?_) _
  show |min r 1| ≤ r
  rw [abs_of_pos hr0]
  exact min_le_left _ _

end EchoFit
