import EchoFit.DFineTune
import OneFit.FUse
/-! # One fit after a look, for Transformers fine-tuned with AdamW

* `smooth_optimizer_one_fit`: every model with a fixed finite-dimensional parameter space, every smooth family of optimizers.
* `transformer_adamw_one_fit`: cross-entropy fine-tuning of a Transformer with AdamW.
* `bert_mini_one_fit`, `qwen3_lora_one_fit`: BERT-Mini with all parameters trained, Qwen3-0.6B with LoRA.
* `bert_mini_one_fit_instance`: a law, a checkpoint and a positive learning rate for which no hypothesis is left.

The algorithm needs a bound `M` for the evaluation score. For the multiclass Brier score `M = 2` is a bound
(`tfAdamW_brier_abs_le`). When the folds start from the same point and use batches of the same form, all folds are treated alike
(`optimizer_foldSymmetric`); then one fit after a look is enough, also as the last of `K` fits in total. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Function CVNet
open EchoFit (EqualPairs FoldSymmetric SameBatches)

namespace OneFit

section optimizer
variable {Z Θ Λ : Type} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*}

/-- **Any smooth optimizer: one fit after a look is enough.** Fix the model, the optimizer family, the numbers of folds and steps, the
batch fraction `1/ρ`, the bound `C₀` on the initial parameters, a bound `M` for the evaluation score and a lower bound `c₀ > 0` on the
variance `s²`. The constants do not depend on the fold size, the group size, the sample law, the frozen quantities, the hyperparameters,
the initial points or the batches. -/
theorem smooth_optimizer_one_fit (U : ParamModel Z Θ Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) {K : ℕ}
    (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (M ρ C₀ : ℝ) {κ₀ c₀ : ℝ} (hκ : 0 ≤ κ₀) (hc₀ : 0 < c₀) : ∃ D C : ℝ, 1 ≤ D ∧ 0 ≤ C ∧
      ∀ (b h : ℕ) (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (q : H) (init : Fin K → Θ) (B : Fin K → ℕ → Finset (Pt K b)),
        2 ≤ b → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
        c₀ ≤ ((U.setup l (O q) init B).cv T (U.regular l hO q init B)).s2 P →
        (∀ x k D ζ, |((U.setup l (O q) init B).cv T (U.regular l hO q init B)).φ x k D ζ| ≤ M) →
          OneFitWorks ((U.setup l (O q) init B).cv T (U.regular l hO q init B)) P s M h κ₀ C
            (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨A₀, D, hD, H'⟩ := EchoFit.tablesUpTo_of_optimizer U hO hK ρ C₀
  obtain ⟨C, e1, H₂⟩ := oneFit_of_tables.{0} hK hs0 hs1 M 0 hc₀ hκ
  refine ⟨D, C, hD, e1, fun b h P _ l q init B hb hlo hhi hi hB hs2 hM => ?_⟩
  exact H₂ Z P b h _ A₀ _ hb (H' b hb l q init B hi hB P c₀ (2 * h) hs2) hM hlo hhi

/-- **All folds are treated alike**, for every optimizer, when all folds start from the same point and use batches of the same form. -/
theorem optimizer_foldSymmetric {K b T : ℕ} (U : TrainSetup Z Θ V K b) (hU : U.Regular T)
    (h0 : ∀ k k', U.init k = U.init k') (hB : SameBatches U.batch) : FoldSymmetric (U.cv T hU) := by
  intro σ x k ζ
  have hc : ∀ t, U.batch (σ k) t = (U.batch k t).map (EchoFit.BlkD.relabel b σ).toEmbedding := fun t => by
    ext p
    rw [Finset.mem_map_equiv]
    have h1 := hB σ k t (σ.symm p.1, p.2)
    simp only [Equiv.apply_symm_apply] at h1
    exact h1
  have hf : ∀ t, (GDSpec.trainPts (σ k) ∅).filter (fun p => p ∈ U.batch (σ k) t)
      = ((GDSpec.trainPts k ∅).filter fun p => p ∈ U.batch k t).map (EchoFit.BlkD.relabel b σ).toEmbedding := fun t => by
    ext p
    rw [hc t]
    simp only [GDSpec.trainPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, Finset.notMem_empty,
      not_false_eq_true, and_true]
    exact and_congr (not_congr (Equiv.symm_apply_eq σ).symm) Iff.rfl
  have e : ∀ t θ, U.batchGrad (fun p => x (σ p.1, p.2)) k ∅ t θ = U.batchGrad x (σ k) ∅ t θ := fun t θ => by
    unfold TrainSetup.batchGrad
    rw [hf t, sum_map, hc t, card_map]
    rfl
  have h : ∀ t, U.state (fun p => x (σ p.1, p.2)) k ∅ t = U.state x (σ k) ∅ t := by
    intro t
    induction t with
    | zero =>
      show U.opt.start (U.init k) = U.opt.start (U.init (σ k))
      rw [h0 k (σ k)]
    | succ t ih =>
      rw [TrainSetup.state_succ, TrainSetup.state_succ, e]
      unfold TrainSetup.theta
      rw [ih]
  show U.score ζ (U.opt.param (U.state (fun p => x (σ p.1, p.2)) k ∅ T)) = U.score ζ (U.opt.param (U.state x (σ k) ∅ T))
  rw [h]

end optimizer

/-- The multiclass Brier score of a fine-tuned Transformer is at most `2`. -/
theorem tfAdamW_brier_abs_le (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R)
    {ε A : ℝ} (hε : 0 < ε) {T K b : ℕ} {q : AdamWHP f.Ix} (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ f.Ix)
    (B : Fin K → ℕ → Finset (Pt K b)) (x : Pt K b → TfSide c × Fin c.C) (k : Fin K) (D : Finset (Pt K b)) (ζ : TfSide c × Fin c.C) :
    |((tfAdamW c f hR false w₀ ε q init B).cv T (tfAdamW_regular c f hR false w₀ hε hq init B)).φ x k D ζ| ≤ 2 :=
  brierC_bdd _ _

/-- **Fine-tuning a Transformer with AdamW: one fit after a look is enough.** Fixed: architecture `c`, fine-tuning plan `f`, number of
folds `K ≥ 2`, number of steps `T`, damping `ε > 0`, bounds `R, A, C₀`, batch fraction `1/ρ`, label noise `γ > 0`, margin `μ > 0`, a bound `M`
for the evaluation score. There are constants such that for all `b ≥ 2`, all group sizes `√n ≤ h ≤ b / 4`, every law with label noise at
least `γ`, all frozen weights, AdamW hyperparameters, initial trainable parameters and batch schedules: if the expected cross-validated
score is below the chance level by at least `μ`, the guarantees `OneFitWorks` hold. -/
theorem transformer_adamw_one_fit (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {ε : ℝ} (hε : 0 < ε) (M A ρ C₀ : ℝ) {κ₀ γ μ : ℝ} (hκ : 0 ≤ κ₀) (hγ : 0 < γ) (hμ : 0 < μ) :
    ∃ D C : ℝ, 1 ≤ D ∧ 0 ≤ C ∧ ∀ (b h : ℕ), 2 ≤ b → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : AdamWHP f.Ix) (hq : q.Bdd T A)
        (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
          let cv := (tfAdamW c f hR ce w₀ ε q init B).cv T (tfAdamW_regular c f hR ce w₀ hε hq init B)
          (∀ x k D ζ, |cv.φ x k D ζ| ≤ M) → ∫ x, cv.Rhat x ∂sampleLaw K b P ≤ chance c.C ce - μ →
            OneFitWorks cv P s M h κ₀ C (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨D, C, hD, e1, H⟩ := smooth_optimizer_one_fit (tfModel c f hR ce) (adamW_smooth (ι := f.Ix) hε T A) hK hs0 hs1 M ρ C₀
    (c₀ := γ * μ ^ 2) hκ (by positivity)
  exact ⟨D, C, hD, e1, fun b h hb hlo hhi P _ hP w₀ q hq init B hi hB hM hbeat =>
    H b h P w₀ ⟨q, hq⟩ init B hb hlo hhi hi hB (tf_s2_ge c f hR ce w₀ (adamW ε q) init B
      (tfAdamW_regular c f hR ce w₀ hε hq init B) P (by omega) (by omega) hγ.le hP hμ.le hbeat) hM⟩

/-- **BERT-Mini, all parameters fine-tuned with AdamW: one fit after a look is enough.** The evaluation is the multiclass Brier score, whose
values are at most `2`. -/
theorem bert_mini_one_fit (N C : ℕ) (cls : Fin 30522) (K T : ℕ) (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {ε : ℝ} (hε : 0 < ε)
    (A ρ C₀ : ℝ) {κ₀ γ μ : ℝ} (hκ : 0 ≤ κ₀) (hγ : 0 < γ) (hμ : 0 < μ) : ∃ D C₁ : ℝ, 1 ≤ D ∧ 0 ≤ C₁ ∧
      ∀ (b h : ℕ), 2 ≤ b → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      ∀ (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
        (∀ᵐ z ∂P, ClsInput (c := bertMini N C) cls z.1) →
        ∀ (q : AdamWHP (bertMiniPlan N C).Ix) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ (bertMiniPlan N C).Ix)
          (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
            let U := tfAdamW (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) false (bertMiniBase N C) ε q init B
            let cv := U.cv T (tfAdamW_regular (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) false (bertMiniBase N C) hε hq
              init B)
            (∀ x k D t, BertMiniWeights (bertMiniW (U.theta x k D t)) (U.theta x k D t)) ∧
            TfAdamWSteps (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) false (bertMiniBase N C) ε q init B T ∧
            (∫ x, cv.Rhat x ∂sampleLaw K b P ≤ chance C false - μ →
              OneFitWorks cv P s 2 h κ₀ C₁ (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b))))) := by
  obtain ⟨D, C₁, hD, e1, H⟩ := transformer_adamw_one_fit (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) false K T hK hs0 hs1
    hε 2 A ρ C₀ hκ hγ hμ
  exact ⟨D, C₁, hD, e1, fun b h hb hlo hhi P hPr hP _ q hq init B hi hB => ⟨fun x k D t => bertMiniWeights _,
    tfAdamWSteps (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) false (bertMiniBase N C) ε q init B hB.subset,
    @H b h hb hlo hhi P hPr hP (bertMiniBase N C) q hq init B hi hB
      (tfAdamW_brier_abs_le (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) (bertMiniBase N C) hε hq init B)⟩⟩

/-- **Qwen3-0.6B with LoRA factors trained with AdamW: one fit after a look is enough.** The evaluation is the multiclass Brier score. -/
theorem qwen3_lora_one_fit (N C r : ℕ) (scale : ℝ) (lab : Fin C ↪ Fin 151936) {R : ℝ} (hR : 0 ≤ R) (K T : ℕ) (hK : 2 ≤ K)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {ε : ℝ} (hε : 0 < ε) (A ρ C₀ : ℝ) {κ₀ γ μ : ℝ} (hκ : 0 ≤ κ₀) (hγ : 0 < γ) (hμ : 0 < μ) :
    ∃ D C₁ : ℝ, 1 ≤ D ∧ 0 ≤ C₁ ∧ ∀ (b h : ℕ), 2 ≤ b → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      ∀ (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P → (∀ᵐ z ∂P, CausalInput z.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R),
          IsQwen3Base lab (fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ix) →
          ∀ (q : AdamWHP (qwenLora N C r scale).Ix) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ (qwenLora N C r scale).Ix)
            (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
              let U := tfAdamW (qwen3 N C) (qwenLora N C r scale) hR false w₀ ε q init B
              let cv := U.cv T (tfAdamW_regular (qwen3 N C) (qwenLora N C r scale) hR false w₀ hε hq init B)
              (∀ x k D t, Qwen3Weights lab (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) (U.theta x k D t)) ∧
              TfAdamWSteps (qwen3 N C) (qwenLora N C r scale) hR false w₀ ε q init B T ∧
              (∫ x, cv.Rhat x ∂sampleLaw K b P ≤ chance C false - μ →
                OneFitWorks cv P s 2 h κ₀ C₁ (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b))))) := by
  obtain ⟨D, C₁, hD, e1, H⟩ := transformer_adamw_one_fit (qwen3 N C) (qwenLora N C r scale) hR false K T hK hs0 hs1 hε 2 A ρ C₀ hκ hγ hμ
  exact ⟨D, C₁, hD, e1, fun b h hb hlo hhi P hPr hP _ w₀ hw q hq init B hi hB => ⟨fun x k D t => qwen3Weights hw _,
    tfAdamWSteps (qwen3 N C) (qwenLora N C r scale) hR false w₀ ε q init B hB.subset,
    @H b h hb hlo hhi P hPr hP w₀ q hq init B hi hB
      (tfAdamW_brier_abs_le (qwen3 N C) (qwenLora N C r scale) hR w₀ hε hq init B)⟩⟩

end OneFit
