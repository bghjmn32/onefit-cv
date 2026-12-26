import CVNet.TransformerAdamW
import CVNet.QwenWitness
/-! # Qwen3-0.6B with LoRA, trained with AdamW

The shape of the released model (`IsQwen3Base`: grouped keys and values, no absolute positions, no biases, tied output head read at label words) is a hypothesis on the frozen base weights;
LoRA adapts the query and value matrices. `qwen3_lora_adamw`: the shape is kept at every step, only query and value matrices move, the training is AdamW on the LoRA factors, and the error bars
hold. `qwen3_lora_adamw_nonvacuous`: the hypotheses are satisfiable, for every AdamW schedule. -/

open MeasureTheory Finset Function

namespace CVNet

section weights
variable {N C r : ℕ} {s : ℝ}

/-- The weights with which the network computes when the LoRA factors are `θ`. -/
noncomputable def qwen3W (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) (θ : EuclideanSpace ℝ (qwenLora N C r s).Ix) : TfIx (qwen3 N C) → ℝ :=
  (qwenLora N C r s).wt (fun ix => w₀ ix) fun j => θ j

/-- What holds for the weights at the LoRA factors `θ`: they have the shape of the released model; all weights outside the query and value matrices are the pretrained ones; the score of class `a` is
the inner product of the final state with the input embedding of the label word `lab a`. -/
structure Qwen3Weights (lab : Fin C → Fin 151936) (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) (θ : EuclideanSpace ℝ (qwenLora N C r s).Ix) : Prop where
  shape : IsQwen3Base lab (qwen3W w₀ θ)
  frozen : ∀ ix, (qwenLora N C r s).adapt ix = none → qwen3W w₀ θ ix = w₀ ix
  tied : ∀ (sd : TfSide (qwen3 N C)) (a : Fin C), tfScores (qwen3 N C) (qwenLora N C r s) w₀ θ sd a
    = ∑ i : Fin 1024, w₀ (.emb (lab a) i) * tfTop (qwen3 N C) sd (qwen3W w₀ θ) (fun _ _ => 0) i

theorem qwen3Weights {lab : Fin C → Fin 151936} {w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))} (h : IsQwen3Base lab fun ix => w₀ ix) (θ : EuclideanSpace ℝ (qwenLora N C r s).Ix) :
    Qwen3Weights lab w₀ θ where
  shape := h.lora _
  frozen _ hix := qwenLora_frozen _ _ hix
  tied sd a := ((h.lora _).score_tied sd _ a).trans (sum_congr rfl fun i _ => congrArg (· * _) (qwenLora_frozen _ _ (ix := .emb (lab a) i) rfl))

end weights

/-- **Error bars for Qwen3-0.6B with LoRA, trained with AdamW, the shape of the released model in the type.** Fixed: length `N`, classes `C`, rank `r`, scale `s`, label words `lab` (pairwise distinct),
number of folds `K ≥ 2`, number of steps `T`, damping `ε > 0` (added as `ε²` under the square root), `0 < τ < 1/2`. For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` contains an integer;
* for every law `P` of (input, label) with label noise at least `γ` whose inputs are causal inputs read at the last text token, every frozen base `w₀` of norm at most `R` with the shape of the
  released model, all AdamW hyperparameters with `0 ≤ β₁, β₂ < 1`, `|lr t|, |wd t| ≤ A` and decay mask in `[-1, 1]`, all initial factors with `‖init k‖ ≤ C₀` and every schedule of batches of training points
  with at least the fraction `1/ρ` of the training set: the weights keep the shape of the released model at every step (`Qwen3Weights`), and the training is AdamW on the batch-average
  cross-entropy in the LoRA factors (`TfAdamWSteps`);
* if the expected cross-validated score is below the chance level by at least `κ₀`, the four conclusions `BarsOK` hold with tolerance `η`. -/
theorem qwen3_lora_adamw (N C r : ℕ) (s : ℝ) (lab : Fin C ↪ Fin 151936) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P → (∀ᵐ z ∂P, CausalInput z.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R), IsQwen3Base lab (fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ix) →
          ∀ (q : AdamWHP (qwenLora N C r s).Ix) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ (qwenLora N C r s).Ix) (B : Fin K → ℕ → Finset (Pt K b)),
            (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
              let U := tfAdamW (qwen3 N C) (qwenLora N C r s) hR ce w₀ ε q init B
              let cv := U.cv T (tfAdamW_regular (qwen3 N C) (qwenLora N C r s) hR ce w₀ hε hq init B)
              (∀ x k D t, Qwen3Weights lab (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) (U.theta x k D t)) ∧
              TfAdamWSteps (qwen3 N C) (qwenLora N C r s) hR ce w₀ ε q init B T ∧
              (∫ x, cv.Rhat x ∂sampleLaw K b P ≤ chance C ce - κ₀ → BarsOK cv P (U.table T) τ z α η) := by
  obtain ⟨n₀, hn⟩ := transformer_vocab_adamw (qwen3 N C) (qwenLora N C r s) hR ce K T hK hε A ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ⟨(hn b hb).1, fun P hPr hP _ w₀ hw q hq init B hi hB => ?_⟩⟩
  have h := (hn b hb).2
  have h' := @h P hPr hP w₀ q hq init B hi hB
  exact ⟨fun x k D t => qwen3Weights hw _, h'.1, h'.2⟩

/-- **The hypotheses of `qwen3_lora_adamw` are satisfiable.** For every length `N ≥ 1`, rank and scale there are label words, a law of (input, label) with label noise `1/4` on causal inputs read at the
last text token, and base weights of norm at most `3` with the shape of the released model, such that for every number of folds, fold size, number of steps, and all AdamW hyperparameters, initial
factors and batches, the expected cross-validated score is below the chance level by at least `1/10`. -/
theorem qwen3_lora_adamw_nonvacuous (N r : ℕ) (hN : 0 < N) (s : ℝ) (ce : Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ (lab : Fin 2 ↪ Fin 151936) (P : Measure (TfSide (qwen3 N 2) × Fin 2)) (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N 2))) 3),
      IsProbabilityMeasure P ∧ NoisyClass (1 / 4) P ∧ (∀ᵐ z ∂P, CausalInput z.1) ∧
      IsQwen3Base lab (fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N 2))) ix) ∧
      ∀ (K b T : ℕ), K ≠ 0 → b ≠ 0 → ∀ (A : ℝ) (q : AdamWHP (qwenLora N 2 r s).Ix) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ (qwenLora N 2 r s).Ix) (B : Fin K → ℕ → Finset (Pt K b)),
        ∫ x, ((tfAdamW (qwen3 N 2) (qwenLora N 2 r s) (by norm_num : (0 : ℝ) ≤ 3) ce w₀ ε q init B).cv T
          (tfAdamW_regular (qwen3 N 2) (qwenLora N 2 r s) (by norm_num : (0 : ℝ) ≤ 3) ce w₀ hε hq init B)).Rhat x ∂sampleLaw K b P ≤ chance 2 ce - 1 / 10 := by
  let sd : TfSide (qwen3 N 2) := (fun _ => (⟨0, by decide⟩ : Fin 151936), fun p q => decide (q ≤ p ∧ q ≤ (⟨N - 1, by omega⟩ : Fin N)), (⟨N - 1, by omega⟩ : Fin N))
  let w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N 2))) 3 := ⟨witBase N, mem_closedBall_zero_iff.2 (norm_witBase_le N)⟩
  have iP : IsProbabilityMeasure (coinLaw sd) := inferInstance
  refine ⟨witLab, coinLaw sd, w₀, iP, coinLaw_noisy sd, ae_coinLaw (fun _ _ => rfl), witBase_shape N, fun K b T hK hb A q hq init B => ?_⟩
  -- the scores do not depend on the factors
  have h2 : ∀ (θ : EuclideanSpace ℝ (qwenLora N 2 r s).Ix) (sd' : TfSide (qwen3 N 2)),
      tfScores (qwen3 N 2) (qwenLora N 2 r s) (witBase N) θ sd' = tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) 0 sd' := fun θ sd' => funext fun a =>
    (wit_logit N r s (WithLp.toLp 2 (0, θ)) sd' a).trans (wit_logit N r s 0 sd' a).symm
  let ℓ : TfSide (qwen3 N 2) × Fin 2 → ℝ := fun z =>
    if ce then ceLoss z.2 (tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) 0 z.1) else brierC z.2 (tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) 0 z.1)
  refine (integral_Rhat_of_const _ (coinLaw sd) hK hb (integrable_coinLaw sd ℓ) fun x k ζ => ?_).trans_le ?_
  · show (if ce then ceLoss ζ.2 (tfScores (qwen3 N 2) (qwenLora N 2 r s) (witBase N) _ ζ.1) else brierC ζ.2 (tfScores (qwen3 N 2) (qwenLora N 2 r s) (witBase N) _ ζ.1)) = _
    rw [h2]
  · rw [integral_coinLaw]
    exact coin_score_le ce (g := tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) 0 sd) ((wit_logit_eq N r s 0 sd rfl 0).trans (by simp))
      ((wit_logit_eq N r s 0 sd rfl 1).trans (by simp))

end CVNet
