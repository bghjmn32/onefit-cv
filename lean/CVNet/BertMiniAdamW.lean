import CVNet.TransformerAdamW
import CVNet.BertMini
/-! # BERT-Mini, fine-tuning of all parameters with AdamW

The architecture `bertMini N C` and the fine-tuning plan `bertMiniPlan N C` (every parameter of the model is trained, the segment vector included; the constant gate that turns the general
feed-forward layer into the ungated one is the only frozen part) are those of the theorem for SGD. The pretrained checkpoint is the initial value `init k`, so the decoupled weight decay acts on
the weights themselves; the mask of the decay excludes biases and normalisation gains, or any other set of coordinates. -/

open MeasureTheory Finset Function

namespace CVNet

section weights
variable {N C : ℕ}

/-- What the weights `W` of the network are when the trained parameters are `θ`:
* the feed-forward layer of every block is `x ↦ W₃ gelu(W₁ x + b₁) + b₃`;
* the vector added to the word embedding at position `p` is the sum of the trained position vector and the trained segment vector;
* every other weight is a trained coordinate: embeddings, attention, feed-forward layers, normalisations, pooling layer, classifier. -/
structure BertMiniWeights (W : TfIx (bertMini N C) → ℝ) (θ : EuclideanSpace ℝ (bertMiniPlan N C).Ix) : Prop where
  ff : ∀ (l : Fin 4) (v : Fin 256 → ℝ) (i : Fin 256), blkFF (bertMini N C).toBlkCfg (fun ix => W (.blk l ix)) v i
    = (∑ a : Fin 1024, W (.blk l (.ffO i a)) * gelu ((∑ j : Fin 256, W (.blk l (.ff 0 a j)) * v j) + W (.blk l (.ffB 0 a)))) + W (.blk l (.ffOB i))
  pos : ∀ (p : Fin N) (i : Fin 256), W (.pos p i) = θ (.inr (.inr (.inl (.pos p i)))) + θ (.inr (.inr (.inr i)))
  rest : ∀ ix : TfIx (bertMini N C), (∀ p i, ix ≠ .pos p i) → (∀ l a j, ix ≠ .blk l (.ff 1 a j)) → (∀ l a, ix ≠ .blk l (.ffB 1 a)) → W ix = θ (.inr (.inr (.inl ix)))

/-- The weights with which the network computes at the trainable parameters `θ`. -/
noncomputable def bertMiniW (θ : EuclideanSpace ℝ (bertMiniPlan N C).Ix) : TfIx (bertMini N C) → ℝ :=
  (bertMiniPlan N C).wt (fun ix => (bertMiniBase N C : EuclideanSpace ℝ (TfIx (bertMini N C))) ix) fun j => θ j

theorem bertMini_scores (θ : EuclideanSpace ℝ (bertMiniPlan N C).Ix) (s : TfSide (bertMini N C)) (a : Fin C) :
    tfScores (bertMini N C) (bertMiniPlan N C) (bertMiniBase N C) θ s a = tfOut (bertMini N C) s (bertMiniW θ) (fun _ _ => 0) a := rfl

theorem bertMiniWeights (θ : EuclideanSpace ℝ (bertMiniPlan N C).Ix) : BertMiniWeights (bertMiniW θ) θ where
  ff l v i := blkFF_ungated (bertMini N C).toBlkCfg (par := fun ix => bertMiniW θ (.blk l ix)) (fun a j => bertMini_wt_gateW _ l a j) (fun a => bertMini_wt_gateB _ l a) v i
  pos p i := bertMini_wt_pos (fun j => θ j) p i
  rest ix h1 h2 h3 := bertMini_wt_rest (fun j => θ j) ix h1 h2 h3

end weights

/-- **Error bars for fine-tuning all parameters of BERT-Mini with AdamW.** Fixed: length `N`, classes `C`, classification token `cls`, number of folds `K ≥ 2`, number of steps `T`, damping `ε > 0`
(added as `ε²` under the square root), `0 < τ < 1/2`. For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` contains an integer;
* for every law `P` of (input, label) with label noise at least `γ` whose inputs are BERT inputs (`ClsInput cls`), all AdamW hyperparameters with `0 ≤ β₁, β₂ < 1`, `|lr t|, |wd t| ≤ A` and decay mask in
  `[-1, 1]`, every pretrained checkpoint `init k` of norm at most `C₀`, and every schedule of batches of training points with at least the fraction `1/ρ` of the training set: at every step the network is
  the ungated BERT network whose weights are the trained parameters (`BertMiniWeights`), and the training is AdamW on the batch-average cross-entropy (`TfAdamWSteps`);
* if the expected cross-validated score is below the chance level by at least `κ₀`, the four conclusions `BarsOK` hold with tolerance `η`. -/
theorem bert_mini_adamw (N C : ℕ) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P → (∀ᵐ z ∂P, ClsInput (c := bertMini N C) cls z.1) →
        ∀ (q : AdamWHP (bertMiniPlan N C).Ix) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ (bertMiniPlan N C).Ix) (B : Fin K → ℕ → Finset (Pt K b)),
          (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
            let U := tfAdamW (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) ε q init B
            let cv := U.cv T (tfAdamW_regular (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) hε hq init B)
            (∀ x k D t, BertMiniWeights (bertMiniW (U.theta x k D t)) (U.theta x k D t)) ∧
            TfAdamWSteps (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) ε q init B T ∧
            (∫ x, cv.Rhat x ∂sampleLaw K b P ≤ chance C ce - κ₀ → BarsOK cv P (U.table T) τ z α η) := by
  obtain ⟨n₀, hn⟩ := transformer_vocab_adamw (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce K T hK hε A ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ⟨(hn b hb).1, fun P hPr hP _ q hq init B hi hB => ?_⟩⟩
  have h := (hn b hb).2
  have h' := @h P hPr hP (bertMiniBase N C) q hq init B hi hB
  exact ⟨fun x k D t => bertMiniWeights _, h'.1, h'.2⟩

end CVNet
