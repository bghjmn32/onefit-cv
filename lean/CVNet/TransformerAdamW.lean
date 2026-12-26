import CVNet.AdamWBars
import CVNet.TransformerOptimizer
/-! # Fine-tuning a Transformer with AdamW

* `tfAdamW`: `K`-fold fine-tuning with the cross-entropy loss and AdamW; the evaluation score is the cross-entropy or the Brier score of the predicted probabilities;
* `TfAdamWSteps`: what this training is, line by line;
* `transformer_vocab_adamw`: the interval theorem.

**What the decay acts on.** The decoupled decay acts on the trainable vector `θ`. For LoRA these are the two factors. For a weight that is trained directly the weight of the network is `w₀ + θ`; to
have the usual decay of the weight itself towards zero, set `w₀ = 0` on this entry and put the pretrained value into `init`. -/

open MeasureTheory Finset Function

namespace CVNet

section defs
variable (c : TfCfg) (f : FtPlan (TfIx c))

/-- `K`-fold fine-tuning of the Transformer with AdamW: base `w₀`, damping `ε`, hyperparameters `q`, initial trainable parameters `init k`, batches `B k t`. -/
noncomputable abbrev tfAdamW {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ} (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (ε : ℝ) (q : AdamWHP f.Ix)
    (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)) : TrainSetup (TfSide c × Fin c.C) (EuclideanSpace ℝ f.Ix) (AdamState f.Ix) K b :=
  (tfModel c f hR ce).adamW w₀ ε q init B

variable {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ}

theorem tfAdamW_regular (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) {ε : ℝ} (hε : 0 < ε) {q : AdamWHP f.Ix} {T : ℕ} {A : ℝ} (hq : q.Bdd T A)
    (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)) : (tfAdamW c f hR ce w₀ ε q init B).Regular T :=
  (tfModel c f hR ce).adamW_regular w₀ init B hε hq

/-- **The training procedure, line by line.** For all samples `x` and folds `k`, with `θ_t, m_t, v_t` the trainable parameters and the moment buffers after `t` steps and `ĝ_t` the gradient at `θ_t`, with
respect to the trainable parameters, of the average cross-entropy over the batch `B k t`:
`m_{t+1} = β₁ m_t + (1-β₁) ĝ_t`, `v_{t+1} = β₂ v_t + (1-β₂) ĝ_t²`, `θ_{t+1} = θ_t - lr_t (m̂_{t+1} / √(v̂_{t+1} + ε²) + wd_t · mask · θ_t)`, with `m̂, v̂` the bias-corrected buffers, `m_0 = v_0 = 0` and
`θ_0 = init k`. -/
def TfAdamWSteps (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (ε : ℝ) (q : AdamWHP f.Ix) (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)) (T : ℕ) : Prop :=
  ∀ (x : Pt K b → TfSide c × Fin c.C) (k : Fin K),
    IsAdamWRun ε q (init k) (fun t θ => gradient (fun θ => ((B k t).card : ℝ)⁻¹ * ∑ p ∈ B k t, ceLoss (x p).2 (tfScores c f w₀ θ (x p).1)) θ) T
      (fun t => (tfAdamW c f hR ce w₀ ε q init B).theta x k ∅ t) (fun t => ((tfAdamW c f hR ce w₀ ε q init B).state x k ∅ t).2.1)
      (fun t => ((tfAdamW c f hR ce w₀ ε q init B).state x k ∅ t).2.2)

theorem tfAdamWSteps (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (ε : ℝ) (q : AdamWHP f.Ix) (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)) {T : ℕ}
    (hB : ∀ k, ∀ t < T, B k t ⊆ GDSpec.trainPts k ∅) : TfAdamWSteps c f hR ce w₀ ε q init B T := fun x k =>
  (tfModel c f hR ce).adamW_run w₀ init B hB x k

/-- The score of the model trained for `T` steps at a new point `(s, y)`. -/
theorem tfAdamW_phi (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (ε : ℝ) (q : AdamWHP f.Ix) (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)) (T : ℕ)
    (x : Pt K b → TfSide c × Fin c.C) (k : Fin K) (D : Finset (Pt K b)) (s : TfSide c) (y : Fin c.C) :
    (tfAdamW c f hR ce w₀ ε q init B).phi T x k D (s, y) =
      if ce then ceLoss y (tfScores c f w₀ ((tfAdamW c f hR ce w₀ ε q init B).theta x k D T) s) else brierC y (tfScores c f w₀ ((tfAdamW c f hR ce w₀ ε q init B).theta x k D T) s) := rfl

end defs

/-- **Error bars for fine-tuning a Transformer with AdamW.** Fixed: architecture `c`, fine-tuning plan `f`, number of folds `K ≥ 2`, number of steps `T`, damping `ε > 0` (added as `ε²` under the
square root), bounds `R, A, C₀`, batch fraction `1/ρ`, label noise `γ > 0`, margin `κ₀ > 0`, and `0 < τ < 1/2`. For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` of source counts contains an integer;
* for every distribution `P` of (input, label) with label noise at least `γ` given the input, every frozen weight vector `‖w₀‖ ≤ R`, all AdamW hyperparameters with `0 ≤ β₁, β₂ < 1`, `|lr t|, |wd t| ≤ A` and
  decay mask in `[-1, 1]`, all initial trainable parameters `‖init k‖ ≤ C₀` and all schedules of nonempty batches of training points that hold at least the fraction `1/ρ` of the training set:
  the training procedure is AdamW on the batch-average cross-entropy (`TfAdamWSteps`);
* if moreover the expected cross-validated score is below the chance level by at least `κ₀`, the four conclusions `BarsOK` hold with tolerance `η`: both ways of reading the variance from one
  training run, and deletion retraining, give intervals whose coverage is within `η` of `1 - α`, and the mean of `|width / ideal width - 1|` is at most `η`. -/
theorem transformer_vocab_adamw (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) (A ρ C₀ : ℝ) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : AdamWHP f.Ix) (hq : q.Bdd T A) (init : Fin K → EuclideanSpace ℝ f.Ix) (B : Fin K → ℕ → Finset (Pt K b)),
          (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
            TfAdamWSteps c f hR ce w₀ ε q init B T ∧
            (∫ x, ((tfAdamW c f hR ce w₀ ε q init B).cv T (tfAdamW_regular c f hR ce w₀ hε hq init B)).Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀ →
              BarsOK ((tfAdamW c f hR ce w₀ ε q init B).cv T (tfAdamW_regular c f hR ce w₀ hε hq init B)) P ((tfAdamW c f hR ce w₀ ε q init B).table T) τ z α η) := by
  obtain ⟨n₀, hn⟩ := transformer_vocab_smooth_optimizer c f hR ce K T hK (adamW_smooth (ι := f.Ix) hε T A) ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ⟨(hn b hb).1, fun P hPr hP w₀ q hq init B hi hB => ⟨tfAdamWSteps c f hR ce w₀ ε q init B hB.subset, ?_⟩⟩⟩
  have h := (hn b hb).2
  exact (@h P hPr hP w₀ ⟨q, hq⟩ init B hi hB).2

end CVNet
