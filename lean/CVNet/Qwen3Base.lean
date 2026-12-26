import CVNet.Transformer.Architectures
import CVNet.TransformerWeights
/-! # Qwen3-0.6B with LoRA: the shape of the released model in the type

`qwen3 N C` fixes the architecture (28 pre-norm RMSNorm blocks of width 1024, 16 query heads of dimension 128, RMSNorm on queries and keys, gated SiLU feed-forward layers of width 3072, rotary
positions with base `10⁶`, vocabulary 151936). `IsQwen3Base lab w` says that the table of weights `w` has the shape of the released checkpoint, read with the label words `lab`:

* the 16 heads share 8 key matrices and 8 value matrices, heads `2g` and `2g + 1` using the `g`-th;
* there is no table of absolute positions, the normalisations have no shift, the projections and the feed-forward layers have no bias;
* the output head is tied: the score of class `a` is the inner product of the final state with the input embedding of the label word `lab a`, without bias. The class probabilities are the softmax over the `C`
  label words.

That the gains of the query and key normalisations are shared by all heads and that these normalisations have no shift needs no condition: the type of weights has one gain `.qkG a i` for all heads and no shift.

`CausalInput s`: the text occupies the positions `0, …, r` (then comes padding), position `p` sees exactly the text positions `q ≤ p`, and the last text position `r` is read. Every position sees at least one
position (`CausalInput.exists_visible`).

* `IsQwen3Base.lora`: LoRA on the query and value matrices (`qwenLora`; the update of the value matrices is shared inside each group) keeps all these constraints, for every value of the trainable
  factors; `qwen3_weights_during_training`: hence they hold after every training step, all other weights stay at their pretrained values, and the class scores are the tied scores;
* `qwen3_lora_minibatch_sgd`: the error bars for this model, mini-batch SGD with momentum and weight decay on the LoRA factors;
* `qwen3_lora_nonvacuous`: the hypotheses are satisfiable. -/

open MeasureTheory Finset Function

namespace CVNet

/-- The table of weights has the shape of a released Qwen3-0.6B checkpoint whose class scores are read at the label words `lab`. -/
structure IsQwen3Base {N C : ℕ} (lab : Fin C → Fin 151936) (w : TfIx (qwen3 N C) → ℝ) : Prop where
  /-- Grouped keys (`a = 0`) and values (`a = 1`): heads `2g` and `2g + 1` use the same matrix. -/
  shareKV : ∀ (l : Fin 28) (a : Fin 2) (g : Fin 8) (i : Fin 128) (j : Fin 1024),
    w (.blk l (.qkv a.succ (⟨2 * g.1, by omega⟩ : Fin 16) i j)) = w (.blk l (.qkv a.succ (⟨2 * g.1 + 1, by omega⟩ : Fin 16) i j))
  /-- No table of absolute positions. -/
  noPos : ∀ (p : Fin N) (i : Fin 1024), w (.pos p i) = 0
  /-- RMSNorm has a gain and no shift: the final one, -/
  noShift : ∀ i : Fin 1024, w (.shift i) = 0
  /-- and the two in each block. -/
  noBlkShift : ∀ (l : Fin 28) (a : Fin 2) (i : Fin 1024), w (.blk l (.shift a i)) = 0
  /-- No bias in the query, key and value projections, -/
  noQKVB : ∀ (l : Fin 28) (a : Fin 3) (h : Fin 16) (i : Fin 128), w (.blk l (.qkvB a h i)) = 0
  /-- in the output projection of the attention, -/
  noOutB : ∀ (l : Fin 28) (i : Fin 1024), w (.blk l (.outB i)) = 0
  /-- in the three matrices of the feed-forward layer. -/
  noFFB : ∀ (l : Fin 28) (a : Fin 2) (u : Fin 3072), w (.blk l (.ffB a u)) = 0
  noFFOB : ∀ (l : Fin 28) (i : Fin 1024), w (.blk l (.ffOB i)) = 0
  /-- The output head has no bias, -/
  noHeadB : ∀ a : Fin C, w (.headB a) = 0
  /-- and is tied to the input embedding of the label words. -/
  tied : ∀ (a : Fin C) (i : Fin 1024), w (.headW a i) = w (.emb (lab a) i)

/-- Input of a causal language model: the text occupies the positions `0, …, r` with `r` the position that is read; position `p` sees exactly the text positions `q ≤ p`. The remaining positions are
padding; without padding `r` is the last position. -/
def CausalInput {c : TfCfg} (s : TfSide c) : Prop := ∀ p q, s.2.1 p q = decide (q ≤ p ∧ q ≤ s.2.2)

/-- No attention row is empty: every position, also in the padding, sees some position (the first one). -/
theorem CausalInput.exists_visible {c : TfCfg} {s : TfSide c} (h : CausalInput s) (p : Fin c.N) : ∃ q, s.2.1 p q = true :=
  ⟨⟨0, p.pos⟩, by rw [h]; exact decide_eq_true ⟨Nat.zero_le p.1, Nat.zero_le _⟩⟩

section weights
variable {N C r : ℕ} {s : ℝ}

/-- Weights outside the adapted query and value matrices are frozen. -/
theorem qwenLora_frozen (w : TfIx (qwen3 N C) → ℝ) (u : (qwenLora N C r s).Ix → ℝ) {ix : TfIx (qwen3 N C)} (h : (qwenLora N C r s).adapt ix = none) :
    (qwenLora N C r s).wt w u ix = w ix := by
  unfold FtPlan.wt
  rw [h]
  show w ix + 0 + ∑ a ∈ (∅ : Finset Empty), _ = _
  rw [sum_empty, add_zero, add_zero]

/-- Value matrices: `W = W₀ + s B A`; the head `h` uses the factors of its group `⌊h/2⌋`. -/
theorem qwenLora_v (w : TfIx (qwen3 N C) → ℝ) (u : (qwenLora N C r s).Ix → ℝ) (l : Fin 28) (h : Fin 16) (i : Fin 128) (j : Fin 1024) :
    (qwenLora N C r s).wt w u (.blk l (.qkv 2 h i j)) = w (.blk l (.qkv 2 h i j))
      + s * ∑ ρ, u (.inl ((l, .inr ((⟨h.1 / 2, by omega⟩ : Fin 8), i)), ρ)) * u (.inr (.inl (ρ, (l, true, j)))) := by
  show _ + _ + ∑ a ∈ (∅ : Finset Empty), _ = _
  rw [sum_empty, add_zero]
  rfl

/-- **LoRA on the query and value matrices keeps the shape of the released model**, for every value of the trainable factors. -/
theorem IsQwen3Base.lora {lab : Fin C → Fin 151936} {w : TfIx (qwen3 N C) → ℝ} (h : IsQwen3Base lab w) (u : (qwenLora N C r s).Ix → ℝ) :
    IsQwen3Base lab ((qwenLora N C r s).wt w u) where
  shareKV l a g i j := by
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl
    · rw [qwenLora_frozen w u (ix := .blk l (.qkv (Fin.succ 0) (⟨2 * g.1, by omega⟩ : Fin 16) i j)) rfl,
        qwenLora_frozen w u (ix := .blk l (.qkv (Fin.succ 0) (⟨2 * g.1 + 1, by omega⟩ : Fin 16) i j)) rfl]
      exact h.shareKV l 0 g i j
    · have h1 := qwenLora_v (r := r) (s := s) w u l (⟨2 * g.1, by omega⟩ : Fin 16) i j
      have h2 := qwenLora_v (r := r) (s := s) w u l (⟨2 * g.1 + 1, by omega⟩ : Fin 16) i j
      have e : (⟨(2 * g.1 + 1) / 2, by omega⟩ : Fin 8) = ⟨2 * g.1 / 2, by omega⟩ := Fin.ext (by show (2 * g.1 + 1) / 2 = 2 * g.1 / 2; omega)
      refine h1.trans (Eq.trans ?_ h2.symm)
      rw [show w (.blk l (.qkv 2 (⟨2 * g.1, by omega⟩ : Fin 16) i j)) = w (.blk l (.qkv 2 (⟨2 * g.1 + 1, by omega⟩ : Fin 16) i j)) from h.shareKV l 1 g i j]
      simp only [e]
  noPos p i := (qwenLora_frozen w u rfl).trans (h.noPos p i)
  noShift i := (qwenLora_frozen w u rfl).trans (h.noShift i)
  noBlkShift l a i := (qwenLora_frozen w u rfl).trans (h.noBlkShift l a i)
  noQKVB l a h' i := (qwenLora_frozen w u rfl).trans (h.noQKVB l a h' i)
  noOutB l i := (qwenLora_frozen w u rfl).trans (h.noOutB l i)
  noFFB l a u' := (qwenLora_frozen w u rfl).trans (h.noFFB l a u')
  noFFOB l i := (qwenLora_frozen w u rfl).trans (h.noFFOB l i)
  noHeadB a := (qwenLora_frozen w u rfl).trans (h.noHeadB a)
  tied a i := (qwenLora_frozen w u (ix := .headW a i) rfl).trans ((h.tied a i).trans (qwenLora_frozen w u (ix := .emb (lab a) i) rfl).symm)

/-- With the shape of the released model, the score of class `a` is the inner product of the final normalised state at the read position with the input embedding of the label word `lab a`. -/
theorem IsQwen3Base.score_tied {lab : Fin C → Fin 151936} {w : TfIx (qwen3 N C) → ℝ} (h : IsQwen3Base lab w) (sd : TfSide (qwen3 N C))
    (x : Fin N → Fin 1024 → ℝ) (a : Fin C) : tfOut (qwen3 N C) sd w x a = ∑ i : Fin 1024, w (.emb (lab a) i) * tfTop (qwen3 N C) sd w x i := by
  show (∑ i : Fin 1024, w (.headW a i) * tfTop (qwen3 N C) sd w x i) + w (.headB a) = _
  rw [h.noHeadB a, add_zero]
  exact sum_congr rfl fun i _ => by rw [h.tied a i]

/-- What training does to the weights of the model: for all samples `x`, folds `k`, deleted sets `D` and steps `t`,
the weights after `t` steps have the shape of the released model; only the query and value matrices have moved; the class scores are the tied scores. -/
def Qwen3Shape (lab : Fin C → Fin 151936) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ} (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R)
    (q : THP 0 (Fin (qwen3 N C).m) (qwenLora N C r s).Ix K b) : Prop :=
  ∀ (x : Pt K b → TfSide (qwen3 N C) × Fin C) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ),
    IsQwen3Base lab (tfWeights (qwen3 N C) (qwenLora N C r s) hR ce w₀ q x k D t) ∧
    (∀ ix, (qwenLora N C r s).adapt ix = none →
      tfWeights (qwen3 N C) (qwenLora N C r s) hR ce w₀ q x k D t ix = (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ix) ∧
    ∀ (sd : TfSide (qwen3 N C)) (a : Fin C),
      tfLogit (qwen3 N C) (qwenLora N C r s) w₀ ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ q).theta x k D t) sd a
        = ∑ i : Fin 1024, (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) (.emb (lab a) i)
            * tfTop (qwen3 N C) sd (tfWeights (qwen3 N C) (qwenLora N C r s) hR ce w₀ q x k D t) (fun _ _ => 0) i

/-- **The shape of the released model is kept by training**, at every step of every fold, with or without deleted points. -/
theorem qwen3_weights_during_training {lab : Fin C → Fin 151936} {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ}
    (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R) (h : IsQwen3Base lab fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ix)
    (q : THP 0 (Fin (qwen3 N C).m) (qwenLora N C r s).Ix K b) : Qwen3Shape lab hR ce w₀ q := fun x k D t =>
  ⟨h.lora _, fun _ hix => qwenLora_frozen _ _ hix, fun sd a => by
    refine ((h.lora _).score_tied sd _ a).trans (sum_congr rfl fun i _ => ?_)
    exact congrArg (· * _) (qwenLora_frozen _ _ (ix := .emb (lab a) i) rfl)⟩

end weights

/-- **Error bars for Qwen3-0.6B with LoRA, the shape of the released model in the type.** Rank `r`, scale `s`, label words `lab` (pairwise distinct), number of folds `K` and number of steps `T` are
fixed, `0 < τ < 1/2`. For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` contains an integer;
* for every law `P` of (input, label) with label noise at least `γ` whose inputs are causal inputs read at the last text token, every frozen base `w₀` of norm at most `R` with the shape of the
  released model (`IsQwen3Base`), every schedule with `‖init k‖ ≤ C₀`, `|lr t|, |wd t|, |mom t| ≤ A` and every schedule of batches of training points with at least the fraction `1/ρ`
  of the training set: the weights keep the shape of the released model at every step (`Qwen3Shape`), every step is the batch-average cross-entropy gradient in the LoRA factors plus weight decay on
  these factors plus momentum (`TfSgdSteps`);
* if the expected cross-validated score is below the chance level by at least `κ₀`, the four conclusions `BarsOK` hold with tolerance `η`. -/
theorem qwen3_lora_minibatch_sgd (N C r : ℕ) (s : ℝ) (lab : Fin C ↪ Fin 151936) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P → (∀ᵐ z ∂P, CausalInput z.1) →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R), IsQwen3Base lab (fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N C))) ix) →
          ∀ (init : Fin K → TfTrain (qwen3 N C) (qwenLora N C r s)) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)),
            (∀ k, ‖init k‖ ≤ C₀) → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) → TrainBatches K b T ρ B →
              Qwen3Shape lab hR ce w₀ (THP.sgd init lr wd mom B) ∧
              TfSgdSteps (qwen3 N C) (qwenLora N C r s) hR ce w₀ init lr wd mom B T ∧
              (∫ x, ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd init lr wd mom B)).toCV T).Rhat x ∂sampleLaw K b P ≤ chance C ce - κ₀ →
                BarsOK ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd init lr wd mom B)).toCV T) P
                  ((tfVocab (qwen3 N C) (qwenLora N C r s) hR ce w₀ (THP.sgd init lr wd mom B)).dfold T) τ z α η) := by
  obtain ⟨n₀, hn⟩ := transformer_minibatch_sgd (qwen3 N C) (qwenLora N C r s) hR ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ⟨(hn b hb).1, fun P hPr hP _ w₀ hw init lr wd mom B hi h1 h2 h3 hB => ?_⟩⟩
  have h := (hn b hb).2
  exact ⟨qwen3_weights_during_training hR ce w₀ hw _, @h P hPr hP w₀ init lr wd mom B hi h1 h2 h3 hB⟩

end CVNet
