import CVNet.TransformerWeights
import CVNet.Transformer.Architectures
/-! # BERT-Mini, fine-tuning of all parameters

`bertMini N C` is the architecture of `google/bert_uncased_L-4_H-256_A-4`: 4 post-norm blocks of width 256, 4 heads of dimension 64, feed-forward layers of width 1024 with the exact GELU,
LayerNorm with stabiliser `10⁻¹²`, vocabulary 30522, learned absolute positions, a tanh pooling layer on the state that is read, and a linear classifier with `C` classes. There is no dropout.
`N` is the length of the input after padding (at most 512 for the released model; the theorems hold for every `N`); one segment is used, and the vector of this segment is a trained parameter that is added at every position.

Every parameter of the model is trained. The general block of the library has a gated feed-forward layer `W₃ (φ(W₁ x + b₁) ⊙ (W₂ x + b₂)) + b₃`; an ungated layer is the case `W₂ = 0`, `b₂ = 1`, and
these constants are the only frozen part: `bertMiniGate`, a vector of norm 64 with 4096 entries `1` and all other entries `0`. The pretrained checkpoint is the initial value `init k` of the
training, so weight decay acts on the weights themselves, towards zero.

* `BertMiniShape`, `bertMini_weights_during_training`: at every step the feed-forward layer is the ungated one, and every weight of the network is a trained coordinate;
* `bert_mini_minibatch_sgd`: the error bars for this model; `bert_mini_nonvacuous`: the hypotheses are satisfiable. -/

open MeasureTheory Finset Function

namespace CVNet

/-- All parameters are trained: embeddings of words, positions and the segment (the segment vector, `Fin 256`, is added at every position), gains and shifts of the normalisations, attention,
feed-forward layers, pooling layer, classifier. The gate entries `.ff 1`, `.ffB 1` of the general block, which BERT does not have, are frozen. -/
noncomputable def bertMiniPlan (N C : ℕ) : FtPlan (TfIx (bertMini N C)) where
  R' := Empty
  Q' := Empty
  J := TfIx (bertMini N C) ⊕ Fin 256
  r := 0
  s := 0
  adapt _ := none
  free ix := match ix with
    | .pos p i => {.inl (.pos p i), .inr i}
    | .blk _ (.ff 1 _ _) => ∅
    | .blk _ (.ffB 1 _) => ∅
    | ix => {.inl ix}

/-- The frozen constants: the gate of every feed-forward layer is `1`. -/
noncomputable def bertMiniGate (N C : ℕ) : EuclideanSpace ℝ (TfIx (bertMini N C)) :=
  WithLp.toLp 2 fun ix => match ix with
    | .blk _ (.ffB 1 _) => 1
    | _ => 0

theorem norm_bertMiniGate (N C : ℕ) : ‖bertMiniGate N C‖ = 64 := by
  classical
  let e : Fin 4 × Fin 1024 → TfIx (bertMini N C) := fun q => .blk q.1 (.ffB 1 q.2)
  have he : Injective e := by
    rintro ⟨l, u⟩ ⟨l', u'⟩ h
    have h0 : (TfIx.blk l (.ffB 1 u) : TfIx (bertMini N C)) = .blk l' (.ffB 1 u') := h
    injection h0 with h1 h2
    injection h2 with _ h3
    exact Prod.ext h1 h3
  have h1 : ∀ q, bertMiniGate N C (e q) = 1 := fun _ => rfl
  have h2 : ∀ ix ∉ univ.image e, bertMiniGate N C ix = 0 := by
    intro ix hix
    show (match ix with
      | .blk _ (.ffB 1 _) => (1 : ℝ)
      | _ => 0) = 0
    split
    · rename_i l u
      exact absurd (mem_image.2 ⟨(l, u), mem_univ _, rfl⟩) hix
    · rfl
  have h3 : ∑ ix, bertMiniGate N C ix ^ 2 = 4096 := by
    rw [← sum_subset (subset_univ (univ.image e)) fun ix _ hix => by rw [h2 ix hix]; norm_num, sum_image fun a _ b _ h => he h]
    simp only [h1, one_pow, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h3, show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The frozen part as a point of the ball of radius 64. -/
noncomputable def bertMiniBase (N C : ℕ) : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (bertMini N C))) 64 :=
  ⟨bertMiniGate N C, mem_closedBall_zero_iff.2 (norm_bertMiniGate N C).le⟩

/-- Input of BERT for the classification of one text: the position 0 holds the classification token `cls` and is read; the text (with its special tokens) occupies the positions `0, …, len - 1`, the
remaining positions are padding; every position sees exactly the positions of the text. -/
def ClsInput {c : TfCfg} (cls : Fin c.V) (s : TfSide c) : Prop :=
  s.2.2.1 = 0 ∧ s.1 s.2.2 = cls ∧ ∃ len : ℕ, 1 ≤ len ∧ ∀ p q, s.2.1 p q = decide (q.1 < len)

/-- No attention row is empty: every position, also in the padding, sees some position (that of the classification token). -/
theorem ClsInput.exists_visible {c : TfCfg} {cls : Fin c.V} {s : TfSide c} (h : ClsInput cls s) (p : Fin c.N) : ∃ q, s.2.1 p q = true := by
  obtain ⟨h0, -, len, h1, h2⟩ := h
  exact ⟨s.2.2, by rw [h2, h0]; exact decide_eq_true h1⟩

section weights
variable {N C : ℕ}

theorem bertMini_wt (u : (bertMiniPlan N C).Ix → ℝ) (ix : TfIx (bertMini N C)) :
    (bertMiniPlan N C).wt (fun ix => (bertMiniBase N C : EuclideanSpace ℝ (TfIx (bertMini N C))) ix) u ix
      = bertMiniGate N C ix + ∑ a ∈ (bertMiniPlan N C).free ix, u (.inr (.inr a)) := by
  show bertMiniGate N C ix + 0 + _ = _
  rw [add_zero]

/-- What training does to the weights of BERT-Mini. For all samples, folds, deleted sets and steps, with `θ_t` the trained parameters and `W_t` the weights used by the network:
* the feed-forward layer of every block is `x ↦ W₃ gelu(W₁ x + b₁) + b₃`;
* the weight added to the word embedding at position `p` is the sum of the trained position vector and the trained segment vector;
* every other weight is a trained coordinate: embeddings, attention, feed-forward layers, normalisations, pooling layer, classifier. -/
structure BertMiniShape {R : ℝ} (hR : 0 ≤ R) (ce : Bool) {K b : ℕ} (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (bertMini N C))) R)
    (q : THP 0 (Fin (bertMini N C).m) (bertMiniPlan N C).Ix K b) (x : Pt K b → TfSide (bertMini N C) × Fin C) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) : Prop where
  ff : ∀ (l : Fin 4) (v : Fin 256 → ℝ) (i : Fin 256),
    blkFF (bertMini N C).toBlkCfg (fun ix => tfWeights (bertMini N C) (bertMiniPlan N C) hR ce w₀ q x k D t (.blk l ix)) v i
      = (∑ a : Fin 1024, tfWeights (bertMini N C) (bertMiniPlan N C) hR ce w₀ q x k D t (.blk l (.ffO i a))
          * gelu ((∑ j : Fin 256, tfWeights (bertMini N C) (bertMiniPlan N C) hR ce w₀ q x k D t (.blk l (.ff 0 a j)) * v j)
              + tfWeights (bertMini N C) (bertMiniPlan N C) hR ce w₀ q x k D t (.blk l (.ffB 0 a))))
        + tfWeights (bertMini N C) (bertMiniPlan N C) hR ce w₀ q x k D t (.blk l (.ffOB i))
  pos : ∀ (p : Fin N) (i : Fin 256), tfWeights (bertMini N C) (bertMiniPlan N C) hR ce w₀ q x k D t (.pos p i)
      = ((tfVocab (bertMini N C) (bertMiniPlan N C) hR ce w₀ q).theta x k D t).snd (.inr (.inr (.inl (.pos p i))))
        + ((tfVocab (bertMini N C) (bertMiniPlan N C) hR ce w₀ q).theta x k D t).snd (.inr (.inr (.inr i)))
  rest : ∀ ix : TfIx (bertMini N C), (∀ p i, ix ≠ .pos p i) → (∀ l a j, ix ≠ .blk l (.ff 1 a j)) → (∀ l a, ix ≠ .blk l (.ffB 1 a)) →
    tfWeights (bertMini N C) (bertMiniPlan N C) hR ce w₀ q x k D t ix
      = ((tfVocab (bertMini N C) (bertMiniPlan N C) hR ce w₀ q).theta x k D t).snd (.inr (.inr (.inl ix)))

/-- Every weight except the position table and the constant gate is one trained coordinate. -/
theorem bertMini_free (ix : TfIx (bertMini N C)) (h1 : ∀ p i, ix ≠ .pos p i) (h2 : ∀ l a j, ix ≠ .blk l (.ff 1 a j)) (h3 : ∀ l a, ix ≠ .blk l (.ffB 1 a)) :
    (bertMiniPlan N C).free ix = ({.inl ix} : Finset (TfIx (bertMini N C) ⊕ Fin 256)) := by
  unfold bertMiniPlan
  dsimp only
  split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _ _)
  · exact absurd rfl (h3 _ _)
  · rfl

theorem bertMini_wt_gateW (u : (bertMiniPlan N C).Ix → ℝ) (l : Fin 4) (a : Fin 1024) (j : Fin 256) :
    (bertMiniPlan N C).wt (fun ix => (bertMiniBase N C : EuclideanSpace ℝ (TfIx (bertMini N C))) ix) u (.blk l (.ff 1 a j)) = 0 := by
  have h : (∑ a ∈ (∅ : Finset (TfIx (bertMini N C) ⊕ Fin 256)), u (.inr (.inr a))) = 0 := sum_empty
  exact (bertMini_wt u (.blk l (.ff 1 a j))).trans ((zero_add _).trans h)

theorem bertMini_wt_gateB (u : (bertMiniPlan N C).Ix → ℝ) (l : Fin 4) (a : Fin 1024) :
    (bertMiniPlan N C).wt (fun ix => (bertMiniBase N C : EuclideanSpace ℝ (TfIx (bertMini N C))) ix) u (.blk l (.ffB 1 a)) = 1 := by
  have h : (∑ a ∈ (∅ : Finset (TfIx (bertMini N C) ⊕ Fin 256)), u (.inr (.inr a))) = 0 := sum_empty
  exact (bertMini_wt u (.blk l (.ffB 1 a))).trans ((congrArg ((1 : ℝ) + ·) h).trans (add_zero _))

theorem bertMini_wt_pos (u : (bertMiniPlan N C).Ix → ℝ) (p : Fin N) (i : Fin 256) :
    (bertMiniPlan N C).wt (fun ix => (bertMiniBase N C : EuclideanSpace ℝ (TfIx (bertMini N C))) ix) u (.pos p i)
      = u (.inr (.inr (.inl (.pos p i)))) + u (.inr (.inr (.inr i))) := by
  have h : (∑ a ∈ ({.inl (.pos p i), .inr i} : Finset (TfIx (bertMini N C) ⊕ Fin 256)), u (.inr (.inr a)))
      = u (.inr (.inr (.inl (.pos p i)))) + u (.inr (.inr (.inr i))) := sum_pair Sum.inl_ne_inr
  exact (bertMini_wt u (.pos p i)).trans ((zero_add _).trans h)

theorem bertMini_wt_rest (u : (bertMiniPlan N C).Ix → ℝ) (ix : TfIx (bertMini N C)) (h1 : ∀ p i, ix ≠ .pos p i) (h2 : ∀ l a j, ix ≠ .blk l (.ff 1 a j))
    (h3 : ∀ l a, ix ≠ .blk l (.ffB 1 a)) :
    (bertMiniPlan N C).wt (fun ix => (bertMiniBase N C : EuclideanSpace ℝ (TfIx (bertMini N C))) ix) u ix = u (.inr (.inr (.inl ix))) := by
  have h0 : bertMiniGate N C ix = 0 := by
    show (match ix with
      | .blk _ (.ffB 1 _) => (1 : ℝ)
      | _ => 0) = 0
    split
    · exact absurd rfl (h3 _ _)
    · rfl
  have h : (∑ a ∈ ({.inl ix} : Finset (TfIx (bertMini N C) ⊕ Fin 256)), u (.inr (.inr a))) = u (.inr (.inr (.inl ix))) := sum_singleton _ _
  rw [bertMini_wt, h0, zero_add, ← h]
  exact congrArg (fun S : Finset (TfIx (bertMini N C) ⊕ Fin 256) => ∑ a ∈ S, u (.inr (.inr a))) (bertMini_free ix h1 h2 h3)

theorem bertMini_weights_during_training (ce : Bool) {K b : ℕ} (q : THP 0 (Fin (bertMini N C).m) (bertMiniPlan N C).Ix K b)
    (x : Pt K b → TfSide (bertMini N C) × Fin C) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    BertMiniShape (R := 64) (by norm_num) ce (bertMiniBase N C) q x k D t where
  ff l v i := blkFF_ungated (bertMini N C).toBlkCfg
    (par := fun ix => tfWeights (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) q x k D t (.blk l ix))
    (fun a j => bertMini_wt_gateW _ l a j) (fun a => bertMini_wt_gateB _ l a) v i
  pos p i := bertMini_wt_pos (fun j => ((tfVocab (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) q).theta x k D t).snd j) p i
  rest ix h1 h2 h3 :=
    bertMini_wt_rest (fun j => ((tfVocab (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) q).theta x k D t).snd j) ix h1 h2 h3

end weights

/-- **Error bars for fine-tuning all parameters of BERT-Mini.** Length `N`, classes `C`, classification token `cls`, number of folds `K` and number of steps `T` are fixed, `0 < τ < 1/2`.
For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` contains an integer;
* for every law `P` of (input, label) with label noise at least `γ` whose inputs are BERT inputs (`ClsInput cls`), every pretrained checkpoint `init k` of norm at most `C₀` (the frozen part is
  the constant gate and nothing else), every schedule `|lr t|, |wd t|, |mom t| ≤ A` and every schedule of batches of training points with at least the fraction `1/ρ` of the training set: at every step
  the network is the ungated BERT network whose weights are the trained parameters (`BertMiniShape`), and every step is the batch-average cross-entropy gradient plus weight decay towards zero
  plus momentum (`TfSgdSteps`);
* if the expected cross-validated score is below the chance level by at least `κ₀`, the four conclusions `BarsOK` hold with tolerance `η`. -/
theorem bert_mini_minibatch_sgd (N C : ℕ) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) (A ρ C₀ : ℝ)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P → (∀ᵐ z ∂P, ClsInput (c := bertMini N C) cls z.1) →
        ∀ (init : Fin K → TfTrain (bertMini N C) (bertMiniPlan N C)) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)),
          (∀ k, ‖init k‖ ≤ C₀) → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) → TrainBatches K b T ρ B →
            (∀ x k D t, BertMiniShape (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd init lr wd mom B) x k D t) ∧
            TfSgdSteps (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) init lr wd mom B T ∧
            (∫ x, ((tfVocab (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd init lr wd mom B)).toCV T).Rhat x ∂sampleLaw K b P
                ≤ chance C ce - κ₀ →
              BarsOK ((tfVocab (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd init lr wd mom B)).toCV T) P
                ((tfVocab (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce (bertMiniBase N C) (THP.sgd init lr wd mom B)).dfold T) τ z α η) := by
  obtain ⟨n₀, hn⟩ := transformer_minibatch_sgd (bertMini N C) (bertMiniPlan N C) (R := 64) (by norm_num) ce K T hK A ρ C₀ hA hρ hC₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ⟨(hn b hb).1, fun P hPr hP _ init lr wd mom B hi h1 h2 h3 hB => ?_⟩⟩
  have h := (hn b hb).2
  exact ⟨fun x k D t => bertMini_weights_during_training ce _ x k D t, @h P hPr hP (bertMiniBase N C) init lr wd mom B hi h1 h2 h3 hB⟩

end CVNet
