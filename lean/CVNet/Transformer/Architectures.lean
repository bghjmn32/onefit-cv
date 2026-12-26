import CVNet.Transformer.BeatsChance
/-! # Two published network structures -/

open MeasureTheory Finset

namespace CVNet

/-- Structure of `bert_uncased_L-4_H-256_A-4` (BERT-Mini). -/
noncomputable def bertMini (N C : ℕ) : TfCfg where
  m := 256
  H := 4
  k := 64
  w := 1024
  δ := 1 / 10 ^ 12
  δ_pos := by norm_num
  pre := false
  rms := false
  qk := false
  act := gelu
  act_temp := tok_temperate_gelu
  L := 4
  N := N
  V := 30522
  C := C
  pool := true
  rot := fun _ i j => if i = j then 1 else 0

/-- Full fine-tuning: word, position and segment embeddings, gains and biases of the
normalisations, attention, feed-forward layers, pooling layer and classification head are all
trained. The feed-forward layers have no gate: the gate matrix and bias (0 and 1 in the base) are
not trained. -/
noncomputable def bertPlan (N C : ℕ) : FtPlan (TfIx (bertMini N C)) where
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

theorem bertPlan_pos (N C : ℕ) (w₀ : TfIx (bertMini N C) → ℝ) (u : (bertPlan N C).Ix → ℝ) (p : Fin N) (i : Fin 256) :
    (bertPlan N C).wt w₀ u (.pos p i) = w₀ (.pos p i) + (u (.inr (.inr (.inl (.pos p i)))) + u (.inr (.inr (.inr i)))) := by
  show w₀ _ + 0 + ∑ a ∈ ({.inl (.pos p i), .inr i} : Finset (TfIx (bertMini N C) ⊕ Fin 256)), u (.inr (.inr a)) = _
  rw [sum_pair (by simp), add_zero]

theorem bert_mini_finetune (N C : ℕ) {R : ℝ} (hR : 0 ≤ R) (K T : ℕ) (hK : 2 ≤ K) (A r₀ : ℝ)
    {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure (TfSide (bertMini N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (bertMini N C))) R) (init : Fin K → TfTrain (bertMini N C) (bertPlan N C))
        (lr : ℕ → ℝ), (∀ k, ‖init k‖ ≤ r₀) → (∀ t < T, |lr t| ≤ A) →
          ∫ x, ((tfGD (bertMini N C) (bertPlan N C) hR w₀ b init lr).toCV T).Rhat x ∂sampleLaw K b P ≤ 1 - 1 / C - κ₀ →
            ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
              ReadOK ((tfGD (bertMini N C) (bertPlan N C) hR w₀ b init lr).toCV T) P
                ((tfGD (bertMini N C) (bertPlan N C) hR w₀ b init lr).dfold T) h z α η :=
  transformer_vocab_beats_chance (bertMini N C) (bertPlan N C) hR K T hK A r₀ hγ hκ hz hτ hη

/-- Rotary position encoding: the `k × k` matrix of position `p` pairs the first half of the
coordinates with the second; the `r`-th pair is rotated by the angle `p θ^{-2r/k}`. -/
noncomputable def rotary (θ : ℝ) (k p : ℕ) (i j : Fin k) : ℝ :=
  let ang : ℕ → ℝ := fun r => p * θ ^ (-(2 * (r : ℝ)) / k)
  if i.1 < k / 2 then
    if j.1 = i.1 then Real.cos (ang i.1) else if j.1 = i.1 + k / 2 then -Real.sin (ang i.1) else 0
  else
    if j.1 = i.1 then Real.cos (ang (i.1 - k / 2)) else if j.1 + k / 2 = i.1 then Real.sin (ang (i.1 - k / 2)) else 0

/-- Structure of `Qwen3-0.6B`, scored on `C` label words at the readout position. -/
noncomputable def qwen3 (N C : ℕ) : TfCfg where
  m := 1024
  H := 16
  k := 128
  w := 3072
  δ := 1 / 10 ^ 6
  δ_pos := by norm_num
  pre := true
  rms := true
  qk := true
  act := silu
  act_temp := tok_temperate_silu
  L := 28
  N := N
  V := 151936
  C := C
  pool := false
  rot := fun p => rotary (10 ^ 6) 128 p

/-- LoRA of rank `r` and scaling `s` on the query matrices (16 heads × 128 rows) and value
matrices (8 groups × 128 rows, head `h` uses group `⌊h/2⌋`) of every layer; everything else is
frozen. -/
noncomputable def qwenLora (N C r : ℕ) (s : ℝ) : FtPlan (TfIx (qwen3 N C)) where
  R' := Fin 28 × ((Fin 16 × Fin 128) ⊕ (Fin 8 × Fin 128))
  Q' := Fin 28 × Bool × Fin 1024
  J := Empty
  r := r
  s := s
  adapt ix := match ix with
    | .blk l (.qkv 0 h i j) => some ((l, .inl (h, i)), (l, false, j))
    | .blk l (.qkv 2 h i j) => some ((l, .inr (⟨h.1 / 2, by have := h.2; change h.1 < 16 at this; omega⟩, i)), (l, true, j))
    | _ => none
  free _ := ∅

theorem qwenLora_q (N C r : ℕ) (s : ℝ) (w₀ : TfIx (qwen3 N C) → ℝ) (u : (qwenLora N C r s).Ix → ℝ) (l : Fin 28) (h : Fin 16) (i : Fin 128)
    (j : Fin 1024) : (qwenLora N C r s).wt w₀ u (.blk l (.qkv 0 h i j))
      = w₀ (.blk l (.qkv 0 h i j)) + s * ∑ ρ, u (.inl ((l, .inl (h, i)), ρ)) * u (.inr (.inl (ρ, (l, false, j)))) := by
  show _ + _ + ∑ a ∈ (∅ : Finset Empty), _ = _
  rw [sum_empty, add_zero]
  rfl

theorem qwen3_lora_finetune (N C r : ℕ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) (K T : ℕ) (hK : 2 ≤ K) (A r₀ : ℝ)
    {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ (P : Measure (TfSide (qwen3 N C) × Fin C)) [IsProbabilityMeasure P], NoisyClass γ P →
      ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N C))) R) (init : Fin K → TfTrain (qwen3 N C) (qwenLora N C r s))
        (lr : ℕ → ℝ), (∀ k, ‖init k‖ ≤ r₀) → (∀ t < T, |lr t| ≤ A) →
          ∫ x, ((tfGD (qwen3 N C) (qwenLora N C r s) hR w₀ b init lr).toCV T).Rhat x ∂sampleLaw K b P ≤ 1 - 1 / C - κ₀ →
            ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
              ReadOK ((tfGD (qwen3 N C) (qwenLora N C r s) hR w₀ b init lr).toCV T) P
                ((tfGD (qwen3 N C) (qwenLora N C r s) hR w₀ b init lr).dfold T) h z α η :=
  transformer_vocab_beats_chance (qwen3 N C) (qwenLora N C r s) hR K T hK A r₀ hγ hκ hz hτ hη

end CVNet
