import CVNet.Qwen3Base
/-! # The hypotheses of the Qwen3-0.6B theorem are satisfiable

Two classes with label words `1` and `2`. The base weights have the shape of the released model; the layers write nothing into the stream, so the final state is the normalised embedding of the token
that is read. That token is the word `0`, the label is `0` with probability `3/4`. The tied scores are `(log 3, 0)`: the probabilities `(3/4, 1/4)`. For every training schedule whatsoever
the expected cross-validated score is below the chance level by at least `1/10`, in cross-entropy and in the Brier score. -/

open MeasureTheory Finset Function

namespace CVNet

/-- Label words `1` and `2`. -/
def witLab : Fin 2 ↪ Fin 151936 := ⟨fun a => ⟨a.1 + 1, by omega⟩, fun a a' h => by
  have := congrArg Fin.val h
  exact Fin.ext (by simpa using this)⟩

/-- `log 3 · √(10⁻⁶ + 1/1024)`. -/
noncomputable def witAmp : ℝ := Real.log 3 * √(1 / 10 ^ 6 + (1024 : ℝ)⁻¹)

theorem witAmp_nonneg : 0 ≤ witAmp := mul_nonneg (Real.log_nonneg (by norm_num)) (Real.sqrt_nonneg _)

theorem witAmp_le : witAmp ≤ 1 / 2 := by
  have h1 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h2 : √(1 / 10 ^ 6 + (1024 : ℝ)⁻¹) ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h3 := Real.sqrt_nonneg (1 / 10 ^ 6 + (1024 : ℝ)⁻¹)
  unfold witAmp
  nlinarith

/-- Base weights: the word `0` is embedded as the first unit vector, the label word `1` as `witAmp` times this vector; the final gain is `1` on the first coordinate; the head is tied. -/
noncomputable def witBase (N : ℕ) : EuclideanSpace ℝ (TfIx (qwen3 N 2)) :=
  EuclideanSpace.single (.emb (⟨0, by decide⟩ : Fin 151936) (⟨0, by decide⟩ : Fin 1024)) 1
    + EuclideanSpace.single (.emb (⟨1, by decide⟩ : Fin 151936) (⟨0, by decide⟩ : Fin 1024)) witAmp
    + EuclideanSpace.single (.gain (⟨0, by decide⟩ : Fin 1024)) 1
    + EuclideanSpace.single (.headW (⟨0, by decide⟩ : Fin 2) (⟨0, by decide⟩ : Fin 1024)) witAmp

theorem norm_witBase_le (N : ℕ) : ‖witBase N‖ ≤ 3 := by
  have h1 := witAmp_nonneg
  have h2 := witAmp_le
  unfold witBase
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _).trans ?_
  simp only [PiLp.norm_single, norm_one, Real.norm_eq_abs, abs_of_nonneg h1]
  linarith

theorem witBase_apply (N : ℕ) (ix : TfIx (qwen3 N 2)) : witBase N ix
    = (if ix = .emb (⟨0, by decide⟩ : Fin 151936) (⟨0, by decide⟩ : Fin 1024) then 1 else 0)
      + (if ix = .emb (⟨1, by decide⟩ : Fin 151936) (⟨0, by decide⟩ : Fin 1024) then witAmp else 0)
      + (if ix = .gain (⟨0, by decide⟩ : Fin 1024) then 1 else 0)
      + (if ix = .headW (⟨0, by decide⟩ : Fin 2) (⟨0, by decide⟩ : Fin 1024) then witAmp else 0) := by
  unfold witBase
  simp only [PiLp.add_apply, PiLp.single_apply]

theorem witBase_blk (N : ℕ) (l : Fin 28) (ix : BlkIx (qwen3 N 2).toBlkCfg) : witBase N (.blk l ix) = 0 := by
  rw [witBase_apply]
  simp

theorem witBase_emb (N : ℕ) (v : Fin 151936) (i : Fin 1024) :
    witBase N (.emb v i) = if i.1 = 0 then (if v.1 = 0 then 1 else if v.1 = 1 then witAmp else 0) else 0 := by
  rw [witBase_apply]
  have e : ∀ v' : Fin 151936, ((TfIx.emb v i : TfIx (qwen3 N 2)) = .emb v' (⟨0, by decide⟩ : Fin 1024)) ↔ v = v' ∧ i.1 = 0 := fun v' => by
    constructor
    · intro h
      injection h with h1 h2
      exact ⟨h1, congrArg Fin.val h2⟩
    · rintro ⟨rfl, h⟩
      exact congrArg _ (Fin.ext h)
  simp only [e, Fin.ext_iff]
  by_cases hi : i.1 = 0
  · by_cases h0 : v.1 = 0
    · simp [hi, h0]
    · by_cases h1 : v.1 = 1 <;> simp [hi, h0, h1]
  · simp [hi]

theorem witBase_headW (N : ℕ) (a : Fin 2) (i : Fin 1024) : witBase N (.headW a i) = if i.1 = 0 then (if a.1 = 0 then witAmp else 0) else 0 := by
  rw [witBase_apply]
  have e : ((TfIx.headW a i : TfIx (qwen3 N 2)) = .headW (⟨0, by decide⟩ : Fin 2) (⟨0, by decide⟩ : Fin 1024)) ↔ a.1 = 0 ∧ i.1 = 0 := by
    constructor
    · intro h
      injection h with h1 h2
      exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · rintro ⟨h1, h⟩
      exact congrArg₂ _ (Fin.ext h1) (Fin.ext h)
  simp only [e]
  by_cases hi : i.1 = 0
  · by_cases h0 : a.1 = 0 <;> simp [hi, h0]
  · simp [hi]

theorem witBase_gain (N : ℕ) (i : Fin 1024) : witBase N (.gain i) = if i.1 = 0 then 1 else 0 := by
  rw [witBase_apply]
  have e : ((TfIx.gain i : TfIx (qwen3 N 2)) = .gain (⟨0, by decide⟩ : Fin 1024)) ↔ i.1 = 0 := by
    constructor
    · intro h
      injection h with h1
      exact congrArg Fin.val h1
    · intro h
      exact congrArg _ (Fin.ext h)
  simp only [e]
  simp

/-- The witness has the shape of the released model. -/
theorem witBase_shape (N : ℕ) : IsQwen3Base (N := N) witLab fun ix => witBase N ix where
  shareKV l a g i j := (witBase_blk N l _).trans (witBase_blk N l _).symm
  noPos p i := by rw [witBase_apply]; simp
  noShift i := by rw [witBase_apply]; simp
  noBlkShift l a i := witBase_blk N l _
  noQKVB l a h i := witBase_blk N l _
  noOutB l i := witBase_blk N l _
  noFFB l a u := witBase_blk N l _
  noFFOB l i := witBase_blk N l _
  noHeadB a := by rw [witBase_apply]; simp
  tied a i := by
    refine (witBase_headW N a i).trans (Eq.trans ?_ (witBase_emb N (witLab a) i).symm)
    have h1 : (witLab a).1 = a.1 + 1 := rfl
    rw [h1]
    by_cases hi : i.1 = 0
    · by_cases h0 : a.1 = 0
      · simp [hi, h0]
      · simp [hi, h0]
    · simp [hi]

/-- The plan `qwenLora` moves only query and value matrices. -/
theorem qwenLora_frozen_of_ne (N r : ℕ) (s : ℝ) (u : (qwenLora N 2 r s).Ix → ℝ) (ix : TfIx (qwen3 N 2))
    (h : ∀ l a h i j, ix ≠ .blk l (.qkv a h i j)) : (qwenLora N 2 r s).wt (fun ix => witBase N ix) u ix = witBase N ix := by
  refine qwenLora_frozen _ u ?_
  cases ix with
  | blk l ix =>
    cases ix with
    | qkv a h' i j => exact absurd rfl (h l a h' i j)
    | _ => rfl
  | _ => rfl

/-- The scores of the witness do not depend on the LoRA factors. -/
theorem wit_logit (N r : ℕ) (s : ℝ) (θ : TfTrain (qwen3 N 2) (qwenLora N 2 r s)) (sd : TfSide (qwen3 N 2)) (a : Fin 2) :
    tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) θ sd a
      = ∑ i : Fin 1024, witBase N (.headW a i) * (witBase N (.gain i) * rmsNorm (1 / 10 ^ 6 : ℝ) (fun j : Fin 1024 => witBase N (.emb (sd.1 sd.2.2) j)) i) := by
  have h := tfLogit_of_silent (c := qwen3 N 2) (qwenLora N 2 r s) (witBase N) rfl rfl rfl (qwenLora_frozen_of_ne N r s)
    (fun l _ _ _ => witBase_blk N l _) (fun l _ => witBase_blk N l _) (fun l _ _ => witBase_blk N l _) (fun l _ => witBase_blk N l _)
    (fun p i => (witBase_shape N).noPos p i) θ sd a
  refine h.trans ?_
  rw [(witBase_shape N).noHeadB a, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [(witBase_shape N).noShift i, add_zero]
  rfl

/-- If the token that is read is the word `0`, the scores are `(log 3, 0)`. -/
theorem wit_logit_eq (N r : ℕ) (s : ℝ) (θ : TfTrain (qwen3 N 2) (qwenLora N 2 r s)) (sd : TfSide (qwen3 N 2)) (h : (sd.1 sd.2.2).1 = 0) (a : Fin 2) :
    tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) θ sd a = if a.1 = 0 then Real.log 3 else 0 := by
  have h1 : (fun j : Fin 1024 => witBase N (.emb (sd.1 sd.2.2) j)) = fun j => if j.1 = 0 then 1 else 0 := by
    funext j
    refine (witBase_emb N _ j).trans ?_
    simp only [h, ite_true]
  have h2 : ∑ j : Fin 1024, (if j.1 = 0 then (1 : ℝ) else 0) ^ 2 = 1 := by
    rw [sum_eq_single (⟨0, by decide⟩ : Fin 1024)]
    · simp
    · intro j _ hj
      have : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      simp [this]
    · intro h; exact absurd (mem_univ _) h
  have h3 : rmsNorm (1 / 10 ^ 6 : ℝ) (fun j : Fin 1024 => if j.1 = 0 then (1 : ℝ) else 0) (⟨0, by decide⟩ : Fin 1024) = 1 / √(1 / 10 ^ 6 + (1024 : ℝ)⁻¹) := by
    unfold rmsNorm
    rw [h2, Fintype.card_fin, mul_one]
    simp
  have h4 : 0 < √(1 / 10 ^ 6 + (1024 : ℝ)⁻¹) := Real.sqrt_pos.2 (by norm_num)
  rw [wit_logit, h1, sum_eq_single (⟨0, by decide⟩ : Fin 1024)]
  · rw [h3, witBase_headW, witBase_gain]
    simp only [ite_true]
    by_cases ha : a.1 = 0
    · simp only [ha, ite_true]
      unfold witAmp
      field_simp
    · simp only [ha, ite_false, zero_mul]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    rw [witBase_headW]
    simp only [hj0, ite_false, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- **The hypotheses of `qwen3_lora_minibatch_sgd` are satisfiable.** For every length `N ≥ 1`, rank and scale there are label words, a law of (input, label) with label noise `1/4` on causal inputs read at the
last text token, and base weights of norm at most `3` with the shape of the released model, such that for every number of folds, fold size, number of steps and training schedule the expected cross-validated
score is below the chance level by at least `1/10`. -/
theorem qwen3_lora_nonvacuous (N r : ℕ) (hN : 0 < N) (s : ℝ) (ce : Bool) :
    ∃ (lab : Fin 2 ↪ Fin 151936) (P : Measure (TfSide (qwen3 N 2) × Fin 2)) (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N 2))) 3),
      IsProbabilityMeasure P ∧ NoisyClass (1 / 4) P ∧ (∀ᵐ z ∂P, CausalInput z.1) ∧
      IsQwen3Base lab (fun ix => (w₀ : EuclideanSpace ℝ (TfIx (qwen3 N 2))) ix) ∧
      ∀ (K b T : ℕ), K ≠ 0 → b ≠ 0 → ∀ q : THP 0 (Fin (qwen3 N 2).m) (qwenLora N 2 r s).Ix K b,
        ∫ x, ((tfVocab (qwen3 N 2) (qwenLora N 2 r s) (by norm_num : (0 : ℝ) ≤ 3) ce w₀ q).toCV T).Rhat x ∂sampleLaw K b P ≤ chance 2 ce - 1 / 10 := by
  let sd : TfSide (qwen3 N 2) := (fun _ => (⟨0, by decide⟩ : Fin 151936), fun p q => decide (q ≤ p ∧ q ≤ (⟨N - 1, by omega⟩ : Fin N)), (⟨N - 1, by omega⟩ : Fin N))
  let w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx (qwen3 N 2))) 3 := ⟨witBase N, mem_closedBall_zero_iff.2 (norm_witBase_le N)⟩
  have iP : IsProbabilityMeasure (coinLaw sd) := inferInstance
  refine ⟨witLab, coinLaw sd, w₀, iP, coinLaw_noisy sd, ae_coinLaw (fun _ _ => rfl), witBase_shape N, fun K b T hK hb q => ?_⟩
  let ℓ : TfSide (qwen3 N 2) × Fin 2 → ℝ := fun z =>
    if ce then ceLoss z.2 (tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) 0 z.1) else brierC z.2 (tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) 0 z.1)
  have h1 : ∀ (x : Pt K b → TfSide (qwen3 N 2) × Fin 2) (k : Fin K) (ζ : TfSide (qwen3 N 2) × Fin 2),
      ((tfVocab (qwen3 N 2) (qwenLora N 2 r s) (by norm_num : (0 : ℝ) ≤ 3) ce w₀ q).toCV T).φ x k ∅ ζ = ℓ ζ := fun x k ζ => by
    refine (tfVocab_loss (qwen3 N 2) (qwenLora N 2 r s) (by norm_num : (0 : ℝ) ≤ 3) ce w₀ q ζ.1 ζ.2 _).trans ?_
    have h2 : ∀ θ : TfTrain (qwen3 N 2) (qwenLora N 2 r s), tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) θ ζ.1
        = tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) 0 ζ.1 := fun θ => funext fun a => (wit_logit N r s θ ζ.1 a).trans (wit_logit N r s 0 ζ.1 a).symm
    show (if ce then ceLoss ζ.2 (tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) _ ζ.1) else brierC ζ.2 (tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) _ ζ.1)) = _
    rw [h2]
  refine (integral_Rhat_of_const _ (coinLaw sd) hK hb (integrable_coinLaw sd ℓ) h1).trans_le ?_
  rw [integral_coinLaw]
  exact coin_score_le ce (g := tfLogit (qwen3 N 2) (qwenLora N 2 r s) (witBase N) 0 sd) ((wit_logit_eq N r s 0 sd rfl 0).trans (by simp))
    ((wit_logit_eq N r s 0 sd rfl 1).trans (by simp))

end CVNet
