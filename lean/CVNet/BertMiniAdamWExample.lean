import CVNet.BertMiniAdamW
import CVNet.SmallSteps
/-! # The hypotheses of the BERT-Mini theorem are satisfiable, with a positive learning rate

Two classes. The input is a fixed BERT input, the label is `0` with probability `3/4`. The checkpoint has the bias `log 3` for class `0` in the classifier and zeros elsewhere: it predicts the probabilities
`(3/4, 1/4)`, which is better than chance by at least `1/10`. AdamW on all parameters with a small positive learning rate keeps the expected cross-validated score below the chance level by at
least `1/20`, for all fold sizes, all batches and all other hyperparameters.

* `bert_mini_adamw_nonvacuous`: the hypotheses of `bert_mini_adamw` hold;
* `bert_mini_adamw_instance`: hence the conclusion, without any hypothesis left, for full-batch AdamW with `β₁ = 0.9`, `β₂ = 0.999`, weight decay `0.01`. -/

open MeasureTheory Finset Function

namespace CVNet

/-- The checkpoint, as a table of weights: bias `log 3` for class `0`, zeros elsewhere. -/
noncomputable def coinWeights (N : ℕ) : TfIx (bertMini N 2) → ℝ
  | .headB a => if a.1 = 0 then Real.log 3 else 0
  | _ => 0

/-- The checkpoint as a vector of trainable parameters. -/
noncomputable def coinInit (N : ℕ) : EuclideanSpace ℝ (bertMiniPlan N 2).Ix :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (coinWeights N) fun _ => 0)))

theorem coinInit_weight (N : ℕ) (ix : TfIx (bertMini N 2)) : coinInit N (.inr (.inr (.inl ix))) = coinWeights N ix := rfl

/-- The coordinate of the bias of class `0`. -/
def biasIx (N : ℕ) : (bertMiniPlan N 2).Ix := .inr (.inr (.inl (.headB (⟨0, Nat.zero_lt_two⟩ : Fin 2))))

theorem coinInit_bias (N : ℕ) : coinInit N (biasIx N) = Real.log 3 := rfl

theorem coinInit_zero (N : ℕ) (j : (bertMiniPlan N 2).Ix) (hj : j ≠ biasIx N) : coinInit N j = 0 := by
  rcases j with j | j | j | j
  · rfl
  · rfl
  · cases j with
    | headB a =>
      have ha : a.1 ≠ 0 := fun h => hj (congrArg (fun a : Fin 2 => (.inr (.inr (.inl (.headB a))) : (bertMiniPlan N 2).Ix)) (Fin.ext h))
      show (if a.1 = 0 then Real.log 3 else 0) = 0
      rw [ite_eq_right ha]
    | _ => rfl
  · rfl

theorem log_three_le_two : Real.log 3 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  linarith

theorem norm_coinInit_le (N : ℕ) : ‖coinInit N‖ ≤ 2 := by
  have h1 : ∑ j, ‖coinInit N j‖ ^ 2 = Real.log 3 ^ 2 := by
    rw [sum_eq_single (biasIx N)]
    · rw [coinInit_bias, Real.norm_eq_abs, sq_abs]
    · intro j _ hj
      rw [coinInit_zero N j hj, norm_zero]
      norm_num
    · intro h
      exact absurd (mem_univ _) h
  rw [EuclideanSpace.norm_eq, h1, Real.sqrt_sq (Real.log_nonneg (by norm_num))]
  exact log_three_le_two

/-- If all weights of the classifier matrix vanish, the scores are the biases of the classifier. -/
theorem bertMini_scores_of_headW (N : ℕ) (θ : EuclideanSpace ℝ (bertMiniPlan N 2).Ix) (h : ∀ a i, θ (.inr (.inr (.inl (.headW a i)))) = 0) (s : TfSide (bertMini N 2)) (a : Fin 2) :
    tfScores (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) θ s a = θ (.inr (.inr (.inl (.headB a)))) := by
  have hW := bertMiniWeights θ
  have h1 : ∀ i : Fin 256, bertMiniW θ (.headW a i) = 0 := fun i => (hW.rest (.headW a i) (by intros; simp) (by intros; simp) (by intros; simp)).trans (h a i)
  have h2 : bertMiniW θ (.headB a) = θ (.inr (.inr (.inl (.headB a)))) := hW.rest (.headB a) (by intros; simp) (by intros; simp) (by intros; simp)
  rw [bertMini_scores]
  show (∑ i : Fin 256, bertMiniW θ (.headW a i) * _) + bertMiniW θ (.headB a) = _
  rw [h2]
  simp only [h1, zero_mul, sum_const_zero, zero_add]

/-- The checkpoint gives class `0` the score `log 3` and class `1` the score `0`, on every input. -/
theorem coinInit_scores (N : ℕ) (s : TfSide (bertMini N 2)) (a : Fin 2) :
    tfScores (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) (coinInit N) s a = if a.1 = 0 then Real.log 3 else 0 :=
  bertMini_scores_of_headW N (coinInit N) (fun _ _ => rfl) s a

/-- A BERT input: the token `cls` at every position, no padding. -/
def coinInput (N : ℕ) (hN : 0 < N) (cls : Fin 30522) : TfSide (bertMini N 2) := (fun _ => cls, fun _ q => decide (q.1 < N), (⟨0, hN⟩ : Fin N))

theorem coinInput_cls (N : ℕ) (hN : 0 < N) (cls : Fin 30522) : ClsInput (c := bertMini N 2) cls (coinInput N hN cls) := ⟨rfl, rfl, N, hN, fun _ _ => rfl⟩

/-- The expected score of the checkpoint is below the chance level by at least `1/10`. -/
theorem coinInit_beats_chance (N : ℕ) (hN : 0 < N) (cls : Fin 30522) (ce : Bool) :
    ∫ ζ, (tfModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce).score (bertMiniBase N 2) ζ (coinInit N) ∂coinLaw (coinInput N hN cls) ≤ chance 2 ce - 1 / 10 := by
  rw [integral_coinLaw]
  exact coin_score_le ce (g := tfScores (bertMini N 2) (bertMiniPlan N 2) (bertMiniBase N 2) (coinInit N) (coinInput N hN cls)) (coinInit_scores N _ 0) (coinInit_scores N _ 1)

/-- **The hypotheses of `bert_mini_adamw` are satisfiable, with positive learning rates.** For every length `N ≥ 1`, classification token, damping, number of steps `T` and bound `A` there are a law with
label noise `1/4` on BERT inputs, a checkpoint of norm at most `2` and a number `r > 0` such that for all numbers of folds, fold sizes, batches, and all AdamW hyperparameters with learning
rates at most `r`, the expected cross-validated score is below the chance level by at least `1/20`. -/
theorem bert_mini_adamw_nonvacuous (N : ℕ) (hN : 0 < N) (cls : Fin 30522) (ce : Bool) {ε : ℝ} (hε : 0 < ε) (T : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ (P : Measure (TfSide (bertMini N 2) × Fin 2)) (init₀ : EuclideanSpace ℝ (bertMiniPlan N 2).Ix) (r : ℝ), IsProbabilityMeasure P ∧ NoisyClass (1 / 4) P ∧
      (∀ᵐ z ∂P, ClsInput (c := bertMini N 2) cls z.1) ∧ ‖init₀‖ ≤ 2 ∧ 0 < r ∧
      ∀ (K b : ℕ), K ≠ 0 → b ≠ 0 → ∀ (q : AdamWHP (bertMiniPlan N 2).Ix) (hq : q.Bdd T A), (∀ t < T, |q.lr t| ≤ r) → ∀ B : Fin K → ℕ → Finset (Pt K b),
        ∫ x, ((tfAdamW (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) ε q (fun _ => init₀) B).cv T
          (tfAdamW_regular (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) hε hq (fun _ => init₀) B)).Rhat x ∂sampleLaw K b P ≤ chance 2 ce - 1 / 20 := by
  obtain ⟨r, hr, h⟩ := (tfModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce).adamW_keeps_score hε T hA (zero_le_two) (κ := 1 / 10) (by norm_num)
  let P : Measure (TfSide (bertMini N 2) × Fin 2) := coinLaw (coinInput N hN cls)
  have iP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (coinLaw (coinInput N hN cls)))
  refine ⟨P, coinInit N, r, iP, coinLaw_noisy _, ae_coinLaw (coinInput_cls N hN cls), norm_coinInit_le N, hr, fun K b hK hb q hq hlr B => ?_⟩
  refine (@h K b hK hb P iP (bertMiniBase N 2) q hq hlr (fun _ => coinInit N) B (fun _ => norm_coinInit_le N) (chance 2 ce) fun _ => coinInit_beats_chance N hN cls ce).trans ?_
  norm_num

/-- AdamW with constant learning rate `r`, weight decay `0.01` on all coordinates, `β₁ = 0.9`, `β₂ = 0.999`. -/
noncomputable def standardAdamW (ι : Type*) (r : ℝ) : AdamWHP ι where
  lr _ := r
  wd _ := 1 / 100
  mask _ := 1
  β₁ := 9 / 10
  β₂ := 999 / 1000

theorem standardAdamW_bdd (ι : Type*) [Fintype ι] {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (T : ℕ) : (standardAdamW ι r).Bdd T 1 where
  lr_le t _ := by show |r| ≤ 1; rwa [abs_of_pos h0]
  wd_le t _ := by show |(1 / 100 : ℝ)| ≤ 1; norm_num
  mask_le i := by show |(1 : ℝ)| ≤ 1; norm_num
  β₁_nonneg := by show (0 : ℝ) ≤ 9 / 10; norm_num
  β₁_lt := by show (9 / 10 : ℝ) < 1; norm_num
  β₂_nonneg := by show (0 : ℝ) ≤ 999 / 1000; norm_num
  β₂_lt := by show (999 / 1000 : ℝ) < 1; norm_num

/-- **An instance without any hypothesis left.** BERT-Mini with two classes, all parameters trained by full-batch AdamW for `T` steps with a positive constant learning rate `r`, weight decay `0.01`,
`β₁ = 0.9`, `β₂ = 0.999`: there are a law of (input, label), a checkpoint and `r > 0` such that for all large `b` the four conclusions `BarsOK` hold. -/
theorem bert_mini_adamw_instance (N : ℕ) (hN : 0 < N) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ (P : Measure (TfSide (bertMini N 2) × Fin 2)) (init₀ : EuclideanSpace ℝ (bertMiniPlan N 2).Ix) (r : ℝ), IsProbabilityMeasure P ∧ 0 < r ∧ ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      let U := tfAdamW (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) ε (standardAdamW _ r) (fun _ => init₀) (fun (k : Fin K) _ => GDSpec.trainPts (b := b) k ∅)
      ∃ hU : U.Regular T, BarsOK (U.cv T hU) P (U.table T) τ z α η := by
  obtain ⟨P, init₀, r, iP, hn, hcls, hi, hr, h⟩ := bert_mini_adamw_nonvacuous N hN cls ce hε T (A := 1) zero_le_one
  set r' := min r 1 with hr'
  have hr0 : 0 < r' := lt_min hr one_pos
  have hq : (standardAdamW (bertMiniPlan N 2).Ix r').Bdd T 1 := standardAdamW_bdd _ hr0 (min_le_right _ _) T
  obtain ⟨n₀, hn₀⟩ := bert_mini_adamw N 2 cls ce K T hK hε 1 1 2 (γ := 1 / 4) (κ₀ := 1 / 20) (by norm_num) (by norm_num) hz hτ hτ2 hη
  refine ⟨P, init₀, r', iP, hr0, max n₀ 1, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := (le_max_right _ _).trans hb
  have h1 := (hn₀ b ((le_max_left _ _).trans hb)).2 P hn hcls (standardAdamW _ r') hq (fun _ => init₀) (fun k _ => GDSpec.trainPts k ∅) (fun _ => hi) (trainBatches_full hK hb1 T)
  refine ⟨tfAdamW_regular (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce (bertMiniBase N 2) hε hq (fun _ => init₀) _, h1.2.2 ?_⟩
  refine h K b (by omega) (by omega) (standardAdamW _ r') hq (fun t _ => ?_) _
  show |r'| ≤ r
  rw [abs_of_pos hr0]
  exact min_le_left _ _

end CVNet
