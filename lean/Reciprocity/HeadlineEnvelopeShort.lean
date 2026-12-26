import Reciprocity.LevelEnvelope
import Reciprocity.SignSums
/-! # Headline: without a condition on the spread of the readings the envelope reading can be too short

Two folds of four fair signs and a learner whose loss is the scored sign times the sum of the training signs. The statement uses nothing but
Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

/-- **Without a condition on the spread of the readings the envelope reading can be too short.** Two folds of four rows; the rows are independent
fair signs. The loss of the model trained on `S` at the row `z` is `y z` times the sum of the training signs, divided by `√L`, `L = 4`; it is
symmetric in the training rows, has no seed, and its risk is `0`. The new held-out set takes the first two rows of each fold. `Dhat`, `Ghat`, the
envelope and the reading `V` are those of `envelope_reading_mean` with `K = 2`, `b = 4`, so `L = 4`, `m = 0`, `c = 2` and `mu = 1`. Then the
variance of `√n (Rhat - Rbar)` is `2`, the means of `Dhat` and `Ghat` are `1` and `1 / 2`, and the linear reading `Dhat + K Ghat` has mean exactly
`2`. The mean of `V` is `23 / 16`, which is `0.71875` times the variance, and it stays below the variance after multiplication by `(2.05 / 1.96) ^
2`. The lower bound of `envelope_reading_mean` is attained here: `E V = s2 (1 - lam E (Y - X)₊)`. In the library: `level_envelope_two_folds`,
`Signs.mean`. -/
theorem envelope_reading_short_example (P : Measure Bool) [IsProbabilityMeasure P] (hP : P.real {true} = 1 / 2)
    (y : Bool → ℝ) (hy : ∀ z, y z = if z then 1 else -1)
    (loss : Multiset Bool → Bool → ℝ) (hloss : ∀ S z, loss S z = y z * (S.map y).sum / √4)
    (N : Finset (Fin 2 × Fin 4)) (hN : N = univ.filter fun q => q.2.val < 2)
    -- the envelope of `K = 2`, `b = 4`: `L = 4`, `m = 0`, `c = 2`
    (x Γ : ℕ → ℝ) (hx : ∀ j, x j = (Nat.choose 2 j : ℝ) / Nat.choose 4 j)
    (hΓ : ∀ j, Γ j = 4 * ((Nat.choose (0 + 1) j : ℝ) / Nat.choose 4 j - (Nat.choose 0 j : ℝ) / Nat.choose 4 j))
    (A : ℝ → ℝ) (hA : ConcaveOn ℝ (Set.Icc 0 1) A) (hA1 : ∀ j ≤ 4, Γ j ≤ A (x j))
    (hA2 : ∀ A' : ℝ → ℝ, ConcaveOn ℝ (Set.Icc 0 1) A' → (∀ j ≤ 4, Γ j ≤ A' (x j)) → ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u)
    (Abar ψ : ℝ → ℝ) (hAbar : ∀ u ∈ Set.Icc (0 : ℝ) 1, Abar u = sSup (A '' Set.Icc u 1))
    (hψ : ∀ t, ψ t = if t ≤ 1 then Abar (1 - t) else 1)
    (e e' : (Fin 2 × Fin 4 → Bool) → Fin 2 × Fin 4 → ℝ)
    (he : ∀ ω p, e ω p = loss ((univ.filter fun q => q.1 ≠ p.1).val.map ω) (ω p))
    (he' : ∀ ω p, e' ω p = loss ((univ \ N).val.map ω) (ω p))
    (Rhat Rbar Dhat Ghat V : (Fin 2 × Fin 4 → Bool) → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (2 * 4))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ((univ.filter fun q : Fin 2 × Fin 4 => q.1 ≠ k).val.map ω) ζ ∂P) / 2)
    (hDhat : ∀ ω, Dhat ω = (∑ k, ∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / 4) ^ 2) / (2 * 4 - 2))
    (hGhat : ∀ ω, Ghat ω = (∑ k, ∑ p ∈ N.filter (fun q => q.1 = k), (e' ω p - e ω p
        - (∑ q ∈ N.filter (fun q => q.1 = k), (e' ω q - e ω q)) / 2) ^ 2) / (2 * (4 - 2)))
    (hV : ∀ ω, V ω = Dhat ω * (1 + ψ (Ghat ω / Dhat ω))) :
    Var[fun ω => √(2 * 4) * (Rhat ω - Rbar ω); Measure.pi fun _ => P] = 2 ∧
    ∫ ω, Dhat ω ∂(Measure.pi fun _ => P) = 1 ∧ ∫ ω, Ghat ω ∂(Measure.pi fun _ => P) = 1 / 2 ∧
    ∫ ω, (Dhat ω + 2 * Ghat ω) ∂(Measure.pi fun _ => P) = 2 ∧
    ∫ ω, V ω ∂(Measure.pi fun _ => P) = 23 / 16 ∧
    ∫ ω, V ω ∂(Measure.pi fun _ => P) = 2 * (1 - 1 / 2 * ∫ ω, max (Dhat ω / 1 - Ghat ω / (1 / 2)) 0 ∂(Measure.pi fun _ => P)) ∧
    (2.05 / 1.96) ^ 2 * ∫ ω, V ω ∂(Measure.pi fun _ => P) < Var[fun ω => √(2 * 4) * (Rhat ω - Rbar ω); Measure.pi fun _ => P] := by
  have s4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ey : ∀ z, y z = (Signs.sg z : ℚ) := fun z => by rw [hy]; unfold Signs.sg; cases z <;> simp
  have el : ∀ (s : Finset (Fin 2 × Fin 4)) (ω : Fin 2 × Fin 4 → Bool) z, loss (s.val.map ω) z = y z * (∑ q ∈ s, y (ω q)) / 2 :=
    fun s ω z => by rw [hloss, s4, Multiset.map_map]; rfl
  have eo : ∀ ω p, e ω p = (Signs.old ω p : ℚ) := fun ω p => by
    rw [he, el]; unfold Signs.old; push_cast; simp only [ey]
  have hN' : univ \ N = univ.filter fun q : Fin 2 × Fin 4 => ¬ q.2.val < 2 := by rw [hN]; ext q; simp
  have en : ∀ ω p, e' ω p = (Signs.new ω p : ℚ) := fun ω p => by
    rw [he', hN', el]; unfold Signs.new; push_cast; simp only [ey]
  have eD : ∀ ω, Dhat ω = (Signs.dq ω : ℚ) := fun ω => by
    rw [hDhat]; unfold Signs.dq; push_cast; simp only [eo]; norm_num
  have eG : ∀ ω, Ghat ω = (Signs.gq ω : ℚ) := fun ω => by
    rw [hGhat, hN]; unfold Signs.gq; push_cast; simp only [eo, en, Finset.filter_filter]; norm_num
  have Dn : ∀ ω, 0 ≤ Dhat ω := fun ω => by
    rw [hDhat]; exact div_nonneg (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have Gn : ∀ ω, 0 ≤ Ghat ω := fun ω => by
    rw [hGhat]; exact div_nonneg (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have two := level_envelope_two_folds 4 2 (by norm_num) (by norm_num) (by norm_num) x Γ hx (by simpa using hΓ) A hA hA1 hA2 Abar hAbar
  have eψ : ∀ t, 0 ≤ t → ψ t = min 1 (2 * t) := fun t ht => by
    rw [hψ]
    split_ifs with h
    · rw [two (1 - t) ⟨by linarith, by linarith⟩, sub_sub_cancel]
    · rw [min_eq_left (by linarith [not_le.1 h])]
  have eV : ∀ ω, V ω = (Signs.dq ω + min (Signs.dq ω) (2 * Signs.gq ω) : ℚ) := fun ω => by
    push_cast
    rw [← eD, ← eG, hV, eψ _ (div_nonneg (Gn ω) (Dn ω)), mul_add, mul_one]
    rcases (Dn ω).eq_or_lt with h | h
    · rw [← h, zero_mul, min_eq_left (mul_nonneg zero_le_two (Gn ω))]
    · rw [mul_min_of_nonneg _ _ h.le, mul_one]
      congr 2; field_simp
  have eM : ∀ ω, max (Dhat ω / 1 - Ghat ω / (1 / 2)) 0 = (max (Signs.dq ω - 2 * Signs.gq ω) 0 : ℚ) := fun ω => by
    push_cast; rw [← eD, ← eG]; congr 1; ring
  -- the risk of every model is zero
  have hf : P.real {false} = 1 / 2 := by
    have := probReal_compl_eq_one_sub (μ := P) (measurableSet_singleton true)
    rw [show ({true} : Set Bool)ᶜ = {false} by ext z; cases z <;> simp] at this
    rw [this, hP]; norm_num
  have eR : ∀ ω, Rbar ω = 0 := fun ω => by
    rw [hRbar]
    have : ∀ k : Fin 2, ∫ ζ, loss ((univ.filter fun q : Fin 2 × Fin 4 => q.1 ≠ k).val.map ω) ζ ∂P = 0 := fun k => by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, hP, hf, el, el, hy, hy]
      simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]; ring
    simp only [this, Finset.sum_const_zero, zero_div]
  have eF : ∀ ω, √(2 * 4) * (Rhat ω - Rbar ω) = √8 / 8 * ((∑ p, Signs.old ω p : ℚ) : ℝ) := fun ω => by
    rw [eR, hRhat, sub_zero]; simp only [eo]; push_cast; norm_num; ring
  have i1 := Signs.mean hP (f := Dhat) eD
  have i2 := Signs.mean hP (f := Ghat) eG
  have i3 := Signs.mean hP (f := V) eV
  have i4 := Signs.mean hP (f := fun ω => max (Dhat ω / 1 - Ghat ω / (1 / 2)) 0) eM
  have i5 := Signs.mean hP (f := fun ω => ((∑ p, Signs.old ω p : ℚ) : ℝ)) fun ω => rfl
  have i6 := Signs.mean hP (f := fun ω => ((∑ p, Signs.old ω p : ℚ) : ℝ) ^ 2) (g := fun ω => (∑ p, Signs.old ω p) ^ 2) fun ω => by push_cast; rfl
  rw [Signs.sum_dq] at i1
  rw [Signs.sum_gq] at i2
  rw [Signs.sum_vq] at i3
  rw [Signs.sum_mq] at i4
  rw [Signs.sum_eq] at i5
  rw [Signs.sum_eq_sq] at i6
  have var : Var[fun ω => √(2 * 4) * (Rhat ω - Rbar ω); Measure.pi fun _ => P] = 2 := by
    simp only [eF]
    rw [variance_const_mul, variance_eq_sub MemLp.of_discrete]
    simp only [Pi.pow_apply]
    rw [i5, i6, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨var, by rw [i1]; norm_num, by rw [i2]; norm_num, ?_, by rw [i3]; norm_num, by rw [i3, i4]; norm_num, by rw [var, i3]; norm_num⟩
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, i1, i2]; norm_num

end Reciprocity
