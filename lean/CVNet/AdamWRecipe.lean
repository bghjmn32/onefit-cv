import CVNet.TransformerAdamW
import CVNet.GradientClipping
/-! # AdamW as it is used: size of the damping, warm-up with linear decay, clipping of the gradient norm

* `sqrt_damping`, `damping_ratio`: the denominator `√(v + ε²)` compared with the denominator `√v + ε` of common implementations;
* `warmupLinear`, `warmupLinear_mem`: the usual schedule stays between `0` and the base rate, so it is covered by the uniform theorems;
* `transformer_vocab_clipped_adamw`: the interval theorem for AdamW fed with gradients whose global norm is clipped. -/

open MeasureTheory Finset Function

namespace CVNet

/-- `√(v + ε²)` lies between `√v` and `√v + ε`: the two ways of adding the damping differ by at most `ε`. -/
theorem sqrt_damping {v ε : ℝ} (hv : 0 ≤ v) (hε : 0 ≤ ε) : √v ≤ √(v + ε ^ 2) ∧ √(v + ε ^ 2) ≤ √v + ε := by
  refine ⟨Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε]), ?_⟩
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt hv
  have h2 := Real.sqrt_nonneg v
  nlinarith [mul_nonneg h2 hε]

/-- The normalised steps `m / √(v + ε²)` and `m / (√v + ε)` have the same sign, and their ratio lies between `1` and `√2`. -/
theorem damping_ratio {v ε : ℝ} (hv : 0 ≤ v) (hε : 0 < ε) : 1 ≤ (√v + ε) / √(v + ε ^ 2) ∧ (√v + ε) / √(v + ε ^ 2) ≤ √2 := by
  have hD : 0 < √(v + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨(one_le_div hD).2 (sqrt_damping hv hε.le).2, (div_le_iff₀ hD).2 ?_⟩
  rw [← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := Real.sq_sqrt hv
  nlinarith [sq_nonneg (√v - ε)]

/-- Linear warm-up over `W` steps, then linear decay to zero at step `N`, with base rate `r`. -/
noncomputable def warmupLinear (r : ℝ) (W N : ℕ) (t : ℕ) : ℝ := r * min (((t : ℝ) + 1) / W) (((N : ℝ) - t) / ((N : ℝ) - W))

/-- The schedule stays between `0` and the base rate during training. -/
theorem warmupLinear_mem {r : ℝ} (hr : 0 ≤ r) {W N t : ℕ} (hW : 0 < W) (hWN : W < N) (ht : t < N) : 0 ≤ warmupLinear r W N t ∧ warmupLinear r W N t ≤ r := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hN : (0 : ℝ) < (N : ℝ) - W := by
    have : (W : ℝ) < N := by exact_mod_cast hWN
    linarith
  have ht' : (0 : ℝ) ≤ (N : ℝ) - t := by
    have : (t : ℝ) < N := by exact_mod_cast ht
    linarith
  have h1 : min (((t : ℝ) + 1) / W) (((N : ℝ) - t) / ((N : ℝ) - W)) ≤ 1 := by
    rcases Nat.lt_or_ge t W with h | h
    · refine (min_le_left _ _).trans ((div_le_one hW').2 ?_)
      exact_mod_cast h
    · refine (min_le_right _ _).trans ((div_le_one hN).2 ?_)
      have : (W : ℝ) ≤ t := by exact_mod_cast h
      linarith
  exact ⟨mul_nonneg hr (le_min (by positivity) (div_nonneg ht' hN.le)), mul_le_of_le_one_right hr h1⟩

/-- **Error bars for fine-tuning a Transformer with AdamW and clipping of the global gradient norm.** The setting is that of `transformer_vocab_adamw`. Before each AdamW step the average batch gradient `g` is replaced by
`c g / √(c² + ‖g‖²)` (`clipVec`): a vector in the direction of `g`, of norm at most `min c ‖g‖` and at least `min c ‖g‖ / √2` (`clipVec_factor`). The constants are uniform over all clipping levels
`c ≥ c₀ > 0` and all AdamW hyperparameters with `0 ≤ β₁, β₂ < 1`, `|lr t|, |wd t| ≤ A`. -/
theorem transformer_vocab_clipped_adamw (c : TfCfg) (f : FtPlan (TfIx c)) {R : ℝ} (hR : 0 ≤ R) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) {c₀ : ℝ} (hc₀ : 0 < c₀) (A ρ C₀ : ℝ)
    {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ (P : Measure (TfSide c × Fin c.C)) [IsProbabilityMeasure P], NoisyClass γ P →
        ∀ (w₀ : Metric.closedBall (0 : EuclideanSpace ℝ (TfIx c)) R) (q : AdamWHP f.Ix) (hq : q.Bdd T A) (lvl : ℝ) (hl : c₀ ≤ lvl) (init : Fin K → EuclideanSpace ℝ f.Ix)
          (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → TrainBatches K b T ρ B →
            let U := tfSetup c f hR ce w₀ ((adamW ε q).clip lvl) init B
            let cv := U.cv T ((tfModel c f hR ce).regular w₀ ((adamW_smooth (ι := f.Ix) hε T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) init B)
            TfOptimizerSteps c f hR ce w₀ ((adamW ε q).clip lvl) init B T ∧
            (∫ x, cv.Rhat x ∂sampleLaw K b P ≤ chance c.C ce - κ₀ → BarsOK cv P (U.table T) τ z α η) := by
  obtain ⟨n₀, hn⟩ := transformer_vocab_smooth_optimizer c f hR ce K T hK ((adamW_smooth (ι := f.Ix) hε T A).clip hc₀) ρ C₀ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ?_⟩
  obtain ⟨h0, h⟩ := hn b hb
  exact ⟨h0, fun P hPr hP w₀ q hq lvl hl init B hi hB => @h P hPr hP w₀ (⟨q, hq⟩, ⟨lvl, hl⟩) init B hi hB⟩

end CVNet
