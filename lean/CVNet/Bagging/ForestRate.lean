import CVNet.Bagging.ForestBias
/-! # The rate of the bias for every drawing scheme

A drawing scheme enters the bound of `abs_forest_bias_le` through two numbers: the probability `p₁` that a tree avoids a given training point and the probability `p₂` that it avoids two given ones. When
`p₁ ≥ 1/4` and `p₂ ≤ p₁²`, the bias of `V̂` is at most `C (1 + n / B²) / √n` for every number `B` of trees and at most `C / √n` for `B ≥ √n`; `C` depends on the number of folds, on the number of outputs and
their range, and on the constants of the score (`forest_rate_all`, `forest_rate_sqrt`). Bootstrap draws and draws without replacement are the examples in `RandomForest` and `Subsample`. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

/-- The constant of the bias bound: `K` folds, `c` outputs in an interval of length `w`, score constants `G₁, G₂`. -/
noncomputable def forestConst (K : ℕ) (c w G₁ G₂ : ℝ) : ℝ := 3 * √(2 * K) * (c * w * (2.48 * G₁ + 2 * w * G₂)) ^ 2

namespace BaggedLearner
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {𝒲 : Type w} [MeasurableSpace 𝒲] {ι : Type v} (T : BaggedLearner Z K b 𝒲 ι) {B : ℕ}

variable {T} in
theorem AvoidLaw.nonneg_two {ν : Fin K → Measure 𝒲} {p₁ p₂ : ℝ} (h : T.AvoidLaw ν p₁ p₂) (hK : 2 ≤ K) (hb : 2 ≤ b) : 0 ≤ p₂ := by
  rw [← h.two ⟨0, by omega⟩ (⟨1, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) (by simp) (by simp) (by simp)]
  exact measureReal_nonneg

variable [Fintype ι] [Nonempty ι] {lo hi G₁ G₂ p₁ p₂ M : ℝ} (hT : T.Range lo hi) (hs : SmoothScore T.score lo hi G₁ G₂) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
  (hM : ∀ ζ v, (∀ a, v a ∈ Set.Icc lo hi) → |T.score ζ v| ≤ M) (ν : Fin K → Measure 𝒲) [∀ k, IsProbabilityMeasure (ν k)] (h : T.AvoidLaw ν p₁ p₂) (hq4 : 1 / 4 ≤ p₁)
  (P : Measure Z) [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b)
include hT hs hG₁ hG₂ hM h hq4 hK hb

/-- **Bias of the variance estimate of a bagged learner, for every number of trees.** Every training point is left out of a tree with the same probability `p₁ ≥ 1/4`, every pair with the same probability
`p₂ ≤ p₁²`; the trees are independent of each other and of the sample. -/
theorem forest_rate_le (hB : 1 ≤ B) :
    |T.meanVhat ν P B - T.forestS2 ν P B|
      ≤ 3 * √(2 * K) / √((K : ℝ) * b) * (Fintype.card ι * (hi - lo) * (G₁ + √(((K : ℝ) - 1) * b) / B * (1.48 * G₁ + 2 * (hi - lo) * G₂))) ^ 2 := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hT2 : T.LossLe B M := fun k s x D ζ => hM _ _ fun a => hT.vote_mem k s x D ζ a
  have hp0 : 0 < p₁ := h.pos
  have hp1 : p₁ ≤ 1 := h.le_one hK (by omega)
  have hp2 : 0 ≤ p₂ := h.nonneg_two hK hb
  have hq : p₂ ≤ p₁ := h.neg.trans (by nlinarith)
  have h1 := abs_forest_bias_le (B := B) hT hs hG₁ hG₂ ν h hq hB hK hT2 hb P
  obtain ⟨hf0, hf1⟩ := looFactor_le (K := K) (by omega) hb
  have hw : 0 ≤ hi - lo := by
    have := nonempty_of_isProbabilityMeasure P
    have := hT.noTree (Classical.arbitrary Z) (Classical.arbitrary ι)
    linarith [this.1, this.2]
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  -- the infinite forest
  have h2 : √((p₁ - p₂) / (4 * p₁ ^ 2)) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    rw [one_pow, div_le_one (by positivity)]
    nlinarith
  -- the cost of finitely many trees
  have h3 : (hi - lo) * G₂ / (2 * (B * p₁)) ≤ 2 * (hi - lo) * G₂ / B := by
    have h4 : 0 ≤ (hi - lo) * G₂ * B := by positivity
    rw [div_le_div_iff₀ (by positivity) hB0]
    nlinarith
  have h5 : (1 - p₁) ^ B ≤ 1.48 / B := by
    refine (one_sub_pow_le hp0 hp1 hB).trans ?_
    have h6 : (0.6795 : ℝ) ≤ Real.exp 1 * p₁ := by nlinarith [Real.exp_one_gt_d9]
    rw [div_le_div_iff₀ (by positivity) hB0]
    nlinarith
  have h7 : treeCost (Fintype.card ι) (hi - lo) G₁ G₂ p₁ B ≤ Fintype.card ι * (hi - lo) * ((1.48 * G₁ + 2 * (hi - lo) * G₂) / B) := by
    unfold treeCost
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ 2 * (hi - lo) * G₂ / B + G₁ * (1.48 / B) := add_le_add h3 (mul_le_mul_of_nonneg_left h5 hG₁)
      _ = _ := by ring
  have h8 : 0 ≤ treeCost (Fintype.card ι) (hi - lo) G₁ G₂ p₁ B := by
    have : 0 ≤ (1 - p₁) ^ B := pow_nonneg (by linarith) B
    unfold treeCost
    positivity
  have hE : energyBound (Fintype.card ι) (hi - lo) G₁ G₂ p₁ p₂ (((K : ℝ) - 1) * b) B
      ≤ (Fintype.card ι * (hi - lo) * (G₁ + √(((K : ℝ) - 1) * b) / B * (1.48 * G₁ + 2 * (hi - lo) * G₂))) ^ 2 := by
    unfold energyBound
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc _ ≤ Fintype.card ι * (hi - lo) * G₁ * 1 + √(((K : ℝ) - 1) * b) * (Fintype.card ι * (hi - lo) * ((1.48 * G₁ + 2 * (hi - lo) * G₂) / B)) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) (mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg _))
      _ = _ := by ring
  exact h1.trans ((mul_le_mul_of_nonneg_left hE hf0).trans (mul_le_mul_of_nonneg_right hf1 (sq_nonneg _)))

/-- **Every number of trees, one constant**: `|E V̂ - s²| ≤ C (1 + n / B²) / √n`. -/
theorem forest_rate_all (hB : 1 ≤ B) :
    |T.meanVhat ν P B - T.forestS2 ν P B|
      ≤ forestConst K (Fintype.card ι) (hi - lo) G₁ G₂ * (1 + (K : ℝ) * b / (B : ℝ) ^ 2) / √((K : ℝ) * b) := by
  refine (forest_rate_le T hT hs hG₁ hG₂ hM ν h hq4 P hK hb hB).trans ?_
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hw : 0 ≤ hi - lo := by
    have := nonempty_of_isProbabilityMeasure P
    have := hT.noTree (Classical.arbitrary Z) (Classical.arbitrary ι)
    linarith [this.1, this.2]
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  set y : ℝ := √(((K : ℝ) - 1) * b) / B with hy
  have hy2 : y ^ 2 ≤ (K : ℝ) * b / (B : ℝ) ^ 2 := by
    rw [hy, div_pow, Real.sq_sqrt (mul_nonneg (by linarith) hb0)]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  set u : ℝ := 1.48 * G₁ + 2 * (hi - lo) * G₂ with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 : (G₁ + y * u) ^ 2 ≤ (G₁ + u) ^ 2 * (1 + (K : ℝ) * b / (B : ℝ) ^ 2) := by
    have h2 : (G₁ + y * u) ^ 2 ≤ (G₁ ^ 2 + u ^ 2) * (1 + y ^ 2) := by nlinarith [sq_nonneg (G₁ * y - u)]
    have h3 : G₁ ^ 2 + u ^ 2 ≤ (G₁ + u) ^ 2 := by nlinarith [mul_nonneg hG₁ hu0]
    exact h2.trans (mul_le_mul h3 (by linarith) (by positivity) (sq_nonneg _))
  have h4 : G₁ + u = 2.48 * G₁ + 2 * (hi - lo) * G₂ := by rw [hu]; ring
  have h5 : (Fintype.card ι * (hi - lo) * (G₁ + y * u)) ^ 2 ≤ (Fintype.card ι * (hi - lo) * (2.48 * G₁ + 2 * (hi - lo) * G₂)) ^ 2 * (1 + (K : ℝ) * b / (B : ℝ) ^ 2) := by
    rw [mul_pow ((Fintype.card ι : ℝ) * (hi - lo)) (G₁ + y * u), mul_pow ((Fintype.card ι : ℝ) * (hi - lo)) (2.48 * G₁ + 2 * (hi - lo) * G₂), ← h4, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
  unfold forestConst
  ring

/-- **`√n` trees are enough**: with `B ≥ √n` trees per fold, `|E V̂ - s²| ≤ C / √n`, `C = 3 √(2K) (c w (2.48 G₁ + 2 w G₂))²`. -/
theorem forest_rate_sqrt (hB : √((K : ℝ) * b) ≤ B) :
    |T.meanVhat ν P B - T.forestS2 ν P B|
      ≤ forestConst K (Fintype.card ι) (hi - lo) G₁ G₂ / √((K : ℝ) * b) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hb1 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs0 : 0 < √((K : ℝ) * b) := Real.sqrt_pos.mpr (by positivity)
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le hs0 hB
  have hB1 : 1 ≤ B := by exact_mod_cast (Nat.cast_pos.1 hB0 : 0 < B)
  refine (forest_rate_le T hT hs hG₁ hG₂ hM ν h hq4 P hK hb hB1).trans ?_
  have hw : 0 ≤ hi - lo := by
    have := nonempty_of_isProbabilityMeasure P
    have := hT.noTree (Classical.arbitrary Z) (Classical.arbitrary ι)
    linarith [this.1, this.2]
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hy : √(((K : ℝ) - 1) * b) / B ≤ 1 := by
    rw [div_le_one hB0]
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans hB
  have hu0 : 0 ≤ 1.48 * G₁ + 2 * (hi - lo) * G₂ := by positivity
  have h1 : (Fintype.card ι * (hi - lo) * (G₁ + √(((K : ℝ) - 1) * b) / B * (1.48 * G₁ + 2 * (hi - lo) * G₂))) ^ 2 ≤ (Fintype.card ι * (hi - lo) * (2.48 * G₁ + 2 * (hi - lo) * G₂)) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) 2
    nlinarith [mul_le_mul_of_nonneg_right hy hu0]
  unfold forestConst
  calc _ ≤ 3 * √(2 * K) / √((K : ℝ) * b) * (Fintype.card ι * (hi - lo) * (2.48 * G₁ + 2 * (hi - lo) * G₂)) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

end BaggedLearner
end CVNet
