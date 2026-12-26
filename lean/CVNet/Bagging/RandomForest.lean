import CVNet.Bagging.ForestRate
import CVNet.Bagging.Bootstrap
/-! # Error bars of a random forest from its stored trees

Random forests with bootstrap draws: `K` folds of `b` points, `n = K b`, in every fold `B` trees, each grown from `m ≤ L = (K - 1) b` draws with replacement (the usual choice is `m = L`) by any measurable rule
with outputs in `[lo, hi]`. The variance estimate `V̂` is computed from the trees that were trained and from the record of their draws; no tree is grown for it.

* `random_forest_identity`: for every score with bounded losses, every number of trees and every list of draws, `s² = D + E Q(Δ)`, exactly;
* `random_forest_bias_le`: for a smooth score, `|E V̂ - s²| ≤ 3 √(2K)/√n · (c w (G₁ + (√L/B)(1.48 G₁ + 2 w G₂)))²`, for every number of trees `B ≥ 1`;
* `random_forest_bias_sqrt`: with `B ≥ √n` trees, `|E V̂ - s²| ≤ 3 √(2K) (c w (2.48 G₁ + 2 w G₂))² / √n`;
* `random_forest_bias_uniform`: the constant depends on `K`, on the number of outputs and their range, and on the two constants of the score only. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {𝒰 : Type w} [MeasurableSpace 𝒰] {ι : Type v} {m B : ℕ}

/-- **Exact variance identity for random forests.** Any rule for growing a tree, any number of trees, any score with bounded losses (the zero-one loss of the majority vote included), any data law, any list of draws `S`:
the variance of `√n (R̂ - R̄)` is `D + E Q(Δ)`, where the deletion of `j` averages the trees that did not draw `j`. -/
theorem random_forest_identity (R : TreeSpec Z 𝒰 ι m ((K - 1) * b)) (o : TrainOrder K b) {M : ℝ} (hM : ∀ ζ v, |R.score ζ v| ≤ M) (P : Measure Z) [IsProbabilityMeasure P]
    (hK : 2 ≤ K) (hb : 1 ≤ b) (S : Fin K → Fin B → (Fin m → Fin ((K - 1) * b)) × 𝒰) :
    ((bootstrapForest R o).run S).s2 P = ((bootstrapForest R o).run S).Dn P + ∫ x, Qform (((bootstrapForest R o).run S).Delta P x) ∂sampleLaw K b P :=
  (bootstrapForest R o).forest_variance_identity (fun _ _ _ _ _ => hM _ _) P hK hb S

section Smooth
variable [Fintype ι] [Nonempty ι] (R : TreeSpec Z 𝒰 ι m ((K - 1) * b)) (o : TrainOrder K b) {lo hi G₁ G₂ M : ℝ}
  (hrule : ∀ u D z ζ a, R.rule u D z ζ a ∈ Set.Icc lo hi) (hno : ∀ ζ a, R.noTree ζ a ∈ Set.Icc lo hi)
  (hs : SmoothScore R.score lo hi G₁ G₂) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (hM : ∀ ζ v, (∀ a, v a ∈ Set.Icc lo hi) → |R.score ζ v| ≤ M)
  (νU : Measure 𝒰) [IsProbabilityMeasure νU] (P : Measure Z) [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b) (hm : m ≤ (K - 1) * b)
include hrule hno hs hG₁ hG₂ hM hK hb hm

/-- **Bias of the variance estimate of a random forest, for every number of trees.** The trees are independent of each other and of the sample. -/
theorem random_forest_bias_le (hB : 1 ≤ B) :
    |(bootstrapForest R o).meanVhat (treeLaw K b m νU) P B - (bootstrapForest R o).forestS2 (treeLaw K b m νU) P B|
      ≤ 3 * √(2 * K) / √((K : ℝ) * b) * (Fintype.card ι * (hi - lo) * (G₁ + √(((K : ℝ) - 1) * b) / B * (1.48 * G₁ + 2 * (hi - lo) * G₂))) ^ 2 := by
  have : ∀ k : Fin K, IsProbabilityMeasure (treeLaw K b m νU k) := treeLaw_isProbability hK hb m νU
  exact (bootstrapForest R o).forest_rate_le ⟨fun _ _ _ _ _ => hrule _ _ _ _ _, hno⟩ hs hG₁ hG₂ hM (treeLaw K b m νU) (bootstrap_avoidLaw R o hK hb νU) (quarter_le_avoid (numTrain_ge hK hb) hm) P hK hb hB

/-- **Every number of trees, one constant**: `|E V̂ - s²| ≤ C (1 + n / B²) / √n`. -/
theorem random_forest_bias_all (hB : 1 ≤ B) :
    |(bootstrapForest R o).meanVhat (treeLaw K b m νU) P B - (bootstrapForest R o).forestS2 (treeLaw K b m νU) P B|
      ≤ forestConst K (Fintype.card ι) (hi - lo) G₁ G₂ * (1 + (K : ℝ) * b / (B : ℝ) ^ 2) / √((K : ℝ) * b) := by
  have : ∀ k : Fin K, IsProbabilityMeasure (treeLaw K b m νU k) := treeLaw_isProbability hK hb m νU
  exact (bootstrapForest R o).forest_rate_all ⟨fun _ _ _ _ _ => hrule _ _ _ _ _, hno⟩ hs hG₁ hG₂ hM (treeLaw K b m νU) (bootstrap_avoidLaw R o hK hb νU) (quarter_le_avoid (numTrain_ge hK hb) hm) P hK hb hB

/-- **`√n` trees are enough**: with `B ≥ √n` trees per fold, `|E V̂ - s²| ≤ C / √n`, `C = 3 √(2K) (c w (2.48 G₁ + 2 w G₂))²`. -/
theorem random_forest_bias_sqrt (hB : √((K : ℝ) * b) ≤ B) :
    |(bootstrapForest R o).meanVhat (treeLaw K b m νU) P B - (bootstrapForest R o).forestS2 (treeLaw K b m νU) P B|
      ≤ forestConst K (Fintype.card ι) (hi - lo) G₁ G₂ / √((K : ℝ) * b) := by
  have : ∀ k : Fin K, IsProbabilityMeasure (treeLaw K b m νU k) := treeLaw_isProbability hK hb m νU
  exact (bootstrapForest R o).forest_rate_sqrt ⟨fun _ _ _ _ _ => hrule _ _ _ _ _, hno⟩ hs hG₁ hG₂ hM (treeLaw K b m νU) (bootstrap_avoidLaw R o hK hb νU) (quarter_le_avoid (numTrain_ge hK hb) hm) P hK hb hB

end Smooth

/-- **One constant for all learners.** Fix the number of folds `K`, the number of outputs, the range `[lo, hi]` of the trees and the two constants of the score. Then one `C` serves every data space and data law,
every rule for growing a tree, every fold size `b`, every number of draws `m ≤ L` and every number of trees `B ≥ √n`: `|E V̂ - s²| ≤ C / √n`. -/
theorem random_forest_bias_uniform (ι : Type v) [Fintype ι] [Nonempty ι] (K : ℕ) (hK : 2 ≤ K) (lo hi G₁ G₂ : ℝ) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) :
    ∃ C : ℝ, ∀ (Z : Type u) [MeasurableSpace Z] (𝒰 : Type w) [MeasurableSpace 𝒰] (P : Measure Z) [IsProbabilityMeasure P] (νU : Measure 𝒰) [IsProbabilityMeasure νU]
      (b m B : ℕ) (R : TreeSpec Z 𝒰 ι m ((K - 1) * b)) (o : TrainOrder K b) (M : ℝ),
      2 ≤ b → m ≤ (K - 1) * b → √((K : ℝ) * b) ≤ B →
      (∀ u D z ζ a, R.rule u D z ζ a ∈ Set.Icc lo hi) → (∀ ζ a, R.noTree ζ a ∈ Set.Icc lo hi) →
      SmoothScore R.score lo hi G₁ G₂ → (∀ ζ v, (∀ a, v a ∈ Set.Icc lo hi) → |R.score ζ v| ≤ M) →
      |(bootstrapForest R o).meanVhat (treeLaw K b m νU) P B - (bootstrapForest R o).forestS2 (treeLaw K b m νU) P B| ≤ C / √((K : ℝ) * b) :=
  ⟨forestConst K (Fintype.card ι) (hi - lo) G₁ G₂, fun _ _ _ _ P _ νU _ _ _ _ R o _ hb hm hB hrule hno hs hM =>
    random_forest_bias_sqrt R o hrule hno hs hG₁ hG₂ hM νU P hK hb hm hB⟩

end CVNet
