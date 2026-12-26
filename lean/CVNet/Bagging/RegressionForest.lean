import CVNet.Bagging.SquareIntegrable
/-! # Regression forests with unbounded labels

Squared loss, labels with a finite fourth moment, trees that predict from the labels in their bag (`regression_forest_exact`). The outputs of the trees and the losses are then unbounded. The
condition on the trees is `|output| ≤ ∑ |labels in the bag|`; it holds for every tree whose output is an average of labels of its bag (`abs_average_le`), whatever its splits. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

/-- A weighted average, with nonnegative weights of sum one, is at most the sum of the absolute values. -/
theorem abs_average_le {m : ℕ} (c a : Fin m → ℝ) (h0 : ∀ i, 0 ≤ c i) (h1 : ∑ i, c i = 1) : |∑ i, c i * a i| ≤ ∑ i, |a i| := by
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 i)]
  exact mul_le_of_le_one_left (abs_nonneg _) (h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (mem_univ i))

namespace BaggedLearner
variable {Z : Type u} [MeasurableSpace Z] {K b B : ℕ} {𝒲 : Type w} [MeasurableSpace 𝒲] {ι : Type v} (T : BaggedLearner Z K b 𝒲 ι)

/-- The prediction of the forest without `D` is at most the bound of the empty forest plus the sum of the absolute outputs of all trees. -/
theorem abs_vote_le (k : Fin K) (s : Fin B → 𝒲) (x : Pt K b → Z) (D : Finset (Pt K b)) (ζ : Z) (a : ι) {c₀ : ℝ} (hno : |T.noTree ζ a| ≤ c₀) :
    |T.vote k s x D ζ a| ≤ c₀ + ∑ t, |T.grow k (s t) x ζ a| := by
  have h0 : 0 ≤ ∑ t, |T.grow k (s t) x ζ a| := Finset.sum_nonneg fun t _ => abs_nonneg _
  unfold vote
  by_cases h : (T.kept k s D).card = 0
  · rw [ite_eq_left h]; linarith
  · rw [ite_eq_right h, abs_div, Nat.abs_cast]
    have h1 : (1 : ℝ) ≤ (T.kept k s D).card := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
    have h2 : |∑ t ∈ T.kept k s D, T.grow k (s t) x ζ a| ≤ ∑ t, |T.grow k (s t) x ζ a| :=
      (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => abs_nonneg _)
    have h3 : 0 ≤ c₀ := (abs_nonneg _).trans hno
    exact (div_le_self (abs_nonneg _) h1).trans (h2.trans (by linarith))

end BaggedLearner

section
variable {Z : Type u} [MeasurableSpace Z] {K b B m : ℕ} {𝒰 : Type w} [MeasurableSpace 𝒰]

/-- Squared loss is square integrable for such forests. -/
theorem regression_forest_sqInt (R : TreeSpec Z 𝒰 Unit m ((K - 1) * b)) (o : TrainOrder K b) {y : Z → ℝ} (hR : R.score = fun z v => (y z - v ()) ^ 2)
    (hrule : ∀ u D z ζ, |R.rule u D z ζ ()| ≤ ∑ i, |y (z i)|) {c₀ : ℝ} (hno : ∀ ζ, |R.noTree ζ ()| ≤ c₀) (P : Measure Z) [IsProbabilityMeasure P]
    (hy : MemLp y 4 P) (S : Fin K → Fin B → (Fin m → Fin ((K - 1) * b)) × 𝒰) : ((bootstrapForest R o).run S).SqInt P := by
  intro k D _
  have hV : MemLp (fun x : Pt K b → Z => c₀ + ∑ t : Fin B, ∑ i : Fin m, ‖y (x (o k ((S k t).1 i)).1)‖) 4 (sampleLaw K b P) :=
    (memLp_const c₀).add (memLp_finsetSum _ fun t _ => memLp_finsetSum _ fun i _ =>
      (hy.comp_measurePreserving (measurePreserving_eval (fun _ : Pt K b => P) (o k ((S k t).1 i)).1)).norm)
  have hW : MemLp (fun q : (Pt K b → Z) × Z => ‖y q.2‖ + (c₀ + ∑ t : Fin B, ∑ i : Fin m, ‖y (q.1 (o k ((S k t).1 i)).1)‖)) ((4 : ℕ) : ENNReal) ((sampleLaw K b P).prod P) := by
    exact_mod_cast (hy.norm.comp_snd (sampleLaw K b P)).add (hV.comp_fst P)
  have hW2 : MemLp (fun q : (Pt K b → Z) × Z => (‖y q.2‖ + (c₀ + ∑ t : Fin B, ∑ i : Fin m, ‖y (q.1 (o k ((S k t).1 i)).1)‖)) ^ 2) 2 ((sampleLaw K b P).prod P) := by
    refine (memLp_two_iff_integrable_sq (hW.aestronglyMeasurable.pow 2)).2 ((hW.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun q => ?_))
    show ‖_‖ ^ 4 = (_ ^ 2) ^ 2
    rw [Real.norm_eq_abs, ← pow_mul, ← abs_pow, abs_of_nonneg (by positivity)]
  refine hW2.of_le (((bootstrapForest R o).run S).meas k D).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  have h1 : |(bootstrapForest R o).vote k (S k) q.1 D q.2 ()| ≤ c₀ + ∑ t : Fin B, ∑ i : Fin m, ‖y (q.1 (o k ((S k t).1 i)).1)‖ :=
    ((bootstrapForest R o).abs_vote_le k (S k) q.1 D q.2 () (hno q.2)).trans (add_le_add_right (Finset.sum_le_sum fun t _ => hrule _ _ _ _) _)
  have h2 : ((bootstrapForest R o).run S).φ q.1 k D q.2 = (y q.2 - (bootstrapForest R o).vote k (S k) q.1 D q.2 ()) ^ 2 := by
    show R.score q.2 _ = _
    rw [hR]
  rw [h2, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) (((abs_sub _ _).trans (add_le_add_right h1 _)).trans (le_abs_self _)) 2

/-- **Regression forests, squared loss, unbounded labels, any number of trees.** For the forests that were grown: `E D̂ = D`, the variance identity is exact with deletions made by dropping trees, and
`|E V̂ - s²| ≤ h_b · n⁻¹ ∑ E d_{pq}²`. -/
theorem regression_forest_exact (R : TreeSpec Z 𝒰 Unit m ((K - 1) * b)) (o : TrainOrder K b) {y : Z → ℝ} (hR : R.score = fun z v => (y z - v ()) ^ 2)
    (hrule : ∀ u D z ζ, |R.rule u D z ζ ()| ≤ ∑ i, |y (z i)|) {c₀ : ℝ} (hno : ∀ ζ, |R.noTree ζ ()| ≤ c₀) (P : Measure Z) [IsProbabilityMeasure P]
    (hy : MemLp y 4 P) (S : Fin K → Fin B → (Fin m → Fin ((K - 1) * b)) × 𝒰) (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, ((bootstrapForest R o).run S).Dhat x ∂sampleLaw K b P = ((bootstrapForest R o).run S).Dn P ∧
    ((bootstrapForest R o).run S).s2 P = ((bootstrapForest R o).run S).Dn P + ∫ x, Qform (((bootstrapForest R o).run S).Delta P x) ∂sampleLaw K b P ∧
    |∫ x, ((bootstrapForest R o).run S).Vhat x ∂sampleLaw K b P - ((bootstrapForest R o).run S).s2 P| ≤ looFactor b * ((bootstrapForest R o).run S).tableEnergy P :=
  random_forest_exact R o P S (regression_forest_sqInt R o hR hrule hno P hy S) hK hb

end
end CVNet
