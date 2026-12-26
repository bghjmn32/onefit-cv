import CVNet.Bagging.RandomForest
import CVNet.Bagging.ScoreExamples
/-! # Random forests with standard scores

* `random_forest_identity_majority`: the zero-one loss of the majority vote; the variance identity holds for it, although this score is not smooth;
* `random_forest_brier`: the Brier score of the class frequencies, any number of classes;
* `random_forest_scalar`: regression, or any score of one predicted number with two bounded derivatives. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

section Majority
variable {Z : Type u} [MeasurableSpace Z] {ι : Type v} [Fintype ι] [LinearOrder ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- `a` wins the vote `v`: no class has a larger value, and no smaller class (in the order of `ι`) has the same value. This is the first index at which `v` is largest. -/
def IsWinner (v : ι → ℝ) (a : ι) : Prop := ∀ c, v c ≤ v a ∧ (c < a → v c < v a)

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem IsWinner.unique {v : ι → ℝ} {a a' : ι} (h : IsWinner v a) (h' : IsWinner v a') : a = a' := by
  rcases lt_trichotomy a a' with hlt | heq | hgt
  · exact absurd ((h' a).2 hlt) (not_lt.2 (h a').1)
  · exact heq
  · exact absurd ((h a').2 hgt) (not_lt.2 (h' a).1)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem exists_isWinner [Nonempty ι] (v : ι → ℝ) : ∃ a, IsWinner v a := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image univ v univ_nonempty
  have hne : (univ.filter fun a => v a = v m).Nonempty := ⟨m, by simp⟩
  refine ⟨(univ.filter fun a => v a = v m).min' hne, fun c => ?_⟩
  have h1 : v ((univ.filter fun a => v a = v m).min' hne) = v m := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  rw [h1]
  refine ⟨hm c (mem_univ c), fun hc => lt_of_le_of_ne (hm c (mem_univ c)) fun h2 => ?_⟩
  exact absurd (Finset.min'_le _ c (by simp [h2])) (not_le.2 hc)

open Classical in
/-- The zero-one loss of the majority vote: `0` if the label of the test point wins the vote, `1` otherwise. -/
noncomputable def majorityLoss (lab : Z → ι) (z : Z) (v : ι → ℝ) : ℝ := if IsWinner v (lab z) then 0 else 1

omit [Fintype ι] [MeasurableSpace Z] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem abs_majorityLoss_le (lab : Z → ι) (z : Z) (v : ι → ℝ) : |majorityLoss lab z v| ≤ 1 := by
  unfold majorityLoss; split_ifs <;> simp

theorem measurable_majorityLoss {lab : Z → ι} (hlab : Measurable lab) : Measurable fun q : Z × (ι → ℝ) => majorityLoss lab q.1 q.2 := by
  have e : {q : Z × (ι → ℝ) | IsWinner q.2 (lab q.1)} = ⋃ a : ι, (Prod.fst ⁻¹' (lab ⁻¹' {a})) ∩ Prod.snd ⁻¹' {v | IsWinner v a} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨lab q.1, rfl, h⟩, fun ⟨a, h1, h2⟩ => h1 ▸ h2⟩
  have hW : ∀ a : ι, MeasurableSet {v : ι → ℝ | IsWinner v a} := fun a => by
    have e2 : {v : ι → ℝ | IsWinner v a} = ⋂ c : ι, {v | v c ≤ v a} ∩ {v | c < a → v c < v a} := by
      ext v; simp [IsWinner]
    rw [e2]
    refine MeasurableSet.iInter fun c => (measurableSet_le (measurable_pi_apply c) (measurable_pi_apply a)).inter ?_
    by_cases hc : c < a
    · simpa [hc] using measurableSet_lt (measurable_pi_apply c) (measurable_pi_apply a)
    · simp [hc]
  have h : MeasurableSet {q : Z × (ι → ℝ) | IsWinner q.2 (lab q.1)} := by
    rw [e]
    exact MeasurableSet.iUnion fun a => (measurable_fst (hlab (measurableSet_singleton a))).inter (measurable_snd (hW a))
  unfold majorityLoss
  exact Measurable.ite h measurable_const measurable_const

end Majority

variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {𝒰 : Type w} [MeasurableSpace 𝒰] {ι : Type v} {m B : ℕ}

/-- **Classification error of a random forest.** Zero-one loss of the majority vote: `s² = D + E Q(Δ)`, exactly, for every rule for growing a tree, every number of trees, every list of draws and every data law. -/
theorem random_forest_identity_majority [LinearOrder ι] (R : TreeSpec Z 𝒰 ι m ((K - 1) * b)) (o : TrainOrder K b) (lab : Z → ι) (hR : R.score = majorityLoss lab)
    (P : Measure Z) [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 1 ≤ b) (S : Fin K → Fin B → (Fin m → Fin ((K - 1) * b)) × 𝒰) :
    ((bootstrapForest R o).run S).s2 P = ((bootstrapForest R o).run S).Dn P + ∫ x, Qform (((bootstrapForest R o).run S).Delta P x) ∂sampleLaw K b P :=
  random_forest_identity R o (M := 1) (fun ζ v => by rw [hR]; exact abs_majorityLoss_le lab ζ v) P hK hb S

/-- **Brier score of a random forest.** Every tree returns class frequencies in `[0, 1]`; with `B ≥ √n` trees per fold the bias is at most `3 √(2K) (6.96 c)² / √n`, `c` the number of classes. -/
theorem random_forest_brier [Fintype ι] [Nonempty ι] [DecidableEq ι] (R : TreeSpec Z 𝒰 ι m ((K - 1) * b)) (o : TrainOrder K b) (lab : Z → ι) (hR : R.score = classBrier lab)
    (hrule : ∀ u D z ζ a, R.rule u D z ζ a ∈ Set.Icc (0 : ℝ) 1) (hno : ∀ ζ a, R.noTree ζ a ∈ Set.Icc (0 : ℝ) 1)
    (νU : Measure 𝒰) [IsProbabilityMeasure νU] (P : Measure Z) [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b) (hm : m ≤ (K - 1) * b) (hB : √((K : ℝ) * b) ≤ B) :
    |(bootstrapForest R o).meanVhat (treeLaw K b m νU) P B - (bootstrapForest R o).forestS2 (treeLaw K b m νU) P B|
      ≤ 3 * √(2 * K) * (6.96 * Fintype.card ι) ^ 2 / √((K : ℝ) * b) := by
  refine (random_forest_bias_sqrt R o hrule hno (by rw [hR]; exact smoothScore_classBrier lab) (by norm_num) (by norm_num)
    (fun ζ v hv => by rw [hR]; exact classBrier_le lab ζ hv) νU P hK hb hm hB).trans (le_of_eq ?_)
  unfold forestConst
  congr 3
  ring

/-- **Random forests with one predicted number**: regression with a bounded range, or a predicted probability. The score has two derivatives in the prediction on `[lo, hi]`, at most `G₁` and `G₂`;
with `B ≥ √n` trees per fold, `|E V̂ - s²| ≤ 3 √(2K) (w (2.48 G₁ + w G₂))² / √n`, `w = hi - lo`. For a predicted probability `w = 1`. -/
theorem random_forest_scalar (R : TreeSpec Z 𝒰 Unit m ((K - 1) * b)) (o : TrainOrder K b) {ℓ ℓ' ℓ'' : Z → ℝ → ℝ} (hR : R.score = fun z v => ℓ z (v ())) {lo hi G₁ G₂ M : ℝ}
    (h1 : ∀ z, ∀ t ∈ Set.Icc lo hi, HasDerivWithinAt (ℓ z) (ℓ' z t) (Set.Icc lo hi) t) (h2 : ∀ z, ∀ t ∈ Set.Icc lo hi, HasDerivWithinAt (ℓ' z) (ℓ'' z t) (Set.Icc lo hi) t)
    (hd1 : ∀ z, ∀ t ∈ Set.Icc lo hi, |ℓ' z t| ≤ G₁) (hd2 : ∀ z, ∀ t ∈ Set.Icc lo hi, |ℓ'' z t| ≤ G₂) (hM : ∀ z, ∀ t ∈ Set.Icc lo hi, |ℓ z t| ≤ M)
    (hrule : ∀ u D z ζ a, R.rule u D z ζ a ∈ Set.Icc lo hi) (hno : ∀ ζ a, R.noTree ζ a ∈ Set.Icc lo hi)
    (νU : Measure 𝒰) [IsProbabilityMeasure νU] (P : Measure Z) [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b) (hm : m ≤ (K - 1) * b) (hB : √((K : ℝ) * b) ≤ B) :
    |(bootstrapForest R o).meanVhat (treeLaw K b m νU) P B - (bootstrapForest R o).forestS2 (treeLaw K b m νU) P B|
      ≤ 3 * √(2 * K) * ((hi - lo) * (2.48 * G₁ + (hi - lo) * G₂)) ^ 2 / √((K : ℝ) * b) := by
  have := nonempty_of_isProbabilityMeasure P
  have h0 := hno (Classical.arbitrary Z) ()
  have hG₁ : 0 ≤ G₁ := (abs_nonneg _).trans (hd1 (Classical.arbitrary Z) _ h0)
  have hG₂ : 0 ≤ G₂ := (abs_nonneg _).trans (hd2 (Classical.arbitrary Z) _ h0)
  refine (random_forest_bias_sqrt R o hrule hno (G₁ := G₁) (G₂ := G₂ / 2) (M := M) (by rw [hR]; exact smoothScore_of_two_derivs h1 h2 hd1 hd2) hG₁ (by positivity)
    (fun ζ v hv => by rw [hR]; exact hM ζ _ (hv ())) νU P hK hb hm hB).trans (le_of_eq ?_)
  unfold forestConst
  rw [Fintype.card_unit, Nat.cast_one]
  congr 3
  ring

end CVNet
