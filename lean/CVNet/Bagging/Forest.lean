import CVNet.Bagging.SeedAverage
/-! # Bagged learners: deletion by dropping trees

A forest stores, for every tree, which training points were drawn for it. Deleting a set `D` of training points means here: average the trees whose bag
contains no point of `D`; no tree is grown anew. This is a `K`-fold procedure in the sense of `CVArray` (`BaggedLearner.forest`), since a tree whose bag
avoids `D` does not read the points of `D`. So the variance identity `s² = D + E Q(Δ)` is exact for the forest that was trained, for every number of trees,
every rule for growing a tree, every bounded measurable score and every data law (`forest_variance_identity`). -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

/-- A bagged learner with its score. `𝒲` collects the randomness of one tree: the points drawn for it and everything else its growing rule uses.
`bag k w` is the set of training points drawn for a tree of fold `k`, `grow k w x ζ` is the output of this tree at the query `ζ` when the sample is `x`: `ι` numbers, for
example class frequencies. The tree reads the sample at the points of its bag only (`reads`); apart from measurability nothing else is assumed about the
rule. `noTree` is the fixed prediction of an empty set of trees, `score ζ v` the evaluation loss of the prediction `v` at the test point `ζ`. -/
structure BaggedLearner (Z : Type u) [MeasurableSpace Z] (K b : ℕ) (𝒲 : Type w) [MeasurableSpace 𝒲] (ι : Type v) where
  bag : Fin K → 𝒲 → Finset (Pt K b)
  grow : Fin K → 𝒲 → (Pt K b → Z) → Z → ι → ℝ
  noTree : Z → ι → ℝ
  score : Z → (ι → ℝ) → ℝ
  bag_train : ∀ k w, ∀ p ∈ bag k w, p.1 ≠ k
  reads : ∀ k w (x x' : Pt K b → Z), (∀ p ∈ bag k w, x p = x' p) → grow k w x = grow k w x'
  meas_bag : ∀ k p, MeasurableSet {w | p ∈ bag k w}
  meas_grow : ∀ k, Measurable fun q : 𝒲 × ((Pt K b → Z) × Z) => grow k q.1 q.2.1 q.2.2
  meas_noTree : Measurable noTree
  meas_score : Measurable fun q : Z × (ι → ℝ) => score q.1 q.2

namespace BaggedLearner
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {𝒲 : Type w} [MeasurableSpace 𝒲] {ι : Type v} (T : BaggedLearner Z K b 𝒲 ι) {B : ℕ}

/-- The trees whose bag contains no point of `D`. -/
def kept (k : Fin K) (s : Fin B → 𝒲) (D : Finset (Pt K b)) : Finset (Fin B) := univ.filter fun t => Disjoint (T.bag k (s t)) D

/-- The prediction of the forest without `D`: the average of the trees whose bag contains no point of `D`; the fixed value `noTree` when there is no such tree.
`D = ∅` is the full forest. -/
noncomputable def vote (k : Fin K) (s : Fin B → 𝒲) (x : Pt K b → Z) (D : Finset (Pt K b)) (ζ : Z) : ι → ℝ := fun a =>
  if (T.kept k s D).card = 0 then T.noTree ζ a else (∑ t ∈ T.kept k s D, T.grow k (s t) x ζ a) / (T.kept k s D).card

/-- Indicator of a tree whose bag contains no point of `D`. -/
def avoid (k : Fin K) (D : Finset (Pt K b)) (w : 𝒲) : ℝ := if Disjoint (T.bag k w) D then 1 else 0

theorem kept_empty (k : Fin K) (s : Fin B → 𝒲) : T.kept k s ∅ = univ := by simp [kept]

theorem mem_kept_singleton (k : Fin K) (s : Fin B → 𝒲) (j : Pt K b) (t : Fin B) : t ∈ T.kept k s {j} ↔ j ∉ T.bag k (s t) := by simp [kept]

/-- The full forest is the average of all `B ≥ 1` trees. -/
theorem vote_empty (hB : B ≠ 0) (k : Fin K) (s : Fin B → 𝒲) (x : Pt K b → Z) (ζ : Z) (a : ι) :
    T.vote k s x ∅ ζ a = (∑ t, T.grow k (s t) x ζ a) / B := by
  simp [vote, kept_empty, hB]

theorem card_kept (k : Fin K) (s : Fin B → 𝒲) (D : Finset (Pt K b)) : ((T.kept k s D).card : ℝ) = ∑ t, T.avoid k D (s t) := by
  simp [kept, avoid]

theorem vote_eq (k : Fin K) (s : Fin B → 𝒲) (x : Pt K b → Z) (D : Finset (Pt K b)) (ζ : Z) (a : ι) :
    T.vote k s x D ζ a = if ∑ t, T.avoid k D (s t) = 0 then T.noTree ζ a
      else (∑ t, T.avoid k D (s t) * T.grow k (s t) x ζ a) / ∑ t, T.avoid k D (s t) := by
  have e : ∑ t ∈ T.kept k s D, T.grow k (s t) x ζ a = ∑ t, T.avoid k D (s t) * T.grow k (s t) x ζ a := by
    unfold kept avoid
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  unfold vote
  rw [e]
  by_cases h : (T.kept k s D).card = 0
  · have h' : ∑ t, T.avoid k D (s t) = 0 := by rw [← card_kept, h, Nat.cast_zero]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ∑ t, T.avoid k D (s t) ≠ 0 := by rw [← card_kept]; exact_mod_cast h
    rw [ite_eq_right h, ite_eq_right h', card_kept]

theorem measurable_avoid (k : Fin K) (D : Finset (Pt K b)) : Measurable (T.avoid k D) := by
  have h : MeasurableSet {w | Disjoint (T.bag k w) D} := by
    have e : {w | Disjoint (T.bag k w) D} = ⋂ p ∈ D, {w | p ∈ T.bag k w}ᶜ := by
      ext w
      simp only [Set.mem_ofPred_eq, Finset.disjoint_right, Set.mem_iInter, Set.mem_compl_iff]
    rw [e]
    exact Finset.measurableSet_biInter D fun p _ => (T.meas_bag k p).compl
  exact Measurable.ite h measurable_const measurable_const

theorem measurable_vote (k : Fin K) (D : Finset (Pt K b)) :
    Measurable fun q : (Fin B → 𝒲) × ((Pt K b → Z) × Z) => T.vote k q.1 q.2.1 D q.2.2 := by
  refine measurable_pi_iff.2 fun a => ?_
  simp only [T.vote_eq]
  have hs : ∀ t : Fin B, Measurable fun q : (Fin B → 𝒲) × ((Pt K b → Z) × Z) => q.1 t := fun t => (measurable_pi_apply t).comp measurable_fst
  have h1 : Measurable fun q : (Fin B → 𝒲) × ((Pt K b → Z) × Z) => ∑ t, T.avoid k D (q.1 t) :=
    Finset.measurable_fun_sum _ fun t _ => (T.measurable_avoid k D).comp (hs t)
  have h2 : ∀ t : Fin B, Measurable fun q : (Fin B → 𝒲) × ((Pt K b → Z) × Z) => T.grow k (q.1 t) q.2.1 q.2.2 a := fun t =>
    (measurable_pi_apply a).comp ((T.meas_grow k).comp ((hs t).prodMk measurable_snd))
  refine Measurable.ite (h1 (measurableSet_singleton 0)) ?_ ?_
  · exact (measurable_pi_apply a).comp (T.meas_noTree.comp (measurable_snd.comp measurable_snd))
  · exact (Finset.measurable_fun_sum _ fun t _ => ((T.measurable_avoid k D).comp (hs t)).mul (h2 t)).div h1

theorem vote_congr (k : Fin K) (s : Fin B → 𝒲) {D D' : Finset (Pt K b)} {x x' : Pt K b → Z}
    (hD : ∀ p : Pt K b, p.1 ≠ k → (p ∈ D ↔ p ∈ D')) (hx : ∀ p : Pt K b, p.1 ≠ k → p ∉ D → x p = x' p) : T.vote k s x D = T.vote k s x' D' := by
  have h1 : T.kept k s D = T.kept k s D' := by
    unfold kept
    refine Finset.filter_congr fun t _ => ?_
    rw [Finset.disjoint_left, Finset.disjoint_left]
    exact forall₂_congr fun p hp => not_congr (hD p (T.bag_train k _ p hp))
  funext ζ a
  unfold vote
  rw [← h1]
  congr 2
  refine Finset.sum_congr rfl fun t ht => ?_
  have h2 : Disjoint (T.bag k (s t)) D := (Finset.mem_filter.1 ht).2
  rw [T.reads k (s t) x x' fun p hp => hx p (T.bag_train k _ p hp) (Finset.disjoint_left.1 h2 hp)]

/-- **The forest as a `K`-fold procedure.** `s` is the list of the seeds of the `B` trees; the model without `D` is the average of the trees that avoid `D`. -/
noncomputable def forest (s : Fin B → 𝒲) : CVArray Z K b where
  φ x k D ζ := T.score ζ (T.vote k s x D ζ)
  reads k D D' x x' hD hx := by
    funext ζ
    rw [T.vote_congr k s hD hx]
  meas k D := T.meas_score.comp (measurable_snd.prodMk ((T.measurable_vote k D).comp (measurable_const.prodMk measurable_id)))

/-- The run: fold `k` grows its `B` trees with the seeds `S k 0, …, S k (B-1)`. -/
noncomputable def run (S : Fin K → Fin B → 𝒲) : CVArray Z K b := withSeeds T.forest S

/-- The entry `(p, q)` of the deletion table of the run, `p` and `q` in different folds: the loss at `x p` of the average of all trees of the fold of `p`,
minus the loss at `x p` of the average of those trees that did not draw `q`. -/
theorem run_delTable (S : Fin K → Fin B → 𝒲) (x : Pt K b → Z) {p q : Pt K b} (h : p.1 ≠ q.1) :
    (T.run S).delTable x p q = T.score (x p) (T.vote p.1 (S p.1) x ∅ (x p)) - T.score (x p) (T.vote p.1 (S p.1) x {q} (x p)) := by
  unfold CVArray.delTable
  rw [ite_eq_right h]
  rfl

/-- Every loss of the forest and of its deletion models is at most `M` in absolute value. This holds when the score is bounded, and also when it is bounded on the
range of the trees. -/
def LossLe (B : ℕ) (M : ℝ) : Prop := ∀ (k : Fin K) (s : Fin B → 𝒲) (x : Pt K b → Z) (D : Finset (Pt K b)) (ζ : Z), |T.score ζ (T.vote k s x D ζ)| ≤ M

variable {T} in
theorem LossLe.seeded {M : ℝ} (hM : T.LossLe B M) : SeededArray (T.forest (B := B)) M where
  meas k D := T.meas_score.comp ((measurable_snd.comp measurable_snd).prodMk (T.measurable_vote k D))
  bdd _ _ _ _ _ := hM _ _ _ _ _

/-- **Exact variance identity for the forest that was trained.** For every list of drawn points and every number of trees, every rule for growing a tree,
every measurable score with bounded losses (the zero-one loss included) and every data law: `s² = D + E Q(Δ)`, where `Δ` is computed with the trees that did not draw the deleted point. -/
theorem forest_variance_identity {M : ℝ} (hM : T.LossLe B M) (P : Measure Z) [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 1 ≤ b)
    (S : Fin K → Fin B → 𝒲) :
    (T.run S).s2 P = (T.run S).Dn P + ∫ x, Qform ((T.run S).Delta P x) ∂sampleLaw K b P := by
  rw [← CVArray.Cn_eq_Delta]
  exact (s2_decomp hK hb P (T.run S) fun _ _ _ _ => hM _ _ _ _ _).1

/-- **Bias for the forest that was trained, any score.** For every list of drawn points, `|E V̂ - s²| ≤ h_b · n⁻¹ ∑ E d_{pq}²`. -/
theorem forest_bias_le {M : ℝ} (hM : T.LossLe B M) (P : Measure Z) [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b) (S : Fin K → Fin B → 𝒲) :
    |∫ x, (T.run S).Vhat x ∂sampleLaw K b P - (T.run S).s2 P| ≤ looFactor b * (T.run S).tableEnergy P :=
  (T.run S).abs_integral_Vhat_sub_s2_le P (fun _ _ _ _ => hM _ _ _ _ _) hK hb

end BaggedLearner
end CVNet
