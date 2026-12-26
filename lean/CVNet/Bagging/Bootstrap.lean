import CVNet.Bagging.SmoothScore
/-! # Bootstrap draws

A tree of fold `k` draws `m` positions out of the `L = (K - 1) b` positions of its training set, uniformly and with replacement: all `L ^ m` lists of draws are equally likely (`drawLaw`). It is then grown
from the drawn points, repetitions included, by any measurable rule with its own independent randomness (`bootstrapForest`). Every training point is avoided with probability
`p₁ = ((L - 1) / L) ^ m` and every pair with probability `p₂ = ((L - 2) / L) ^ m ≤ p₁²` (`bootstrap_avoidLaw`); for `m ≤ L`, in particular for the usual `m = L`, `p₁ ≥ 1/4`. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

/-- The uniform law on the lists of `m` draws with replacement from `L` positions. -/
noncomputable def drawLaw (m L : ℕ) : Measure (Fin m → Fin L) := uniformOn Set.univ

instance (m L : ℕ) [NeZero L] : IsProbabilityMeasure (drawLaw m L) := by
  have : Nonempty (Fin L) := ⟨0⟩
  unfold drawLaw
  infer_instance

/-- The probability that all `m` draws fall into a set `S` of positions is `(|S| / L) ^ m`. -/
theorem drawLaw_real_forall {m L : ℕ} (S : Finset (Fin L)) : (drawLaw m L).real {D | ∀ i, D i ∈ S} = ((S.card : ℝ) / L) ^ m := by
  have e : {D : Fin m → Fin L | ∀ i, D i ∈ S} = ((Fintype.piFinset fun _ : Fin m => S : Finset (Fin m → Fin L)) : Set (Fin m → Fin L)) := by
    ext D; simp
  unfold drawLaw
  rw [measureReal_def, uniformOn_univ, e, Measure.count_apply_finset, Fintype.card_piFinset_const, ENNReal.toReal_div]
  simp [div_pow]

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {𝒰 : Type w} [MeasurableSpace 𝒰] {ι : Type v}

/-- A rule for growing a tree from `m` drawn points out of `L`. `rule u D z ζ` is the output at the query `ζ` of the tree with own randomness `u`, drawn positions `D` and drawn points
`z 0, …, z (m-1)`; only joint measurability is assumed. `noTree` is the prediction of the empty forest and `score` the evaluation loss. -/
structure TreeSpec (Z : Type u) [MeasurableSpace Z] (𝒰 : Type w) [MeasurableSpace 𝒰] (ι : Type v) (m L : ℕ) where
  rule : 𝒰 → (Fin m → Fin L) → (Fin m → Z) → Z → ι → ℝ
  noTree : Z → ι → ℝ
  score : Z → (ι → ℝ) → ℝ
  meas_rule : Measurable fun q : (𝒰 × (Fin m → Fin L)) × ((Fin m → Z) × Z) => rule q.1.1 q.1.2 q.2.1 q.2.2
  meas_noTree : Measurable noTree
  meas_score : Measurable fun q : Z × (ι → ℝ) => score q.1 q.2

/-- An enumeration of the training points of every fold: the order in which they are stored. -/
abbrev TrainOrder (K b : ℕ) := ∀ k : Fin K, Fin ((K - 1) * b) ≃ {p : Pt K b // p.1 ≠ k}

/-- **The random forest with bootstrap draws.** The seed of a tree is the pair of its draws `D` and its own randomness `u`; the tree of fold `k` is grown from the training points at the
positions `D 0, …, D (m-1)`, and its bag is the set of these points. -/
noncomputable def bootstrapForest {m : ℕ} (R : TreeSpec Z 𝒰 ι m ((K - 1) * b)) (o : TrainOrder K b) : BaggedLearner Z K b ((Fin m → Fin ((K - 1) * b)) × 𝒰) ι where
  bag k w := univ.image fun i => (o k (w.1 i)).1
  grow k w x ζ := R.rule w.2 w.1 (fun i => x (o k (w.1 i)).1) ζ
  noTree := R.noTree
  score := R.score
  bag_train k w p hp := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
    exact (o k (w.1 i)).2
  reads k w x x' h := by
    have e : (fun i => x (o k (w.1 i)).1) = fun i => x' (o k (w.1 i)).1 := funext fun i => h _ (Finset.mem_image_of_mem _ (mem_univ i))
    rw [e]
  meas_bag k p := by
    have h : MeasurableSet {D : Fin m → Fin ((K - 1) * b) | p ∈ univ.image fun i => (o k (D i)).1} := MeasurableSet.of_discrete
    exact h.preimage measurable_fst
  meas_grow k := by
    refine R.meas_rule.comp (Measurable.prodMk ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))
      (Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) (measurable_snd.comp measurable_snd)))
    have h1 : Measurable fun q : Fin ((K - 1) * b) × (Pt K b → Z) => q.2 (o k q.1).1 :=
      measurable_from_prod_countable_right fun j => measurable_pi_apply (o k j).1
    have h2 : Measurable fun q : ((Fin m → Fin ((K - 1) * b)) × 𝒰) × ((Pt K b → Z) × Z) => (q.1.1 i, q.2.1) :=
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp measurable_snd)
    exact h1.comp h2
  meas_noTree := R.meas_noTree
  meas_score := R.meas_score

/-- The law of the seed of a tree: uniform draws and independent own randomness. The same in every fold. -/
noncomputable def treeLaw (K b m : ℕ) (νU : Measure 𝒰) : Fin K → Measure ((Fin m → Fin ((K - 1) * b)) × 𝒰) := fun _ => (drawLaw m ((K - 1) * b)).prod νU

theorem numTrain_ge {K b : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) : 2 ≤ (K - 1) * b := by
  calc 2 = 1 * 2 := rfl
    _ ≤ (K - 1) * b := Nat.mul_le_mul (by omega) hb

theorem treeLaw_isProbability (hK : 2 ≤ K) (hb : 2 ≤ b) (m : ℕ) (νU : Measure 𝒰) [IsProbabilityMeasure νU] (k : Fin K) : IsProbabilityMeasure (treeLaw K b m νU k) := by
  have : NeZero ((K - 1) * b) := ⟨by have := numTrain_ge hK hb; omega⟩
  unfold treeLaw
  infer_instance

/-- **Avoidance probabilities from the law of the draws.** `ρ` is any law on the lists of `m` positions under which every position is missed with probability `p₁` and every pair of positions with
probability `p₂ ≤ p₁²`; the own randomness of the tree is independent of the draws. -/
theorem avoidLaw_of_draws {m : ℕ} (R : TreeSpec Z 𝒰 ι m ((K - 1) * b)) (o : TrainOrder K b) (ρ : Measure (Fin m → Fin ((K - 1) * b))) [IsProbabilityMeasure ρ]
    (νU : Measure 𝒰) [IsProbabilityMeasure νU] {p₁ p₂ : ℝ} (h1 : ∀ j, ρ.real {D | ∀ i, D i ∈ univ.erase j} = p₁)
    (h2 : ∀ i j, i ≠ j → ρ.real {D | ∀ t, D t ∈ (univ.erase i).erase j} = p₂) (pos : 0 < p₁) (neg : p₂ ≤ p₁ ^ 2) :
    (bootstrapForest R o).AvoidLaw (fun _ : Fin K => ρ.prod νU) p₁ p₂ := by
  -- a statement about the draws alone
  have red : ∀ E : Set (Fin m → Fin ((K - 1) * b)), (ρ.prod νU).real {w | w.1 ∈ E} = ρ.real E := fun E => by
    have e : {w : (Fin m → Fin ((K - 1) * b)) × 𝒰 | w.1 ∈ E} = E ×ˢ (Set.univ : Set 𝒰) := by ext w; simp
    rw [e, measureReal_prod_prod]
    simp
  refine ⟨fun k j hj => ?_, fun k i j hi hj hij => ?_, pos, neg⟩
  · have e : {w : (Fin m → Fin ((K - 1) * b)) × 𝒰 | j ∉ (bootstrapForest R o).bag k w} = {w | w.1 ∈ {D : Fin m → Fin ((K - 1) * b) | ∀ i, D i ∈ univ.erase ((o k).symm ⟨j, hj⟩)}} := by
      ext w
      simp only [bootstrapForest, Set.mem_ofPred_eq, Finset.mem_image, mem_univ, true_and, not_exists, Finset.mem_erase, and_true]
      refine forall_congr' fun i => not_congr ?_
      rw [Equiv.eq_symm_apply, Subtype.ext_iff]
    rw [e, red, h1]
  · have e : {w : (Fin m → Fin ((K - 1) * b)) × 𝒰 | i ∉ (bootstrapForest R o).bag k w ∧ j ∉ (bootstrapForest R o).bag k w}
        = {w | w.1 ∈ {D : Fin m → Fin ((K - 1) * b) | ∀ t, D t ∈ (univ.erase ((o k).symm ⟨i, hi⟩)).erase ((o k).symm ⟨j, hj⟩)}} := by
      ext w
      simp only [bootstrapForest, Set.mem_ofPred_eq, Finset.mem_image, mem_univ, true_and, not_exists, Finset.mem_erase, and_true]
      rw [← forall_and]
      refine forall_congr' fun t => ?_
      rw [and_comm]
      refine and_congr (not_congr ?_) (not_congr ?_) <;> rw [Equiv.eq_symm_apply, Subtype.ext_iff]
    rw [e, red, h2]
    intro h
    exact hij (congrArg Subtype.val ((o k).symm.injective h))

/-- **Avoidance probabilities of the bootstrap.** -/
theorem bootstrap_avoidLaw {m : ℕ} (R : TreeSpec Z 𝒰 ι m ((K - 1) * b)) (o : TrainOrder K b) (hK : 2 ≤ K) (hb : 2 ≤ b) (νU : Measure 𝒰) [IsProbabilityMeasure νU] :
    (bootstrapForest R o).AvoidLaw (treeLaw K b m νU) ((((((K - 1) * b : ℕ) : ℝ) - 1) / ((K - 1) * b : ℕ)) ^ m) ((((((K - 1) * b : ℕ) : ℝ) - 2) / ((K - 1) * b : ℕ)) ^ m) := by
  have hL := numTrain_ge hK hb
  have hLr : (2 : ℝ) ≤ ((K - 1) * b : ℕ) := by exact_mod_cast hL
  have : NeZero ((K - 1) * b) := ⟨by omega⟩
  refine avoidLaw_of_draws R o (drawLaw m ((K - 1) * b)) νU (fun j => ?_) (fun i j hij => ?_) (pow_pos (div_pos (by linarith) (by linarith)) m) ?_
  · rw [drawLaw_real_forall, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
  · rw [drawLaw_real_forall, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, mem_univ _⟩), Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    congr 2
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    norm_num
  · generalize (((K - 1) * b : ℕ) : ℝ) = L at hLr
    rw [← pow_mul, mul_comm m 2, pow_mul]
    refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ m
    rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith

end

/-- `(1 - 1/L)^m ≥ 1/4` for `m ≤ L` draws, `L ≥ 2`. -/
theorem quarter_le_avoid {m L : ℕ} (hL : 2 ≤ L) (hm : m ≤ L) : (1 / 4 : ℝ) ≤ (((L : ℝ) - 1) / L) ^ m := by
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h0 : (0 : ℝ) ≤ ((L : ℝ) - 1) / L := div_nonneg (by linarith) (by linarith)
  have h1 : ((L : ℝ) - 1) / L ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine le_trans ?_ (pow_le_pow_of_le_one h0 h1 hm)
  have h2 : (1 / 2 : ℝ) ≤ (((L : ℝ) - 1) / L) ^ ((L : ℝ) / 2) := by
    have h3 := one_add_mul_self_le_rpow_one_add (s := -(1 / (L : ℝ))) (p := (L : ℝ) / 2) (by
      rw [neg_le_neg_iff, div_le_one (by linarith)]; linarith) (by linarith)
    have e1 : 1 + (L : ℝ) / 2 * -(1 / (L : ℝ)) = 1 / 2 := by field_simp; norm_num
    have e2 : 1 + -(1 / (L : ℝ)) = ((L : ℝ) - 1) / L := by field_simp; ring
    rwa [e1, e2] at h3
  have h4 : (((L : ℝ) - 1) / L) ^ L = ((((L : ℝ) - 1) / L) ^ ((L : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    congr 1
    push_cast
    ring
  rw [h4]
  calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 2

end CVNet
