import CVNet.Bagging.RandomForest
/-! # Draws without replacement

A tree of fold `k` draws `m` distinct positions out of the `L = (K - 1) b` positions of its training set; all lists of `m` distinct positions are equally likely (`distinctLaw`). Everything else is as for the
bootstrap. A training point is avoided with probability `p₁ = 1 - m / L` and a pair with probability `p₂ = (1 - m / L)(1 - m / (L - 1)) ≤ p₁²` (`distinct_avoidLaw`). For `m ≤ 3L/4` the bias of `V̂` obeys
the bounds of the bootstrap with the same constant (`subsampled_forest_bias_sqrt`); subsamples of half the training set are included. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

/-- The uniform law on the lists of `m` distinct positions out of `L`. -/
noncomputable def distinctLaw (m L : ℕ) : Measure (Fin m → Fin L) := uniformOn {D | Function.Injective D}

theorem distinctLaw_isProbability {m L : ℕ} (hm : m ≤ L) : IsProbabilityMeasure (distinctLaw m L) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨Fin.castLE hm, Fin.castLE_injective hm⟩

/-- The number of lists of `m` distinct members of `S`. -/
theorem card_injective_into {m L : ℕ} (S : Finset (Fin L)) : (univ.filter fun D : Fin m → Fin L => Function.Injective D ∧ ∀ i, D i ∈ S).card = S.card.descFactorial m := by
  have e : (univ.filter fun D : Fin m → Fin L => Function.Injective D ∧ ∀ i, D i ∈ S)
      = (univ : Finset (Fin m ↪ {x // x ∈ S})).map ⟨fun e i => (e i).1, fun e e' h => by ext i; exact congrArg Fin.val (congrFun h i)⟩ := by
    ext D
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun i => ⟨D i, h2 i⟩, fun i j hij => h1 (Subtype.ext_iff.1 hij)⟩, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨fun i j hij => e.injective (Subtype.ext hij), fun i => (e i).2⟩
  rw [e, Finset.card_map, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

theorem distinctLaw_real_forall {m L : ℕ} (S : Finset (Fin L)) : (distinctLaw m L).real {D | ∀ i, D i ∈ S} = (S.card.descFactorial m : ℝ) / (L.descFactorial m : ℝ) := by
  have e1 : {D : Fin m → Fin L | Function.Injective D} = ((univ.filter fun D : Fin m → Fin L => Function.Injective D ∧ ∀ i, D i ∈ (univ : Finset (Fin L)) : Finset (Fin m → Fin L)) : Set (Fin m → Fin L)) := by
    ext D; simp
  have e2 : {D : Fin m → Fin L | Function.Injective D} ∩ {D | ∀ i, D i ∈ S} = ((univ.filter fun D : Fin m → Fin L => Function.Injective D ∧ ∀ i, D i ∈ S : Finset (Fin m → Fin L)) : Set (Fin m → Fin L)) := by
    ext D; simp
  unfold distinctLaw uniformOn
  rw [measureReal_def, cond_apply (Set.toFinite _).measurableSet, e2, e1, Measure.count_apply_finset, Measure.count_apply_finset, card_injective_into, card_injective_into,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

/-- One position fewer: `(n)_m / (n+1)_m = 1 - m/(n+1)`. -/
theorem descFactorial_ratio {n m : ℕ} (hm : m ≤ n + 1) : (n.descFactorial m : ℝ) / ((n + 1).descFactorial m : ℝ) = 1 - m / ((n : ℝ) + 1) := by
  have h0 : ((n + 1).descFactorial m : ℝ) ≠ 0 := by
    exact_mod_cast fun h => absurd (Nat.descFactorial_eq_zero_iff_lt.1 h) (by omega)
  have h1 : ((n + 1 - m : ℕ) : ℝ) * ((n + 1).descFactorial m : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.descFactorial m : ℝ) := by exact_mod_cast Nat.succ_descFactorial n m
  rw [Nat.cast_sub hm] at h1
  push_cast at h1
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  linarith

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {𝒰 : Type w} [MeasurableSpace 𝒰] {ι : Type v} {m B : ℕ}

/-- The law of the seed of a tree: draws without replacement and independent own randomness. -/
noncomputable def distinctTreeLaw (K b m : ℕ) (νU : Measure 𝒰) : Fin K → Measure ((Fin m → Fin ((K - 1) * b)) × 𝒰) := fun _ => (distinctLaw m ((K - 1) * b)).prod νU

/-- **Avoidance probabilities of draws without replacement.** -/
theorem distinct_avoidLaw (R : TreeSpec Z 𝒰 ι m ((K - 1) * b)) (o : TrainOrder K b) (hK : 2 ≤ K) (hb : 2 ≤ b) (hm : m < (K - 1) * b) (νU : Measure 𝒰) [IsProbabilityMeasure νU] :
    (bootstrapForest R o).AvoidLaw (distinctTreeLaw K b m νU) (1 - m / (((K - 1) * b : ℕ) : ℝ)) ((1 - m / ((((K - 1) * b : ℕ) : ℝ) - 1)) * (1 - m / (((K - 1) * b : ℕ) : ℝ))) := by
  have hL := numTrain_ge hK hb
  have := distinctLaw_isProbability hm.le
  obtain ⟨n, hn⟩ : ∃ n, (K - 1) * b = n + 2 := ⟨(K - 1) * b - 2, by omega⟩
  have hLn : (((K - 1) * b : ℕ) : ℝ) = (n : ℝ) + 2 := by rw [hn]; push_cast; ring
  have hmr : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ n + 1)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have r1 : ((n + 1).descFactorial m : ℝ) / ((n + 2).descFactorial m : ℝ) = 1 - m / ((n : ℝ) + 2) := by
    have := descFactorial_ratio (n := n + 1) (m := m) (by omega)
    rw [this]; push_cast; ring
  have r2 : (n.descFactorial m : ℝ) / ((n + 1).descFactorial m : ℝ) = 1 - m / ((n : ℝ) + 1) := descFactorial_ratio (by omega)
  have r0 : ((n + 1).descFactorial m : ℝ) ≠ 0 := by exact_mod_cast fun h => absurd (Nat.descFactorial_eq_zero_iff_lt.1 h) (by omega)
  refine avoidLaw_of_draws R o (distinctLaw m ((K - 1) * b)) νU (fun j => ?_) (fun i j hij => ?_) ?_ ?_
  · rw [distinctLaw_real_forall, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, hLn, ← r1, hn]
    rfl
  · rw [distinctLaw_real_forall, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, mem_univ _⟩), Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, hLn,
      show (n : ℝ) + 2 - 1 = n + 1 by ring, ← r1, ← r2, hn, div_mul_div_cancel₀ r0]
    rfl
  · rw [hLn, sub_pos, div_lt_one (by positivity)]
    linarith
  · rw [hLn, pow_two]
    have h1 : 0 ≤ 1 - (m : ℝ) / ((n : ℝ) + 2) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
    refine mul_le_mul_of_nonneg_right ?_ h1
    have h2 : (m : ℝ) / ((n : ℝ) + 2) ≤ m / ((n : ℝ) + 2 - 1) := div_le_div_of_nonneg_left hm0 (by linarith) (by linarith)
    linarith

/-- **Forests on subsamples drawn without replacement**, at most three quarters of the training set each: with `B ≥ √n` trees per fold, `|E V̂ - s²| ≤ C / √n` with the constant of the bootstrap. -/
theorem subsampled_forest_bias_sqrt [Fintype ι] [Nonempty ι] (R : TreeSpec Z 𝒰 ι m ((K - 1) * b)) (o : TrainOrder K b) {lo hi G₁ G₂ M : ℝ}
    (hrule : ∀ u D z ζ a, R.rule u D z ζ a ∈ Set.Icc lo hi) (hno : ∀ ζ a, R.noTree ζ a ∈ Set.Icc lo hi)
    (hs : SmoothScore R.score lo hi G₁ G₂) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) (hM : ∀ ζ v, (∀ a, v a ∈ Set.Icc lo hi) → |R.score ζ v| ≤ M)
    (νU : Measure 𝒰) [IsProbabilityMeasure νU] (P : Measure Z) [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b) (hm : 4 * m ≤ 3 * ((K - 1) * b)) (hB : √((K : ℝ) * b) ≤ B) :
    |(bootstrapForest R o).meanVhat (distinctTreeLaw K b m νU) P B - (bootstrapForest R o).forestS2 (distinctTreeLaw K b m νU) P B|
      ≤ forestConst K (Fintype.card ι) (hi - lo) G₁ G₂ / √((K : ℝ) * b) := by
  have hL := numTrain_ge hK hb
  have := distinctLaw_isProbability (m := m) (L := (K - 1) * b) (by omega)
  have : ∀ k : Fin K, IsProbabilityMeasure (distinctTreeLaw K b m νU k) := fun k => by unfold distinctTreeLaw; infer_instance
  have hLr : (0 : ℝ) < (((K - 1) * b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (K - 1) * b)
  have h4 : (1 / 4 : ℝ) ≤ 1 - m / (((K - 1) * b : ℕ) : ℝ) := by
    have h5 : (4 : ℝ) * m ≤ 3 * (((K - 1) * b : ℕ) : ℝ) := by exact_mod_cast hm
    have h6 : (m : ℝ) / (((K - 1) * b : ℕ) : ℝ) ≤ 3 / 4 := by rw [div_le_iff₀ hLr]; linarith
    linarith
  exact (bootstrapForest R o).forest_rate_sqrt ⟨fun _ _ _ _ _ => hrule _ _ _ _ _, hno⟩ hs hG₁ hG₂ hM (distinctTreeLaw K b m νU) (distinct_avoidLaw R o hK hb (by omega) νU) h4 P hK hb hB

end
end CVNet
