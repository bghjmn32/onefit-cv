import Mathlib
/-! # 0–1 losses: the table carries only the `K` error counts

For 0–1 losses the reduction needs neither Gaussian rows nor second moments: it holds for every
learner whose training does not depend on the order of the rows inside a fold, for every row law.
`invariant_shuffle`: if the joint law of `K` binary strings and a statistic is unchanged by
permuting each string separately, it is recovered from (counts, statistic) by writing
`count` ones followed by zeros and shuffling with fresh uniform permutations. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace CVTable

variable {K b : ℕ}

instance : MeasurableSpace (Equiv.Perm (Fin b)) := ⊤
instance : MeasurableSingletonClass (Equiv.Perm (Fin b)) := ⟨fun _ => trivial⟩
instance : DiscreteMeasurableSpace (Equiv.Perm (Fin b)) := ⟨fun _ => trivial⟩

/-- Uniform law on the permutations of the `b` rows of a fold. -/
def unif (b : ℕ) : Measure (Equiv.Perm (Fin b)) :=
  (Fintype.card (Equiv.Perm (Fin b)) : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure (unif b) := by
  constructor
  unfold unif
  have h : (Fintype.card (Equiv.Perm (Fin b)) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ, Set.encard_univ,
    ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _)

lemma unif_mul_left (τ : Equiv.Perm (Fin b)) (A : Set (Equiv.Perm (Fin b))) :
    unif b ((fun σ => τ * σ) ⁻¹' A) = unif b A := by
  unfold unif
  rw [smul_apply, smul_apply, Measure.count_apply MeasurableSet.of_discrete,
    Measure.count_apply MeasurableSet.of_discrete]
  congr 2
  exact Set.encard_preimage_of_bijective (Group.mulLeft_bijective τ) A

/-- Number of errors. -/
def count (e : Fin b → Bool) : ℕ := Fintype.card {i // e i = true}

/-- The string with `n` ones followed by zeros. -/
def canon (b n : ℕ) : Fin b → Bool := fun i => decide (i.val < n)

lemma exists_perm (e : Fin b → Bool) : ∃ τ : Equiv.Perm (Fin b), ∀ i, e i = canon b (count e) (τ i) := by
  classical
  have hle : count e ≤ b := by
    unfold count
    simpa using Fintype.card_subtype_le fun i => e i = true
  have hcard : Fintype.card {i // e i = true} = Fintype.card {i : Fin b // i.val < count e} := by
    have h : Fintype.card {i : Fin b // i.val < count e} = count e := by
      rw [Fintype.card_subtype]
      have h2 : (Finset.univ.filter fun i : Fin b => i.val < count e).card = count e := by
        have := Fin.card_filter_val_lt (n := b) (m := count e)
        simpa [min_eq_right hle, min_eq_left hle] using this
      exact h2
    rw [h]; rfl
  obtain ⟨f⟩ := Fintype.card_eq.mp hcard
  refine ⟨f.extendSubtype, fun i => ?_⟩
  unfold canon
  by_cases hi : e i = true
  · have := f.extendSubtype_mem i hi
    simp [hi, this]
  · have := f.extendSubtype_not_mem i hi
    simp only [Bool.not_eq_true] at hi
    simp [hi, this]

/-- Shuffling a string = shuffling the canonical string with the same number of ones. -/
lemma shuffle_law (e : Fin b → Bool) :
    (unif b).map (fun σ i => e (σ i)) = (unif b).map (fun σ i => canon b (count e) (σ i)) := by
  obtain ⟨τ, hτ⟩ := exists_perm e
  ext A hA
  rw [Measure.map_apply (Measurable.of_discrete) hA, Measure.map_apply (Measurable.of_discrete) hA]
  have h : (fun (σ : Equiv.Perm (Fin b)) i => e (σ i)) ⁻¹' A
      = (fun σ => τ * σ) ⁻¹' ((fun (σ : Equiv.Perm (Fin b)) i => canon b (count e) (σ i)) ⁻¹' A) := by
    ext σ
    simp only [Set.mem_preimage]
    have : (fun i => e (σ i)) = fun i => canon b (count e) ((τ * σ) i) := by
      funext i; exact hτ (σ i)
    rw [this]
  rw [h, unif_mul_left]

/-- **Exchangeability within folds gives reshuffling from the counts.** -/
theorem invariant_shuffle {T : Type*} [MeasurableSpace T]
    (ρ : Measure ((Fin K → Fin b → Bool) × T)) [IsProbabilityMeasure ρ]
    (hρ : ∀ σ : Fin K → Equiv.Perm (Fin b),
      ρ.map (fun q => (fun k i => q.1 k (σ k i), q.2)) = ρ) :
    (ρ.prod (Measure.pi fun _ : Fin K => unif b)).map
      (fun r => (fun k i => canon b (count (r.1.1 k)) (r.2 k i), r.1.2)) = ρ := by
  have hdisc : ∀ g : (Fin K → Fin b → Bool) × (Fin K → Equiv.Perm (Fin b)) → Fin K → Fin b → Bool,
      Measurable fun r : ((Fin K → Fin b → Bool) × T) × (Fin K → Equiv.Perm (Fin b)) =>
        ((g (r.1.1, r.2), r.1.2) : (Fin K → Fin b → Bool) × T) := by
    intro g
    have hg : Measurable g := measurable_from_prod_countable_right fun σ => measurable_of_finite _
    exact (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have hΦ := hdisc fun p k i => canon b (count (p.1 k)) (p.2 k i)
  have hΨ := hdisc fun p k i => p.1 k (p.2 k i)
  ext A hA
  rw [Measure.map_apply hΦ hA, Measure.prod_apply (hΦ hA)]
  have key : ∀ q : (Fin K → Fin b → Bool) × T,
      (Measure.pi fun _ : Fin K => unif b) (Prod.mk q ⁻¹'
        ((fun r : ((Fin K → Fin b → Bool) × T) × (Fin K → Equiv.Perm (Fin b)) =>
          ((fun k i => canon b (count (r.1.1 k)) (r.2 k i), r.1.2) :
            (Fin K → Fin b → Bool) × T)) ⁻¹' A))
      = (Measure.pi fun _ : Fin K => unif b) (Prod.mk q ⁻¹'
        ((fun r : ((Fin K → Fin b → Bool) × T) × (Fin K → Equiv.Perm (Fin b)) =>
          ((fun k i => r.1.1 k (r.2 k i), r.1.2) : (Fin K → Fin b → Bool) × T)) ⁻¹' A)) := by
    intro q
    have h3 : (Measure.pi fun _ : Fin K => unif b).map (fun σ k i => q.1 k (σ k i))
        = (Measure.pi fun _ : Fin K => unif b).map
          (fun σ k i => canon b (count (q.1 k)) (σ k i)) := by
      have ha := Measure.pi_map_pi (μ := fun _ : Fin K => unif b)
        (f := fun k (σ : Equiv.Perm (Fin b)) i => q.1 k (σ i))
        (fun k => Measurable.of_discrete.aemeasurable)
      have hb := Measure.pi_map_pi (μ := fun _ : Fin K => unif b)
        (f := fun k (σ : Equiv.Perm (Fin b)) i => canon b (count (q.1 k)) (σ i))
        (fun k => Measurable.of_discrete.aemeasurable)
      rw [ha, hb]
      congr 1
      funext k
      exact shuffle_law (q.1 k)
    have hA' : MeasurableSet ((fun e : Fin K → Fin b → Bool => (e, q.2)) ⁻¹' A) :=
      (measurable_id.prodMk measurable_const) hA
    have h4 := congrArg (fun μ => μ ((fun e : Fin K → Fin b → Bool => (e, q.2)) ⁻¹' A)) h3
    beta_reduce at h4
    rw [Measure.map_apply (measurable_of_finite _) hA',
      Measure.map_apply (measurable_of_finite _) hA'] at h4
    exact h4.symm
  simp_rw [key]
  rw [← Measure.prod_apply (hΨ hA), Measure.prod_apply_symm (hΨ hA)]
  have h5 : ∀ σ : Fin K → Equiv.Perm (Fin b), ρ ((fun q => (q, σ)) ⁻¹'
      ((fun r : ((Fin K → Fin b → Bool) × T) × (Fin K → Equiv.Perm (Fin b)) =>
          ((fun k i => r.1.1 k (r.2 k i), r.1.2) : (Fin K → Fin b → Bool) × T)) ⁻¹' A)) = ρ A := by
    intro σ
    have hm : Measurable fun q : (Fin K → Fin b → Bool) × T =>
        ((fun k i => q.1 k (σ k i), q.2) : (Fin K → Fin b → Bool) × T) :=
      hΨ.comp (measurable_id.prodMk measurable_const)
    conv_rhs => rw [← hρ σ, Measure.map_apply hm hA]
    rfl
  simp [h5]

end CVTable
