import Reciprocity.Learner
/-! # The overlap curve is convex, with nonnegative differences of every order

The seed is attached to the scored row, so the curve `ov` of a seeded learner is the overlap curve of a learner without a seed on
pairs (seed, row), and the nonnegativity of all differences at zero applies. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Curve
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n : ℕ}

/-- The learner on pairs (seed, row): the seed of the scored pair is used, the seeds of the training pairs are ignored. -/
noncomputable def seeded (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) : Multiset (𝒰 × Z) → 𝒰 × Z → ℝ :=
  fun S q => gl T P q.1 (S.map Prod.snd) q.2

lemma mp_seeded {ι : Type*} [Fintype ι] :
    MeasurePreserving (fun x : Option ι → 𝒰 × Z => ((fun i => (x (some i)).2), x none)) (Measure.pi fun _ => ν.prod P)
      ((Measure.pi fun _ : ι => P).prod (ν.prod P)) := by
  have h1 := mp_two (ν.prod P) (e₁ := (some : ι → Option ι)) (e₂ := fun _ : Unit => none) (Option.some_injective ι)
    (fun _ _ _ => Subsingleton.elim _ _) (fun i j => by simp)
  have h2 : MeasurePreserving (fun (y : ι → 𝒰 × Z) i => (y i).2) (Measure.pi fun _ => ν.prod P) (Measure.pi fun _ => P) :=
    measurePreserving_pi (fun _ => ν.prod P) (fun _ => P) fun _ => measurePreserving_snd
  exact (h2.prod (mp_point (ν.prod P))).comp h1

lemma seeded_mean (S : Multiset (𝒰 × Z)) : ∫ q, seeded T P S q ∂ν.prod P = 0 := by
  by_cases h : Integrable (seeded T P S) (ν.prod P)
  · rw [integral_prod _ h]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => gl_mean u _)
  · exact integral_undef h

lemma jk_seeded {ι : Type*} (A : Finset ι) (x : Option ι → 𝒰 × Z) :
    PriceOfTable.jk (seeded T P) (ν.prod P) none (A.map .some) x
      = gl T P (x none).1 (A.val.map fun i => (x (some i)).2) (x none).2 := by
  unfold PriceOfTable.jk
  rw [seeded_mean, sub_zero]
  unfold seeded
  rw [Finset.map_val, Multiset.map_map, Multiset.map_map]
  rfl

lemma SqAt.seeded (h : SqAt T P ν n) : PriceOfTable.SqInt (seeded T P) (ν.prod P) n := by
  have e : PriceOfTable.jk (Reciprocity.seeded T P) (ν.prod P) none (PriceOfTable.stdA n)
      = (fun q : (Fin n → Z) × (𝒰 × Z) => gl T P q.2.1 ((univ : Finset (Fin n)).val.map q.1) q.2.2)
        ∘ (fun x : Option (Fin n) → 𝒰 × Z => ((fun i => (x (some i)).2), x none)) := funext fun x => jk_seeded univ x
  obtain ⟨t1, t2⟩ := h.train (univ : Finset (Fin n)) (by simp)
  exact ⟨by rw [e]; exact t1.comp (mp_seeded (P := P) (ν := ν)).measurable, by rw [e]; exact t2.comp_measurePreserving mp_seeded⟩

/-- Two sets of `n` rows with `c` common rows. -/
lemma exists_sets {c : ℕ} (hc : c ≤ n) :
    ∃ A A' : Finset (Fin n ⊕ Fin n), A.card = n ∧ A'.card = n ∧ (A ∩ A').card = c := by
  let A : Finset (Fin n ⊕ Fin n) := univ.map .inl
  let A₂ : Finset (Fin n ⊕ Fin n) := univ.map .inr
  have hA : A.card = n := by simp [A]
  have hA₂ : A₂.card = n := by simp [A₂]
  obtain ⟨B, hB, cB⟩ := Finset.exists_subset_card_eq (s := A) (n := c) (by rw [hA]; exact hc)
  obtain ⟨B', hB', cB'⟩ := Finset.exists_subset_card_eq (s := A₂) (n := n - c) (by rw [hA₂]; exact Nat.sub_le _ _)
  have dA : Disjoint A A₂ := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 h1
    obtain ⟨j, -, h3⟩ := Finset.mem_map.1 h2
    exact Sum.inr_ne_inl h3
  refine ⟨A, B ∪ B', hA, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hB (Finset.disjoint_of_subset_right hB' dA)), cB, cB']
    omega
  · have e : A ∩ (B ∪ B') = B := by
      rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.2 hB,
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_right hB' dA), Finset.union_empty]
    rw [e, cB]

/-- The curve of the seeded learner. -/
theorem Gam_eq_ov (h : SqAt T P ν n) {c : ℕ} (hc : c ≤ n) :
    PriceOfTable.Gam (seeded T P) (ν.prod P) n c = ov T P ν n c := by
  classical
  obtain ⟨A, A', hA, hA', hi⟩ := exists_sets hc
  have key := PriceOfTable.overlap_eq h.seeded (t := (none : Option (Fin n ⊕ Fin n))) (A := A.map .some)
    (A' := A'.map .some) (by simp) (by simp) (by rw [Finset.card_map, hA]) (by rw [Finset.card_map, hA']) (m := c)
    (by rw [← Finset.map_inter, Finset.card_map, hi])
  rw [← key, ← ov_sets h hA hA' hi, ← Ladder.mp_integral mp_seeded
    (Ladder.int_mul (h.train A hA).2 (h.train _ hA').2).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [jk_seeded])

/-- The `k`-th difference of the curve at zero. -/
noncomputable def coef (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (ν : Measure 𝒰) (n k : ℕ) : ℝ :=
  (fwdDiff (1 : ℕ))^[k] (PriceOfTable.Gam (seeded T P) (ν.prod P) n) 0

theorem coef_nonneg (h : SqAt T P ν n) {k : ℕ} (hk : k ≤ n) : 0 ≤ coef T P ν n k := by
  unfold coef
  rw [PriceOfTable.fwdDiff_zero_eq]
  exact PriceOfTable.diff_nonneg h.seeded hk

/-- The curve is a combination of binomial coefficients with nonnegative weights. -/
theorem ov_eq_sum (h : SqAt T P ν n) {c : ℕ} (hc : c ≤ n) :
    ov T P ν n c = ∑ k ∈ range (n + 1), (c.choose k : ℝ) * coef T P ν n k := by
  have e := shift_eq_sum_fwdDiff_iter 1 (PriceOfTable.Gam (seeded T P) (ν.prod P) n) c 0
  rw [zero_add, smul_eq_mul, mul_one] at e
  rw [← Gam_eq_ov h hc, e]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
  rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.not.1 hk; omega), Nat.cast_zero, zero_mul]

/-- One increment of the curve. -/
lemma ov_step (h : SqAt T P ν n) {c : ℕ} (hc : c + 1 ≤ n) :
    ov T P ν n (c + 1) - ov T P ν n c = ∑ k ∈ range n, (c.choose k : ℝ) * coef T P ν n (k + 1) := by
  rw [ov_eq_sum h hc, ov_eq_sum h (by omega), ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, sub_self, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.choose_succ_succ]; push_cast; ring

/-- The increments of the curve do not decrease. -/
theorem ov_convex (h : SqAt T P ν n) {c c' : ℕ} (hcc : c ≤ c') (hc : c' + 1 ≤ n) :
    ov T P ν n (c + 1) - ov T P ν n c ≤ ov T P ν n (c' + 1) - ov T P ν n c' := by
  rw [ov_step h hc, ov_step h (by omega)]
  exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k hcc)
    (coef_nonneg h (by have := Finset.mem_range.1 hk; omega))

/-- One increment at `m` is at most the mean increment over any later stretch of the curve. -/
theorem ov_chord (h : SqAt T P ν n) {m a k : ℕ} (hma : m ≤ a) (hk : a + k ≤ n) :
    k * (ov T P ν n (m + 1) - ov T P ν n m) ≤ ov T P ν n (a + k) - ov T P ν n a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := ov_convex h (c := m) (c' := a + k) (by omega) (by omega)
    push_cast
    rw [← add_assoc]
    linarith

end Curve

end Reciprocity
