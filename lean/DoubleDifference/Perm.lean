import Reciprocity.Pair
import DoubleDifference.Unseen
/-! # Relabelling the rows

For a learner that is symmetric in its training rows, the mean product of two losses or risks does not change when the rows are
relabelled. So it only depends on the sizes of the two training sets, on the number of shared rows and on the position of the scored rows. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl)

namespace DoubleDifference

section Sets
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two pairs of sets with the same sizes and the same size of the intersection differ by a relabelling. -/
lemma exists_perm {A A' B B' : Finset ι} (h1 : A.card = B.card) (h2 : A'.card = B'.card) (h3 : (A ∩ A').card = (B ∩ B').card) :
    ∃ σ : Equiv.Perm ι, A.map σ.toEmbedding = B ∧ A'.map σ.toEmbedding = B' := by
  have key : ∀ y : Bool × Bool, Fintype.card {k // (decide (k ∈ A), decide (k ∈ A')) = y}
      ≤ Fintype.card {k // (decide (k ∈ B), decide (k ∈ B')) = y} := by
    have a1 := Finset.card_sdiff_add_card_inter A A'
    have a2 := Finset.card_sdiff_add_card_inter A' A
    have b1 := Finset.card_sdiff_add_card_inter B B'
    have b2 := Finset.card_sdiff_add_card_inter B' B
    have a3 := Finset.card_union_add_card_inter A A'
    have b3 := Finset.card_union_add_card_inter B B'
    have a4 := Finset.card_compl_add_card (A ∪ A')
    have b4 := Finset.card_compl_add_card (B ∪ B')
    have a5 := congrArg Finset.card (Finset.inter_comm A A')
    have b5 := congrArg Finset.card (Finset.inter_comm B B')
    rintro ⟨_ | _, _ | _⟩ <;> rw [Fintype.card_subtype, Fintype.card_subtype]
    · have ea : (univ.filter fun k => (decide (k ∈ A), decide (k ∈ A')) = (false, false)) = (A ∪ A')ᶜ := by ext; simp
      have eb : (univ.filter fun k => (decide (k ∈ B), decide (k ∈ B')) = (false, false)) = (B ∪ B')ᶜ := by ext; simp
      rw [ea, eb]; omega
    · have ea : (univ.filter fun k => (decide (k ∈ A), decide (k ∈ A')) = (false, true)) = A' \ A := by ext; simp [and_comm]
      have eb : (univ.filter fun k => (decide (k ∈ B), decide (k ∈ B')) = (false, true)) = B' \ B := by ext; simp [and_comm]
      rw [ea, eb]; omega
    · have ea : (univ.filter fun k => (decide (k ∈ A), decide (k ∈ A')) = (true, false)) = A \ A' := by ext; simp
      have eb : (univ.filter fun k => (decide (k ∈ B), decide (k ∈ B')) = (true, false)) = B \ B' := by ext; simp
      rw [ea, eb]; omega
    · have ea : (univ.filter fun k => (decide (k ∈ A), decide (k ∈ A')) = (true, true)) = A ∩ A' := by ext; simp
      have eb : (univ.filter fun k => (decide (k ∈ B), decide (k ∈ B')) = (true, true)) = B ∩ B' := by ext; simp
      rw [ea, eb]; omega
  obtain ⟨e, he, hl⟩ := PriceOfTable.exists_label_inj (fun k => (decide (k ∈ A), decide (k ∈ A')))
    (fun k => (decide (k ∈ B), decide (k ∈ B'))) key
  have m1 : ∀ k, e k ∈ B ↔ k ∈ A := fun k => by simpa using congrArg Prod.fst (hl k)
  have m2 : ∀ k, e k ∈ B' ↔ k ∈ A' := fun k => by simpa using congrArg Prod.snd (hl k)
  let σ : Equiv.Perm ι := Equiv.ofBijective e (Finite.injective_iff_bijective.1 he)
  refine ⟨σ, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_map, h1])
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hy
    exact (m1 k).2 hk
  · refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_map, h2])
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hy
    exact (m2 k).2 hk

omit [Fintype ι] in
lemma map_swap {B : Finset ι} {i k : ι} (h : i ∈ B ↔ k ∈ B) : B.map (Equiv.swap i k).toEmbedding = B := by
  ext y
  rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h.symm
  · subst h2; exact h
  · rfl

/-- The same with one marked row in the second set but not in the first. -/
lemma exists_perm_row {A A' B B' : Finset ι} {i k : ι} (h1 : A.card = B.card) (h2 : A'.card = B'.card)
    (h3 : (A ∩ A').card = (B ∩ B').card) (hi : i ∉ A) (hi' : i ∈ A') (hk : k ∉ B) (hk' : k ∈ B') :
    ∃ σ : Equiv.Perm ι, A.map σ.toEmbedding = B ∧ A'.map σ.toEmbedding = B' ∧ σ i = k := by
  obtain ⟨σ, s1, s2⟩ := exists_perm h1 h2 h3
  have n1 : σ i ∉ B := fun h => by
    rw [← s1] at h; obtain ⟨y, hy, e⟩ := Finset.mem_map.1 h
    exact hi (σ.injective e ▸ hy)
  have n2 : σ i ∈ B' := s2 ▸ Finset.mem_map_of_mem _ hi'
  refine ⟨σ.trans (Equiv.swap (σ i) k), ?_, ?_, ?_⟩
  · rw [show (σ.trans (Equiv.swap (σ i) k)).toEmbedding = σ.toEmbedding.trans (Equiv.swap (σ i) k).toEmbedding from rfl,
      ← Finset.map_map, s1, map_swap (iff_of_false n1 hk)]
  · rw [show (σ.trans (Equiv.swap (σ i) k)).toEmbedding = σ.toEmbedding.trans (Equiv.swap (σ i) k).toEmbedding from rfl,
      ← Finset.map_map, s2, map_swap (iff_of_true n2 hk')]
  · exact Equiv.swap_apply_left _ _

end Sets

section Risk
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {ι : Type*}

/-- The true risk of the model trained on the rows `A` of the sample. -/
noncomputable def rk (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (A : Finset ι) (ω : (ι → Z) × 𝒰) : ℝ :=
  ∫ ζ, T ω.2 (A.val.map ω.1) ζ ∂P

variable {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  {n c : ℕ} [Fintype ι] [DecidableEq ι] {A A' : Finset ι} {i j : ι}

omit [DecidableEq ι] in
lemma rk_sq (h : SqAt T P ν n) (hA : A.card = n) : MemLp (rk T P A) 2 ((Measure.pi fun _ => P).prod ν) := by
  have mp : MeasurePreserving (fun q : ((ι → Z) × 𝒰) × Z => (q.1.2, (q.1.1 ∘ Reciprocity.enum A hA, q.2)))
      (((Measure.pi fun _ : ι => P).prod ν).prod P) (ν.prod ((Measure.pi fun _ : Fin n => P).prod P)) :=
    ((Reciprocity.mp_left_comm (Measure.pi fun _ : Fin n => P) ν P).comp
      ((PriceOfTable.mp_comp_inj P (Reciprocity.enum_injective A hA)).prod (MeasurePreserving.id (ν.prod P)))).comp
      (measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) ν P)
  have e : rk T P A = fun ω => ∫ ζ, T ω.2 (Reciprocity.rows (ω.1 ∘ Reciprocity.enum A hA)) ζ ∂P := by
    funext ω; rw [Reciprocity.rows_enum]; rfl
  rw [e]
  exact memLp_mean_right (h.sq.comp_measurePreserving mp)

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] [Fintype ι] in
lemma rk_update (hi : i ∉ A) (x : ι → Z) (y : Z) (u : 𝒰) : rk T P A (Function.update x i y, u) = rk T P A (x, u) := by
  unfold rk
  rw [Multiset.map_congr rfl fun k hk => Function.update_of_ne (fun h : k = i => hi (h ▸ hk)) _ _]

omit [MeasurableSpace 𝒰] [Fintype ι] in
lemma held_mean_row (hi : i ∉ A) (x : ι → Z) (u : 𝒰) : ∫ z, held T P A i (Function.update x i z, u) ∂P = 0 := by
  have e : ∀ z, held T P A i (Function.update x i z, u) = gl T P u (A.val.map x) z := fun z =>
    Reciprocity.held_upd_self hi (x, (u, z))
  simp only [e]
  exact Reciprocity.gl_mean _ _

/-- If the scored row is unknown to the other model, the loss at this row is uncorrelated with the risk of the other model. -/
lemma held_rk_zero (h : SqAt T P ν n) (hA : A.card = n) (hA' : A'.card = n) (hi : i ∉ A) (hi' : i ∉ A') :
    ∫ ω, held T P A i ω * rk T P A' ω ∂(Measure.pi fun _ => P).prod ν = 0 :=
  orth_row (h.held hA hi).2 (rk_sq h hA') i (held_mean_row hi) (rk_update hi')

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] in
lemma rk_perm (σ : Equiv.Perm ι) (x : ι → Z) (u : 𝒰) : rk T P A (x ∘ σ, u) = rk T P (A.map σ.toEmbedding) (x, u) := by
  unfold rk
  rw [Finset.map_val, Multiset.map_map]; rfl

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] in
lemma held_perm (σ : Equiv.Perm ι) (x : ι → Z) (u : 𝒰) :
    held T P A i (x ∘ σ, u) = held T P (A.map σ.toEmbedding) (σ i) (x, u) := by
  unfold held
  rw [Finset.map_val, Multiset.map_map]; rfl

omit [DecidableEq ι] in
lemma mp_perm (σ : Equiv.Perm ι) : MeasurePreserving (fun ω : (ι → Z) × 𝒰 => (ω.1 ∘ σ, ω.2)) ((Measure.pi fun _ => P).prod ν)
    ((Measure.pi fun _ => P).prod ν) := (PriceOfTable.mp_comp_inj P σ.injective).prod (MeasurePreserving.id ν)

/-- The mean product of two risks depends on the number of shared training rows. -/
theorem rk_rk_const (h : SqAt T P ν n) (ι : Type*) [Fintype ι] [DecidableEq ι] (c : ℕ) :
    ∃ w : ℝ, ∀ A A' : Finset ι, A.card = n → A'.card = n → (A ∩ A').card = c →
      ∫ ω, rk T P A ω * rk T P A' ω ∂(Measure.pi fun _ => P).prod ν = w := by
  by_cases H : ∃ B B' : Finset ι, B.card = n ∧ B'.card = n ∧ (B ∩ B').card = c
  · obtain ⟨B, B', b1, b2, b3⟩ := H
    refine ⟨∫ ω, rk T P B ω * rk T P B' ω ∂(Measure.pi fun _ => P).prod ν, fun A A' a1 a2 a3 => ?_⟩
    obtain ⟨σ, s1, s2⟩ := exists_perm (a1.trans b1.symm) (a2.trans b2.symm) (a3.trans b3.symm)
    rw [← Ladder.mp_integral (mp_perm σ) (Ladder.int_mul (rk_sq h a1) (rk_sq h a2)).aestronglyMeasurable]
    simp only [rk_perm, s1, s2]
  · exact ⟨0, fun A A' a1 a2 a3 => absurd ⟨A, A', a1, a2, a3⟩ H⟩

/-- The mean product of the centred loss at the row `i` and the risk of a model that was trained on this row depends on the number of
shared training rows. -/
theorem held_rk_const (h : SqAt T P ν n) (ι : Type*) [Fintype ι] [DecidableEq ι] (c : ℕ) :
    ∃ w : ℝ, ∀ (A A' : Finset ι) (i : ι), A.card = n → A'.card = n → (A ∩ A').card = c → i ∉ A → i ∈ A' →
      ∫ ω, held T P A i ω * rk T P A' ω ∂(Measure.pi fun _ => P).prod ν = w := by
  by_cases H : ∃ (B B' : Finset ι) (k : ι), B.card = n ∧ B'.card = n ∧ (B ∩ B').card = c ∧ k ∉ B ∧ k ∈ B'
  · obtain ⟨B, B', k, b1, b2, b3, b4, b5⟩ := H
    refine ⟨∫ ω, held T P B k ω * rk T P B' ω ∂(Measure.pi fun _ => P).prod ν, fun A A' i a1 a2 a3 a4 a5 => ?_⟩
    obtain ⟨σ, s1, s2, s3⟩ := exists_perm_row (a1.trans b1.symm) (a2.trans b2.symm) (a3.trans b3.symm) a4 a5 b4 b5
    rw [← Ladder.mp_integral (mp_perm σ) (Ladder.int_mul (h.held a1 a4).2 (rk_sq h a2)).aestronglyMeasurable]
    simp only [rk_perm, held_perm, s1, s2, s3]
  · exact ⟨0, fun A A' i a1 a2 a3 a4 a5 => absurd ⟨A, A', i, a1, a2, a3, a4, a5⟩ H⟩

/-- **Mean products of losses.** For each number `c` of shared rows there are two constants `w` and `χ` such that for two models that share
`c` training rows the mean product of the losses at two rows `i ≠ j` is `w`, plus `χ` for each of the two rows that the other model was trained
on, plus the reciprocal product `recip` if both were. -/
theorem raw_moment (h : SqAt T P ν n) (ι : Type*) [Fintype ι] [DecidableEq ι] (c : ℕ) :
    ∃ w χ : ℝ, ∀ (A A' : Finset ι) (i j : ι), A.card = n → A'.card = n → (A ∩ A').card = c → i ∉ A → j ∉ A' → i ≠ j →
      ∫ ω : (ι → Z) × 𝒰, T ω.2 (A.val.map ω.1) (ω.1 i) * T ω.2 (A'.val.map ω.1) (ω.1 j) ∂(Measure.pi fun _ => P).prod ν
        = w + χ * ((if j ∈ A then 1 else 0) + if i ∈ A' then 1 else 0)
          + Reciprocity.recip T P ν n c * ((if j ∈ A then 1 else 0) * if i ∈ A' then 1 else 0) := by
  obtain ⟨w, hw⟩ := rk_rk_const h ι c
  obtain ⟨χ, hχ⟩ := held_rk_const h ι c
  refine ⟨w, χ, fun A A' i j a1 a2 a3 hi hj hij => ?_⟩
  have e : ∀ ω : (ι → Z) × 𝒰, T ω.2 (A.val.map ω.1) (ω.1 i) * T ω.2 (A'.val.map ω.1) (ω.1 j)
      = held T P A i ω * held T P A' j ω + held T P A i ω * rk T P A' ω + held T P A' j ω * rk T P A ω + rk T P A ω * rk T P A' ω := fun ω => by
    have e1 : T ω.2 (A.val.map ω.1) (ω.1 i) = held T P A i ω + rk T P A ω := by unfold held gl rk; ring
    have e2 : T ω.2 (A'.val.map ω.1) (ω.1 j) = held T P A' j ω + rk T P A' ω := by unfold held gl rk; ring
    rw [e1, e2]; ring
  have i1 := Ladder.int_mul (h.held a1 hi).2 (h.held a2 hj).2
  have i2 := Ladder.int_mul (h.held a1 hi).2 (rk_sq h a2)
  have i3 := Ladder.int_mul (h.held a2 hj).2 (rk_sq h a1)
  have i4 := Ladder.int_mul (rk_sq h a1) (rk_sq h a2)
  have i12 : Integrable (fun ω => held T P A i ω * held T P A' j ω + held T P A i ω * rk T P A' ω) ((Measure.pi fun _ => P).prod ν) := i1.add i2
  have i123 : Integrable (fun ω => held T P A i ω * held T P A' j ω + held T P A i ω * rk T P A' ω + held T P A' j ω * rk T P A ω)
      ((Measure.pi fun _ => P).prod ν) := i12.add i3
  have v2 : ∫ ω, held T P A i ω * rk T P A' ω ∂(Measure.pi fun _ => P).prod ν = χ * if i ∈ A' then 1 else 0 := by
    by_cases hi' : i ∈ A'
    · rw [hχ A A' i a1 a2 a3 hi hi']; simp [hi']
    · rw [held_rk_zero h a1 a2 hi hi']; simp [hi']
  have v3 : ∫ ω, held T P A' j ω * rk T P A ω ∂(Measure.pi fun _ => P).prod ν = χ * if j ∈ A then 1 else 0 := by
    by_cases hj' : j ∈ A
    · rw [hχ A' A j a2 a1 (by rw [Finset.inter_comm]; exact a3) hj hj']; simp [hj']
    · rw [held_rk_zero h a2 a1 hj hj']; simp [hj']
  have v1 : ∫ ω, held T P A i ω * held T P A' j ω ∂(Measure.pi fun _ => P).prod ν
      = Reciprocity.recip T P ν n c * ((if j ∈ A then 1 else 0) * if i ∈ A' then 1 else 0) := by
    by_cases hi' : i ∈ A'
    · by_cases hj' : j ∈ A
      · rw [Reciprocity.pair_eq h a1 a2 hi hj hj' hi' a3]; simp [hi', hj']
      · have : ∫ ω, held T P A' j ω * held T P A i ω ∂(Measure.pi fun _ => P).prod ν = 0 :=
          Reciprocity.zero_row h h a2 a1 hj hj' hi hij
        simp only [mul_comm (held T P A i _), this]; simp [hj']
    · rw [Reciprocity.zero_row h h a1 a2 hi hi' hj hij.symm]; simp [hi']
  simp only [e]
  rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, v1, v2, v3, hw A A' a1 a2 a3]
  ring

end Risk

end DoubleDifference
