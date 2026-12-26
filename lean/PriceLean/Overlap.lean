import PriceLean.Inj
/-! # The overlap curve and its finite differences -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {Z : Type*} [MeasurableSpace Z] {L m k : ℕ}

/-- Standard index set: a new point, `m` shared training points, and `L-m` further training
points on each side. -/
abbrev Ov (L m : ℕ) := Option (Fin m ⊕ (Fin (L - m) ⊕ Fin (L - m)))

def inA : Ov L m → Bool
  | none => false
  | some (.inl _) => true
  | some (.inr (.inl _)) => true
  | some (.inr (.inr _)) => false

def inB : Ov L m → Bool
  | none => false
  | some (.inl _) => true
  | some (.inr (.inl _)) => false
  | some (.inr (.inr _)) => true

def ovA (L m : ℕ) : Finset (Ov L m) := Finset.univ.filter fun k => inA k = true
def ovB (L m : ℕ) : Finset (Ov L m) := Finset.univ.filter fun k => inB k = true

/-- The overlap curve `Γ_m`. -/
noncomputable def Gam (ℓ : Rule Z) (P : Measure Z) (L m : ℕ) : ℝ :=
  ∫ y, jk ℓ P none (ovA L m) y * jk ℓ P none (ovB L m) y ∂(Measure.pi fun _ : Ov L m => P)

lemma none_ovA : (none : Ov L m) ∉ ovA L m := fun h => by
  have := (Finset.mem_filter.1 h).2; simp [inA] at this
lemma none_ovB : (none : Ov L m) ∉ ovB L m := fun h => by
  have := (Finset.mem_filter.1 h).2; simp [inB] at this

lemma sum_Ov (f : Ov L m → ℕ) : ∑ k, f k = f none + (∑ i, f (some (.inl i))
    + (∑ i, f (some (.inr (.inl i))) + ∑ i, f (some (.inr (.inr i))))) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]

lemma card_ovA (h : m ≤ L) : (ovA L m).card = L := by
  unfold ovA; rw [Finset.card_filter, sum_Ov]
  simp [inA]; omega

lemma card_ovB (h : m ≤ L) : (ovB L m).card = L := by
  unfold ovB; rw [Finset.card_filter, sum_Ov]
  simp [inB]; omega

variable {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]

theorem overlap_eq (h : SqInt ℓ P L) {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ι} {A A' : Finset ι}
    (ht : t ∉ A) (ht' : t ∉ A') (hA : A.card = L) (hA' : A'.card = L) {m : ℕ} (hm : (A ∩ A').card = m) :
    ∫ x, jk ℓ P t A x * jk ℓ P t A' x ∂(Measure.pi fun _ : ι => P) = Gam ℓ P L m := by
  have hmL : m ≤ L := by rw [← hm, ← hA]; exact Finset.card_le_card Finset.inter_subset_left
  let c : Ov L m → Bool × Bool × Bool := fun k => (k.isNone, inA k, inB k)
  let d : ι → Bool × Bool × Bool := fun i => (decide (i = t), decide (i ∈ A), decide (i ∈ A'))
  have hc : ∀ a, Fintype.card {k // c k = a} = if a = (false, true, true) then m else
      if a = (false, true, false) then L - m else if a = (false, false, true) then L - m else
      if a = (true, false, false) then 1 else 0 := by
    rintro ⟨a1, a2, a3⟩
    rw [Fintype.card_subtype, Finset.card_filter, sum_Ov]
    cases a1 <;> cases a2 <;> cases a3 <;> simp [c, inA, inB]
  have cAA : (A \ A').card = L - m := by
    have := Finset.card_sdiff_add_card_inter A A'; omega
  have cAA' : (A' \ A).card = L - m := by
    have := Finset.card_sdiff_add_card_inter A' A; rw [Finset.inter_comm] at this; omega
  have hcard : ∀ a, Fintype.card {k // c k = a} ≤ Fintype.card {i // d i = a} := by
    intro a
    rw [hc a, Fintype.card_subtype]
    split_ifs with h1 h2 h3 h4
    · subst h1; rw [← hm]
      refine Finset.card_le_card fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_inter.1 hi
      have : i ≠ t := fun hh => ht (hh ▸ hi1)
      simp [d, this, hi1, hi2]
    · subst h2; rw [← cAA]
      refine Finset.card_le_card fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
      have : i ≠ t := fun hh => ht (hh ▸ hi1)
      simp [d, this, hi1, hi2]
    · subst h3; rw [← cAA']
      refine Finset.card_le_card fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
      have : i ≠ t := fun hh => ht' (hh ▸ hi1)
      simp [d, this, hi1, hi2]
    · subst h4
      exact Finset.card_pos.2 ⟨t, by simp [d, ht, ht']⟩
    · exact Nat.zero_le _
  obtain ⟨e, he, hl⟩ := exists_label_inj c d hcard
  let e' : Ov L m ↪ ι := ⟨e, he⟩
  have l1 : ∀ k, decide (e k = t) = k.isNone := fun k => congrArg (fun a => a.1) (hl k)
  have l2 : ∀ k, decide (e k ∈ A) = inA k := fun k => congrArg (fun a => a.2.1) (hl k)
  have l3 : ∀ k, decide (e k ∈ A') = inB k := fun k => congrArg (fun a => a.2.2) (hl k)
  have ht0 : e none = t := by have := l1 none; simpa using this
  have hA0 : (ovA L m).map e' = A := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [Finset.card_map, card_ovA hmL, hA])
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
    have h1 : inA k = true := (Finset.mem_filter.1 hk).2
    have := l2 k; rw [h1] at this; exact of_decide_eq_true this
  have hB0 : (ovB L m).map e' = A' := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by rw [Finset.card_map, card_ovB hmL, hA'])
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
    have h1 : inB k = true := (Finset.mem_filter.1 hk).2
    have := l3 k; rw [h1] at this; exact of_decide_eq_true this
  have := h.transport e' none_ovA (card_ovA hmL) none_ovB (card_ovB hmL)
  rw [hA0, hB0] at this
  change ∫ x, jk ℓ P (e none) A x * jk ℓ P (e none) A' x ∂_ = _ at this
  rwa [ht0] at this

/-- Glues three pieces together. -/
def join3 {ι₀ ι₁ : Type*} (q : (ι₀ → Z) × ((ι₁ → Z) × (ι₁ → Z))) : ι₀ ⊕ (ι₁ ⊕ ι₁) → Z :=
  Sum.elim q.1 (Sum.elim q.2.1 q.2.2)

lemma join3_mp {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] (P : Measure Z) [IsProbabilityMeasure P] :
    MeasurePreserving (join3 (Z := Z) (ι₀ := ι₀) (ι₁ := ι₁))
      ((Measure.pi fun _ => P).prod ((Measure.pi fun _ => P).prod (Measure.pi fun _ => P)))
      (Measure.pi fun _ => P) := by
  have m : Measurable (join3 (Z := Z) (ι₀ := ι₀) (ι₁ := ι₁)) := by
    refine Measurable.of_eval fun j => ?_
    rcases j with i | i | i
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (.univ_pi hs)]
  have e : join3 (Z := Z) (ι₀ := ι₀) (ι₁ := ι₁) ⁻¹' (univ.pi s)
      = (univ.pi fun i => s (.inl i)) ×ˢ
        ((univ.pi fun i => s (.inr (.inl i))) ×ˢ (univ.pi fun i => s (.inr (.inr i)))) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod, Sum.forall, join3,
      Sum.elim_inl, Sum.elim_inr]
  rw [e, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
    Fintype.prod_sum_type, Fintype.prod_sum_type]

/-- Embedding of the indices into the first or the second copy. -/
def cp1 (ι₀ ι₁ : Type*) : ι₀ ⊕ ι₁ ↪ ι₀ ⊕ (ι₁ ⊕ ι₁) :=
  ⟨Sum.map id Sum.inl, Function.Injective.sumMap Function.injective_id Sum.inl_injective⟩
def cp2 (ι₀ ι₁ : Type*) : ι₀ ⊕ ι₁ ↪ ι₀ ⊕ (ι₁ ⊕ ι₁) :=
  ⟨Sum.map id Sum.inr, Function.Injective.sumMap Function.injective_id Sum.inr_injective⟩

theorem two_copy {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] {f : (ι₀ ⊕ ι₁ → Z) → ℝ} (hf : Measurable f)
    (h2 : MemLp f 2 (Measure.pi fun _ => P)) :
    ∫ x, f (x ∘ cp1 ι₀ ι₁) * f (x ∘ cp2 ι₀ ι₁) ∂(Measure.pi fun _ : ι₀ ⊕ (ι₁ ⊕ ι₁) => P)
      = ∫ w, (∫ v, f (Sum.elim w v) ∂(Measure.pi fun _ : ι₁ => P)) ^ 2 ∂(Measure.pi fun _ : ι₀ => P) := by
  have p1 := mp_comp_inj P (cp1 ι₀ ι₁).injective
  have p2 := mp_comp_inj P (cp2 ι₀ ι₁).injective
  have mF : Measurable fun x : ι₀ ⊕ (ι₁ ⊕ ι₁) → Z => f (x ∘ cp1 ι₀ ι₁) * f (x ∘ cp2 ι₀ ι₁) :=
    (hf.comp p1.measurable).mul (hf.comp p2.measurable)
  have hi : Integrable (fun x : ι₀ ⊕ (ι₁ ⊕ ι₁) → Z => f (x ∘ cp1 ι₀ ι₁) * f (x ∘ cp2 ι₀ ι₁))
      (Measure.pi fun _ => P) :=
    (h2.comp_measurePreserving p1).integrable_mul (h2.comp_measurePreserving p2)
  have mp := join3_mp (Z := Z) (ι₀ := ι₀) (ι₁ := ι₁) P
  have hi' := (mp.integrable_comp mF.aestronglyMeasurable).2 hi
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mF.aestronglyMeasurable]
  refine (integral_prod _ hi').trans ?_
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have e1 : ∀ q : (ι₁ → Z) × (ι₁ → Z), join3 (w, q) ∘ cp1 ι₀ ι₁ = Sum.elim w q.1 := fun q => by
    funext j; rcases j with j | j <;> rfl
  have e2 : ∀ q : (ι₁ → Z) × (ι₁ → Z), join3 (w, q) ∘ cp2 ι₀ ι₁ = Sum.elim w q.2 := fun q => by
    funext j; rcases j with j | j <;> rfl
  show ∫ q : (ι₁ → Z) × (ι₁ → Z), f (join3 (w, q) ∘ cp1 ι₀ ι₁) * f (join3 (w, q) ∘ cp2 ι₀ ι₁)
    ∂((Measure.pi fun _ => P).prod (Measure.pi fun _ => P)) = _
  simp only [e1, e2]
  rw [integral_prod_mul (fun v : ι₁ → Z => f (Sum.elim w v)) (fun v : ι₁ → Z => f (Sum.elim w v)), sq]

theorem two_copy_nonneg {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁] {f : (ι₀ ⊕ ι₁ → Z) → ℝ}
    (hf : Measurable f) (h2 : MemLp f 2 (Measure.pi fun _ => P)) :
    0 ≤ ∫ x, f (x ∘ cp1 ι₀ ι₁) * f (x ∘ cp2 ι₀ ι₁) ∂(Measure.pi fun _ : ι₀ ⊕ (ι₁ ⊕ ι₁) => P) := by
  rw [two_copy hf h2]; exact integral_nonneg fun _ => sq_nonneg _

/-- Each of the first `k` training points has two candidates and `B` says which one is used; the
remaining `L-k` are drawn separately. -/
def inD (B : Finset (Fin k)) : Option (Fin k × Bool) ⊕ Fin (L - k) → Bool
  | .inl none => false
  | .inl (some (i, c)) => c == decide (i ∈ B)
  | .inr _ => true

def dA (L : ℕ) (B : Finset (Fin k)) : Finset (Option (Fin k × Bool) ⊕ Fin (L - k)) :=
  Finset.univ.filter fun j => inD B j = true

lemma mem_dA {B : Finset (Fin k)} {j} : j ∈ dA L B ↔ inD B j = true := by simp [dA]

lemma card_dA (hk : k ≤ L) (B : Finset (Fin k)) : (dA L B).card = L := by
  have h1 : ∀ i : Fin k, ∑ c : Bool, (if inD (L := L) B (.inl (some (i, c))) = true then 1 else 0) = 1 :=
    fun i => by by_cases h : i ∈ B <;> simp [inD, h]
  unfold dA; rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [h1]
  simp [inD]
  omega

lemma none_dA (B : Finset (Fin k)) : (.inl none : Option (Fin k × Bool) ⊕ Fin (L - k)) ∉ dA L B := by
  simp [mem_dA, inD]

lemma card_dA_inter (B B' : Finset (Fin k)) :
    ((dA L B).map (cp1 _ _) ∩ (dA L B').map (cp2 _ _)).card = k - (symmDiff B B').card := by
  have e : (dA L B).map (cp1 _ _) ∩ (dA L B').map (cp2 _ _)
      = (Finset.univ \ symmDiff B B').map
        ⟨fun i => (.inl (some (i, decide (i ∈ B))) :
          Option (Fin k × Bool) ⊕ (Fin (L - k) ⊕ Fin (L - k))), fun i j h => by
            simp only [Sum.inl.injEq, Option.some.injEq, Prod.mk.injEq] at h; exact h.1⟩ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_map, mem_dA, Function.Embedding.coeFn_mk, cp1, cp2,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_symmDiff]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, ⟨j', hj', hjj⟩⟩
      rcases j with (_ | ⟨i, c⟩) | j
      · simp [inD] at hj
      · rcases j' with (_ | ⟨i', c'⟩) | j'
        · simp [inD] at hj'
        · simp only [Sum.map_inl, id, Sum.inl.injEq, Option.some.injEq, Prod.mk.injEq] at hjj
          obtain ⟨rfl, rfl⟩ := hjj
          simp only [inD, beq_iff_eq] at hj hj'
          refine ⟨i', ?_, by
            show (Sum.inl (some (i', decide (i' ∈ B))) :
              Option (Fin k × Bool) ⊕ (Fin (L - k) ⊕ Fin (L - k))) = Sum.inl (some (i', c'))
            rw [hj]⟩
          have : (i' ∈ B) ↔ (i' ∈ B') := by rw [← decide_eq_decide, ← hj, ← hj']
          tauto
        · simp at hjj
      · rcases j' with j' | j'
        · simp at hjj
        · simp at hjj
    · rintro ⟨i, hi, rfl⟩
      have h1 : (i ∈ B) ↔ (i ∈ B') := by tauto
      refine ⟨⟨.inl (some (i, decide (i ∈ B))), by simp [inD], rfl⟩,
        ⟨.inl (some (i, decide (i ∈ B))), by simp [inD, h1], rfl⟩⟩
  rw [e, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp

lemma sign_symmDiff (B E : Finset (Fin k)) :
    (-1 : ℝ) ^ B.card * (-1) ^ (symmDiff B E).card = (-1) ^ E.card := by
  have h1 : (symmDiff B E).card = (B \ E).card + (E \ B).card := by
    rw [symmDiff]; exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  have h2 := Finset.card_sdiff_add_card_inter B E
  have h3 := Finset.card_sdiff_add_card_inter E B
  rw [Finset.inter_comm] at h3
  rw [← pow_add, show B.card + (symmDiff B E).card = 2 * (B \ E).card + E.card by omega, pow_add, pow_mul]
  simp

lemma dA_term (h : SqInt ℓ P L) (hk : k ≤ L) (B B' : Finset (Fin k)) :
    Integrable (fun x : Option (Fin k × Bool) ⊕ (Fin (L - k) ⊕ Fin (L - k)) → Z =>
      jk ℓ P (.inl none) ((dA L B).map (cp1 _ _)) x * jk ℓ P (.inl none) ((dA L B').map (cp2 _ _)) x)
      (Measure.pi fun _ => P) ∧
    ∫ x : Option (Fin k × Bool) ⊕ (Fin (L - k) ⊕ Fin (L - k)) → Z,
      jk ℓ P (.inl none) ((dA L B).map (cp1 _ _)) x * jk ℓ P (.inl none) ((dA L B').map (cp2 _ _)) x
      ∂(Measure.pi fun _ => P) = Gam ℓ P L (k - (symmDiff B B').card) := by
  have n1 : (.inl none : Option (Fin k × Bool) ⊕ (Fin (L - k) ⊕ Fin (L - k)))
      ∉ (dA L B).map (cp1 _ _) := fun hh => by
    obtain ⟨j, hj, hj'⟩ := Finset.mem_map.1 hh
    rcases j with j | j
    · have : j = none := by simpa [cp1] using hj'
      subst this; exact none_dA B hj
    · simp [cp1] at hj'
  have n2 : (.inl none : Option (Fin k × Bool) ⊕ (Fin (L - k) ⊕ Fin (L - k)))
      ∉ (dA L B').map (cp2 _ _) := fun hh => by
    obtain ⟨j, hj, hj'⟩ := Finset.mem_map.1 hh
    rcases j with j | j
    · have : j = none := by simpa [cp2] using hj'
      subst this; exact none_dA B' hj
    · simp [cp2] at hj'
  have c1 : ((dA L B).map (cp1 (Option (Fin k × Bool)) (Fin (L - k)))).card = L := by
    rw [Finset.card_map, card_dA hk]
  have c2 : ((dA L B').map (cp2 (Option (Fin k × Bool)) (Fin (L - k)))).card = L := by
    rw [Finset.card_map, card_dA hk]
  exact ⟨h.integrable_mul n1 c1 n2 c2, overlap_eq h n1 n2 c1 c2 (card_dA_inter B B')⟩

/-- Signed average `Σ_B (-1)^{|B|} J(choice B)`. -/
noncomputable def altSum (ℓ : Rule Z) (P : Measure Z) (L k : ℕ)
    (x : Option (Fin k × Bool) ⊕ Fin (L - k) → Z) : ℝ :=
  ∑ B : Finset (Fin k), (-1 : ℝ) ^ B.card * jk ℓ P (.inl none) (dA L B) x

omit [IsProbabilityMeasure P] in
lemma altSum_mul (x : Option (Fin k × Bool) ⊕ (Fin (L - k) ⊕ Fin (L - k)) → Z) :
    altSum ℓ P L k (x ∘ cp1 _ _) * altSum ℓ P L k (x ∘ cp2 _ _)
      = ∑ B : Finset (Fin k), ∑ B' : Finset (Fin k), (-1 : ℝ) ^ B.card * (-1) ^ B'.card *
          (jk ℓ P (.inl none) ((dA L B).map (cp1 _ _)) x
            * jk ℓ P (.inl none) ((dA L B').map (cp2 _ _)) x) := by
  unfold altSum
  simp only [jk_comp, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun B' _ => ?_
  have t1 : cp1 (Option (Fin k × Bool)) (Fin (L - k)) (.inl none) = .inl none := rfl
  have t2 : cp2 (Option (Fin k × Bool)) (Fin (L - k)) (.inl none) = .inl none := rfl
  rw [t1, t2]; ring

theorem diff_nonneg (h : SqInt ℓ P L) (hk : k ≤ L) :
    0 ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ((-1) ^ j * Gam ℓ P L (k - j)) := by
  classical
  have mf : Measurable (altSum ℓ P L k) := Finset.measurable_fun_sum _ fun B _ =>
    (h.measurable (none_dA B) (card_dA hk B)).const_mul _
  have f2 : MemLp (altSum ℓ P L k) 2 (Measure.pi fun _ => P) := memLp_finsetSum _ fun B _ =>
    (h.memLp (none_dA B) (card_dA hk B)).const_mul _
  have h0 := two_copy_nonneg mf f2
  simp only [altSum_mul] at h0
  rw [integral_finsetSum _ fun B _ => integrable_finsetSum _ fun B' _ =>
    (dA_term h hk B B').1.const_mul _] at h0
  have e1 : ∀ B : Finset (Fin k), ∫ x : Option (Fin k × Bool) ⊕ (Fin (L - k) ⊕ Fin (L - k)) → Z,
      ∑ B' : Finset (Fin k), (-1 : ℝ) ^ B.card * (-1) ^ B'.card *
          (jk ℓ P (.inl none) ((dA L B).map (cp1 _ _)) x
            * jk ℓ P (.inl none) ((dA L B').map (cp2 _ _)) x) ∂(Measure.pi fun _ => P)
      = ∑ B' : Finset (Fin k),
        (-1 : ℝ) ^ B.card * (-1) ^ B'.card * Gam ℓ P L (k - (symmDiff B B').card) := fun B => by
    rw [integral_finsetSum _ fun B' _ => (dA_term h hk B B').1.const_mul _]
    refine Finset.sum_congr rfl fun B' _ => ?_
    rw [integral_const_mul, (dA_term h hk B B').2]
  have e2 : ∀ B : Finset (Fin k), ∑ B' : Finset (Fin k),
      (-1 : ℝ) ^ B.card * (-1) ^ B'.card * Gam ℓ P L (k - (symmDiff B B').card)
      = ∑ E : Finset (Fin k), (-1 : ℝ) ^ E.card * Gam ℓ P L (k - E.card) := fun B => by
    refine Fintype.sum_equiv ⟨fun E => symmDiff B E, fun E => symmDiff B E,
      fun E => symmDiff_symmDiff_cancel_left _ _, fun E => symmDiff_symmDiff_cancel_left _ _⟩ _ _
      fun B' => ?_
    show _ = (-1 : ℝ) ^ (symmDiff B B').card * Gam ℓ P L (k - (symmDiff B B').card)
    rw [← sign_symmDiff B (symmDiff B B'), symmDiff_symmDiff_cancel_left]
  simp only [e1, e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
  have h1 := nonneg_of_mul_nonneg_right h0 (by exact_mod_cast Fintype.card_pos)
  have h2 := Finset.sum_powerset_apply_card (fun j => (-1 : ℝ) ^ j * Gam ℓ P L (k - j))
    (x := (Finset.univ : Finset (Fin k)))
  rw [Finset.powerset_univ] at h2
  rw [h2] at h1
  simpa [nsmul_eq_mul] using h1

end PriceOfTable
