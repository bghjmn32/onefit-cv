import PriceLean.Trunc
/-! # Invariance under relabelling, integration over the test point first -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

lemma exists_label_inj {κ ι Λ : Type*} [Fintype κ] [Fintype ι] [DecidableEq Λ] (c : κ → Λ) (d : ι → Λ)
    (h : ∀ a, Fintype.card {k // c k = a} ≤ Fintype.card {i // d i = a}) :
    ∃ e : κ → ι, Function.Injective e ∧ ∀ k, d (e k) = c k := by
  let E := fun a => (Function.Embedding.nonempty_of_card_le (h a)).some
  refine ⟨fun k => (E (c k) ⟨k, rfl⟩).1, ?_, fun k => (E (c k) ⟨k, rfl⟩).2⟩
  intro k k' hk
  have hc : c k = c k' := by
    rw [← (E (c k) ⟨k, rfl⟩).2, ← (E (c k') ⟨k', rfl⟩).2]; exact congrArg d hk
  have aux : ∀ a (ha : c k' = a), (E a ⟨k', ha⟩).1 = (E (c k') ⟨k', rfl⟩).1 := by
    rintro _ rfl; rfl
  have h1 : E (c k) ⟨k, rfl⟩ = E (c k) ⟨k', hc.symm⟩ := Subtype.ext (hk.trans (aux _ hc.symm).symm)
  exact congrArg Subtype.val ((E (c k)).injective h1)

section Mp
variable {Z : Type*} [MeasurableSpace Z] {κ ι : Type*} [Fintype κ] [Fintype ι]

lemma mp_comp_inj (P : Measure Z) [IsProbabilityMeasure P] {e : κ → ι} (he : Function.Injective e) :
    MeasurePreserving (fun x : ι → Z => x ∘ e) (Measure.pi fun _ => P) (Measure.pi fun _ => P) := by
  have m : Measurable fun x : ι → Z => x ∘ e :=
    Measurable.of_eval fun j => measurable_pi_apply (e j)
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (.univ_pi hs)]
  have e1 : (fun x : ι → Z => x ∘ e) ⁻¹' (univ.pi s) = univ.pi (Function.extend e s fun _ => univ) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases hi : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := hi; rw [he.extend_apply]; exact h j
      · rw [Function.extend_apply' _ _ _ hi]; trivial
    · intro h j; have := h (e j); rwa [he.extend_apply] at this
  rw [e1, Measure.pi_pi]
  refine (Fintype.prod_of_injective e he _ _ (fun i hi => ?_) fun j => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hi)]; simp
  · rw [he.extend_apply]

lemma update_mp' [DecidableEq ι] (P : Measure Z) [IsProbabilityMeasure P] (p : ι) :
    MeasurePreserving (fun q : (ι → Z) × Z => Function.update q.1 p q.2)
      ((Measure.pi fun _ : ι => P).prod P) (Measure.pi fun _ : ι => P) := by
  have m : Measurable fun q : (ι → Z) × Z => Function.update q.1 p q.2 := measurable_update'
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (.univ_pi hs)]
  have e : (fun q : (ι → Z) × Z => Function.update q.1 p q.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s p univ)) ×ˢ (s p) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h p⟩
      by_cases hi : i = p
      · subst hi; simp
      · simpa [hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = p
      · subst hi; simpa using h2
      · simpa [hi] using h1 i
  rw [e, Measure.prod_prod, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ p),
    ← Finset.prod_erase_mul (Finset.univ) (fun i => P (s i)) (Finset.mem_univ p)]
  simp only [Function.update_self, measure_univ, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [(Finset.mem_erase.1 hi).1]

/-- Centred loss when training on the index set `A` and testing at the index `t`. -/
noncomputable def jk (ℓ : Rule Z) (P : Measure Z) (t : ι) (A : Finset ι) (x : ι → Z) : ℝ :=
  ℓ (A.val.map x) (x t) - ∫ z, ℓ (A.val.map x) z ∂P

omit [Fintype κ] [Fintype ι] in
lemma jk_comp (ℓ : Rule Z) (P : Measure Z) (e : κ ↪ ι) (t : κ) (A : Finset κ) (x : ι → Z) :
    jk ℓ P t A (x ∘ e) = jk ℓ P (e t) (A.map e) x := by
  unfold jk
  rw [Finset.map_val, Multiset.map_map]; rfl

/-- Standard index set: `none` is the test point, `some i` the `i`-th training point. -/
def stdA (L : ℕ) : Finset (Option (Fin L)) := Finset.univ.map .some

/-- For training size `L` the centred loss is measurable and square integrable. -/
structure SqInt (ℓ : Rule Z) (P : Measure Z) (L : ℕ) : Prop where
  meas : Measurable (jk ℓ P none (stdA L))
  sq : MemLp (jk ℓ P none (stdA L)) 2 (Measure.pi fun _ => P)

lemma exists_std {ι : Type*} {L : ℕ} {t : ι} {A : Finset ι} (ht : t ∉ A) (hA : A.card = L) :
    ∃ e : Option (Fin L) ↪ ι, e none = t ∧ (stdA L).map e = A := by
  let g := (A.equivFinOfCardEq hA).symm
  refine ⟨⟨fun o => o.elim t fun i => (g i : ι), ?_⟩, rfl, ?_⟩
  · rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (show t = (g j : ι) from h) fun h' => ht (h' ▸ (g j).2)
    · exact absurd (show (g i : ι) = t from h) fun h' => ht (h' ▸ (g i).2)
    · exact congrArg some (g.injective (Subtype.ext h))
  · ext i
    simp only [stdA, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      exists_exists_eq_and, Function.Embedding.some_apply, Option.elim]
    constructor
    · rintro ⟨j, rfl⟩; exact (g j).2
    · intro hi; exact ⟨g.symm ⟨i, hi⟩, by simp⟩

variable {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P] {L : ℕ}

lemma SqInt.measurable (h : SqInt ℓ P L) {t : ι} {A : Finset ι} (ht : t ∉ A) (hA : A.card = L) :
    Measurable (jk ℓ P t A) := by
  obtain ⟨e, h1, h2⟩ := exists_std ht hA
  have : jk ℓ P t A = fun x => jk ℓ P none (stdA L) (x ∘ e) := by
    funext x; rw [jk_comp, h1, h2]
  rw [this]
  exact h.meas.comp (mp_comp_inj P e.injective).measurable

lemma SqInt.memLp (h : SqInt ℓ P L) {t : ι} {A : Finset ι} (ht : t ∉ A) (hA : A.card = L) :
    MemLp (jk ℓ P t A) 2 (Measure.pi fun _ => P) := by
  obtain ⟨e, h1, h2⟩ := exists_std ht hA
  have : jk ℓ P t A = jk ℓ P none (stdA L) ∘ (fun x => x ∘ e) := by
    funext x; show _ = jk ℓ P none (stdA L) (x ∘ e); rw [jk_comp, h1, h2]
  rw [this]
  exact h.sq.comp_measurePreserving (mp_comp_inj P e.injective)

lemma SqInt.integrable_mul₂ {ℓ' : Rule Z} (h : SqInt ℓ P L) (h' : SqInt ℓ' P L) {t t' : ι} {A A' : Finset ι}
    (ht : t ∉ A) (hA : A.card = L) (ht' : t' ∉ A') (hA' : A'.card = L) :
    Integrable (fun x => jk ℓ P t A x * jk ℓ' P t' A' x) (Measure.pi fun _ => P) :=
  (h.memLp ht hA).integrable_mul (h'.memLp ht' hA')

lemma SqInt.integrable_mul (h : SqInt ℓ P L) {t t' : ι} {A A' : Finset ι} (ht : t ∉ A) (hA : A.card = L)
    (ht' : t' ∉ A') (hA' : A'.card = L) :
    Integrable (fun x => jk ℓ P t A x * jk ℓ P t' A' x) (Measure.pi fun _ => P) :=
  h.integrable_mul₂ h ht hA ht' hA'

lemma SqInt.transport₂ {ℓ' : Rule Z} (h : SqInt ℓ P L) (h' : SqInt ℓ' P L) (e : κ ↪ ι) {t t' : κ}
    {A A' : Finset κ} (ht : t ∉ A) (hA : A.card = L) (ht' : t' ∉ A') (hA' : A'.card = L) :
    ∫ x, jk ℓ P (e t) (A.map e) x * jk ℓ' P (e t') (A'.map e) x ∂(Measure.pi fun _ : ι => P)
      = ∫ y, jk ℓ P t A y * jk ℓ' P t' A' y ∂(Measure.pi fun _ : κ => P) := by
  have mp := mp_comp_inj P e.injective
  have mF : Measurable fun y : κ → Z => jk ℓ P t A y * jk ℓ' P t' A' y :=
    (h.measurable ht hA).mul (h'.measurable ht' hA')
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mF.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show _ = jk ℓ P t A (x ∘ e) * jk ℓ' P t' A' (x ∘ e)
  rw [jk_comp, jk_comp]

lemma SqInt.transport (h : SqInt ℓ P L) (e : κ ↪ ι) {t t' : κ} {A A' : Finset κ} (ht : t ∉ A)
    (hA : A.card = L) (ht' : t' ∉ A') (hA' : A'.card = L) :
    ∫ x, jk ℓ P (e t) (A.map e) x * jk ℓ P (e t') (A'.map e) x ∂(Measure.pi fun _ : ι => P)
      = ∫ y, jk ℓ P t A y * jk ℓ P t' A' y ∂(Measure.pi fun _ : κ => P) :=
  h.transport₂ h e ht hA ht' hA'

lemma integral_center (f : Z → ℝ) : ∫ z, (f z - ∫ w, f w ∂P) ∂P = 0 := by
  by_cases hf : Integrable f P
  · rw [integral_sub hf (integrable_const _)]; simp
  · rw [integral_undef hf]; simpa using integral_undef hf

lemma SqInt.zero₂ [DecidableEq ι] {ℓ' : Rule Z} (h : SqInt ℓ P L) (h' : SqInt ℓ' P L) {t t' : ι} {A A' : Finset ι} (ht : t ∉ A)
    (hA : A.card = L) (ht' : t' ∉ A') (hA' : A'.card = L) (htt : t ≠ t') (htA' : t ∉ A') :
    ∫ x, jk ℓ P t A x * jk ℓ' P t' A' x ∂(Measure.pi fun _ : ι => P) = 0 := by
  have mp := update_mp' (ι := ι) P t
  have hi := h.integrable_mul₂ h' ht hA ht' hA'
  have mF : Measurable fun x : ι → Z => jk ℓ P t A x * jk ℓ' P t' A' x :=
    (h.measurable ht hA).mul (h'.measurable ht' hA')
  have e : ∀ (B : Finset ι), t ∉ B → ∀ (x : ι → Z) (z : Z),
      B.val.map (Function.update x t z) = B.val.map x := fun B hB x z =>
    Multiset.map_congr rfl fun a ha => by
      have hne : a ≠ t := fun hh => hB (by rw [← hh]; exact ha)
      exact Function.update_of_ne hne _ _
  have hi' : Integrable ((fun x => jk ℓ P t A x * jk ℓ' P t' A' x) ∘
      fun q : (ι → Z) × Z => Function.update q.1 t q.2) ((Measure.pi fun _ : ι => P).prod P) :=
    (mp.integrable_comp mF.aestronglyMeasurable).2 hi
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mF.aestronglyMeasurable]
  refine (integral_prod _ hi').trans ?_
  have : ∀ x : ι → Z, ∫ z, ((fun x => jk ℓ P t A x * jk ℓ' P t' A' x) ∘
      fun q : (ι → Z) × Z => Function.update q.1 t q.2) (x, z) ∂P = 0 := fun x => by
    have e2 : ∀ z, ((fun x => jk ℓ P t A x * jk ℓ' P t' A' x) ∘
        fun q : (ι → Z) × Z => Function.update q.1 t q.2) (x, z)
        = (ℓ (A.val.map x) z - ∫ w, ℓ (A.val.map x) w ∂P) * jk ℓ' P t' A' x := fun z => by
      show jk ℓ P t A (Function.update x t z) * jk ℓ' P t' A' (Function.update x t z) = _
      unfold jk
      rw [e A ht, e A' htA', Function.update_self, Function.update_of_ne htt.symm]
    simp only [e2]
    rw [integral_mul_const, integral_center, zero_mul]
  simp only [this, integral_zero]

lemma SqInt.zero [DecidableEq ι] (h : SqInt ℓ P L) {t t' : ι} {A A' : Finset ι} (ht : t ∉ A)
    (hA : A.card = L) (ht' : t' ∉ A') (hA' : A'.card = L) (htt : t ≠ t') (htA' : t ∉ A') :
    ∫ x, jk ℓ P t A x * jk ℓ P t' A' x ∂(Measure.pi fun _ : ι => P) = 0 :=
  h.zero₂ h ht hA ht' hA' htt htA'

end Mp

end PriceOfTable
