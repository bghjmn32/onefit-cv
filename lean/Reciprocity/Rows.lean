import Reciprocity.Learner
/-! # Rows that a model has not been trained on

`held A i` is the centred loss, at the row `i` of the sample, of the model trained on the rows `A` of the same sample. If `i` is
not in `A`, the row `i` may be replaced by a fresh row. Two such losses at different rows are uncorrelated as soon as one of the
rows is in neither training set. The sample variance over rows that are pairwise uncorrelated is unbiased. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

section Held
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {ι : Type*}

/-- The centred loss, at the row `i` of the sample, of the model trained on the rows `A` of the sample. -/
noncomputable def held (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (A : Finset ι) (i : ι) (q : (ι → Z) × 𝒰) : ℝ :=
  gl T P q.2 (A.val.map q.1) (q.1 i)

/-- The centred loss of the same model at a fresh row. -/
noncomputable def fresh (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (A : Finset ι) (q : (ι → Z) × (𝒰 × Z)) : ℝ :=
  gl T P q.2.1 (A.val.map q.1) q.2.2

variable {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  {n n' : ℕ} [Fintype ι] {A A' : Finset ι} {i j : ι}

lemma SqAt.held (h : SqAt T P ν n) (hA : A.card = n) (hi : i ∉ A) :
    Measurable (held T P A i) ∧ MemLp (held T P A i) 2 ((Measure.pi fun _ : ι => P).prod ν) := by
  have c := ((MeasurePreserving.id (Measure.pi fun _ : Fin n => P)).prod (mp_point P)).comp
    (mp_two P (enum_injective A hA) (e₂ := fun _ : Unit => i) (fun _ _ _ => Subsingleton.elim _ _)
      fun k _ e => hi (e ▸ enum_mem A hA k))
  have mp : MeasurePreserving (fun q : (ι → Z) × 𝒰 => (q.2, (q.1 ∘ enum A hA, q.1 i)))
      ((Measure.pi fun _ : ι => P).prod ν) (ν.prod ((Measure.pi fun _ : Fin n => P).prod P)) :=
    Measure.measurePreserving_swap.comp (c.prod (MeasurePreserving.id ν))
  have e : Reciprocity.held T P A i = (fun q : 𝒰 × (Fin n → Z) × Z => gl T P q.1 (rows q.2.1) q.2.2)
      ∘ (fun q : (ι → Z) × 𝒰 => (q.2, (q.1 ∘ enum A hA, q.1 i))) := by
    funext q
    show _ = gl T P q.2 (rows (q.1 ∘ enum A hA)) (q.1 i)
    rw [rows_enum]; rfl
  rw [e]
  exact ⟨h.gmeas.comp mp.measurable, h.gsq.comp_measurePreserving mp⟩

/-- The row `i` is replaced by a fresh row. -/
lemma mp_upd [DecidableEq ι] (i : ι) :
    MeasurePreserving (fun q : (ι → Z) × (𝒰 × Z) => (Function.update q.1 i q.2.2, q.2.1))
      ((Measure.pi fun _ : ι => P).prod (ν.prod P)) ((Measure.pi fun _ : ι => P).prod ν) :=
  ((PriceOfTable.update_mp' P i).prod (MeasurePreserving.id ν)).comp
    (((measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) P ν).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id _).prod Measure.measurePreserving_swap))

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] [Fintype ι] in
lemma held_upd_self [DecidableEq ι] (hi : i ∉ A) (q : (ι → Z) × (𝒰 × Z)) :
    held T P A i (Function.update q.1 i q.2.2, q.2.1) = fresh T P A q := by
  have e : A.val.map (Function.update q.1 i q.2.2) = A.val.map q.1 :=
    Multiset.map_congr rfl fun k hk => Function.update_of_ne (fun h : k = i => hi (h ▸ hk)) _ _
  show gl T P q.2.1 (A.val.map (Function.update q.1 i q.2.2)) (Function.update q.1 i q.2.2 i) = _
  rw [e, Function.update_self]; rfl

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] [Fintype ι] in
lemma held_upd_other [DecidableEq ι] (hi : i ∉ A) (hij : j ≠ i) (q : (ι → Z) × (𝒰 × Z)) :
    held T P A j (Function.update q.1 i q.2.2, q.2.1) = held T P A j (q.1, q.2.1) := by
  have e : A.val.map (Function.update q.1 i q.2.2) = A.val.map q.1 :=
    Multiset.map_congr rfl fun k hk => Function.update_of_ne (fun h : k = i => hi (h ▸ hk)) _ _
  show gl T P q.2.1 (A.val.map (Function.update q.1 i q.2.2)) (Function.update q.1 i q.2.2 j) = _
  rw [e, Function.update_of_ne hij]; rfl

/-- Two models scored at one row that neither has seen. -/
theorem same_row (h : SqAt T P ν n) (h' : SqAt T P ν n') (hA : A.card = n) (hA' : A'.card = n') (hi : i ∉ A) (hi' : i ∉ A') :
    ∫ q, held T P A i q * held T P A' i q ∂(Measure.pi fun _ : ι => P).prod ν
      = ∫ q, fresh T P A q * fresh T P A' q ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) := by
  classical
  rw [← Ladder.mp_integral (mp_upd i) (Ladder.int_mul (h.held hA hi).2 (h'.held hA' hi').2).aestronglyMeasurable]
  simp only [held_upd_self hi, held_upd_self hi']

/-- If the row `i` is in neither training set, the losses at `i` and at another row are uncorrelated. -/
theorem zero_row (h : SqAt T P ν n) (h' : SqAt T P ν n') (hA : A.card = n) (hA' : A'.card = n') (hi : i ∉ A) (hi' : i ∉ A')
    (hj : j ∉ A') (hij : j ≠ i) : ∫ q, held T P A i q * held T P A' j q ∂(Measure.pi fun _ : ι => P).prod ν = 0 := by
  classical
  have I := Ladder.int_mul (h.held hA hi).2 (h'.held hA' hj).2
  have I' : Integrable (fun q : (ι → Z) × (𝒰 × Z) => fresh T P A q * held T P A' j (q.1, q.2.1))
      ((Measure.pi fun _ : ι => P).prod (ν.prod P)) := by
    have := (mp_upd (P := P) (ν := ν) i).integrable_comp_of_integrable I
    simpa only [Function.comp_def, held_upd_self hi, held_upd_other hi' hij] using this
  rw [← Ladder.mp_integral (mp_upd i) I.aestronglyMeasurable]
  simp only [held_upd_self hi, held_upd_other hi' hij]
  have a := measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) ν P
  have I2 : Integrable (fun q : ((ι → Z) × 𝒰) × Z => gl T P q.1.2 (A.val.map q.1.1) q.2 * held T P A' j q.1)
      (((Measure.pi fun _ : ι => P).prod ν).prod P) := a.integrable_comp_of_integrable I'
  rw [← Ladder.mp_integral a I'.aestronglyMeasurable]
  refine (integral_prod _ I2).trans (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_))
  show ∫ z, gl T P q.2 (A.val.map q.1) z * held T P A' j q ∂P = 0
  rw [integral_mul_const, gl_mean, zero_mul]

theorem held_mean (h : SqAt T P ν n) (hA : A.card = n) (hi : i ∉ A) :
    ∫ q, held T P A i q ∂(Measure.pi fun _ : ι => P).prod ν = 0 := by
  classical
  have I := (h.held hA hi).2.integrable one_le_two
  have I' : Integrable (fresh T P A) ((Measure.pi fun _ : ι => P).prod (ν.prod P)) :=
    ((mp_upd (P := P) (ν := ν) i).integrable_comp_of_integrable I).congr
      (Filter.Eventually.of_forall fun q => held_upd_self hi q)
  rw [← Ladder.mp_integral (mp_upd i) I.aestronglyMeasurable]
  simp only [held_upd_self hi]
  have a := measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) ν P
  have I2 : Integrable (fun q : ((ι → Z) × 𝒰) × Z => gl T P q.1.2 (A.val.map q.1.1) q.2)
      (((Measure.pi fun _ : ι => P).prod ν).prod P) := a.integrable_comp_of_integrable I'
  rw [← Ladder.mp_integral a I'.aestronglyMeasurable]
  refine (integral_prod _ I2).trans (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_))
  show ∫ z, gl T P q.2 (A.val.map q.1) z ∂P = 0
  exact gl_mean _ _

end Held

section SampleVariance
variable {ι : Type*}

/-- The sample variance of `d` over the finite set `B`. -/
noncomputable def svar (B : Finset ι) (d : ι → ℝ) : ℝ := (∑ p ∈ B, (d p - (∑ q ∈ B, d q) / B.card) ^ 2) / (B.card - 1)

lemma svar_eq {B : Finset ι} (hB : 1 ≤ B.card) (d : ι → ℝ) :
    svar B d = (∑ p ∈ B, d p ^ 2 - (∑ p ∈ B, d p) ^ 2 / B.card) / (B.card - 1) := by
  have h0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast (show B.card ≠ 0 by omega)
  unfold svar
  congr 1
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ q ∈ B, d q := ⟨_, rfl⟩
  rw [← hS]
  have e : ∀ p, (d p - S / B.card) ^ 2 = d p ^ 2 - 2 * (S / B.card) * d p + (S / B.card) ^ 2 := fun p => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← hS]
  field_simp; ring

lemma svar_shift {B : Finset ι} (hB : 1 ≤ B.card) {d D : ι → ℝ} (s : ℝ) (h : ∀ p ∈ B, d p = D p + s) : svar B d = svar B D := by
  have h0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast (show B.card ≠ 0 by omega)
  have e : (∑ q ∈ B, d q) / B.card = (∑ q ∈ B, D q) / B.card + s := by
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp
  unfold svar
  rw [e]
  congr 1
  exact Finset.sum_congr rfl fun p hp => by rw [h p hp]; ring

lemma svar_congr {B : Finset ι} {d D : ι → ℝ} (h : ∀ p ∈ B, d p = D p) : svar B d = svar B D := by
  unfold svar
  rw [Finset.sum_congr rfl h]
  congr 1
  exact Finset.sum_congr rfl fun p hp => by rw [h p hp]

/-- The sample variance of pairwise uncorrelated variables with a common second moment is unbiased for it. -/
theorem svar_mean {X : Type*} [MeasurableSpace X] {μ : Measure X} {B : Finset ι} (hB : 2 ≤ B.card) {D : ι → X → ℝ}
    (h2 : ∀ p ∈ B, MemLp (D p) 2 μ) {V : ℝ} (hV : ∀ p ∈ B, ∫ x, D p x ^ 2 ∂μ = V)
    (h0 : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∫ x, D p x * D q x ∂μ = 0) :
    Integrable (fun x => svar B fun p => D p x) μ ∧ ∫ x, svar B (fun p => D p x) ∂μ = V := by
  have c0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast (show B.card ≠ 0 by omega)
  have c1 : (B.card : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
    linarith
  have i1 : Integrable (fun x => ∑ p ∈ B, D p x ^ 2) μ := integrable_finsetSum _ fun p hp => (h2 p hp).integrable_sq
  have i2 : Integrable (fun x => (∑ p ∈ B, D p x) ^ 2 / B.card) μ := (memLp_finsetSum _ h2).integrable_sq.div_const _
  simp only [svar_eq (show 1 ≤ B.card by omega)]
  refine ⟨(i1.sub i2).div_const _, ?_⟩
  rw [integral_div, integral_sub i1 i2, integral_div, Ladder.integral_sq_sum_orth B h2 h0,
    integral_finsetSum _ fun p hp => (h2 p hp).integrable_sq, Finset.sum_congr rfl hV, Finset.sum_const, nsmul_eq_mul]
  field_simp

end SampleVariance

end Reciprocity
