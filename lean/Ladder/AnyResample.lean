import Ladder.AnyDefs
/-! # Replacing observations by fresh ones

Tools for `Ladder.Any*`. `put B x y` is the data set `x` with the observations in `B` replaced by those of an independent copy `y`;
its law is again that of the data. From this come the two facts used everywhere:
a function centred over `B` is orthogonal to every function that ignores `B` (`orth_put`), and
a held-out loss is orthogonal to every function that ignores the held-out observation (`orth_diag`). -/

open MeasureTheory ProbabilityTheory Finset

namespace Ladder

/-! ## Small facts about square-integrable functions -/
section L2
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Change of variables along a measure-preserving map. -/
lemma mp_integral {μ : Measure α} {ν : Measure β} {φ : α → β} (h : MeasurePreserving φ μ ν) {f : β → ℝ}
    (hf : AEStronglyMeasurable f ν) : ∫ a, f (φ a) ∂μ = ∫ y, f y ∂ν := by
  rw [← h.map_eq] at hf ⊢
  exact (integral_map h.measurable.aemeasurable hf).symm

/-- Square-integrability transfers back along a measure-preserving map. -/
lemma mp_memLp {μ : Measure α} {ν : Measure β} {φ : α → β} (h : MeasurePreserving φ μ ν) {f : β → ℝ}
    (hf : Measurable f) (hφ : MemLp (fun a => f (φ a)) 2 μ) : MemLp f 2 ν := by
  rw [← h.map_eq]
  exact (memLp_map_measure_iff hf.aestronglyMeasurable h.measurable.aemeasurable).2 hφ

lemma sq_integral_le {ρ : Measure β} [IsProbabilityMeasure ρ] {g : β → ℝ} (hg : MemLp g 2 ρ) :
    (∫ y, g y ∂ρ) ^ 2 ≤ ∫ y, g y ^ 2 ∂ρ := by
  have h := variance_nonneg g ρ
  rw [variance_eq_sub hg] at h
  have e : ρ[g ^ 2] = ∫ y, g y ^ 2 ∂ρ := rfl
  rw [e] at h
  linarith

/-- Averaging out one of two independent variables keeps square-integrability. -/
lemma memLp_integral_right {μ : Measure α} {ρ : Measure β} [SFinite μ] [IsProbabilityMeasure ρ] {G : α × β → ℝ}
    (hG : Measurable G) (h : MemLp G 2 (μ.prod ρ)) : MemLp (fun a => ∫ y, G (a, y) ∂ρ) 2 μ := by
  have hm : Measurable fun a => ∫ y, G (a, y) ∂ρ := (hG.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have h2 : Integrable (fun q => G q ^ 2) (μ.prod ρ) := h.integrable_sq
  refine Integrable.mono' h2.integral_prod_left (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [h2.prod_right_ae] with a ha
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hs : Measurable fun y => G (a, y) := hG.comp measurable_prodMk_left
  exact sq_integral_le ((memLp_two_iff_integrable_sq hs.aestronglyMeasurable).2 ha)

lemma int_mul {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ :=
  hf.integrable_mul hg

/-- Pairwise orthogonal square-integrable functions: the second moment of the sum is the sum of the second moments. -/
lemma integral_sq_sum_orth {ι : Type*} {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ x, f i x * f j x ∂μ = 0) :
    ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ = ∑ i ∈ s, ∫ x, f i x ^ 2 ∂μ := by
  classical
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => int_mul (hf i hi) (hf j hj)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j hj => int_mul (hf i hi) (hf j hj)]
  exact Finset.sum_eq_single_of_mem i hi fun j hj hji => h i hi j hj (Ne.symm hji)

/-- The mean product of two sums. -/
lemma integral_sum_mul_sum {ι κ : Type*} {μ : Measure α} (s : Finset ι) (t : Finset κ) {f : ι → α → ℝ} {g : κ → α → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) (hg : ∀ j ∈ t, MemLp (g j) 2 μ) :
    ∫ x, (∑ i ∈ s, f i x) * (∑ j ∈ t, g j x) ∂μ = ∑ i ∈ s, ∑ j ∈ t, ∫ x, f i x * g j x ∂μ := by
  simp only [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => int_mul (hf i hi) (hg j hj)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j hj => int_mul (hf i hi) (hg j hj)]

lemma integral_comb3 {μ : Measure α} {a b c : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    ∫ x, (a x + b x + c x) ∂μ = ∫ x, a x ∂μ + ∫ x, b x ∂μ + ∫ x, c x ∂μ := by
  have hab : Integrable (fun x => a x + b x) μ := ha.add hb
  rw [integral_add hab hc, integral_add ha hb]

lemma integral_comb4 {μ : Measure α} {a b c d : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) :
    ∫ x, (a x - b x - c x + d x) ∂μ = ∫ x, a x ∂μ - ∫ x, b x ∂μ - ∫ x, c x ∂μ + ∫ x, d x ∂μ := by
  have hab : Integrable (fun x => a x - b x) μ := ha.sub hb
  have habc : Integrable (fun x => a x - b x - c x) μ := hab.sub hc
  rw [integral_add habc hd, integral_sub hab hc, integral_sub ha hb]

lemma integral_comb6 {μ : Measure α} {a b c d e f : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) (he : Integrable e μ) (hf : Integrable f μ) :
    ∫ x, ((a x + b x + c x) + (d x + e x + f x)) ∂μ
      = (∫ x, a x ∂μ + ∫ x, b x ∂μ + ∫ x, c x ∂μ) + (∫ x, d x ∂μ + ∫ x, e x ∂μ + ∫ x, f x ∂μ) := by
  have h1 : Integrable (fun x => a x + b x + c x) μ := (ha.add hb).add hc
  have h2 : Integrable (fun x => d x + e x + f x) μ := (hd.add he).add hf
  rw [integral_add h1 h2, integral_comb3 ha hb hc, integral_comb3 hd he hf]

end L2

/-! ## Replacing a set of observations by an independent copy -/
section Put
variable {Z : Type*} {K b : ℕ}

/-- `x` with the observations in `B` replaced by those of `y`. -/
def put (B : Finset (Pt K b)) (x y : Pt K b → Z) : Pt K b → Z := fun p => if p ∈ B then y p else x p

lemma put_put (B : Finset (Pt K b)) (x y y' : Pt K b → Z) : put B (put B x y) y' = put B x y' := by
  funext p; unfold put; by_cases hp : p ∈ B <;> simp [hp]

lemma put_mem {B : Finset (Pt K b)} {p : Pt K b} (hp : p ∈ B) (x y : Pt K b → Z) : put B x y p = y p := by simp [put, hp]
lemma put_not_mem {B : Finset (Pt K b)} {p : Pt K b} (hp : p ∉ B) (x y : Pt K b → Z) : put B x y p = x p := by simp [put, hp]

variable [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]

omit [MeasurableSpace Z] in
lemma measurable_put [MeasurableSpace Z] (B : Finset (Pt K b)) :
    Measurable fun q : (Pt K b → Z) × (Pt K b → Z) => put B q.1 q.2 := by
  refine Measurable.of_eval fun p => ?_
  by_cases hp : p ∈ B
  · simp only [put_mem hp]; exact (measurable_pi_apply p).comp measurable_snd
  · simp only [put_not_mem hp]; exact (measurable_pi_apply p).comp measurable_fst

/-- Replacing a set of observations by an independent copy does not change the law of the data. -/
lemma mp_put (B : Finset (Pt K b)) : MeasurePreserving (fun q : (Pt K b → Z) × (Pt K b → Z) => put B q.1 q.2)
    ((dataLaw K b P).prod (dataLaw K b P)) (dataLaw K b P) := by
  refine ⟨measurable_put B, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_put B) (MeasurableSet.univ_pi hs)]
  have h : (fun q : (Pt K b → Z) × (Pt K b → Z) => put B q.1 q.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi fun p => if p ∈ B then Set.univ else s p) ×ˢ (Set.univ.pi fun p => if p ∈ B then s p else Set.univ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, put, ← forall_and]
    refine forall_congr' fun p => ?_
    by_cases hp : p ∈ B <;> simp [hp]
  rw [h, Measure.prod_prod, dataLaw, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ B <;> simp [hp]

lemma mp_update (p : Pt K b) : MeasurePreserving (fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2)
    ((dataLaw K b P).prod P) (dataLaw K b P) := by
  have hm : Measurable fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2 := measurable_update'
  refine ⟨hm, ?_⟩
  have h1 : MeasurePreserving (Prod.map id (Function.eval p) : (Pt K b → Z) × (Pt K b → Z) → (Pt K b → Z) × Z)
      ((dataLaw K b P).prod (dataLaw K b P)) ((dataLaw K b P).prod P) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval (fun _ : Pt K b => P) p)
  have e : (fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2) ∘ (Prod.map id (Function.eval p))
      = fun q : (Pt K b → Z) × (Pt K b → Z) => put {p} q.1 q.2 := by
    funext q i
    by_cases hi : i = p
    · subst hi; simp [put]
    · simp [put, hi]
  rw [← h1.map_eq, Measure.map_map hm h1.measurable, e]
  exact (mp_put P ({p} : Finset (Pt K b))).map_eq

/-! ## The same with a further independent variable `r` -/
variable {R : Type*} [MeasurableSpace R] (η : Measure R) [IsProbabilityMeasure η]

lemma mp_assoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (μ₁ : Measure α) (μ₂ : Measure β)
    (μ₃ : Measure γ) [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] :
    MeasurePreserving (fun q : (α × β) × γ => (q.1.1, (q.1.2, q.2))) ((μ₁.prod μ₂).prod μ₃) (μ₁.prod (μ₂.prod μ₃)) :=
  measurePreserving_prodAssoc μ₁ μ₂ μ₃

lemma mp_assoc' {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (μ₁ : Measure α) (μ₂ : Measure β)
    (μ₃ : Measure γ) [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] :
    MeasurePreserving (fun q : α × (β × γ) => ((q.1, q.2.1), q.2.2)) (μ₁.prod (μ₂.prod μ₃)) ((μ₁.prod μ₂).prod μ₃) :=
  (measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm MeasurableEquiv.prodAssoc

/-- `((x, r), y) ↦ ((x, y), r)` preserves the product measure. -/
lemma mp_right_comm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (μ₁ : Measure α) (μ₂ : Measure β)
    (μ₃ : Measure γ) [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] :
    MeasurePreserving (fun q : (α × β) × γ => ((q.1.1, q.2), q.1.2)) ((μ₁.prod μ₂).prod μ₃) ((μ₁.prod μ₃).prod μ₂) :=
  ((mp_assoc' μ₁ μ₃ μ₂).comp ((MeasurePreserving.id μ₁).prod Measure.measurePreserving_swap)).comp (mp_assoc μ₁ μ₂ μ₃)

lemma mp_putR (B : Finset (Pt K b)) :
    MeasurePreserving (fun q : ((Pt K b → Z) × R) × (Pt K b → Z) => (put B q.1.1 q.2, q.1.2))
      (((dataLaw K b P).prod η).prod (dataLaw K b P)) ((dataLaw K b P).prod η) :=
  ((mp_put P B).prod (MeasurePreserving.id η)).comp (mp_right_comm (dataLaw K b P) η (dataLaw K b P))

lemma mp_updateR (p : Pt K b) :
    MeasurePreserving (fun q : ((Pt K b → Z) × R) × Z => (Function.update q.1.1 p q.2, q.1.2))
      (((dataLaw K b P).prod η).prod P) ((dataLaw K b P).prod η) :=
  ((mp_update P p).prod (MeasurePreserving.id η)).comp (mp_right_comm (dataLaw K b P) η P)

/-- A function centred over `B` is orthogonal to every function that ignores `B`. -/
lemma orth_put (B : Finset (Pt K b)) {F H : (Pt K b → Z) × R → ℝ}
    (hFH : Integrable (fun q => F q * H q) ((dataLaw K b P).prod η))
    (hF : ∀ᵐ q ∂(dataLaw K b P).prod η, ∫ y, F (put B q.1 y, q.2) ∂dataLaw K b P = 0)
    (hH : ∀ x y r, H (put B x y, r) = H (x, r)) : ∫ q, F q * H q ∂(dataLaw K b P).prod η = 0 := by
  have hm := mp_putR P η B
  have h1 : Integrable (fun q : ((Pt K b → Z) × R) × (Pt K b → Z) => F (put B q.1.1 q.2, q.1.2) * H (put B q.1.1 q.2, q.1.2))
      (((dataLaw K b P).prod η).prod (dataLaw K b P)) := hm.integrable_comp_of_integrable hFH
  rw [← mp_integral hm hFH.aestronglyMeasurable, integral_prod _ h1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hF] with q hq
  simp only [hH, Pi.zero_apply]
  rw [integral_mul_const, hq, zero_mul]

/-- The function `φ x r z` evaluated at the observation `z = x p`. -/
def diag (p : Pt K b) (φ : (Pt K b → Z) × (R × Z) → ℝ) (q : (Pt K b → Z) × R) : ℝ := φ (q.1, (q.2, q.1 p))

/-- `φ` ignores observation `p` of the data. -/
def Free (p : Pt K b) (φ : (Pt K b → Z) × (R × Z) → ℝ) : Prop :=
  ∀ x z r z', φ (Function.update x p z, (r, z')) = φ (x, (r, z'))

omit [MeasurableSpace Z] [MeasurableSpace R] in
lemma diag_update {p : Pt K b} {φ : (Pt K b → Z) × (R × Z) → ℝ} (h : Free p φ) (x : Pt K b → Z) (z : Z) (r : R) :
    diag p φ (Function.update x p z, r) = φ (x, (r, z)) := by
  unfold diag; simp only [Function.update_self]; exact h x z r z

lemma measurable_diag (p : Pt K b) {φ : (Pt K b → Z) × (R × Z) → ℝ} (hφ : Measurable φ) : Measurable (diag p φ) := by
  unfold diag
  exact hφ.comp (measurable_fst.prodMk (measurable_snd.prodMk ((measurable_pi_apply p).comp measurable_fst)))

lemma memLp_diag {p : Pt K b} {φ : (Pt K b → Z) × (R × Z) → ℝ} (h : Free p φ) (hφ : Measurable φ)
    (h2 : MemLp φ 2 ((dataLaw K b P).prod (η.prod P))) : MemLp (diag p φ) 2 ((dataLaw K b P).prod η) := by
  refine mp_memLp (mp_updateR P η p) (measurable_diag p hφ) ?_
  simp only [diag_update h]
  exact h2.comp_measurePreserving (mp_assoc (dataLaw K b P) η P)

/-- An observation the model did not see is as good as a fresh one. -/
lemma integral_diag_sq {p : Pt K b} {φ : (Pt K b → Z) × (R × Z) → ℝ} (h : Free p φ) (hφ : Measurable φ) :
    ∫ q, diag p φ q ^ 2 ∂(dataLaw K b P).prod η = ∫ q, φ q ^ 2 ∂(dataLaw K b P).prod (η.prod P) := by
  rw [← mp_integral (mp_updateR P η p) ((measurable_diag p hφ).pow_const 2).aestronglyMeasurable,
    ← mp_integral (mp_assoc (dataLaw K b P) η P) (hφ.pow_const 2).aestronglyMeasurable]
  simp only [diag_update h]

/-- A held-out loss is orthogonal to every function that ignores the held-out observation. -/
lemma orth_diag {p : Pt K b} {φ : (Pt K b → Z) × (R × Z) → ℝ} {H : (Pt K b → Z) × R → ℝ} (h : Free p φ)
    (hφH : Integrable (fun q => diag p φ q * H q) ((dataLaw K b P).prod η))
    (h0 : ∀ᵐ q ∂(dataLaw K b P).prod η, ∫ z, φ (q.1, (q.2, z)) ∂P = 0)
    (hH : ∀ x z r, H (Function.update x p z, r) = H (x, r)) : ∫ q, diag p φ q * H q ∂(dataLaw K b P).prod η = 0 := by
  have hm := mp_updateR P η p
  have h1 : Integrable (fun q : ((Pt K b → Z) × R) × Z =>
      diag p φ (Function.update q.1.1 p q.2, q.1.2) * H (Function.update q.1.1 p q.2, q.1.2))
      (((dataLaw K b P).prod η).prod P) := hm.integrable_comp_of_integrable hφH
  rw [← mp_integral hm hφH.aestronglyMeasurable, integral_prod _ h1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0] with q hq
  simp only [hH, diag_update h, Pi.zero_apply]
  rw [integral_mul_const, hq, zero_mul]

/-! ## Averaging over a set of observations -/

/-- `F` averaged over the observations in `B`, everything else held fixed. -/
noncomputable def avgOver (B : Finset (Pt K b)) (F : (Pt K b → Z) × R → ℝ) (q : (Pt K b → Z) × R) : ℝ :=
  ∫ y, F (put B q.1 y, q.2) ∂dataLaw K b P

omit [IsProbabilityMeasure P] [MeasurableSpace R] in
lemma avgOver_put (B : Finset (Pt K b)) (F : (Pt K b → Z) × R → ℝ) (x y : Pt K b → Z) (r : R) :
    avgOver P B F (put B x y, r) = avgOver P B F (x, r) := by
  unfold avgOver; simp only [put_put]

lemma measurable_avgOver (B : Finset (Pt K b)) {F : (Pt K b → Z) × R → ℝ} (hF : Measurable F) : Measurable (avgOver P B F) := by
  have h : Measurable fun q : ((Pt K b → Z) × R) × (Pt K b → Z) => F (put B q.1.1 q.2, q.1.2) :=
    hF.comp (((measurable_put B).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := dataLaw K b P)).measurable

lemma memLp_avgOver (B : Finset (Pt K b)) {F : (Pt K b → Z) × R → ℝ} (hF : Measurable F)
    (h2 : MemLp F 2 ((dataLaw K b P).prod η)) : MemLp (avgOver P B F) 2 ((dataLaw K b P).prod η) :=
  memLp_integral_right (hF.comp (mp_putR P η B).measurable) (h2.comp_measurePreserving (mp_putR P η B))

/-- `F` minus its average over `B` is centred over `B`. -/
lemma avgOver_sub (B : Finset (Pt K b)) {F : (Pt K b → Z) × R → ℝ} (h2 : Integrable F ((dataLaw K b P).prod η)) :
    ∀ᵐ q ∂(dataLaw K b P).prod η, ∫ y, (F (put B q.1 y, q.2) - avgOver P B F (put B q.1 y, q.2)) ∂dataLaw K b P = 0 := by
  have h1 : Integrable (fun q : ((Pt K b → Z) × R) × (Pt K b → Z) => F (put B q.1.1 q.2, q.1.2))
      (((dataLaw K b P).prod η).prod (dataLaw K b P)) := (mp_putR P η B).integrable_comp_of_integrable h2
  filter_upwards [h1.prod_right_ae] with q hq
  simp only [avgOver_put]
  rw [integral_sub hq (integrable_const _), integral_const, probReal_univ, one_smul]
  exact sub_self _

end Put
end Ladder
