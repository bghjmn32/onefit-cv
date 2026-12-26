import Reciprocity.Rows
/-! # Losses of an arbitrary model at rows it was not trained on

A sample is a family `x : ι → Z` of independent rows, `u` is a seed. A model is given by its training rows `W` and by any function
`ℓ` of the labelled family of these rows, of the seed and of the scored row. `lossAt ℓ i` is its loss at the row `i` of the sample,
`risk ℓ P` its mean loss at a fresh row, `dev ℓ P i` the difference. If `i` is not a training row, `dev ℓ P i` has mean zero over the
row `i` alone, so it is orthogonal to everything that ignores the row `i`. -/

open MeasureTheory ProbabilityTheory Finset

namespace DoubleDifference

section L2
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Averaging out one of two independent variables keeps square integrability. -/
lemma memLp_mean_right {μ : Measure α} {ρ : Measure β} [SFinite μ] [IsProbabilityMeasure ρ] {G : α × β → ℝ}
    (h : MemLp G 2 (μ.prod ρ)) : MemLp (fun a => ∫ y, G (a, y) ∂ρ) 2 μ := by
  have hm : AEStronglyMeasurable (fun a => ∫ y, G (a, y) ∂ρ) μ := h.aestronglyMeasurable.integral_prod_right'
  rw [memLp_two_iff_integrable_sq hm]
  have h2 : Integrable (fun q => G q ^ 2) (μ.prod ρ) := h.integrable_sq
  refine Integrable.mono' h2.integral_prod_left (hm.pow 2) ?_
  filter_upwards [h2.prod_right_ae, h.aestronglyMeasurable.prodMk_left] with a ha hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Ladder.sq_integral_le ((memLp_two_iff_integrable_sq hs).2 ha)

end L2

section Orth
variable {Z 𝒰 ι : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι]
  {P : Measure Z} {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

/-- A function with mean zero over the row `i` is orthogonal to every function that ignores the row `i`. -/
theorem orth_row {Φ ψ : (ι → Z) × 𝒰 → ℝ} (hΦ : MemLp Φ 2 ((Measure.pi fun _ => P).prod ν))
    (hψ : MemLp ψ 2 ((Measure.pi fun _ => P).prod ν)) (i : ι) (h0 : ∀ x u, ∫ z, Φ (Function.update x i z, u) ∂P = 0)
    (hf : ∀ x y u, ψ (Function.update x i y, u) = ψ (x, u)) : ∫ ω, Φ ω * ψ ω ∂(Measure.pi fun _ => P).prod ν = 0 := by
  have I := Ladder.int_mul hΦ hψ
  have I' : Integrable (fun q : (ι → Z) × (𝒰 × Z) => Φ (Function.update q.1 i q.2.2, q.2.1) * ψ (q.1, q.2.1))
      ((Measure.pi fun _ : ι => P).prod (ν.prod P)) := by
    have := (Reciprocity.mp_upd (P := P) (ν := ν) i).integrable_comp_of_integrable I
    simpa only [Function.comp_def, hf] using this
  rw [← Ladder.mp_integral (Reciprocity.mp_upd i) I.aestronglyMeasurable]
  simp only [hf]
  have a := measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) ν P
  have I2 : Integrable (fun q : ((ι → Z) × 𝒰) × Z => Φ (Function.update q.1.1 i q.2, q.1.2) * ψ (q.1.1, q.1.2))
      (((Measure.pi fun _ : ι => P).prod ν).prod P) := a.integrable_comp_of_integrable I'
  rw [← Ladder.mp_integral a I'.aestronglyMeasurable]
  refine (integral_prod _ I2).trans (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_))
  show ∫ z, Φ (Function.update q.1 i z, q.2) * ψ (q.1, q.2) ∂P = 0
  rw [integral_mul_const, h0, zero_mul]

/-- A function with mean zero over one row has mean zero. -/
theorem mean_row {Φ : (ι → Z) × 𝒰 → ℝ} (hΦ : MemLp Φ 2 ((Measure.pi fun _ => P).prod ν)) (i : ι)
    (h0 : ∀ x u, ∫ z, Φ (Function.update x i z, u) ∂P = 0) : ∫ ω, Φ ω ∂(Measure.pi fun _ => P).prod ν = 0 := by
  have := orth_row hΦ (memLp_const (1 : ℝ)) i h0 fun _ _ _ => rfl
  simpa only [mul_one] using this

end Orth

section Model
variable {Z 𝒰 ι : Type*}

/-- The loss of the model at the row `i` of the sample. -/
def lossAt {W : Finset ι} (ℓ : (W → Z) × 𝒰 × Z → ℝ) (i : ι) (ω : (ι → Z) × 𝒰) : ℝ := ℓ (fun j => ω.1 j, ω.2, ω.1 i)

/-- The mean loss of the model at a fresh row. -/
noncomputable def risk [MeasurableSpace Z] {W : Finset ι} (ℓ : (W → Z) × 𝒰 × Z → ℝ) (P : Measure Z) (ω : (ι → Z) × 𝒰) : ℝ :=
  ∫ ζ, ℓ (fun j => ω.1 j, ω.2, ζ) ∂P

/-- The loss at the row `i` minus the risk. -/
noncomputable def dev [MeasurableSpace Z] {W : Finset ι} (ℓ : (W → Z) × 𝒰 × Z → ℝ) (P : Measure Z) (i : ι) (ω : (ι → Z) × 𝒰) : ℝ :=
  lossAt ℓ i ω - risk ℓ P ω

variable [MeasurableSpace Z] [MeasurableSpace 𝒰] {P : Measure Z} {ν : Measure 𝒰} {W W' : Finset ι}
  {ℓ : (W → Z) × 𝒰 × Z → ℝ} {ℓ' : (W' → Z) × 𝒰 × Z → ℝ} {i j : ι}

omit [MeasurableSpace Z] in
lemma restrict_update [DecidableEq ι] (hi : i ∉ W) (x : ι → Z) (y : Z) :
    (fun j : W => Function.update x i y j) = fun j : W => x j :=
  funext fun j => Function.update_of_ne (fun h : (j : ι) = i => hi (h ▸ j.2)) _ _

omit [MeasurableSpace 𝒰] in
lemma risk_update [DecidableEq ι] (hi : i ∉ W) (x : ι → Z) (y : Z) (u : 𝒰) : risk ℓ P (Function.update x i y, u) = risk ℓ P (x, u) := by
  unfold risk
  simp only [restrict_update hi]

omit [MeasurableSpace 𝒰] in
lemma dev_update_self [DecidableEq ι] (hi : i ∉ W) (x : ι → Z) (y : Z) (u : 𝒰) :
    dev ℓ P i (Function.update x i y, u) = ℓ (fun j => x j, u, y) - risk ℓ P (x, u) := by
  unfold dev lossAt
  rw [risk_update hi]
  simp only [restrict_update hi, Function.update_self]

omit [MeasurableSpace 𝒰] in
lemma dev_update_other [DecidableEq ι] (hi : i ∉ W) (hij : j ≠ i) (x : ι → Z) (y : Z) (u : 𝒰) :
    dev ℓ P j (Function.update x i y, u) = dev ℓ P j (x, u) := by
  unfold dev lossAt
  rw [risk_update hi]
  simp only [restrict_update hi, Function.update_of_ne hij]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

omit [MeasurableSpace 𝒰] in
/-- Over a row that the model was not trained on, the loss minus the risk has mean zero. -/
lemma dev_mean_row [DecidableEq ι] (hi : i ∉ W) (x : ι → Z) (u : 𝒰) : ∫ y, dev ℓ P i (Function.update x i y, u) ∂P = 0 := by
  simp only [dev_update_self hi]
  exact PriceOfTable.integral_center _

variable [Fintype ι]

/-- The training rows, the seed and an unseen row are independent. -/
lemma mp_unseen (hi : i ∉ W) : MeasurePreserving (fun ω : (ι → Z) × 𝒰 => ((fun j : W => ω.1 j), (ω.2, ω.1 i)))
    ((Measure.pi fun _ => P).prod ν) ((Measure.pi fun _ => P).prod (ν.prod P)) := by
  have c := ((MeasurePreserving.id (Measure.pi fun _ : W => P)).prod (Reciprocity.mp_point P)).comp
    (Reciprocity.mp_two P (e₁ := ((↑) : W → ι)) (e₂ := fun _ : Unit => i) Subtype.val_injective (fun _ _ _ => Subsingleton.elim _ _)
      fun k _ (e : (k : ι) = i) => hi (e ▸ k.2))
  exact ((MeasurePreserving.id (Measure.pi fun _ : W => P)).prod Measure.measurePreserving_swap).comp
    ((measurePreserving_prodAssoc (Measure.pi fun _ : W => P) P ν).comp (c.prod (MeasurePreserving.id ν)))

lemma memLp_lossAt (hℓ : MemLp ℓ 2 ((Measure.pi fun _ => P).prod (ν.prod P))) (hi : i ∉ W) :
    MemLp (lossAt ℓ i) 2 ((Measure.pi fun _ => P).prod ν) := hℓ.comp_measurePreserving (mp_unseen hi)

lemma memLp_risk (hℓ : MemLp ℓ 2 ((Measure.pi fun _ => P).prod (ν.prod P))) : MemLp (risk (ι := ι) ℓ P) 2 ((Measure.pi fun _ => P).prod ν) := by
  have h := memLp_mean_right (hℓ.comp_measurePreserving (measurePreserving_prodAssoc (Measure.pi fun _ : W => P) ν P))
  exact h.comp_measurePreserving ((PriceOfTable.mp_comp_inj P (e := ((↑) : W → ι)) Subtype.val_injective).prod (MeasurePreserving.id ν))

lemma memLp_dev (hℓ : MemLp ℓ 2 ((Measure.pi fun _ => P).prod (ν.prod P))) (hi : i ∉ W) :
    MemLp (dev ℓ P i) 2 ((Measure.pi fun _ => P).prod ν) := (memLp_lossAt hℓ hi).sub (memLp_risk hℓ)

variable [DecidableEq ι]

/-- If the row `i` is unknown to both models, the deviations at `i` and at another row are uncorrelated. -/
theorem dev_orth (hℓ : MemLp ℓ 2 ((Measure.pi fun _ => P).prod (ν.prod P))) (hℓ' : MemLp ℓ' 2 ((Measure.pi fun _ => P).prod (ν.prod P)))
    (hi : i ∉ W) (hi' : i ∉ W') (hj : j ∉ W') (hij : j ≠ i) :
    ∫ ω, dev ℓ P i ω * dev ℓ' P j ω ∂(Measure.pi fun _ => P).prod ν = 0 :=
  orth_row (memLp_dev hℓ hi) (memLp_dev hℓ' hj) i (dev_mean_row hi) (dev_update_other hi' hij)

/-- At a row that is unknown to both models the mean product of the deviations does not depend on the row. -/
theorem dev_same (hℓ : MemLp ℓ 2 ((Measure.pi fun _ => P).prod (ν.prod P))) (hℓ' : MemLp ℓ' 2 ((Measure.pi fun _ => P).prod (ν.prod P)))
    (hi : i ∉ W) (hi' : i ∉ W') :
    ∫ ω, dev ℓ P i ω * dev ℓ' P i ω ∂(Measure.pi fun _ => P).prod ν
      = ∫ q : (ι → Z) × (𝒰 × Z), (ℓ (fun j => q.1 j, q.2.1, q.2.2) - risk ℓ P (q.1, q.2.1))
          * (ℓ' (fun j => q.1 j, q.2.1, q.2.2) - risk ℓ' P (q.1, q.2.1)) ∂(Measure.pi fun _ => P).prod (ν.prod P) := by
  rw [← Ladder.mp_integral (Reciprocity.mp_upd i) (Ladder.int_mul (memLp_dev hℓ hi) (memLp_dev hℓ' hi')).aestronglyMeasurable]
  simp only [dev_update_self hi, dev_update_self hi']

lemma dev_mean (hℓ : MemLp ℓ 2 ((Measure.pi fun _ => P).prod (ν.prod P))) (hi : i ∉ W) :
    ∫ ω, dev ℓ P i ω ∂(Measure.pi fun _ => P).prod ν = 0 := mean_row (memLp_dev hℓ hi) i (dev_mean_row hi)

end Model

end DoubleDifference
