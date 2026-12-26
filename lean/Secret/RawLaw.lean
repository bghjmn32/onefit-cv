import Secret.ConjBlock
import Secret.PostMom
/-! # Raw data as an image of two independent standard normal vectors, and second moments of sums
over coordinates -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret
variable {K b d : ℕ}

/-- Coordinates of the mean and of the noise of the first vectors. -/
abbrev Ux (K b d : ℕ) := Fin d ⊕ (Pt K b × Fin d)

/-- Raw data built from the mean and noise of the first vectors, and the second vectors. -/
noncomputable def raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) : Pt K b → Raw d :=
  fun p => (fun j => sc d * q.1 (Sum.inl j) + q.1 (Sum.inr (p, j)), fun j => q.2 (p, j))

theorem measurable_raw : Measurable (raw (K := K) (b := b) (d := d)) := by unfold raw; fun_prop

/-- The two groups of coordinates are independent standard normals. -/
noncomputable def rawN (K b d : ℕ) : Measure ((Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) := (gs (Ux K b d)).prod (gs (Pt K b × Fin d))

instance : IsProbabilityMeasure (rawN K b d) := by unfold rawN; infer_instance

theorem dataLaw_raw : dataLaw K b d = (rawN K b d).map raw := by
  have m1 : MeasurePreserving (fun x : Ux K b d → ℝ => ((fun i => x (Sum.inl i)), fun j => x (Sum.inr j))) (gs (Ux K b d))
      ((gs (Fin d)).prod (gs (Pt K b × Fin d))) := ⟨by fun_prop, NetPrice.gs_sum⟩
  have m2 := m1.prod (MeasurePreserving.id (gs (Pt K b × Fin d)))
  have m3 := measurePreserving_prodAssoc (gs (Fin d)) (gs (Pt K b × Fin d)) (gs (Pt K b × Fin d))
  have h1 := (PolyPrice.mp_curry (ι := Pt K b) (κ := Fin d) (gaussianReal 0 1)).prod (PolyPrice.mp_curry (ι := Pt K b) (κ := Fin d) (gaussianReal 0 1))
  have h2 := (measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Pt K b) (fun _ => gs (Fin d)) (fun _ => gs (Fin d))).symm
  have m4 := (MeasurePreserving.id (gs (Fin d))).prod (h2.comp h1)
  have m5 : MeasurePreserving (fun q : (Fin d → ℝ) × (Pt K b → Raw d) => shift q.1 q.2)
      ((gs (Fin d)).prod (sampleLaw K b (pop 0))) (dataLaw K b d) := ⟨measurable_shift, rfl⟩
  exact (m5.comp (m4.comp (m3.comp m2))).map_eq.symm

theorem isProb_dataLaw : IsProbabilityMeasure (dataLaw K b d) := by
  rw [dataLaw_raw]; exact (Measure.isProbabilityMeasure_map_iff measurable_raw.aemeasurable).2 inferInstance

/-- Mean square of a linear form, as an extended integral. -/
theorem lint_sq {ι : Type*} [Fintype ι] (w : ι → ℝ) : ∫⁻ y, ENNReal.ofReal (dot w y ^ 2) ∂gs ι = ENNReal.ofReal (dot w w) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (sq_lin w).1 (ae_of_all _ fun y => sq_nonneg _), (sq_lin w).2]

/-- Mean square of `∑_i ⟨u_i, y⟩ ⟨w_i, y⟩ - c` when the pairs are uncorrelated for different `i`. -/
theorem mse_rows {ι : Type*} [Fintype ι] (u w : Fin d → ι → ℝ) {A B C : ℝ} (hu : ∀ i j, dot (u i) (u j) = if i = j then A else 0)
    (hw : ∀ i j, dot (w i) (w j) = if i = j then B else 0) (h : ∀ i j, dot (u i) (w j) = if i = j then C else 0) (c : ℝ) :
    Integrable (fun y => (∑ i, dot (u i) y * dot (w i) y - c) ^ 2) (gs ι) ∧
      ∫ y, (∑ i, dot (u i) y * dot (w i) y - c) ^ 2 ∂gs ι = d * (A * B + C ^ 2) + (d * C - c) ^ 2 := by
  classical
  have h1 : ∀ y : ι → ℝ, ∑ i, dot (u i) y * dot (w i) y = ∑ i : Fin d, 1 * ((u i ⬝ᵥ y) * (w i ⬝ᵥ y)) := fun y =>
    Finset.sum_congr rfl fun i _ => by rw [one_mul]; rfl
  have i1 := PriceOfTable.BB.integrable_avg_sq (κ := ι) (fun _ : Fin d => (1 : ℝ)) u w c
  have i2 := PriceOfTable.BB.avg_mse (κ := ι) (fun _ : Fin d => (1 : ℝ)) u w c
  simp only [h1]
  refine ⟨i1, i2.trans ?_⟩
  have e1 : ∀ i j : Fin d, u i ⬝ᵥ u j = if i = j then A else 0 := hu
  have e2 : ∀ i j : Fin d, w i ⬝ᵥ w j = if i = j then B else 0 := hw
  have e3 : ∀ i j : Fin d, u i ⬝ᵥ w j = if i = j then C else 0 := h
  have e4 : ∀ i j : Fin d, w i ⬝ᵥ u j = if i = j then C else 0 := fun i j => by
    rw [dotProduct_comm, e3]; simp only [eq_comm]
  simp only [e1, e2, e3, e4, ite_true, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e5 : ∀ i j : Fin d, ((if i = j then A else 0) * (if i = j then B else 0) + (if i = j then C else 0) * if i = j then C else 0)
      = if i = j then A * B + C ^ 2 else 0 := fun i j => by
    split_ifs
    · ring
    · ring
  simp only [e5, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem lint_rows {ι : Type*} [Fintype ι] (u w : Fin d → ι → ℝ) {A B C : ℝ} (hu : ∀ i j, dot (u i) (u j) = if i = j then A else 0)
    (hw : ∀ i j, dot (w i) (w j) = if i = j then B else 0) (h : ∀ i j, dot (u i) (w j) = if i = j then C else 0) (c : ℝ) :
    ∫⁻ y, ENNReal.ofReal ((∑ i, dot (u i) y * dot (w i) y - c) ^ 2) ∂gs ι = ENNReal.ofReal (d * (A * B + C ^ 2) + (d * C - c) ^ 2) := by
  have h1 := mse_rows u w hu hw h c
  rw [← ofReal_integral_eq_lintegral_ofReal h1.1 (ae_of_all _ fun y => sq_nonneg _), h1.2]

/-- Markov's inequality for the raw data, with the expectation taken in the two groups of normals. -/
theorem raw_markov {F : (Pt K b → Raw d) → ℝ} (hF : Measurable F) (_h0 : ∀ x, 0 ≤ F x) {v s : ℝ} (hv : 0 ≤ v) (hs : 0 < s)
    (h : ∫⁻ q, ENNReal.ofReal (F (raw q)) ∂rawN K b d ≤ ENNReal.ofReal v) : (dataLaw K b d).real {x | ¬ F x ≤ s} ≤ v / s := by
  have h1 := mul_meas_ge_le_lintegral (μ := dataLaw K b d) hF.ennreal_ofReal (ENNReal.ofReal s)
  have h2 : ∫⁻ x, ENNReal.ofReal (F x) ∂dataLaw K b d = ∫⁻ q, ENNReal.ofReal (F (raw q)) ∂rawN K b d := by
    rw [dataLaw_raw, lintegral_map hF.ennreal_ofReal measurable_raw]
  have i0 : IsProbabilityMeasure (dataLaw K b d) := isProb_dataLaw
  rw [h2] at h1
  have h3 : ENNReal.ofReal s * dataLaw K b d {x | ¬ F x ≤ s} ≤ ENNReal.ofReal v := by
    refine (mul_le_mul_right (measure_mono fun x hx => ?_) _).trans (h1.trans h)
    exact ENNReal.ofReal_le_ofReal (not_le.1 hx).le
  have h4 : dataLaw K b d {x | ¬ F x ≤ s} = ENNReal.ofReal ((dataLaw K b d).real {x | ¬ F x ≤ s}) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [h4, ← ENNReal.ofReal_mul hs.le, ENNReal.ofReal_le_ofReal_iff hv] at h3
  rw [le_div_iff₀ hs]
  linarith

end Secret
