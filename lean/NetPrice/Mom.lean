import NetPrice.Gram
/-! # Second moments used in the comparison -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable

/-- `E(N² - 1)²`. -/
noncomputable def c4 : ℝ := ∫ x, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1

lemma c4_nonneg : 0 ≤ c4 := integral_nonneg fun _ => sq_nonneg _

lemma memLp_sq : MemLp (fun x : ℝ => x ^ 2 - 1) 2 (gaussianReal 0 1) := by
  have h : MemLp (fun x : ℝ => x) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  have h2 : MemLp (fun x : ℝ => x * x) 2 (gaussianReal 0 1) :=
    h.mul (p := 4) (q := 4) (r := 2) h (hpqr := ⟨by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num⟩)
  have h3 := h2.sub (memLp_const (1 : ℝ))
  refine h3.ae_eq (ae_of_all _ fun x => ?_)
  simp [sq]

lemma integral_sq_sub : ∫ x : ℝ, (x ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  have h1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) (by rw [integral_id_gaussianReal])] at h
    simpa using h
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  rw [integral_sub h2 (integrable_const _), h1]; simp

section
variable {ι : Type*} [Fintype ι]

lemma integral_normsq (ι : Type*) [Fintype ι] :
    Integrable (fun h : ι → ℝ => (dot h h - Fintype.card ι) ^ 2) (gs ι) ∧
      ∫ h, (dot h h - Fintype.card ι) ^ 2 ∂gs ι = c4 * Fintype.card ι := by
  have e : ∀ h : ι → ℝ, dot h h - Fintype.card ι = ∑ i, (h i ^ 2 - 1) := by
    intro h; simp [dot, sq, Finset.sum_sub_distrib]
  have hv := variance_sum_pi (ι := ι) (μ := fun _ => gaussianReal 0 1) (X := fun _ x => x ^ 2 - 1) fun _ => memLp_sq
  have hm : ∀ i, MemLp (fun h : ι → ℝ => h i ^ 2 - 1) 2 (gs ι) := fun i =>
    memLp_sq.comp_measurePreserving (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)
  have hS : MemLp (fun h : ι → ℝ => ∑ i, (h i ^ 2 - 1)) 2 (gs ι) := memLp_finsetSum _ fun i _ => hm i
  have h0 : ∫ h : ι → ℝ, ∑ i, (h i ^ 2 - 1) ∂gs ι = 0 := by
    rw [integral_finsetSum _ fun i _ => (hm i).integrable (by norm_num)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h5 := integral_map (μ := gs ι) (φ := fun h => h i) (f := fun x : ℝ => x ^ 2 - 1)
      (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [← h5]
    have h6 : (gs ι).map (fun h => h i) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq
    rw [h6, integral_sq_sub]
  have c0 : Var[fun x : ℝ => x ^ 2 - 1; gaussianReal 0 1] = c4 := by
    rw [variance_of_integral_eq_zero (by fun_prop) integral_sq_sub]; rfl
  have e2 : (∑ i, fun h : ι → ℝ => h i ^ 2 - 1) = fun h => ∑ i, (h i ^ 2 - 1) := by ext h; simp
  rw [e2] at hv
  have hv2 : Var[fun h : ι → ℝ => ∑ i, (h i ^ 2 - 1); gs ι] = ∑ _i : ι, c4 := by
    refine hv.trans (Finset.sum_congr rfl fun i _ => c0)
  rw [variance_of_integral_eq_zero hS.aemeasurable h0] at hv2
  simp only [e]
  refine ⟨hS.integrable_sq, hv2.trans ?_⟩
  simp [mul_comm]

lemma integral_normsq_div (d : ℕ) (hd : 0 < d) :
    Integrable (fun h : Fin d → ℝ => (dot h h / d - 1) ^ 2) (gs (Fin d)) ∧
      ∫ h, (dot h h / d - 1) ^ 2 ∂gs (Fin d) = c4 / d := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  obtain ⟨h1, h2⟩ := integral_normsq (Fin d)
  rw [Fintype.card_fin] at h1 h2
  have e : ∀ h : Fin d → ℝ, (dot h h / d - 1) ^ 2 = ((d : ℝ) ^ 2)⁻¹ * (dot h h - d) ^ 2 := by
    intro h; field_simp
  simp only [e]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, h2]; field_simp

lemma integral_dot_self (ι : Type*) [Fintype ι] :
    Integrable (fun h : ι → ℝ => dot h h) (gs ι) ∧ ∫ h, dot h h ∂gs ι = Fintype.card ι := by
  have h1 : ∀ i, Integrable (fun h : ι → ℝ => h i * h i) (gs ι) := fun i => by
    have := ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)).integrable_sq
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [sq]
  unfold dot
  refine ⟨integrable_finsetSum _ fun i _ => h1 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h1 i]
  have h2 : ∀ i, ∫ h : ι → ℝ, h i * h i ∂gs ι = 1 := by
    intro i
    classical
    have := integral_dot_sq (fun j => if j = i then (1 : ℝ) else 0)
    simp only [dot_single] at this
    simp only [← sq]; rw [this]; simp
  simp [h2]

lemma integral_dot_pair (ι : Type*) [Fintype ι] :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => dot p.1 p.2 ^ 2) ((gs ι).prod (gs ι)) ∧
      ∫ p, dot p.1 p.2 ^ 2 ∂(gs ι).prod (gs ι) = Fintype.card ι := by
  have m : Measurable fun p : (ι → ℝ) × (ι → ℝ) => dot p.1 p.2 ^ 2 :=
    (measurable_dot₂ measurable_fst measurable_snd).pow_const 2
  have hi : ∀ u : ι → ℝ, Integrable (fun v => dot u v ^ 2) (gs ι) := fun u => by
    have h := (memLp_lin (fun _ : Unit => u)).integrable_sq
    simp only [lin_unit] at h
    rw [gs_eq, integrable_map_measure ((measurable_dot u).pow_const 2).aestronglyMeasurable
      (measurable_pi_apply ()).aemeasurable]
    exact h
  have hI : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => dot p.1 p.2 ^ 2) ((gs ι).prod (gs ι)) := by
    rw [integrable_prod_iff m.aestronglyMeasurable]
    refine ⟨ae_of_all _ hi, ?_⟩
    refine (integral_dot_self ι).1.congr (ae_of_all _ fun u => ?_)
    simp only [Real.norm_eq_abs, abs_pow, sq_abs]
    exact (integral_dot_sq u).symm
  refine ⟨hI, ?_⟩
  rw [integral_prod _ hI]
  simp only [integral_dot_sq]
  exact (integral_dot_self ι).2

end

lemma integral_sqrt_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (h0 : ∀ a, 0 ≤ f a) :
    Integrable (fun a => √(f a)) μ ∧ ∫ a, √(f a) ∂μ ≤ √(∫ a, f a ∂μ) := by
  have hm : AEStronglyMeasurable (fun a => √(f a)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have h2 : MemLp (fun a => √(f a)) 2 μ := by
    rw [memLp_two_iff_integrable_sq hm]
    exact hf.congr (ae_of_all _ fun a => (Real.sq_sqrt (h0 a)).symm)
  refine ⟨h2.integrable (by norm_num), Real.le_sqrt_of_sq_le ?_⟩
  have h3 := variance_nonneg (fun a => √(f a)) μ
  rw [variance_eq_sub h2] at h3
  simp only [Pi.pow_apply, Real.sq_sqrt (h0 _)] at h3
  linarith

end NetPrice
