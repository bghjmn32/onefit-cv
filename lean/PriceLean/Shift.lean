import PriceLean.Many
/-! # Total variation: translations and products -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

lemma pdf_shift_le {a a' x : ℝ} (h : (x - a') ^ 2 ≤ (x - a) ^ 2) : gaussianPDF a 1 x ≤ gaussianPDF a' 1 x := by
  unfold gaussianPDF gaussianPDFReal
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  simp only [NNReal.coe_one, mul_one]
  linarith

lemma pdf_le_one (a x : ℝ) : gaussianPDF a 1 x ≤ 1 := by
  unfold gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    simp only [NNReal.coe_one, mul_one]
    linarith [Real.pi_gt_three]
  have h2 : Real.exp (-(x - a) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    simp only [NNReal.coe_one, mul_one]
    have := sq_nonneg (x - a)
    linarith
  exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans (by norm_num)

lemma gauss_real_mono {a a' : ℝ} {S : Set ℝ} (h : ∀ x ∈ S, gaussianPDF a 1 x ≤ gaussianPDF a' 1 x) :
    (gaussianReal a 1).real S ≤ (gaussianReal a' 1).real S := by
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero]
  exact setLIntegral_mono (measurable_gaussianPDF _ _) h

lemma gauss_interval_le {c : ℝ} (hc : 0 ≤ c) : (gaussianReal 0 1).real (Ioc (-c) c) ≤ 2 * c := by
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
  rw [gaussianReal_apply _ one_ne_zero]
  calc ∫⁻ x in Ioc (-c) c, gaussianPDF 0 1 x ≤ ∫⁻ _ in Ioc (-c) c, 1 :=
        lintegral_mono fun x => pdf_le_one 0 x
    _ = ENNReal.ofReal (2 * c) := by
        rw [setLIntegral_one, Real.volume_Ioc]; congr 1; ring

lemma shift_one_nonneg {a : ℝ} (ha : 0 ≤ a) : TVLe (gaussianReal a 1) (gaussianReal 0 1) a := by
  refine tvLe_of_one_sided fun S hS => ?_
  set A : Set ℝ := Ioi (a / 2) with hA
  have mA : MeasurableSet A := measurableSet_Ioi
  have e1 := measureReal_inter_add_sdiff (μ := gaussianReal a 1) (s := S) mA
  have e2 := measureReal_inter_add_sdiff (μ := gaussianReal 0 1) (s := S) mA
  have e3 := measureReal_inter_add_sdiff (μ := gaussianReal a 1) (s := A) hS
  have e4 := measureReal_inter_add_sdiff (μ := gaussianReal 0 1) (s := A) hS
  have i1 : (gaussianReal a 1).real (S \ A) ≤ (gaussianReal 0 1).real (S \ A) := by
    refine gauss_real_mono fun x hx => pdf_shift_le ?_
    have : x ≤ a / 2 := not_lt.1 hx.2
    nlinarith
  have i2 : (gaussianReal 0 1).real (A \ S) ≤ (gaussianReal a 1).real (A \ S) := by
    refine gauss_real_mono fun x hx => pdf_shift_le ?_
    have : a / 2 < x := hx.1
    nlinarith
  have i3 : (gaussianReal a 1).real A ≤ (gaussianReal 0 1).real A + a := by
    have e : gaussianReal a 1 = (gaussianReal 0 1).map (fun x => x + a) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [e, map_measureReal_apply (by fun_prop) mA]
    have sub : (fun x : ℝ => x + a) ⁻¹' A ⊆ A ∪ Ioc (-(a / 2)) (a / 2) := by
      intro x hx
      have hx' : a / 2 < x + a := hx
      by_cases h : a / 2 < x
      · exact Or.inl h
      · exact Or.inr ⟨by linarith, not_lt.1 h⟩
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    have := gauss_interval_le (c := a / 2) (by linarith)
    linarith
  rw [inter_comm A S] at e3 e4
  linarith

lemma shift_one (a : ℝ) : TVLe (gaussianReal a 1) (gaussianReal 0 1) |a| := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]; exact shift_one_nonneg h
  · rw [abs_of_nonpos h]
    have := (shift_one_nonneg (a := -a) (by linarith)).map (f := fun x => x + a) (by fun_prop)
    rw [gaussianReal_map_add_const, gaussianReal_map_add_const, neg_add_cancel, zero_add] at this
    exact this.symm

section Pi
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [MeasurableSpace α]

lemma pi_update_map (ρ : ι → Measure α) [∀ i, IsProbabilityMeasure (ρ i)] (p : ι) (Q : Measure α)
    [IsProbabilityMeasure Q] :
    ((Measure.pi ρ).prod Q).map (fun q : (ι → α) × α => Function.update q.1 p q.2)
      = Measure.pi (Function.update ρ p Q) := by
  have m : Measurable fun q : (ι → α) × α => Function.update q.1 p q.2 := measurable_update'
  have inst : ∀ i, IsProbabilityMeasure (Function.update ρ p Q i) := by
    intro i
    by_cases h : i = p
    · subst h; simpa
    · simpa [h] using (inferInstance : IsProbabilityMeasure (ρ i))
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply m (.univ_pi hs)]
  have e : (fun q : (ι → α) × α => Function.update q.1 p q.2) ⁻¹' (Set.univ.pi s)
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
    ← Finset.prod_erase_mul (Finset.univ) (fun i => (Function.update ρ p Q i) (s i)) (Finset.mem_univ p)]
  simp only [Function.update_self, measure_univ, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [(Finset.mem_erase.1 hi).1]

lemma TVLe.pi_update {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (h : TVLe μ ν ε) (ρ : ι → Measure α) [∀ i, IsProbabilityMeasure (ρ i)] (p : ι) :
    TVLe (Measure.pi (Function.update ρ p μ)) (Measure.pi (Function.update ρ p ν)) ε := by
  rw [← pi_update_map, ← pi_update_map]
  exact (h.prod_left _).map measurable_update'

theorem TVLe.pi_sum (μ ν : ι → Measure α) [hμ : ∀ i, IsProbabilityMeasure (μ i)]
    [hν : ∀ i, IsProbabilityMeasure (ν i)] {ε : ι → ℝ} (h : ∀ i, TVLe (μ i) (ν i) (ε i)) :
    TVLe (Measure.pi μ) (Measure.pi ν) (∑ i, ε i) := by
  have key : ∀ A : Finset ι, TVLe (Measure.pi fun i => if i ∈ A then μ i else ν i) (Measure.pi ν)
      (∑ i ∈ A, ε i) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa using TVLe.refl (Measure.pi ν) le_rfl
    | insert a A ha ih =>
      have inst : ∀ i, IsProbabilityMeasure (if i ∈ A then μ i else ν i) := by
        intro i; split_ifs
        · exact hμ i
        · exact hν i
      have s := (h a).pi_update (fun i => if i ∈ A then μ i else ν i) a
      have e1 : Function.update (fun i => if i ∈ A then μ i else ν i) a (μ a)
          = fun i => if i ∈ insert a A then μ i else ν i := by
        funext i
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      have e2 : Function.update (fun i => if i ∈ A then μ i else ν i) a (ν a)
          = fun i => if i ∈ A then μ i else ν i := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [ha]
        · simp [hi]
      rw [e1, e2] at s
      rw [Finset.sum_insert ha]
      exact s.trans ih
  simpa using key Finset.univ

end Pi

/-- Law of a standard normal vector. -/
noncomputable def stdG (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdG ι) := by unfold stdG; infer_instance

variable {ι : Type*} [Fintype ι]

theorem shift_pi (s : ι → ℝ) : TVLe ((stdG ι).map fun x i => s i + x i) (stdG ι) (∑ i, |s i|) := by
  classical
  have e : (stdG ι).map (fun x i => s i + x i) = Measure.pi fun i => gaussianReal (s i) 1 := by
    have h : ∀ i, (gaussianReal 0 1).map (fun x => s i + x) = gaussianReal (s i) 1 := fun i => by
      rw [gaussianReal_map_const_add, zero_add]
    have inst : ∀ i, SigmaFinite ((gaussianReal 0 1).map (fun x => s i + x)) := fun i => by
      rw [h]; infer_instance
    rw [stdG, Measure.pi_map_pi (f := fun i x => s i + x) (fun i => by fun_prop)]
    simp only [h]
  rw [e]
  exact TVLe.pi_sum _ _ fun i => shift_one (s i)

theorem shift_scaled {r : ℝ} (hr : 0 < r) (s s' : ι → ℝ) :
    TVLe ((stdG ι).map fun x i => s i + r * x i) ((stdG ι).map fun x i => s' i + r * x i)
      (∑ i, |s i - s' i| / r) := by
  have h := (shift_pi fun i => (s i - s' i) / r).map (f := fun (y : ι → ℝ) i => s' i + r * y i) (by fun_prop)
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
  have e : (fun (y : ι → ℝ) i => s' i + r * y i) ∘ (fun (x : ι → ℝ) i => (s i - s' i) / r + x i)
      = fun x i => s i + r * x i := by
    funext x i
    simp only [Function.comp]
    field_simp
    ring
  rw [e] at h
  have e2 : ∑ i, |(s i - s' i) / r| = ∑ i, |s i - s' i| / r :=
    Finset.sum_congr rfl fun i _ => by rw [abs_div, abs_of_pos hr]
  rwa [e2] at h

end PriceOfTable
