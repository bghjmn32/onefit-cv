import ZO.Clt
/-! # Second moments of independent switches -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

lemma integral_lin3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (a b c d : ℝ) :
    ∫ ω, (a * f ω + b * g ω + c * h ω + d) ∂μ
      = a * ∫ ω, f ω ∂μ + b * ∫ ω, g ω ∂μ + c * ∫ ω, h ω ∂μ + d := by
  have i1 := hf.const_mul a
  have i2 := hg.const_mul b
  have i3 := hh.const_mul c
  have i12 : Integrable (fun ω => a * f ω + b * g ω) μ := i1.add i2
  have i123 : Integrable (fun ω => a * f ω + b * g ω + c * h ω) μ := i12.add i3
  rw [integral_add i123 (integrable_const d), integral_add i12 i3, integral_add i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul]
  simp

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P] {ξ : S → ℝ} {q : ℝ}
  {ι : Type*} [Fintype ι]

/-- Number of switches in `A` that are on. -/
noncomputable def tot (ξ : S → ℝ) (A : Finset ι) (x : ι → S) : ℝ := ∑ i ∈ A, ξ (x i)
/-- All switches in `A` are off. -/
noncomputable def non (ξ : S → ℝ) (A : Finset ι) (x : ι → S) : ℝ := ∏ i ∈ A, (1 - ξ (x i))
/-- At least one switch in `A` is on. -/
noncomputable def any (ξ : S → ℝ) (A : Finset ι) (x : ι → S) : ℝ := 1 - non ξ A x

lemma non_cases (h01 : ∀ s, ξ s = 0 ∨ ξ s = 1) (A : Finset ι) (x : ι → S) :
    ((∀ i ∈ A, ξ (x i) = 0) ∧ non ξ A x = 1) ∨ ((∃ i ∈ A, ξ (x i) = 1) ∧ non ξ A x = 0) := by
  by_cases h : ∀ i ∈ A, ξ (x i) = 0
  · exact Or.inl ⟨h, Finset.prod_eq_one fun i hi => by rw [h i hi, sub_zero]⟩
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have h1 : ξ (x i) = 1 := (h01 _).resolve_left hne
    exact Or.inr ⟨⟨i, hi, h1⟩, Finset.prod_eq_zero hi (by rw [h1, sub_self])⟩

lemma any_01 (h01 : ∀ s, ξ s = 0 ∨ ξ s = 1) (A : Finset ι) (x : ι → S) : any ξ A x = 0 ∨ any ξ A x = 1 := by
  unfold any
  rcases non_cases h01 A x with h | h <;> simp [h.2]

lemma any_eq_one_iff (h01 : ∀ s, ξ s = 0 ∨ ξ s = 1) (A : Finset ι) (x : ι → S) :
    any ξ A x = 1 ↔ ∃ i ∈ A, ξ (x i) = 1 := by
  unfold any
  rcases non_cases h01 A x with h | h
  · rw [h.2]
    constructor
    · intro h'; norm_num at h'
    · rintro ⟨i, hi, h1⟩; rw [h.1 i hi] at h1; norm_num at h1
  · rw [h.2]; simpa using h.1

lemma tot_eq_zero (h01 : ∀ s, ξ s = 0 ∨ ξ s = 1) (A : Finset ι) (x : ι → S) (h : non ξ A x = 1) : tot ξ A x = 0 := by
  rcases non_cases h01 A x with h' | h'
  · exact Finset.sum_eq_zero h'.1
  · rw [h'.2] at h; norm_num at h

lemma non_mul [DecidableEq ι] (h01 : ∀ s, ξ s = 0 ∨ ξ s = 1) (A B : Finset ι) (x : ι → S) :
    non ξ A x * non ξ B x = non ξ (A ∪ B) x := by
  rcases non_cases h01 (A ∪ B) x with h | h
  · have a : non ξ A x = 1 := Finset.prod_eq_one fun i hi => by
      rw [h.1 i (Finset.mem_union_left _ hi), sub_zero]
    have b : non ξ B x = 1 := Finset.prod_eq_one fun i hi => by
      rw [h.1 i (Finset.mem_union_right _ hi), sub_zero]
    rw [a, b, h.2, one_mul]
  · obtain ⟨⟨i, hi, h1⟩, h0⟩ := h
    rw [h0]
    rcases Finset.mem_union.1 hi with hA | hB
    · have : non ξ A x = 0 := Finset.prod_eq_zero hA (by rw [h1, sub_self])
      rw [this, zero_mul]
    · have : non ξ B x = 0 := Finset.prod_eq_zero hB (by rw [h1, sub_self])
      rw [this, mul_zero]

lemma measurable_coord (hξ : Measurable ξ) (i : ι) : Measurable fun x : ι → S => ξ (x i) :=
  hξ.comp (measurable_pi_apply i)

lemma measurable_tot (hξ : Measurable ξ) (A : Finset ι) : Measurable (tot (ι := ι) ξ A) := by
  unfold tot
  have := measurable_coord (ι := ι) hξ
  fun_prop

lemma measurable_non (hξ : Measurable ξ) (A : Finset ι) : Measurable (non (ι := ι) ξ A) := by
  unfold non
  have := measurable_coord (ι := ι) hξ
  fun_prop

lemma measurable_any (hξ : Measurable ξ) (A : Finset ι) : Measurable (any (ι := ι) ξ A) :=
  (measurable_non hξ A).const_sub 1

lemma tot_bound (h01 : ∀ s, ξ s = 0 ∨ ξ s = 1) (A : Finset ι) (x : ι → S) : 0 ≤ tot ξ A x ∧ tot ξ A x ≤ A.card := by
  constructor
  · exact Finset.sum_nonneg fun i _ => by rcases h01 (x i) with h | h <;> simp [h]
  · calc tot ξ A x ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rcases h01 (x i) with h | h <;> simp [h]
      _ = A.card := by simp

lemma integral_prod_sub (f : S → ℝ) (A : Finset ι) :
    ∫ x : ι → S, ∏ i ∈ A, f (x i) ∂(Measure.pi fun _ => P) = (∫ s, f s ∂P) ^ A.card := by
  classical
  have e : ∀ x : ι → S, ∏ i ∈ A, f (x i) = ∏ i, (if i ∈ A then f else fun _ => 1) (x i) := fun x => by
    rw [← Finset.prod_subset (Finset.subset_univ A)
      (f := fun i => (if i ∈ A then f else fun _ => 1) (x i)) fun i _ hi => by simp [hi]]
    exact Finset.prod_congr rfl fun i hi => by simp [hi]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod]
  have e2 : ∀ i, ∫ s, (if i ∈ A then f else fun _ => 1) s ∂P = if i ∈ A then ∫ s, f s ∂P else 1 := fun i => by
    by_cases h : i ∈ A <;> simp [h]
  simp_rw [e2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

section
variable (hξ : Measurable ξ) (h01 : ∀ s, ξ s = 0 ∨ ξ s = 1) (hq : ∫ s, ξ s ∂P = q)
include hξ h01 hq

lemma integral_non (A : Finset ι) : ∫ x, non ξ A x ∂(Measure.pi fun _ : ι => P) = (1 - q) ^ A.card := by
  unfold non
  rw [integral_prod_sub (fun s => 1 - ξ s) A, integral_sub (integrable_const _) (integrable_two hξ h01), hq]
  simp

lemma integral_coord (i : ι) : ∫ x : ι → S, ξ (x i) ∂(Measure.pi fun _ => P) = q := by
  have := integral_prod_sub (P := P) ξ ({i} : Finset ι)
  simpa [hq] using this

lemma integrable_coord (i : ι) : Integrable (fun x : ι → S => ξ (x i)) (Measure.pi fun _ => P) :=
  integrable_two (measurable_coord hξ i) fun x => h01 (x i)

lemma integral_pair [DecidableEq ι] (i j : ι) :
    ∫ x : ι → S, ξ (x i) * ξ (x j) ∂(Measure.pi fun _ => P) = q ^ 2 + if i = j then q * (1 - q) else 0 := by
  by_cases h : i = j
  · subst h
    have e : ∀ x : ι → S, ξ (x i) * ξ (x i) = ξ (x i) := fun x => by rcases h01 (x i) with h | h <;> simp [h]
    simp_rw [e]
    rw [integral_coord hξ h01 hq]; simp; ring
  · have := integral_prod_sub (P := P) ξ ({i, j} : Finset ι)
    simp only [Finset.prod_pair h, Finset.card_pair h, hq] at this
    rw [this, ite_eq_right h, add_zero]

lemma integral_tot (A : Finset ι) : ∫ x, tot ξ A x ∂(Measure.pi fun _ : ι => P) = A.card * q := by
  unfold tot
  rw [integral_finsetSum _ fun i _ => integrable_coord hξ h01 hq i]
  simp [integral_coord hξ h01 hq]

lemma integral_tot_sq (A : Finset ι) :
    ∫ x, tot ξ A x ^ 2 ∂(Measure.pi fun _ : ι => P) = (A.card * q) ^ 2 + A.card * (q * (1 - q)) := by
  classical
  have e : ∀ x : ι → S, tot ξ A x ^ 2 = ∑ i ∈ A, ∑ j ∈ A, ξ (x i) * ξ (x j) := fun x => by
    unfold tot; rw [sq, Finset.sum_mul_sum]
  have ip : ∀ i j, Integrable (fun x : ι → S => ξ (x i) * ξ (x j)) (Measure.pi fun _ => P) := fun i j => by
    refine integrable_two ((measurable_coord hξ i).mul (measurable_coord hξ j)) fun x => ?_
    rcases h01 (x i) with h | h <;> rcases h01 (x j) with h' | h' <;> simp [h, h']
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ip i j]
  have e2 : ∀ i ∈ A, ∫ x : ι → S, ∑ j ∈ A, ξ (x i) * ξ (x j) ∂(Measure.pi fun _ => P)
      = A.card * q ^ 2 + q * (1 - q) := fun i hi => by
    rw [integral_finsetSum _ fun j _ => ip i j]
    simp_rw [integral_pair hξ h01 hq]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq A i, ite_eq_left hi]
    simp
  rw [Finset.sum_congr rfl e2]
  simp; ring

lemma var_tot (A : Finset ι) :
    ∫ x, (tot ξ A x - A.card * q) ^ 2 ∂(Measure.pi fun _ : ι => P) = A.card * (q * (1 - q)) := by
  have it : Integrable (tot (ι := ι) ξ A) (Measure.pi fun _ => P) :=
    integrable_finsetSum _ fun i _ => integrable_coord hξ h01 hq i
  have it2 : Integrable (fun x => tot (ι := ι) ξ A x ^ 2) (Measure.pi fun _ => P) := by
    refine Integrable.of_bound ((measurable_tot hξ A).pow_const 2).aestronglyMeasurable (A.card ^ 2)
      (Eventually.of_forall fun x => ?_)
    obtain ⟨a, b⟩ := tot_bound h01 A x
    rw [Real.norm_of_nonneg (by positivity)]; gcongr
  have e : ∀ x : ι → S, (tot ξ A x - A.card * q) ^ 2
      = 1 * tot ξ A x ^ 2 + (-2 * (A.card * q)) * tot ξ A x + 0 * tot ξ A x + (A.card * q) ^ 2 := fun x => by ring
  simp_rw [e]
  rw [integral_lin3 it2 it it, integral_tot hξ h01 hq, integral_tot_sq hξ h01 hq]
  ring

lemma integral_any (A : Finset ι) : ∫ x, any ξ A x ∂(Measure.pi fun _ : ι => P) = 1 - (1 - q) ^ A.card := by
  have i1 : Integrable (non (ι := ι) ξ A) (Measure.pi fun _ => P) :=
    integrable_two (measurable_non hξ A) fun x => by
      rcases non_cases h01 A x with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
  unfold any
  rw [integral_sub (integrable_const _) i1, integral_non hξ h01 hq]; simp

lemma cov_any [DecidableEq ι] (A B : Finset ι) :
    ∫ x, (any ξ A x - (1 - (1 - q) ^ A.card)) * (any ξ B x - (1 - (1 - q) ^ B.card)) ∂(Measure.pi fun _ : ι => P)
      = (1 - q) ^ (A ∪ B).card - (1 - q) ^ (A.card + B.card) := by
  have i1 : ∀ C : Finset ι, Integrable (non (ι := ι) ξ C) (Measure.pi fun _ => P) := fun C =>
    integrable_two (measurable_non hξ C) fun x => by
      rcases non_cases h01 C x with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
  have e : ∀ x : ι → S, (any ξ A x - (1 - (1 - q) ^ A.card)) * (any ξ B x - (1 - (1 - q) ^ B.card))
      = 1 * non ξ (A ∪ B) x + (-(1 - q) ^ B.card) * non ξ A x + (-(1 - q) ^ A.card) * non ξ B x
        + (1 - q) ^ A.card * (1 - q) ^ B.card := fun x => by
    rw [← non_mul h01]; unfold any; ring
  simp_rw [e]
  rw [integral_lin3 (i1 _) (i1 _) (i1 _), integral_non hξ h01 hq, integral_non hξ h01 hq, integral_non hξ h01 hq]
  ring

lemma sq_diff_le (_q0 : 0 ≤ q) (q1 : q ≤ 1) (A : Finset ι) :
    ∫ x, (tot ξ A x - any ξ A x) ^ 2 ∂(Measure.pi fun _ : ι => P) ≤ (A.card * q) ^ 2 := by
  have it : Integrable (tot (ι := ι) ξ A) (Measure.pi fun _ => P) :=
    integrable_finsetSum _ fun i _ => integrable_coord hξ h01 hq i
  have it2 : Integrable (fun x => tot (ι := ι) ξ A x ^ 2) (Measure.pi fun _ => P) := by
    refine Integrable.of_bound ((measurable_tot hξ A).pow_const 2).aestronglyMeasurable (A.card ^ 2)
      (Eventually.of_forall fun x => ?_)
    obtain ⟨a, b⟩ := tot_bound h01 A x
    rw [Real.norm_of_nonneg (by positivity)]; gcongr
  have ia : Integrable (any (ι := ι) ξ A) (Measure.pi fun _ => P) :=
    integrable_two (measurable_any hξ A) fun x => any_01 h01 A x
  have e : ∀ x : ι → S, (tot ξ A x - any ξ A x) ^ 2
      = 1 * tot ξ A x ^ 2 + (-2) * tot ξ A x + 1 * any ξ A x + 0 := fun x => by
    rcases non_cases h01 A x with h | h
    · have := tot_eq_zero h01 A x h.2
      simp [any, h.2, this]
    · simp [any, h.2]; ring
  simp_rw [e]
  rw [integral_lin3 it2 it ia, integral_tot hξ h01 hq, integral_tot_sq hξ h01 hq, integral_any hξ h01 hq]
  have b := one_add_mul_le_pow (a := -q) (by linarith) A.card
  have e2 : (1 + -q) = 1 - q := by ring
  rw [e2] at b
  have : 0 ≤ (A.card : ℝ) * q ^ 2 := by positivity
  nlinarith

lemma cov_disjoint (f g : ℝ → ℝ → ℝ) (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    {A B : Finset ι} (hAB : Disjoint A B) :
    ∫ x, f (tot ξ A x) (non ξ A x) * g (tot ξ B x) (non ξ B x) ∂(Measure.pi fun _ : ι => P)
      = (∫ x, f (tot ξ A x) (non ξ A x) ∂(Measure.pi fun _ : ι => P))
        * ∫ x, g (tot ξ B x) (non ξ B x) ∂(Measure.pi fun _ : ι => P) := by
  have ind : iIndepFun (fun (i : ι) (x : ι → S) => x i) (Measure.pi fun _ => P) :=
    iIndepFun_pi (X := fun _ s => s) fun i => aemeasurable_id
  have h := ind.indepFun_finset A B hAB fun i => measurable_pi_apply i
  have mt : ∀ C : Finset ι, Measurable fun y : C → S => ∑ i, ξ (y i) := fun C =>
    Finset.measurable_fun_sum _ fun i _ => hξ.comp (measurable_pi_apply i)
  have mn : ∀ C : Finset ι, Measurable fun y : C → S => ∏ i, (1 - ξ (y i)) := fun C =>
    Finset.measurable_fun_prod _ fun i _ => (hξ.comp (measurable_pi_apply i)).const_sub 1
  have h2 := h.comp (φ := fun y : A → S => f (∑ i, ξ (y i)) (∏ i, (1 - ξ (y i))))
    (ψ := fun y : B → S => g (∑ i, ξ (y i)) (∏ i, (1 - ξ (y i))))
    (hf.comp ((mt A).prodMk (mn A))) (hg.comp ((mt B).prodMk (mn B)))
  have eA : (fun y : A → S => f (∑ i, ξ (y i)) (∏ i, (1 - ξ (y i)))) ∘ (fun (x : ι → S) (i : A) => x i)
      = fun x => f (tot ξ A x) (non ξ A x) := by
    funext x
    simp only [Function.comp, tot, non]
    rw [Finset.sum_coe_sort A (fun i => ξ (x i)), Finset.prod_coe_sort A (fun i => 1 - ξ (x i))]
  have eB : (fun y : B → S => g (∑ i, ξ (y i)) (∏ i, (1 - ξ (y i)))) ∘ (fun (x : ι → S) (i : B) => x i)
      = fun x => g (tot ξ B x) (non ξ B x) := by
    funext x
    simp only [Function.comp, tot, non]
    rw [Finset.sum_coe_sort B (fun i => ξ (x i)), Finset.prod_coe_sort B (fun i => 1 - ξ (x i))]
  rw [eA, eB] at h2
  exact h2.integral_fun_mul_eq_mul_integral
    (hf.comp ((measurable_tot hξ A).prodMk (measurable_non hξ A))).aestronglyMeasurable
    (hg.comp ((measurable_tot hξ B).prodMk (measurable_non hξ B))).aestronglyMeasurable

end

lemma sq_sum_orth {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (T : Finset κ)
    (H : κ → Ω → ℝ) (hm : ∀ i, Measurable (H i)) {M : ℝ} (hM : ∀ i ω, |H i ω| ≤ M)
    (ho : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∫ ω, H i ω * H j ω ∂μ = 0) :
    ∫ ω, (∑ i ∈ T, H i ω) ^ 2 ∂μ = ∑ i ∈ T, ∫ ω, H i ω ^ 2 ∂μ := by
  classical
  have ip : ∀ i j, Integrable (fun ω => H i ω * H j ω) μ := fun i j => by
    refine Integrable.of_bound ((hm i).mul (hm j)).aestronglyMeasurable (M * M) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM i ω) (hM j ω) (abs_nonneg _) ((abs_nonneg _).trans (hM i ω))
  have e : ∀ ω, (∑ i ∈ T, H i ω) ^ 2 = ∑ i ∈ T, ∑ j ∈ T, H i ω * H j ω := fun ω => by rw [sq, Finset.sum_mul_sum]
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ip i j]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => ip i j, Finset.sum_eq_single i]
  · simp_rw [sq]
  · intro j hj hne; exact ho i hi j hj hne.symm
  · intro h; exact absurd hi h

lemma sq_sum_le {κ : Type*} (T : Finset κ) (a : κ → ℝ) : (∑ i ∈ T, a i) ^ 2 ≤ T.card * ∑ i ∈ T, a i ^ 2 :=
  sq_sum_le_card_mul_sum_sq

end PriceOfTable.ZO
