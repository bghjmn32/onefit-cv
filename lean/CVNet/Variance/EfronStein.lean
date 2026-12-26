import CVNet.Base
import SLT.EfronStein
/-! # Bounded measurable functions, re-integration of a coordinate, Efron–Stein on finite index
sets -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

/-- Bounded and measurable. -/
def BM {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

namespace BM
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f g : X → ℝ}

theorem const (c : ℝ) : BM fun _ : X => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem add (hf : BM f) (hg : BM g) : BM fun x => f x + g x := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem neg (hf : BM f) : BM fun x => - f x := by
  obtain ⟨hf, C, hC⟩ := hf
  exact ⟨hf.neg, C, fun x => by rw [abs_neg]; exact hC x⟩

theorem sub (hf : BM f) (hg : BM g) : BM fun x => f x - g x := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : BM f) (hg : BM g) : BM fun x => f x * g x := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem const_mul (c : ℝ) (hf : BM f) : BM fun x => c * f x := (BM.const c).mul hf

theorem div_const (hf : BM f) (c : ℝ) : BM fun x => f x / c := by
  simpa [div_eq_mul_inv] using hf.mul (BM.const c⁻¹)

theorem pow (hf : BM f) (n : ℕ) : BM fun x => f x ^ n := by
  obtain ⟨hf, C, hC⟩ := hf
  refine ⟨hf.pow_const n, C ^ n, fun x => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC x) n

theorem abs (hf : BM f) : BM fun x => |f x| := by
  obtain ⟨hf, C, hC⟩ := hf
  exact ⟨hf.abs, C, fun x => by rw [abs_abs]; exact hC x⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (h : ∀ i ∈ s, BM (f i)) :
    BM fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BM.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ite (c : Prop) [Decidable c] (hf : ¬ c → BM f) (hg : c → BM g) : BM fun x => if c then g x else f x := by
  by_cases h : c
  · simpa [h] using hg h
  · simpa [h] using hf h

theorem comp (hf : BM f) {φ : Y → X} (hφ : Measurable φ) : BM fun y => f (φ y) := by
  obtain ⟨hf, C, hC⟩ := hf
  exact ⟨hf.comp hφ, C, fun y => hC _⟩

theorem integrable (hf : BM f) {μ : Measure X} [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hf, C, hC⟩ := hf
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

theorem memLp (hf : BM f) {μ : Measure X} [IsFiniteMeasure μ] (p : ENNReal) : MemLp f p μ := by
  obtain ⟨hf, C, hC⟩ := hf
  exact MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

theorem integral_right {F : X × Y → ℝ} (hF : BM F) (P : Measure Y) [IsProbabilityMeasure P] :
    BM fun x => ∫ y, F (x, y) ∂P := by
  obtain ⟨hF, C, hC⟩ := hF
  refine ⟨(hF.stronglyMeasurable.integral_prod_right' (ν := P)).measurable, C, fun x => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun y => F (x, y)) (C := C)
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC _)
  simpa using this

end BM

section Resample
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
  [IsProbabilityMeasure P]

theorem map_update_pi (p : ι) :
    ((Measure.pi fun _ : ι => P).prod P).map (fun q : (ι → Z) × Z => Function.update q.1 p q.2)
      = Measure.pi fun _ : ι => P := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have h : (fun q : (ι → Z) × Z => Function.update q.1 p q.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s p Set.univ)) ×ˢ (s p) := by
    ext ⟨x, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = p
        · subst hi; simp
        · have := h i
          simpa [Function.update_of_ne hi] using this
      · simpa using h p
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = p
      · subst hi; simpa using h2
      · have := h1 i
        simpa [Function.update_of_ne hi] using this
  rw [h, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase univ (fun i => P (s i)) (Finset.mem_univ p)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem integral_resample (p : ι) {F : (ι → Z) → ℝ} (hF : BM F) :
    ∫ x, F x ∂(Measure.pi fun _ : ι => P)
      = ∫ x, (∫ z, F (Function.update x p z) ∂P) ∂(Measure.pi fun _ : ι => P) := by
  conv_lhs => rw [← map_update_pi P p]
  rw [integral_map measurable_update'.aemeasurable hF.1.aestronglyMeasurable, integral_prod]
  exact (hF.comp measurable_update').integrable

end Resample

theorem integral_sq_sub_mean_le {Y : Type*} [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    {f : Y → ℝ} (hf : BM f) (c : ℝ) :
    ∫ y, (f y - ∫ u, f u ∂P) ^ 2 ∂P ≤ ∫ y, (f y - c) ^ 2 ∂P := by
  set m := ∫ u, f u ∂P with hm
  have h : ∀ y, (f y - c) ^ 2 = (f y - m) ^ 2 + (2 * (m - c) * (f y - m) + (m - c) ^ 2) := fun y => by ring
  have h1 : ∫ y, (f y - c) ^ 2 ∂P = ∫ y, (f y - m) ^ 2 ∂P + (m - c) ^ 2 := by
    simp only [h]
    rw [integral_add ((hf.sub (BM.const m)).pow 2).integrable
      (((hf.sub (BM.const m)).const_mul (2 * (m - c))).add (BM.const _)).integrable,
      integral_add ((hf.sub (BM.const m)).const_mul (2 * (m - c))).integrable (BM.const _).integrable,
      integral_const_mul, integral_sub hf.integrable (BM.const m).integrable]
    simp [← hm]
  rw [h1]
  nlinarith [sq_nonneg (m - c)]

section SumSq
variable {ι X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem integral_sq_sum (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, BM (f i)) :
    ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ = ∑ i ∈ s, ∑ j ∈ s, ∫ x, f i x * f j x ∂μ := by
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i hi => (BM.sum s fun j hj => (hf i hi).mul (hf j hj)).integrable]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j hj => ((hf i hi).mul (hf j hj)).integrable]

theorem integral_sq_sum_orth (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, BM (f i))
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ x, f i x * f j x ∂μ = 0) :
    ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ = ∑ i ∈ s, ∫ x, f i x ^ 2 ∂μ := by
  classical
  rw [integral_sq_sum s hf]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => h i hi j hj (Ne.symm hji)]
  simp only [sq]

theorem integral_sq_sum_le (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, BM (f i)) :
    ∫ x, (∑ i ∈ s, f i x) ^ 2 ∂μ ≤ (s.card : ℝ) * ∑ i ∈ s, ∫ x, f i x ^ 2 ∂μ := by
  rw [← integral_finsetSum _ fun i hi => ((hf i hi).pow 2).integrable, ← integral_const_mul]
  exact integral_mono ((BM.sum s hf).pow 2).integrable
    ((BM.sum s fun i hi => (hf i hi).pow 2).const_mul _).integrable
    fun x => sq_sum_le_card_mul_sum_sq

end SumSq

theorem integral_mul_sq_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f g : X → ℝ}
    (hf : BM f) (hg : BM g) {c : ℝ} (h1 : ∫ x, f x ^ 4 ∂μ ≤ c) (h2 : ∫ x, g x ^ 4 ∂μ ≤ c) :
    ∫ x, (f x * g x) ^ 2 ∂μ ≤ c := by
  have h : ∫ x, (f x * g x) ^ 2 ∂μ ≤ ∫ x, (1 / 2 : ℝ) * (f x ^ 4 + g x ^ 4) ∂μ := by
    refine integral_mono ((hf.mul hg).pow 2).integrable
      (((hf.pow 4).add (hg.pow 4)).const_mul _).integrable fun x => ?_
    show (f x * g x) ^ 2 ≤ 1 / 2 * (f x ^ 4 + g x ^ 4)
    nlinarith [sq_nonneg (f x ^ 2 - g x ^ 2)]
  rw [integral_const_mul, integral_add (hf.pow 4).integrable (hg.pow 4).integrable] at h
  linarith

section ES
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
  [IsProbabilityMeasure P]

theorem efronStein_fintype {f : (ι → Z) → ℝ} (hf : BM f) :
    ∫ x, (f x - ∫ y, f y ∂(Measure.pi fun _ : ι => P)) ^ 2 ∂(Measure.pi fun _ : ι => P)
      ≤ ∑ r, ∫ x, (f x - ∫ z, f (Function.update x r z) ∂P) ^ 2 ∂(Measure.pi fun _ : ι => P) := by
  classical
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  have hΦm : Measurable (fun (y : Fin (Fintype.card ι) → Z) (i : ι) => y (e i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hΦ : (Measure.pi fun _ : Fin (Fintype.card ι) => P).map
      (fun (y : Fin (Fintype.card ι) → Z) (i : ι) => y (e i)) = Measure.pi fun _ : ι => P := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hΦm (MeasurableSet.univ_pi hs)]
    have h : (fun (y : Fin (Fintype.card ι) → Z) (i : ι) => y (e i)) ⁻¹' (Set.univ.pi s)
        = Set.univ.pi fun j => s (e.symm j) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h j
        simpa using h (e.symm j)
      · intro h i
        simpa using h (e i)
    rw [h, Measure.pi_pi]
    exact (Equiv.prod_comp e.symm fun i => P (s i))
  have key : ∀ {F : (ι → Z) → ℝ}, BM F → ∫ x, F x ∂(Measure.pi fun _ : ι => P)
      = ∫ y, F (fun i => y (e i)) ∂(Measure.pi fun _ : Fin (Fintype.card ι) => P) := by
    intro F hF
    rw [← hΦ, integral_map hΦm.aemeasurable hF.1.aestronglyMeasurable]
  have hupd : ∀ (y : Fin (Fintype.card ι) → Z) (r : ι) (z : Z),
      (fun i => Function.update y (e r) z (e i)) = Function.update (fun i => y (e i)) r z := by
    intro y r z
    ext i
    by_cases hi : i = r
    · subst hi; simp
    · rw [Function.update_of_ne hi, Function.update_of_ne (fun h => hi (e.injective h))]
  have hEf : ∀ r : ι, BM fun x : ι → Z => ∫ z, f (Function.update x r z) ∂P := fun r =>
    BM.integral_right (F := fun q : (ι → Z) × Z => f (Function.update q.1 r q.2)) (hf.comp measurable_update') P
  have hF := hf.comp hΦm
  have h := efronStein (μs := fun _ : Fin (Fintype.card ι) => P)
    (fun y => f (fun i => y (e i))) (hF.memLp 2)
  rw [variance_eq_integral hF.1.aemeasurable] at h
  rw [key ((hf.sub (BM.const _)).pow 2), key hf]
  refine h.trans (le_of_eq ?_)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [key ((hf.sub (hEf r)).pow 2)]
  simp only [condExpExceptCoord, hupd]

theorem efronStein_fintype' {f : (ι → Z) → ℝ} (hf : BM f) {g : ι → (ι → Z) → ℝ} (hg : ∀ r, BM (g r))
    (hup : ∀ r x z, g r (Function.update x r z) = g r x) :
    ∫ x, (f x - ∫ y, f y ∂(Measure.pi fun _ : ι => P)) ^ 2 ∂(Measure.pi fun _ : ι => P)
      ≤ ∑ r, ∫ x, (f x - g r x) ^ 2 ∂(Measure.pi fun _ : ι => P) := by
  refine (efronStein_fintype P hf).trans (Finset.sum_le_sum fun r _ => ?_)
  have hEf : BM fun x : ι → Z => ∫ z, f (Function.update x r z) ∂P :=
    BM.integral_right (F := fun q : (ι → Z) × Z => f (Function.update q.1 r q.2)) (hf.comp measurable_update') P
  rw [integral_resample P r ((hf.sub hEf).pow 2), integral_resample P r ((hf.sub (hg r)).pow 2)]
  refine integral_mono ?_ ?_ fun x => ?_
  · exact (BM.integral_right (F := fun q : (ι → Z) × Z => (f (Function.update q.1 r q.2)
      - ∫ z, f (Function.update (Function.update q.1 r q.2) r z) ∂P) ^ 2)
      (((hf.sub hEf).pow 2).comp measurable_update') P).integrable
  · exact (BM.integral_right (F := fun q : (ι → Z) × Z => (f (Function.update q.1 r q.2)
      - g r (Function.update q.1 r q.2)) ^ 2)
      (((hf.sub (hg r)).pow 2).comp measurable_update') P).integrable
  · simp only [Function.update_idem, hup]
    exact integral_sq_sub_mean_le P (f := fun z => f (Function.update x r z))
      (hf.comp (measurable_update x)) (g r x)

end ES

end CVNet
