import Freeze.Compare
/-! # Drawing part of the sample again; the sample variance and the mean of the squares -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- The sample that equals `x` on `S` and `y` elsewhere. -/
def mix (S : Finset (Pt K b)) (x y : Pt K b → Z) : Pt K b → Z := fun p => if p ∈ S then x p else y p

omit [MeasurableSpace Z] in
theorem mix_mem {S : Finset (Pt K b)} (x y : Pt K b → Z) {p : Pt K b} (h : p ∈ S) : mix S x y p = x p := ite_eq_left h

omit [MeasurableSpace Z] in
theorem mix_not_mem {S : Finset (Pt K b)} (x y : Pt K b → Z) {p : Pt K b} (h : p ∉ S) : mix S x y p = y p :=
  ite_eq_right h

theorem measurable_mix (S : Finset (Pt K b)) :
    Measurable fun q : (Pt K b → Z) × (Pt K b → Z) => mix S q.1 q.2 := by
  refine Measurable.of_eval fun p => ?_
  by_cases h : p ∈ S
  · simp only [mix, h, ite_true]
    exact (measurable_pi_apply p).comp measurable_fst
  · simp only [mix, h, ite_false]
    exact (measurable_pi_apply p).comp measurable_snd

variable (P : Measure Z) [IsProbabilityMeasure P]

theorem map_mix (S : Finset (Pt K b)) :
    ((sampleLaw K b P).prod (sampleLaw K b P)).map (fun q => mix S q.1 q.2) = sampleLaw K b P := by
  symm
  unfold sampleLaw
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_mix S) (MeasurableSet.univ_pi hs)]
  have h : (fun q : (Pt K b → Z) × (Pt K b → Z) => mix S q.1 q.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi fun p => if p ∈ S then s p else Set.univ) ×ˢ (Set.univ.pi fun p => if p ∈ S then Set.univ else s p) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      constructor <;> intro p <;> have := h p <;> by_cases hp : p ∈ S <;> simp_all [mix]
    · rintro ⟨h1, h2⟩ p
      have h1 := h1 p
      have h2 := h2 p
      by_cases hp : p ∈ S <;> simp_all [mix]
  rw [h, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ S <;> simp [hp]

/-- If the conditional probability of an event, given the points in `S`, is always within `ε` of `a`, then so is the
probability. -/
theorem abs_prob_sub_le_of_mix (S : Finset (Pt K b)) {E : Set (Pt K b → Z)} (hE : MeasurableSet E) {a ε : ℝ}
    (h : ∀ x, |(sampleLaw K b P).real {y | mix S x y ∈ E} - a| ≤ ε) : |(sampleLaw K b P).real E - a| ≤ ε := by
  have hm := measurable_mix (Z := Z) S
  set I : (Pt K b → Z) → ℝ := E.indicator fun _ => (1 : ℝ) with hI
  have bI : BM I := bm_indicator_one hE
  have bM : BM fun q : (Pt K b → Z) × (Pt K b → Z) => I (mix S q.1 q.2) := bI.comp hm
  have e1 : (sampleLaw K b P).real E = ∫ x, (∫ y, I (mix S x y) ∂sampleLaw K b P) ∂sampleLaw K b P := by
    have h1 : (sampleLaw K b P).real E = ∫ x, I x ∂sampleLaw K b P := by
      rw [hI, integral_indicator_const _ hE]; simp
    rw [h1]
    conv_lhs => rw [← map_mix P S]
    rw [integral_map hm.aemeasurable bI.1.aestronglyMeasurable, integral_prod _ bM.integrable]
  have e3 : ∀ x, ∫ y, I (mix S x y) ∂sampleLaw K b P = (sampleLaw K b P).real {y | mix S x y ∈ E} := by
    intro x
    have hx : MeasurableSet {y | mix S x y ∈ E} := (hm.comp (measurable_const.prodMk measurable_id)) hE
    have h1 : (fun y => I (mix S x y)) = {y | mix S x y ∈ E}.indicator fun _ => (1 : ℝ) := by
      funext y
      by_cases hy : mix S x y ∈ E
      · rw [hI, Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ {y | mix S x y ∈ E} from hy)]
      · rw [hI, Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ {y | mix S x y ∈ E} from hy)]
    rw [h1, integral_indicator_const _ hx]; simp
  have bx : BM fun x => ∫ y, I (mix S x y) ∂sampleLaw K b P := BM.integral_right bM _
  have e2 : (sampleLaw K b P).real E - a = ∫ x, ((∫ y, I (mix S x y) ∂sampleLaw K b P) - a) ∂sampleLaw K b P := by
    rw [integral_sub bx.integrable (integrable_const a), ← e1]; simp
  rw [e2]
  have h2 := norm_integral_le_of_norm_le_const (μ := sampleLaw K b P) (C := ε)
    (f := fun x => (∫ y, I (mix S x y) ∂sampleLaw K b P) - a)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, e3]; exact h x)
  simpa using h2

end

/-- The sample variance of `g` and the mean of the squares of `f`, where `f` is `g` with the values at `J` set to zero. -/
theorem abs_sampleVar_sub_meanSq_le {b : ℕ} (hb : 2 ≤ b) (J : Finset (Fin b)) {g f : Fin b → ℝ} {A t : ℝ}
    (hg : ∀ i, |g i| ≤ A) (hf : ∀ i, f i = if i ∈ J then 0 else g i) (ht : |∑ i, f i| ≤ t) :
    |(∑ i, (g i - (∑ w, g w) / b) ^ 2) / ((b : ℝ) - 1) - (∑ i, f i ^ 2) / b|
      ≤ A ^ 2 * (2 + 5 * J.card) / b + 4 * t ^ 2 / (b : ℝ) ^ 2 := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hJ : ((J.card : ℕ) : ℝ) ≤ b := by
    have := Finset.card_le_univ J
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hg2 : ∀ i, g i ^ 2 ≤ A ^ 2 := fun i => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
  have e0 : ∑ i, (g i - (∑ w, g w) / b) ^ 2 = ∑ i, g i ^ 2 - (∑ i, g i) ^ 2 / b := by
    have h2 := sum_sq_sub_mean (by omega : b ≠ 0) g 0
    simp only [sub_zero] at h2
    exact h2
  have d1 : ∑ i, g i - ∑ i, f i = ∑ i ∈ J, g i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ J)]
    rw [Finset.sum_eq_zero (s := univ.filter fun i => i ∉ J) fun i hi => by
      rw [hf, ite_eq_right (Finset.mem_filter.mp hi).2, sub_self], add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun i hi => by rw [hf, ite_eq_left hi, sub_zero]
  have d2 : ∑ i, g i ^ 2 - ∑ i, f i ^ 2 = ∑ i ∈ J, g i ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ J)]
    rw [Finset.sum_eq_zero (s := univ.filter fun i => i ∉ J) fun i hi => by
      rw [hf, ite_eq_right (Finset.mem_filter.mp hi).2, sub_self], add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun i hi => by rw [hf, ite_eq_left hi]; ring
  have b1 : |∑ i ∈ J, g i| ≤ J.card * A :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ A fun i _ => hg i).trans (le_of_eq (nsmul_eq_mul _ _)))
  have b2 : ∑ i ∈ J, g i ^ 2 ≤ J.card * A ^ 2 := (Finset.sum_le_card_nsmul _ _ _ fun i _ => hg2 i).trans (le_of_eq (nsmul_eq_mul _ _))
  have b20 : 0 ≤ ∑ i ∈ J, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b3 : ∑ i, g i ^ 2 ≤ b * A ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hg2 i).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have b30 : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set G1 := ∑ i, g i with hG1
  set G2 := ∑ i, g i ^ 2 with hG2
  set F1 := ∑ i, f i with hF1
  set F2 := ∑ i, f i ^ 2 with hF2
  set j : ℝ := (J.card : ℝ) with hj
  have hj0 : 0 ≤ j := Nat.cast_nonneg _
  have b4 : G1 ^ 2 ≤ 2 * t ^ 2 + 2 * (j * b * A ^ 2) := by
    have h1 : G1 = F1 + ∑ i ∈ J, g i := by linarith
    have h2 : F1 ^ 2 ≤ t ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have h3 : (∑ i ∈ J, g i) ^ 2 ≤ (j * A) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
    have h4 : (j * A) ^ 2 ≤ j * b * A ^ 2 := by
      calc (j * A) ^ 2 = j * j * A ^ 2 := by ring
        _ ≤ j * b * A ^ 2 := by gcongr
    rw [h1]
    nlinarith [sq_nonneg (F1 - ∑ i ∈ J, g i)]
  have hinv : 1 / ((b : ℝ) * ((b : ℝ) - 1)) ≤ 2 / (b : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e1 : (∑ i, (g i - G1 / b) ^ 2) / ((b : ℝ) - 1) - F2 / b
      = G2 * (1 / ((b : ℝ) * ((b : ℝ) - 1))) + (G2 - F2) / b - G1 ^ 2 * (1 / ((b : ℝ) * ((b : ℝ) - 1))) := by
    rw [e0]; field_simp; ring
  rw [e1, d2]
  have c1 : 0 ≤ G2 * (1 / ((b : ℝ) * ((b : ℝ) - 1))) := by positivity
  have c2 : G2 * (1 / ((b : ℝ) * ((b : ℝ) - 1))) ≤ 2 * A ^ 2 / b := by
    calc _ ≤ b * A ^ 2 * (2 / (b : ℝ) ^ 2) := mul_le_mul b3 hinv (by positivity) (by positivity)
      _ = _ := by field_simp
  have c3 : 0 ≤ G1 ^ 2 * (1 / ((b : ℝ) * ((b : ℝ) - 1))) := by positivity
  have c4 : G1 ^ 2 * (1 / ((b : ℝ) * ((b : ℝ) - 1))) ≤ 4 * t ^ 2 / (b : ℝ) ^ 2 + 4 * j * A ^ 2 / b := by
    calc _ ≤ (2 * t ^ 2 + 2 * (j * b * A ^ 2)) * (2 / (b : ℝ) ^ 2) := mul_le_mul b4 hinv (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  have c5 : (∑ i ∈ J, g i ^ 2) / b ≤ j * A ^ 2 / b := div_le_div_of_nonneg_right b2 hb0.le
  have c6 : 0 ≤ (∑ i ∈ J, g i ^ 2) / b := by positivity
  have e2 : A ^ 2 * (2 + 5 * j) / b = 2 * A ^ 2 / b + j * A ^ 2 / b + 4 * j * A ^ 2 / b := by ring
  rw [e2, abs_le]
  have c7 : 0 ≤ 4 * t ^ 2 / (b : ℝ) ^ 2 := by positivity
  have c8 : 0 ≤ j * A ^ 2 / b := by positivity
  have c9 : 0 ≤ 2 * A ^ 2 / (b : ℝ) := by positivity
  have c10 : 0 ≤ 4 * j * A ^ 2 / (b : ℝ) := by positivity
  constructor <;> linarith

end Freeze
