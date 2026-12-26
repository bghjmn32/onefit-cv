import CVNet.Base
/-! # Tools that do not depend on the network: `ℓ²` sums, integrable moments, Cauchy–Schwarz -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet.ScoreAux

section Sums
variable {α : Type*}

theorem sqrt_sum_add_sq_le (s : Finset α) (f g : α → ℝ) :
    √(∑ i ∈ s, (f i + g i) ^ 2) ≤ √(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2) := by
  have hf : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hcs : ∑ i ∈ s, f i * g i ≤ √(∑ i ∈ s, f i ^ 2) * √(∑ i ∈ s, g i ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt s f g
  have e : ∑ i ∈ s, (f i + g i) ^ 2 = ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]
  linarith

theorem sqrt_sum_sq_mono (s : Finset α) {f g : α → ℝ} (h : ∀ i ∈ s, |f i| ≤ g i) :
    √(∑ i ∈ s, f i ^ 2) ≤ √(∑ i ∈ s, g i ^ 2) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2

theorem sqrt_sum_const_mul_sq (s : Finset α) {a : ℝ} (ha : 0 ≤ a) (f : α → ℝ) :
    √(∑ i ∈ s, (a * f i) ^ 2) = a * √(∑ i ∈ s, f i ^ 2) := by
  have : ∑ i ∈ s, (a * f i) ^ 2 = a ^ 2 * ∑ i ∈ s, f i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem sum_abs_le (s : Finset α) (c : α → ℝ) {N : ℝ} (hN : (s.card : ℝ) ≤ N) :
    ∑ i ∈ s, |c i| ≤ √N * √(∑ i ∈ s, c i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ)) (fun i => |c i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hN) (Real.sqrt_nonneg _))

theorem sqrt_sum_sq_le_card (s : Finset α) (f : α → ℝ) {t N : ℝ} (ht : 0 ≤ t) (hN : (s.card : ℝ) ≤ N)
    (h : ∀ i ∈ s, |f i| ≤ t) : √(∑ i ∈ s, f i ^ 2) ≤ √N * t := by
  have h0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have : ∑ i ∈ s, f i ^ 2 ≤ N * t ^ 2 := by
    calc ∑ i ∈ s, f i ^ 2 ≤ ∑ _i ∈ s, t ^ 2 := Finset.sum_le_sum fun i hi => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
      _ = s.card * t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * t ^ 2 := mul_le_mul_of_nonneg_right hN (sq_nonneg _)
  refine (Real.sqrt_le_sqrt this).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (h0.trans hN), Real.sqrt_sq ht]

theorem sqrt_sum_sq_le_of_dual (s : Finset α) (G : α → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : |∑ i ∈ s, G i * G i| ≤ K * √(∑ i ∈ s, G i ^ 2)) : √(∑ i ∈ s, G i ^ 2) ≤ K := by
  have h0 : 0 ≤ ∑ i ∈ s, G i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : ∑ i ∈ s, G i * G i = √(∑ i ∈ s, G i ^ 2) * √(∑ i ∈ s, G i ^ 2) := by
    rw [Real.mul_self_sqrt h0]; exact Finset.sum_congr rfl fun i _ => (sq (G i)).symm
  rw [e, abs_of_nonneg (by positivity)] at h
  rcases (Real.sqrt_nonneg (∑ i ∈ s, G i ^ 2)).eq_or_lt with hz | hz
  · rw [← hz]; exact hK
  · exact le_of_mul_le_mul_right h hz

end Sums

section Moments
variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]

/-- Real functions with moments of all orders. -/
def AM (f : Z → ℝ) : Prop := Measurable f ∧ ∀ q : ℕ, Integrable (fun z => |f z| ^ q) P

variable {P} {f g : Z → ℝ}

theorem AM.integrable (hf : AM P f) : Integrable f P := by
  have h := hf.2 1
  simp only [pow_one] at h
  exact (integrable_norm_iff hf.1.aestronglyMeasurable).1 h

theorem AM.of_le (hg : AM P g) (hf : Measurable f) (h : ∀ z, |f z| ≤ |g z|) : AM P f := by
  refine ⟨hf, fun q => (hg.2 q).mono' ((hf.abs).pow_const q).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)⟩
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h z) q

theorem AM.const (c : ℝ) : AM P (fun _ => c) := ⟨measurable_const, fun _ => integrable_const _⟩

theorem AM.abs (hf : AM P f) : AM P (fun z => |f z|) :=
  hf.of_le hf.1.abs fun z => by rw [abs_abs]

theorem AM.add (hf : AM P f) (hg : AM P g) : AM P (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, fun q => ?_⟩
  refine (((hf.2 q).add (hg.2 q)).const_mul (2 ^ q)).mono'
    (((hf.1.add hg.1).abs).pow_const q).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  show |f z + g z| ^ q ≤ 2 ^ q * (|f z| ^ q + |g z| ^ q)
  have hm : |f z + g z| ≤ 2 * max |f z| |g z| := by
    refine (abs_add_le _ _).trans ?_
    have h1 := le_max_left |f z| |g z|
    have h2 := le_max_right |f z| |g z|
    linarith
  have hx : max |f z| |g z| ^ q ≤ |f z| ^ q + |g z| ^ q := by
    rcases max_choice |f z| |g z| with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  calc |f z + g z| ^ q ≤ (2 * max |f z| |g z|) ^ q := pow_le_pow_left₀ (abs_nonneg _) hm q
    _ = 2 ^ q * max |f z| |g z| ^ q := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

theorem AM.mul (hf : AM P f) (hg : AM P g) : AM P (fun z => f z * g z) := by
  refine ⟨hf.1.mul hg.1, fun q => ?_⟩
  refine ((hf.2 (q * 2)).add (hg.2 (q * 2))).mono'
    (((hf.1.mul hg.1).abs).pow_const q).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  show |f z * g z| ^ q ≤ |f z| ^ (q * 2) + |g z| ^ (q * 2)
  rw [abs_mul, mul_pow, pow_mul, pow_mul]
  nlinarith [sq_nonneg (|f z| ^ q - |g z| ^ q), sq_nonneg (|f z| ^ q), sq_nonneg (|g z| ^ q)]

theorem AM.pow (hf : AM P f) (m : ℕ) : AM P (fun z => f z ^ m) := by
  refine ⟨hf.1.pow_const m, fun q => ?_⟩
  have h := hf.2 (m * q)
  simpa only [abs_pow, ← pow_mul] using h

theorem AM.sum {ι : Type*} (s : Finset ι) {F : ι → Z → ℝ} (h : ∀ i ∈ s, AM P (F i)) :
    AM P (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AM.const (P := P) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem AM.const_mul (hf : AM P f) (c : ℝ) : AM P (fun z => c * f z) := (AM.const c).mul hf

theorem cs (hf : AM P f) (hg : AM P g) :
    ∫ z, |f z * g z| ∂P ≤ √(∫ z, f z ^ 2 ∂P) * √(∫ z, g z ^ 2 ∂P) := by
  have h2 : ∀ {h : Z → ℝ}, AM P h → MemLp (fun z => |h z|) (ENNReal.ofReal 2) P := by
    intro h hh
    have : ENNReal.ofReal 2 = 2 := by norm_num
    rw [this, memLp_two_iff_integrable_sq hh.1.abs.aestronglyMeasurable]
    exact hh.2 2
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (p := 2) (q := 2)
    (Real.HolderConjugate.two_two) (f := fun z => |f z|) (g := fun z => |g z|)
    (Filter.Eventually.of_forall fun z => abs_nonneg _)
    (Filter.Eventually.of_forall fun z => abs_nonneg _) (h2 hf) (h2 hg)
  simp only [abs_mul]
  refine h.trans (le_of_eq ?_)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow]

theorem sq_integral_le (hf : AM P f) : (∫ z, f z ∂P) ^ 2 ≤ ∫ z, f z ^ 2 ∂P := by
  have h := cs hf (AM.const (P := P) 1)
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_one] at h
  have h0 : 0 ≤ ∫ z, f z ^ 2 ∂P := integral_nonneg fun z => sq_nonneg _
  have h1 : |∫ z, f z ∂P| ≤ √(∫ z, f z ^ 2 ∂P) := abs_integral_le_integral_abs.trans h
  calc (∫ z, f z ∂P) ^ 2 = |∫ z, f z ∂P| ^ 2 := (sq_abs _).symm
    _ ≤ √(∫ z, f z ^ 2 ∂P) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = _ := Real.sq_sqrt h0

end Moments

end CVNet.ScoreAux
