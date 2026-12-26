import OpenInterp.Iface
/-! # Averages over uniform signs

For independent fair signs the average of a product is the product of the averages. This gives the averages of products of two
signs with hyperbolic functions of the sums `S_k` of the signs over the training points of fold `k`. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

namespace CovC
section Signs
variable {K b : ℕ}

/-- The average over all patterns of a product of functions of single signs is the product of the averages. -/
lemma Av_prod (F : Pt K b → Bool → ℝ) :
    Av (fun σ : Typ K b => ∏ j, F j (σ j)) = ∏ j, (F j true + F j false) / 2 := by
  have e : ∑ σ : Typ K b, ∏ j, F j (σ j) = ∏ j : Pt K b, ∑ t : Bool, F j t := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  unfold Av
  rw [e, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  simp only [Fintype.sum_bool]
  push_cast
  rfl

lemma sg_true : sg true = 1 := by simp [sg]
lemma sg_false : sg false = -1 := by simp [sg]

/-- The signs of a set `T` times the exponential of a linear form. -/
lemma Av_chi_exp (T : Finset (Pt K b)) (a : Pt K b → ℝ) :
    Av (fun σ : Typ K b => chi T σ * Real.exp (∑ j, a j * sv σ j))
      = ∏ j, if j ∈ T then Real.sinh (a j) else Real.cosh (a j) := by
  have e : ∀ σ : Typ K b, chi T σ * Real.exp (∑ j, a j * sv σ j)
      = ∏ j, (if j ∈ T then sg (σ j) else 1) * Real.exp (a j * sg (σ j)) := fun σ => by
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Real.exp_sum]; rfl
  simp only [e]
  rw [Av_prod fun j t => (if j ∈ T then sg t else 1) * Real.exp (a j * sg t)]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ T
  · simp only [h, ite_true, sg_true, sg_false, Real.sinh_eq, mul_one, mul_neg]; ring
  · simp only [h, ite_false, sg_true, sg_false, Real.cosh_eq, mul_one, mul_neg]; ring

/-- An even number of signs times the hyperbolic cosine of a linear form. -/
lemma Av_chi_cosh (T : Finset (Pt K b)) (hT : Even T.card) (a : Pt K b → ℝ) :
    Av (fun σ : Typ K b => chi T σ * Real.cosh (∑ j, a j * sv σ j))
      = (∏ j ∈ T, Real.tanh (a j)) * ∏ j, Real.cosh (a j) := by
  have e : ∀ σ : Typ K b, chi T σ * Real.cosh (∑ j, a j * sv σ j)
      = 1 / 2 * (chi T σ * Real.exp (∑ j, a j * sv σ j)) + 1 / 2 * (chi T σ * Real.exp (∑ j, -a j * sv σ j)) := fun σ => by
    rw [Real.cosh_eq]; simp only [neg_mul, Finset.sum_neg_distrib]; ring
  have e2 : (∏ j, if j ∈ T then Real.sinh (-a j) else Real.cosh (-a j))
      = ∏ j, if j ∈ T then Real.sinh (a j) else Real.cosh (a j) := by
    have h : ∀ j, (if j ∈ T then Real.sinh (-a j) else Real.cosh (-a j))
        = (if j ∈ T then (-1 : ℝ) else 1) * if j ∈ T then Real.sinh (a j) else Real.cosh (a j) := fun j => by
      by_cases h : j ∈ T <;> simp [h]
    simp only [h]
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.prod_const, hT.neg_one_pow, one_mul]
  have e3 : (∏ j, if j ∈ T then Real.sinh (a j) else Real.cosh (a j))
      = (∏ j ∈ T, Real.tanh (a j)) * ∏ j, Real.cosh (a j) := by
    have h : ∀ j, (if j ∈ T then Real.sinh (a j) else Real.cosh (a j))
        = (if j ∈ T then Real.tanh (a j) else 1) * Real.cosh (a j) := fun j => by
      by_cases h : j ∈ T
      · simp only [h, ite_true]
        rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne']
      · simp only [h, ite_false, one_mul]
    simp only [h]
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem]
  simp only [e]
  rw [Av_add, Av_mul_left, Av_mul_left, Av_chi_exp, Av_chi_exp, e2, e3]
  ring

lemma Av_cosh (a : Pt K b → ℝ) :
    Av (fun σ : Typ K b => Real.cosh (∑ j, a j * sv σ j)) = ∏ j, Real.cosh (a j) := by
  have h := Av_chi_cosh (∅ : Finset (Pt K b)) (by simp) a
  simpa [chi] using h

/-- Two signs times the hyperbolic cosine of a linear form. -/
lemma Av_two_cosh (i j : Pt K b) (a : Pt K b → ℝ) :
    Av (fun σ : Typ K b => sv σ i * sv σ j * Real.cosh (∑ l, a l * sv σ l))
      = (if i = j then 1 else Real.tanh (a i) * Real.tanh (a j)) * ∏ l, Real.cosh (a l) := by
  by_cases h : i = j
  · subst h
    have e : ∀ σ : Typ K b, sv σ i * sv σ i = 1 := fun σ => by rw [← pow_two]; exact sv_sq σ i
    simp only [e, one_mul, ite_true]
    exact Av_cosh a
  · have h1 := Av_chi_cosh ({i, j} : Finset (Pt K b)) (by rw [Finset.card_pair h]; exact even_two) a
    have e : ∀ σ : Typ K b, chi {i, j} σ = sv σ i * sv σ j := fun σ => by unfold chi; exact Finset.prod_pair h
    simp only [e] at h1
    rw [h1, Finset.prod_pair h, ite_eq_right h]

/-! ## Sums over the training points -/

/-- `S_k`: sum of the signs over the training points of fold `k`. -/
noncomputable def So (k : Fin K) (σ : Typ K b) : ℝ := ∑ j ∈ outFold K b k, sv σ j

/-- Indicator that a point is outside fold `k`. -/
def od (k : Fin K) (j : Pt K b) : ℝ := if j.1 = k then 0 else 1

lemma So_eq (k : Fin K) (σ : Typ K b) : So k σ = ∑ j, od k j * sv σ j := by
  unfold So outFold od
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : j.1 = k <;> simp [h]

lemma mul_So (s : ℝ) (k : Fin K) (σ : Typ K b) : s * So k σ = ∑ j, s * od k j * sv σ j := by
  rw [So_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

lemma prod_cosh_one (s : ℝ) (k : Fin K) : ∏ j : Pt K b, Real.cosh (s * od k j) = Real.cosh s ^ ((K - 1) * b) := by
  have e : ∀ j : Pt K b, Real.cosh (s * od k j) = if j ∈ outFold K b k then Real.cosh s else 1 := fun j => by
    unfold od; by_cases h : j.1 = k <;> simp [h, mem_outFold]
  simp only [e]
  rw [Fintype.prod_ite_mem, Finset.prod_const, card_outFold]

/-- A product over all points of a function with one value on the common training points of two folds and another elsewhere. -/
lemma prod_two {k l : Fin K} (h : k ≠ l) (x y : ℝ) :
    (∏ j : Pt K b, if j ∈ outFold K b k ∩ outFold K b l then x else y) = x ^ ((K - 2) * b) * y ^ (2 * b) := by
  have hK : 2 ≤ K := by
    have h1 := k.2; have h2 := l.2
    by_contra hh
    exact h (Fin.ext (by omega))
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter, card_out_inter h]
  congr 2
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    card_out_inter h, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.add_sub_cancel_left]

lemma prod_cosh_add (s : ℝ) {k l : Fin K} (h : k ≠ l) :
    ∏ j : Pt K b, Real.cosh (s * od k j + s * od l j) = Real.cosh (2 * s) ^ ((K - 2) * b) * Real.cosh s ^ (2 * b) := by
  rw [← prod_two h]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold od
  by_cases h1 : j.1 = k
  · have h2 : j.1 ≠ l := fun e => h (h1.symm.trans e)
    simp [h1, h, Finset.mem_inter, mem_outFold]
  · by_cases h2 : j.1 = l
    · simp [h2, Ne.symm h, Finset.mem_inter, mem_outFold]
    · simp [h1, h2, Finset.mem_inter, mem_outFold, two_mul]

lemma prod_cosh_sub (s : ℝ) {k l : Fin K} (h : k ≠ l) :
    ∏ j : Pt K b, Real.cosh (s * od k j - s * od l j) = Real.cosh s ^ (2 * b) := by
  rw [← one_mul (Real.cosh s ^ (2 * b)), ← one_pow ((K - 2) * b), ← prod_two h]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold od
  by_cases h1 : j.1 = k
  · simp [h1, h, Finset.mem_inter, mem_outFold]
  · by_cases h2 : j.1 = l
    · simp [h2, Ne.symm h, Finset.mem_inter, mem_outFold]
    · simp [h1, h2, Finset.mem_inter, mem_outFold]

/-- **Two signs and two hyperbolic sines.** -/
lemma Av_pair (s : ℝ) {k l : Fin K} (h : k ≠ l) (i j : Pt K b) :
    Av (fun σ : Typ K b => sv σ i * sv σ j * (Real.sinh (s * So k σ) * Real.sinh (s * So l σ)))
      = 1 / 2 * ((if i = j then 1 else Real.tanh (s * od k i + s * od l i) * Real.tanh (s * od k j + s * od l j))
          * (Real.cosh (2 * s) ^ ((K - 2) * b) * Real.cosh s ^ (2 * b)))
        - 1 / 2 * ((if i = j then 1 else Real.tanh (s * od k i - s * od l i) * Real.tanh (s * od k j - s * od l j))
          * Real.cosh s ^ (2 * b)) := by
  have e : ∀ σ : Typ K b, sv σ i * sv σ j * (Real.sinh (s * So k σ) * Real.sinh (s * So l σ))
      = 1 / 2 * (sv σ i * sv σ j * Real.cosh (∑ a, (s * od k a + s * od l a) * sv σ a))
        + -(1 / 2) * (sv σ i * sv σ j * Real.cosh (∑ a, (s * od k a - s * od l a) * sv σ a)) := fun σ => by
    have e1 : ∑ a, (s * od k a + s * od l a) * sv σ a = s * So k σ + s * So l σ := by
      rw [mul_So, mul_So, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
    have e2 : ∑ a, (s * od k a - s * od l a) * sv σ a = s * So k σ - s * So l σ := by
      rw [mul_So, mul_So, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [e1, e2, Real.cosh_add, Real.cosh_sub]; ring
  simp only [e]
  rw [Av_add, Av_mul_left, Av_mul_left, Av_two_cosh, Av_two_cosh, prod_cosh_add s h, prod_cosh_sub s h]
  ring

/-- Square of a hyperbolic sine. -/
lemma Av_sinh_sq (s : ℝ) (k : Fin K) :
    Av (fun σ : Typ K b => Real.sinh (s * So k σ) ^ 2) = (Real.cosh (2 * s) ^ ((K - 1) * b) - 1) / 2 := by
  have e : ∀ σ : Typ K b, Real.sinh (s * So k σ) ^ 2 = 1 / 2 * Real.cosh (∑ j, 2 * s * od k j * sv σ j) + -(1 / 2) := fun σ => by
    have h1 := Real.cosh_two_mul (s * So k σ)
    have h2 := Real.cosh_sq (s * So k σ)
    rw [← mul_So, mul_assoc, h1, h2]; ring
  simp only [e]
  rw [Av_add, Av_mul_left, Av_const, Av_cosh, prod_cosh_one]
  ring

end Signs
end CovC
end OpenInterp
