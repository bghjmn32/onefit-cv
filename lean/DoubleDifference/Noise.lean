import DoubleDifference.Quad
import Ladder.AnyResample
/-! # Quadratic forms of independent noise

The variance of a quadratic form without diagonal in independent centred variables of equal variance, and the least value of this variance
among all coefficient matrices that have a given product with one symmetric matrix. -/

open MeasureTheory ProbabilityTheory Finset

namespace DoubleDifference

section Moments
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq I] {ξ : I → Ω → ℝ} {v : ℝ}

omit [DecidableEq I] [IsProbabilityMeasure μ] in
/-- The product of two different coordinates is square integrable. -/
lemma noise_sq (hi : iIndepFun ξ μ) (h2 : ∀ p, MemLp (ξ p) 2 μ) {p q : I} (h : p ≠ q) : MemLp (fun ω => ξ p ω * ξ q ω) 2 μ := by
  refine (memLp_two_iff_integrable_sq ((h2 p).aestronglyMeasurable.mul (h2 q).aestronglyMeasurable)).2 ?_
  have i : IndepFun (fun ω => ξ p ω ^ 2) (fun ω => ξ q ω ^ 2) μ :=
    (hi.indepFun h).comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  exact (i.integrable_mul (h2 p).integrable_sq (h2 q).integrable_sq).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)

omit [IsProbabilityMeasure μ] in
/-- A coordinate that occurs once makes the mean product vanish. -/
lemma noise_once (hi : iIndepFun ξ μ) (h2 : ∀ p, MemLp (ξ p) 2 μ) (h0 : ∀ p, ∫ ω, ξ p ω ∂μ = 0) {p q k l : I}
    (hq : q ≠ p) (hk : k ≠ p) (hl : l ≠ p) : ∫ ω, ξ p ω * (ξ q ω * (ξ k ω * ξ l ω)) ∂μ = 0 := by
  have hd : Disjoint ({p} : Finset I) {q, k, l} := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact hq h.symm
    · exact hk h.symm
    · exact hl h.symm
  have i := hi.indepFun_finset₀ {p} {q, k, l} hd fun p => (h2 p).aestronglyMeasurable.aemeasurable
  have i' : IndepFun (ξ p) (fun ω => ξ q ω * (ξ k ω * ξ l ω)) μ :=
    i.comp (φ := fun y : ({p} : Finset I) → ℝ => y ⟨p, by simp⟩)
      (ψ := fun y : ({q, k, l} : Finset I) → ℝ => y ⟨q, by simp⟩ * (y ⟨k, by simp⟩ * y ⟨l, by simp⟩)) (by fun_prop) (by fun_prop)
  rw [i'.integral_fun_mul_eq_mul_integral (h2 p).aestronglyMeasurable
    ((h2 q).aestronglyMeasurable.mul ((h2 k).aestronglyMeasurable.mul (h2 l).aestronglyMeasurable)), h0, zero_mul]

omit [IsProbabilityMeasure μ] in
/-- The mean product of two products of different coordinates. -/
lemma noise_four (hi : iIndepFun ξ μ) (h2 : ∀ p, MemLp (ξ p) 2 μ) (h0 : ∀ p, ∫ ω, ξ p ω ∂μ = 0) (hv : ∀ p, ∫ ω, ξ p ω ^ 2 ∂μ = v)
    {p q k l : I} (hpq : p ≠ q) (hkl : k ≠ l) :
    ∫ ω, ξ p ω * ξ q ω * (ξ k ω * ξ l ω) ∂μ = v ^ 2 * ((if p = k ∧ q = l then 1 else 0) + if p = l ∧ q = k then 1 else 0) := by
  have sq : ∀ {p q : I}, p ≠ q → ∫ ω, ξ p ω ^ 2 * ξ q ω ^ 2 ∂μ = v ^ 2 := fun {p q} h => by
    have i : IndepFun (fun ω => ξ p ω ^ 2) (fun ω => ξ q ω ^ 2) μ :=
      (hi.indepFun h).comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2) (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [i.integral_fun_mul_eq_mul_integral (h2 p).integrable_sq.aestronglyMeasurable (h2 q).integrable_sq.aestronglyMeasurable, hv, hv]; ring
  by_cases h1 : p = k ∧ q = l
  · obtain ⟨rfl, rfl⟩ := h1
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right fun h => hpq h.1, add_zero, mul_one, ← sq hpq]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  by_cases h3 : p = l ∧ q = k
  · obtain ⟨rfl, rfl⟩ := h3
    rw [ite_eq_right fun h => hpq h.1, ite_eq_left ⟨rfl, rfl⟩, zero_add, mul_one, ← sq hpq]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  rw [ite_eq_right h1, ite_eq_right h3, add_zero, mul_zero]
  by_cases hp : k ≠ p ∧ l ≠ p
  · rw [← noise_once hi h2 h0 hpq.symm hp.1 hp.2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · have hq : k ≠ q ∧ l ≠ q := by
      by_contra hq
      rw [not_and_or, not_not, not_not] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact hpq rfl
      · exact h1 ⟨rfl, rfl⟩
      · exact h3 ⟨rfl, rfl⟩
      · exact hpq rfl
    rw [← noise_once hi h2 h0 hpq hq.1 hq.2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)

/-- **The variance of a quadratic form of independent noise.** -/
theorem noise_var [Fintype I] (hi : iIndepFun ξ μ) (h2 : ∀ p, MemLp (ξ p) 2 μ) (h0 : ∀ p, ∫ ω, ξ p ω ∂μ = 0) (hv : ∀ p, ∫ ω, ξ p ω ^ 2 ∂μ = v)
    {c : I → I → ℝ} (hc : ∀ p, c p p = 0) :
    MemLp (fun ω => ∑ p, ∑ q, c p q * (ξ p ω * ξ q ω)) 2 μ ∧ ∫ ω, ∑ p, ∑ q, c p q * (ξ p ω * ξ q ω) ∂μ = 0 ∧
    Var[fun ω => ∑ p, ∑ q, c p q * (ξ p ω * ξ q ω); μ] = v ^ 2 * ∑ p, ∑ q, (c p q ^ 2 + c p q * c q p) := by
  have m : ∀ x : I × I, MemLp (fun ω => c x.1 x.2 * (ξ x.1 ω * ξ x.2 ω)) 2 μ := fun x => by
    by_cases h : x.1 = x.2
    · have : (fun ω => c x.1 x.2 * (ξ x.1 ω * ξ x.2 ω)) = fun _ => 0 := by funext ω; rw [h, hc, zero_mul]
      rw [this]; exact memLp_const 0
    · exact (noise_sq hi h2 h).const_mul _
  have e : (fun ω => ∑ p, ∑ q, c p q * (ξ p ω * ξ q ω)) = fun ω => ∑ x : I × I, c x.1 x.2 * (ξ x.1 ω * ξ x.2 ω) := by
    funext ω; rw [Fintype.sum_prod_type]
  have M : MemLp (fun ω => ∑ x : I × I, c x.1 x.2 * (ξ x.1 ω * ξ x.2 ω)) 2 μ := memLp_finsetSum _ fun x _ => m x
  have z : ∫ ω, ∑ x : I × I, c x.1 x.2 * (ξ x.1 ω * ξ x.2 ω) ∂μ = 0 := by
    rw [integral_finsetSum _ fun x _ => (m x).integrable one_le_two]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h : x.1 = x.2
    · rw [h, hc]; simp only [zero_mul, integral_zero]
    · rw [integral_const_mul, (hi.indepFun h).integral_fun_mul_eq_mul_integral (h2 _).aestronglyMeasurable (h2 _).aestronglyMeasurable, h0,
        zero_mul, mul_zero]
  rw [e]
  refine ⟨M, z, ?_⟩
  rw [variance_of_integral_eq_zero M.aestronglyMeasurable.aemeasurable z]
  simp only [sq]
  rw [Ladder.integral_sum_mul_sum univ univ (fun x _ => m x) fun x _ => m x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have t : ∀ y : I × I, ∫ ω, c p q * (ξ p ω * ξ q ω) * (c y.1 y.2 * (ξ y.1 ω * ξ y.2 ω)) ∂μ
      = v ^ 2 * c p q * ((if y = (p, q) then c y.1 y.2 else 0) + if y = (q, p) then c y.1 y.2 else 0) := fun y => by
    by_cases h : p = q
    · rw [h, hc]; simp only [zero_mul, integral_zero, mul_zero]
    by_cases h' : y.1 = y.2
    · rw [h', hc]; simp only [zero_mul, mul_zero, integral_zero, ite_self, add_zero]
    have r0 : ∀ ω, c p q * (ξ p ω * ξ q ω) * (c y.1 y.2 * (ξ y.1 ω * ξ y.2 ω)) = c p q * c y.1 y.2 * (ξ p ω * ξ q ω * (ξ y.1 ω * ξ y.2 ω)) :=
      fun ω => by ring
    simp only [r0]
    rw [integral_const_mul, noise_four hi h2 h0 hv h h']
    have e1 : (y = (p, q)) ↔ (p = y.1 ∧ q = y.2) := by rw [Prod.ext_iff]; exact and_congr eq_comm eq_comm
    have e2 : (y = (q, p)) ↔ (p = y.2 ∧ q = y.1) := by rw [Prod.ext_iff, and_comm]; exact and_congr eq_comm eq_comm
    simp only [e1, e2]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun y _ => t y, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' univ (p, q),
    Finset.sum_ite_eq' univ (q, p), ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  ring

omit [DecidableEq I] in
/-- Coefficients that have the product `ρ` with a symmetric matrix, itself of squared length `ρ`, make the form at least as noisy as it. -/
lemma least [Fintype I] {c d : I → I → ℝ} {ρ : ℝ} (hd : ∀ p q, d p q = d q p) (hcd : ∑ p, ∑ q, c p q * d p q = ρ)
    (hdd : ∑ p, ∑ q, d p q * d p q = ρ) :
    ∑ p, ∑ q, (d p q ^ 2 + d p q * d q p) = 2 * ρ ∧ 2 * ρ ≤ ∑ p, ∑ q, (c p q ^ 2 + c p q * c q p) := by
  constructor
  · rw [← hdd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [hd q p]; ring
  · have s1 : ∑ p, ∑ q, c q p ^ 2 = ∑ p, ∑ q, c p q ^ 2 := Finset.sum_comm
    have s2 : ∑ p, ∑ q, c q p * d p q = ρ := by
      rw [Finset.sum_comm, ← hcd]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hd q p]
    have n0 : 0 ≤ ∑ p, ∑ q, (c p q + c q p - 2 * d p q) ^ 2 := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
    have e : ∀ p q, (c p q + c q p - 2 * d p q) ^ 2
        = c p q ^ 2 + c q p ^ 2 + 2 * (c p q * c q p) - 4 * (c p q * d p q) - 4 * (c q p * d p q) + 4 * (d p q * d p q) := fun p q => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at n0
    rw [s1, s2, hcd, hdd] at n0
    simp only [Finset.sum_add_distrib]
    linarith

end Moments

section Inner
variable {R : ℕ} {δ : Fin R → ℝ} {x₁ x₂ : ℝ}

/-- The product of the form with a matrix whose rows and columns sum to zero. -/
lemma quad_inner {B : Fin R → Fin R → ℝ} (hr : ∀ r, ∑ s, B r s = 0) (hs : ∀ s, ∑ r, B r s = 0) :
    ∑ r, ∑ s, B r s * quad δ x₁ x₂ r s = ∑ r, ∑ s, B r s * (δ r * δ s) - x₁ * ∑ r, B r r - x₂ * ∑ r, δ r * B r r := by
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ t, δ t := ⟨_, rfl⟩
  have e : ∀ r s, B r s * quad δ x₁ x₂ r s = B r s * (δ r * δ s) + (-(q / R) * δ r + (q / R) ^ 2 + x₁ / R + x₂ * (δ r / R) - x₂ * (q / R ^ 2)) * B r s
      + (-(q / R) * δ s + x₂ * (δ s / R)) * B r s - (if r = s then x₁ * B r s + x₂ * (δ r * B r s) else 0) := fun r s => by
    unfold quad; rw [← hq]; split_ifs <;> ring
  have z1 : ∑ r, ∑ s, (-(q / R) * δ r + (q / R) ^ 2 + x₁ / R + x₂ * (δ r / R) - x₂ * (q / R ^ 2)) * B r s = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [← Finset.mul_sum, hr, mul_zero]
  have z2 : ∑ r, ∑ s, (-(q / R) * δ s + x₂ * (δ s / R)) * B r s = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun s _ => by rw [← Finset.mul_sum, hs, mul_zero]
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [z1, z2]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Inner

end DoubleDifference
