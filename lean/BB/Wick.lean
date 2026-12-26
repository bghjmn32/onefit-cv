import BB.GaussOne
/-! # Products of four normal linear forms -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal

namespace PriceOfTable.BB

variable {κ : Type*} [Fintype κ]

lemma integrable_dot4 (u : κ → ℝ) : Integrable (fun γ => (u ⬝ᵥ γ) ^ 4) (stdG κ) := by
  have h : MemLp (fun γ => u ⬝ᵥ γ) ((4 : ℕ) : ℝ≥0∞) (stdG κ) :=
    (hasGaussianLaw_dot1 u).memLp (ENNReal.natCast_ne_top 4)
  have h2 := h.integrable_norm_pow (by norm_num)
  refine h2.congr (ae_of_all _ fun γ => ?_)
  show ‖u ⬝ᵥ γ‖ ^ 4 = (u ⬝ᵥ γ) ^ 4
  rw [Real.norm_eq_abs]; exact Even.pow_abs (by decide) _

/-- Fourth moments of the standard normal. -/
noncomputable def mom4 : ℝ := ∫ x, x ^ 4 ∂(gaussianReal 0 1)

lemma integral_dot4 (u : κ → ℝ) : ∫ γ, (u ⬝ᵥ γ) ^ 4 ∂stdG κ = mom4 * (u ⬝ᵥ u) ^ 2 := by
  have h0 := dot_self_nonneg u
  have hmap : gaussianReal 0 (Real.toNNReal (u ⬝ᵥ u)) = (gaussianReal 0 1).map (√(u ⬝ᵥ u) * ·) := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp [Real.sq_sqrt h0, Real.coe_toNNReal _ h0]
  have h1 : ∫ γ, (u ⬝ᵥ γ) ^ 4 ∂stdG κ = ∫ x, x ^ 4 ∂((stdG κ).map fun γ => u ⬝ᵥ γ) :=
    (integral_map (measurable_dot u).aemeasurable
      (by fun_prop : Measurable fun x : ℝ => x ^ 4).aestronglyMeasurable).symm
  rw [h1, map_dot, hmap, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_const_mul, mom4, show √(u ⬝ᵥ u) ^ 4 = (√(u ⬝ᵥ u) ^ 2) ^ 2 by ring, Real.sq_sqrt h0]
  ring

lemma polar4 (a b c d : ℝ) : a * b * (c * d) = (1 / 192) *
    ((a + b + c + d) ^ 4 - (a + b + c - d) ^ 4 - (a + b - c + d) ^ 4 + (a + b - c - d) ^ 4
      - (a - b + c + d) ^ 4 + (a - b + c - d) ^ 4 + (a - b - c + d) ^ 4 - (a - b - c - d) ^ 4) := by
  ring

lemma dot4_eq (a b c d γ : κ → ℝ) : (a ⬝ᵥ γ) * (b ⬝ᵥ γ) * ((c ⬝ᵥ γ) * (d ⬝ᵥ γ)) = (1 / 192) *
    (((a + b + c + d) ⬝ᵥ γ) ^ 4 - ((a + b + c - d) ⬝ᵥ γ) ^ 4 - ((a + b - c + d) ⬝ᵥ γ) ^ 4
      + ((a + b - c - d) ⬝ᵥ γ) ^ 4 - ((a - b + c + d) ⬝ᵥ γ) ^ 4 + ((a - b + c - d) ⬝ᵥ γ) ^ 4
      + ((a - b - c + d) ⬝ᵥ γ) ^ 4 - ((a - b - c - d) ⬝ᵥ γ) ^ 4) := by
  rw [polar4]; simp only [add_dotProduct, sub_dotProduct]

lemma integrable_dot22 (a b c d : κ → ℝ) :
    Integrable (fun γ => (a ⬝ᵥ γ) * (b ⬝ᵥ γ) * ((c ⬝ᵥ γ) * (d ⬝ᵥ γ))) (stdG κ) := by
  simp only [dot4_eq]
  exact ((((((((integrable_dot4 _).sub (integrable_dot4 _)).sub (integrable_dot4 _)).add
    (integrable_dot4 _)).sub (integrable_dot4 _)).add (integrable_dot4 _)).add
    (integrable_dot4 _)).sub (integrable_dot4 _)).const_mul _

lemma integral_eight {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {f1 f2 f3 f4 f5 f6 f7 f8 : Ω → ℝ} (h1 : Integrable f1 ρ) (h2 : Integrable f2 ρ)
    (h3 : Integrable f3 ρ) (h4 : Integrable f4 ρ) (h5 : Integrable f5 ρ) (h6 : Integrable f6 ρ)
    (h7 : Integrable f7 ρ) (h8 : Integrable f8 ρ) :
    ∫ x, (f1 x - f2 x - f3 x + f4 x - f5 x + f6 x + f7 x - f8 x) ∂ρ
      = (∫ x, f1 x ∂ρ) - (∫ x, f2 x ∂ρ) - (∫ x, f3 x ∂ρ) + (∫ x, f4 x ∂ρ) - (∫ x, f5 x ∂ρ)
        + (∫ x, f6 x ∂ρ) + (∫ x, f7 x ∂ρ) - ∫ x, f8 x ∂ρ := by
  have i1 : Integrable (fun x => f1 x - f2 x) ρ := h1.sub h2
  have i2 : Integrable (fun x => f1 x - f2 x - f3 x) ρ := i1.sub h3
  have i3 : Integrable (fun x => f1 x - f2 x - f3 x + f4 x) ρ := i2.add h4
  have i4 : Integrable (fun x => f1 x - f2 x - f3 x + f4 x - f5 x) ρ := i3.sub h5
  have i5 : Integrable (fun x => f1 x - f2 x - f3 x + f4 x - f5 x + f6 x) ρ := i4.add h6
  have i6 : Integrable (fun x => f1 x - f2 x - f3 x + f4 x - f5 x + f6 x + f7 x) ρ := i5.add h7
  rw [integral_sub i6 h8, integral_add i5 h7, integral_add i4 h6, integral_sub i3 h5,
    integral_add i2 h4, integral_sub i1 h3, integral_sub h1 h2]

lemma wick_aux (a b c d : κ → ℝ) :
    ∫ γ, (a ⬝ᵥ γ) * (b ⬝ᵥ γ) * ((c ⬝ᵥ γ) * (d ⬝ᵥ γ)) ∂stdG κ
      = mom4 / 3 * ((a ⬝ᵥ b) * (c ⬝ᵥ d) + (a ⬝ᵥ c) * (b ⬝ᵥ d) + (a ⬝ᵥ d) * (b ⬝ᵥ c)) := by
  have I := fun u : κ → ℝ => integrable_dot4 u
  simp only [dot4_eq]
  rw [integral_const_mul, integral_eight (I _) (I _) (I _) (I _) (I _) (I _) (I _) (I _)]
  simp only [integral_dot4]
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm b a, dotProduct_comm c a, dotProduct_comm d a, dotProduct_comm c b,
    dotProduct_comm d b, dotProduct_comm d c]
  ring

lemma mom4_eq : mom4 = 3 := by
  let a : Bool → ℝ := Pi.single true 1
  let c : Bool → ℝ := Pi.single false 1
  have h1 := wick_aux a a c c
  have haa : a ⬝ᵥ a = 1 := by simp [a]
  have hcc : c ⬝ᵥ c = 1 := by simp [c]
  have hac : a ⬝ᵥ c = 0 := by simp [a, c]
  have ha : ∀ γ : Bool → ℝ, a ⬝ᵥ γ = γ true := fun γ => by simp [a]
  have hc : ∀ γ : Bool → ℝ, c ⬝ᵥ γ = γ false := fun γ => by simp [c]
  have sq1 : ∫ x : ℝ, x * x ∂(gaussianReal 0 1) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at h
    simpa [sq] using h
  have h2 : ∫ γ, (a ⬝ᵥ γ) * (a ⬝ᵥ γ) * ((c ⬝ᵥ γ) * (c ⬝ᵥ γ)) ∂stdG Bool = 1 := by
    have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (_ : Bool) (x : ℝ) => x * x)
      (μ := fun _ => gaussianReal 0 1)
    simp only [Fintype.prod_bool, sq1, mul_one] at h
    simp only [ha, hc]
    exact h
  rw [h2, haa, hcc, hac] at h1
  linarith

/-- Wick's formula for four linear forms. -/
theorem wick4 (a b c d : κ → ℝ) :
    ∫ γ, (a ⬝ᵥ γ) * (b ⬝ᵥ γ) * ((c ⬝ᵥ γ) * (d ⬝ᵥ γ)) ∂stdG κ
      = (a ⬝ᵥ b) * (c ⬝ᵥ d) + (a ⬝ᵥ c) * (b ⬝ᵥ d) + (a ⬝ᵥ d) * (b ⬝ᵥ c) := by
  rw [wick_aux, mom4_eq]; ring

lemma integrable_avg_sq {ι : Type*} [Fintype ι] (w : ι → ℝ) (a b : ι → κ → ℝ) (h : ℝ) :
    Integrable (fun γ => (∑ i, w i * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ)) - h) ^ 2) (stdG κ) := by
  have h1 : ∀ i, MemLp (fun γ => (a i ⬝ᵥ γ) * (b i ⬝ᵥ γ)) 2 (stdG κ) := fun i => by
    have hm : Measurable fun γ => (a i ⬝ᵥ γ) * (b i ⬝ᵥ γ) := (measurable_dot _).mul (measurable_dot _)
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    simpa only [sq] using integrable_dot22 (a i) (b i) (a i) (b i)
  have h2 : MemLp (fun γ => ∑ i, w i * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ))) 2 (stdG κ) :=
    memLp_finsetSum _ fun i _ => (h1 i).const_mul (w i)
  exact (h2.sub (memLp_const h)).integrable_sq

theorem avg_mse {ι : Type*} [Fintype ι] (w : ι → ℝ) (a b : ι → κ → ℝ) (h : ℝ) :
    ∫ γ, (∑ i, w i * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ)) - h) ^ 2 ∂stdG κ
      = (∑ i, w i * (a i ⬝ᵥ b i) - h) ^ 2
        + ∑ i, ∑ j, w i * w j * ((a i ⬝ᵥ a j) * (b i ⬝ᵥ b j) + (a i ⬝ᵥ b j) * (b i ⬝ᵥ a j)) := by
  have e : ∀ γ : κ → ℝ, (∑ i, w i * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ)) - h) ^ 2
      = (∑ i, ∑ j, w i * w j * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ) * ((a j ⬝ᵥ γ) * (b j ⬝ᵥ γ)))
          - ∑ i, 2 * h * w i * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ))) + h ^ 2 := fun γ => by
    have h1 : (∑ i, w i * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ))) ^ 2
        = ∑ i, ∑ j, w i * w j * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ) * ((a j ⬝ᵥ γ) * (b j ⬝ᵥ γ))) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i, 2 * h * w i * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ))
        = 2 * h * ∑ i, w i * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [← h1, h2]; ring
  have i1 : ∀ i j, Integrable (fun γ => w i * w j * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ)
      * ((a j ⬝ᵥ γ) * (b j ⬝ᵥ γ)))) (stdG κ) := fun i j => (integrable_dot22 _ _ _ _).const_mul _
  have i2 : ∀ i, Integrable (fun γ => 2 * h * w i * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ))) (stdG κ) :=
    fun i => ((memLp_dot _).integrable_mul (memLp_dot _)).const_mul _
  have I1 := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => i1 i j
  have I2 := integrable_finsetSum Finset.univ fun i _ => i2 i
  have I12 : Integrable (fun γ => ∑ i, ∑ j, w i * w j * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ)
      * ((a j ⬝ᵥ γ) * (b j ⬝ᵥ γ))) - ∑ i, 2 * h * w i * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ))) (stdG κ) := I1.sub I2
  simp only [e]
  rw [integral_add I12 (integrable_const _), integral_sub I1 I2,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j,
    integral_finsetSum _ fun i _ => i2 i]
  have e1 : ∀ i, ∫ γ, ∑ j, w i * w j * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ) * ((a j ⬝ᵥ γ) * (b j ⬝ᵥ γ))) ∂stdG κ
      = ∑ j, w i * w j * ((a i ⬝ᵥ b i) * (a j ⬝ᵥ b j)
        + ((a i ⬝ᵥ a j) * (b i ⬝ᵥ b j) + (a i ⬝ᵥ b j) * (b i ⬝ᵥ a j))) := fun i => by
    rw [integral_finsetSum _ fun j _ => i1 i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, wick4, add_assoc]
  have e2 : ∀ i, ∫ γ, 2 * h * w i * ((a i ⬝ᵥ γ) * (b i ⬝ᵥ γ)) ∂stdG κ = 2 * h * (w i * (a i ⬝ᵥ b i)) :=
    fun i => by rw [integral_const_mul, integral_dot_mul]; ring
  simp only [e1, e2, mul_add (_ * _), Finset.sum_add_distrib, integral_const, probReal_univ, one_smul]
  have h1 : (∑ i, w i * (a i ⬝ᵥ b i)) ^ 2
      = ∑ i, ∑ j, w i * w j * ((a i ⬝ᵥ b i) * (a j ⬝ᵥ b j)) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← h1, ← Finset.mul_sum]
  ring

end PriceOfTable.BB
