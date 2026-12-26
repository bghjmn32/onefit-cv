import BlindFit.Iface
import NetPrice.Scale
/-! # Independent normals with different variances against standard normals

The total variation distance is at most half the root of the excess of the second moment of the density. For independent
normals with the variances `v i` in `(0, 2)` the second moment is the product of the numbers `(v i * (2 - v i))^(-1/2)`. -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable NetPrice
open scoped ENNReal NNReal

namespace BlindFit.BlkB

/-- A law with a density `f` against a probability law: every event has nearly the same probability, with an error of at
most half the root of `∫ f² - 1`. -/
theorem tvLe_withDensity {α : Type*} [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q] {f : α → ℝ}
    (hf : MemLp f 2 Q) (h0 : ∀ x, 0 ≤ f x) (h1 : ∫ x, f x ∂Q = 1) :
    TVLe (Q.withDensity fun x => ENNReal.ofReal (f x)) Q (√(∫ x, f x ^ 2 ∂Q - 1) / 2) := by
  have hI : Integrable f Q := hf.integrable (by norm_num)
  have hD : MemLp (fun x => f x - 1) 2 Q := hf.sub (memLp_const 1)
  have hDI : Integrable (fun x => f x - 1) Q := hD.integrable (by norm_num)
  have hsq : ∫ x, (f x - 1) ^ 2 ∂Q = ∫ x, f x ^ 2 ∂Q - 1 := by
    have e : ∀ x, (f x - 1) ^ 2 = f x ^ 2 - (2 * f x - 1) := fun x => by ring
    simp only [e]
    have hI2 : Integrable (fun x => 2 * f x - 1) Q := (hI.const_mul 2).sub (integrable_const 1)
    rw [integral_sub hf.integrable_sq hI2, integral_sub (hI.const_mul 2) (integrable_const 1), integral_const_mul, h1]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    ring
  have habs : ∫ x, |f x - 1| ∂Q ≤ √(∫ x, f x ^ 2 ∂Q - 1) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hsq.le)
    have h1' : MemLp (fun x => |f x - 1|) 2 Q := hD.abs
    have h2 := variance_nonneg (fun x => |f x - 1|) Q
    rw [variance_eq_sub h1'] at h2
    simp only [Pi.pow_apply, sq_abs] at h2
    linarith
  have hzero : ∫ x, (f x - 1) ∂Q = 0 := by
    rw [integral_sub hI (integrable_const 1), h1]; simp
  intro S hS
  have p1 : (Q.withDensity fun x => ENNReal.ofReal (f x)).real S = ∫ x in S, f x ∂Q := by
    rw [measureReal_def, withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ h0),
      ENNReal.toReal_ofReal (integral_nonneg h0)]
  have p2 : Q.real S = ∫ x in S, (1 : ℝ) ∂Q := by simp
  have p3 : (Q.withDensity fun x => ENNReal.ofReal (f x)).real S - Q.real S = ∫ x in S, (f x - 1) ∂Q := by
    rw [p1, p2, ← integral_sub hI.integrableOn (integrable_const 1).integrableOn]
  have q1 := integral_add_compl hS hDI
  have q2 := integral_add_compl hS hDI.abs
  have q3 : |∫ x in S, (f x - 1) ∂Q| ≤ ∫ x in S, |f x - 1| ∂Q := abs_integral_le_integral_abs
  have q4 : |∫ x in Sᶜ, (f x - 1) ∂Q| ≤ ∫ x in Sᶜ, |f x - 1| ∂Q := abs_integral_le_integral_abs
  have q5 : ∫ x in Sᶜ, (f x - 1) ∂Q = -∫ x in S, (f x - 1) ∂Q := by linarith
  rw [q5, abs_neg] at q4
  rw [p3]
  linarith

section
variable {ι : Type*} [Fintype ι]

/-- Rescaled standard normals against standard normals. -/
theorem tvLe_scale_sharp (s : ι → ℝ) (hs : ∀ i, 0 < s i) (hlt : ∀ i, (s i ^ 2 - 1) ^ 2 < 1) :
    TVLe ((gs ι).map fun x i => s i * x i) (gs ι) (√(∏ i, (√(1 - (s i ^ 2 - 1) ^ 2))⁻¹ - 1) / 2) := by
  have mS : Measurable (fun x : ι → ℝ => fun i => s i * x i) := by fun_prop
  have iP : IsProbabilityMeasure ((gs ι).map (fun x i => s i * x i)) :=
    (Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  have hmem2 : Integrable (fun x : ι → ℝ => ratioP s x ^ 2) (gs ι) := by
    have h := Integrable.fintype_prod (f := fun i y => ratio (s i) y ^ 2) (μ := fun _ : ι => gaussianReal 0 1)
      fun i => (integral_ratio_sq (hs i) (hlt i)).1
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [ratioP, Finset.prod_pow]
  have hint2 : ∫ x, ratioP s x ^ 2 ∂gs ι = ∏ i, (√(1 - (s i ^ 2 - 1) ^ 2))⁻¹ := by
    have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i y => ratio (s i) y ^ 2) (μ := fun _ : ι => gaussianReal 0 1)
    simp only [ratioP, ← Finset.prod_pow]
    exact h.trans (Finset.prod_congr rfl fun i _ => (integral_ratio_sq (hs i) (hlt i)).2)
  have hL2 : MemLp (ratioP s) 2 (gs ι) :=
    (memLp_two_iff_integrable_sq (measurable_ratioP s).aestronglyMeasurable).2 hmem2
  have hI : Integrable (ratioP s) (gs ι) := hL2.integrable (by norm_num)
  have hq := map_scale_eq hs
  have hint1 : ∫ x, ratioP s x ∂gs ι = 1 := by
    have h1 : ((gs ι).map (fun x i => s i * x i)) Set.univ = 1 := measure_univ
    rw [hq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (ratioP_nonneg hs))] at h1
    exact ENNReal.ofReal_eq_one.1 h1
  rw [hq, ← hint2]
  exact tvLe_withDensity (gs ι) hL2 (ratioP_nonneg hs) hint1

/-- Independent normals with the variances `v i` in `(0, 2)` against independent standard normals. -/
theorem tvLe_pi_gaussian (v : ι → ℝ≥0) (h0 : ∀ i, 0 < v i) (h2 : ∀ i, v i < 2) :
    TVLe (Measure.pi fun i => gaussianReal 0 (v i)) (Measure.pi fun _ => gaussianReal 0 1)
      (√(∏ i, (√((v i : ℝ) * (2 - v i)))⁻¹ - 1) / 2) := by
  have hv : ∀ i, √(v i : ℝ) ^ 2 = v i := fun i => Real.sq_sqrt (v i).2
  have p0 : ∀ i, (0 : ℝ) < v i := fun i => by exact_mod_cast h0 i
  have p2 : ∀ i, (v i : ℝ) < 2 := fun i => by exact_mod_cast h2 i
  have h := tvLe_scale_sharp (fun i => √(v i : ℝ)) (fun i => Real.sqrt_pos.2 (p0 i)) (fun i => by
    rw [hv]; nlinarith [p0 i, p2 i])
  have e1 : (gs ι).map (fun x i => √(v i : ℝ) * x i) = Measure.pi fun i => gaussianReal 0 (v i) := by
    have hm : ∀ i, AEMeasurable (fun y : ℝ => √(v i : ℝ) * y) (gaussianReal 0 1) := fun i => by fun_prop
    have e : ∀ i, (gaussianReal 0 1).map (fun y : ℝ => √(v i : ℝ) * y) = gaussianReal 0 (v i) := by
      intro i
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext; simp [hv]
    have : ∀ i, SigmaFinite ((gaussianReal 0 1).map (fun y : ℝ => √(v i : ℝ) * y)) := fun i => by
      rw [e i]; infer_instance
    unfold gs
    rw [Measure.pi_map_pi hm]
    simp only [e]
  have e2 : ∀ i, 1 - (√(v i : ℝ) ^ 2 - 1) ^ 2 = (v i : ℝ) * (2 - v i) := fun i => by rw [hv]; ring
  rw [e1] at h
  simp only [e2] at h
  exact h

end

/-- When `2 ρ d ≤ 1`, the second moment of a density with `d²` factors `(1 - ρ²)^(-1/2)` is at most `29 / 25`. -/
theorem pow_inv_sqrt_le {ρ : ℝ} {d : ℕ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (h : 2 * ρ * d ≤ 1) :
    ((√(1 - ρ ^ 2))⁻¹) ^ (d * d) ≤ 29 / 25 := by
  have a0 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have b : 3 / 4 ≤ (1 - ρ ^ 2) ^ (d * d) := by
    have h2 := one_add_mul_le_pow (a := -ρ ^ 2) (by nlinarith) (d * d)
    have h3 : (1 : ℝ) + -ρ ^ 2 = 1 - ρ ^ 2 := by ring
    rw [h3] at h2
    refine le_trans ?_ h2
    push_cast
    have h4 : (ρ * d) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (mul_nonneg h0 hd) (by linarith) 2
    nlinarith
  have c : √(1 - ρ ^ 2) ^ (d * d) = √((1 - ρ ^ 2) ^ (d * d)) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (pow_nonneg a0 _) (pow_nonneg (Real.sqrt_nonneg _) _), ← pow_mul, mul_comm (d * d) 2,
      pow_mul (√(1 - ρ ^ 2)) 2, Real.sq_sqrt a0]
  rw [inv_pow, c]
  have e : (25 / 29 : ℝ) ≤ √((1 - ρ ^ 2) ^ (d * d)) := Real.le_sqrt_of_sq_le (by nlinarith)
  calc (√((1 - ρ ^ 2) ^ (d * d)))⁻¹ ≤ (25 / 29 : ℝ)⁻¹ := inv_anti₀ (by norm_num) e
    _ = 29 / 25 := by norm_num

/-- The bound in the form in which it is used. -/
theorem half_sqrt_le {ρ : ℝ} {d : ℕ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (h : 2 * ρ * d ≤ 1) :
    √(((√(1 - ρ ^ 2))⁻¹) ^ (d * d) - 1) / 2 ≤ 1 / 5 := by
  have h2 := pow_inv_sqrt_le h0 h1 h
  have h3 : √(((√(1 - ρ ^ 2))⁻¹) ^ (d * d) - 1) ≤ 2 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  linarith

end BlindFit.BlkB
