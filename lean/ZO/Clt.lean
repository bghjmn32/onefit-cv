import Mathlib
/-! # Central limit theorem for weighted sums of independent Bernoulli variables -/
open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    (hg : ∀ i, ‖g i‖ ≤ 1) : ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : ‖∏ i ∈ s, g i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hg i
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i
        = f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h2 := mul_le_mul (hf a) ih (norm_nonneg _) zero_le_one
    have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (f a - g a))
    linarith

lemma exp_three {x : ℝ} (hx : |x| ≤ 1) :
    ‖cexp (x * I) - (1 + x * I - (x : ℂ) ^ 2 / 2)‖ ≤ |x| ^ 3 := by
  have hn : ‖(x * I : ℂ)‖ = |x| := by simp
  have h := Complex.exp_bound (x := (x * I : ℂ)) (by rw [hn]; exact hx) (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, (x * I : ℂ) ^ m / (m.factorial : ℂ) = 1 + x * I - (x : ℂ) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, mul_pow, I_sq]
    push_cast; ring
  rw [e, hn] at h
  refine h.trans ?_
  have : (0 : ℝ) ≤ |x| ^ 3 := by positivity
  norm_num [Nat.factorial]
  linarith

lemma exp_one {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : |Real.exp (-y) - (1 - y)| ≤ y ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -y) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
  have e : Real.exp (-y) - (1 - y) = Real.exp (-y) - 1 - -y := by ring
  rw [e]; simpa using h

section
variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P] {ξ : S → ℝ} {q : ℝ}

lemma integrable_two (hξ : Measurable ξ) (h01 : ∀ s, ξ s = 0 ∨ ξ s = 1) : Integrable ξ P := by
  refine Integrable.of_bound hξ.aestronglyMeasurable 1 (Eventually.of_forall fun s => ?_)
  rcases h01 s with h | h <;> simp [h]

lemma two_point (hξ : Measurable ξ) (h01 : ∀ s, ξ s = 0 ∨ ξ s = 1) (hq : ∫ s, ξ s ∂P = q) (g : ℝ → ℂ) :
    ∫ s, g (ξ s) ∂P = (1 - q) * g 0 + q * g 1 := by
  have e : ∀ s, g (ξ s) = g 0 + ((ξ s : ℝ) : ℂ) * (g 1 - g 0) := fun s => by
    rcases h01 s with h | h <;> simp [h]
  have i1 : Integrable (fun s => ((ξ s : ℝ) : ℂ) * (g 1 - g 0)) P :=
    ((integrable_two hξ h01).ofReal).mul_const _
  simp_rw [e]
  rw [integral_add (integrable_const _) i1, integral_mul_const, integral_complex_ofReal, hq]
  simp; ring

lemma factor_bound (hξ : Measurable ξ) (h01 : ∀ s, ξ s = 0 ∨ ξ s = 1) (hq : ∫ s, ξ s ∂P = q)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) {a : ℝ} (ha : |a| ≤ 1) :
    ‖∫ s, cexp ((a * (ξ s - q) : ℝ) * I) ∂P - (Real.exp (-(a ^ 2 * (q * (1 - q)) / 2)) : ℝ)‖
      ≤ 2 * (|a| ^ 3 * (q * (1 - q))) := by
  rw [two_point hξ h01 hq (fun x => cexp ((a * (x - q) : ℝ) * I))]
  have hv : 0 ≤ q * (1 - q) := mul_nonneg q0 (by linarith)
  have hv1 : q * (1 - q) ≤ 1 := by nlinarith
  have x0 : |a * (0 - q)| ≤ 1 := by
    rw [abs_mul]; have : |0 - q| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul ha this (abs_nonneg _) zero_le_one).trans (by norm_num)
  have x1 : |a * (1 - q)| ≤ 1 := by
    rw [abs_mul]; have : |1 - q| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul ha this (abs_nonneg _) zero_le_one).trans (by norm_num)
  have b0 := exp_three x0
  have b1 := exp_three x1
  have a2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ha
  have a3 : 0 ≤ |a| ^ 3 := by positivity
  set y := a ^ 2 * (q * (1 - q)) / 2 with hy
  have y0 : 0 ≤ y := by positivity
  have y1 : y ≤ 1 := by
    have : a ^ 2 * (q * (1 - q)) ≤ 1 := (mul_le_mul a2 hv1 hv zero_le_one).trans (by norm_num)
    linarith
  have b2 := exp_one y0 y1
  have key : ((1 - q : ℂ) * cexp ((a * (0 - q) : ℝ) * I) + q * cexp ((a * (1 - q) : ℝ) * I)
        - (Real.exp (-y) : ℝ))
      = (1 - q : ℂ) * (cexp ((a * (0 - q) : ℝ) * I)
          - (1 + (a * (0 - q) : ℝ) * I - ((a * (0 - q) : ℝ) : ℂ) ^ 2 / 2))
        + q * (cexp ((a * (1 - q) : ℝ) * I)
          - (1 + (a * (1 - q) : ℝ) * I - ((a * (1 - q) : ℝ) : ℂ) ^ 2 / 2))
        - ((Real.exp (-y) - (1 - y) : ℝ) : ℂ) := by
    rw [hy]; push_cast; ring
  rw [key]
  have n0 : ‖(1 - q : ℂ)‖ = 1 - q := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
  have n1 : ‖(q : ℂ)‖ = q := by rw [norm_real, Real.norm_of_nonneg q0]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_mul, norm_mul, n0, n1, norm_real, Real.norm_eq_abs]
  have c0 : (1 - q) * |a * (0 - q)| ^ 3 ≤ |a| ^ 3 * ((1 - q) * q * q ^ 2) := by
    rw [abs_mul, mul_pow, zero_sub, abs_neg, abs_of_nonneg q0]; apply le_of_eq; ring
  have c1 : q * |a * (1 - q)| ^ 3 ≤ |a| ^ 3 * ((1 - q) * q * (1 - q) ^ 2) := by
    rw [abs_mul, mul_pow, abs_of_nonneg (by linarith : 0 ≤ 1 - q)]; apply le_of_eq; ring
  have c2 : y ^ 2 ≤ |a| ^ 3 * (q * (1 - q)) / 4 := by
    have h1 : a ^ 2 * (q * (1 - q)) ≤ |a| := by
      rw [← sq_abs, pow_two]
      calc |a| * |a| * (q * (1 - q)) ≤ |a| * 1 * 1 := by gcongr
        _ = |a| := by ring
    have h2 : y ^ 2 = (a ^ 2 * (q * (1 - q))) * (a ^ 2 * (q * (1 - q))) / 4 := by rw [hy]; ring
    have h3 : |a| ^ 3 * (q * (1 - q)) = |a| * (a ^ 2 * (q * (1 - q))) := by rw [← sq_abs]; ring
    rw [h2, h3]
    have : 0 ≤ a ^ 2 * (q * (1 - q)) := by positivity
    gcongr
  have c3 : (1 - q) * q * q ^ 2 + (1 - q) * q * (1 - q) ^ 2 ≤ q * (1 - q) := by
    have : q ^ 2 + (1 - q) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have d0 := mul_le_mul_of_nonneg_left b0 (by linarith : 0 ≤ 1 - q)
  have d1 := mul_le_mul_of_nonneg_left b1 q0
  have d3 := mul_le_mul_of_nonneg_left c3 a3
  have d4 : 0 ≤ |a| ^ 3 * (q * (1 - q)) := by positivity
  nlinarith

variable {ι : Type*} [Fintype ι]

/-- Weighted centred sum of independent Bernoulli variables. -/
noncomputable def wsum (ξ : S → ℝ) (q θ : ℝ) (s : ι → ℝ) (x : ι → S) : ℝ := θ * ∑ i, s i * (ξ (x i) - q)

lemma measurable_wsum (hξ : Measurable ξ) (θ : ℝ) (s : ι → ℝ) : Measurable (wsum ξ q θ s) := by
  unfold wsum
  have : ∀ i, Measurable fun x : ι → S => ξ (x i) := fun i => hξ.comp (measurable_pi_apply i)
  fun_prop

theorem charFun_wsum (hξ : Measurable ξ) (h01 : ∀ s, ξ s = 0 ∨ ξ s = 1) (hq : ∫ s, ξ s ∂P = q)
    (q0 : 0 ≤ q) (q1 : q ≤ 1) {θ M : ℝ} (hθ : 0 ≤ θ) {s : ι → ℝ} (hs : ∀ i, |s i| ≤ M) {t : ℝ}
    (ht : |t| * θ * M ≤ 1) :
    ‖charFun ((Measure.pi fun _ : ι => P).map (wsum ξ q θ s)) t
        - (Real.exp (-(t ^ 2 * (θ ^ 2 * (q * (1 - q)) * ∑ i, s i ^ 2) / 2)) : ℝ)‖
      ≤ 2 * (|t| * θ * M) * (t ^ 2 * (θ ^ 2 * (q * (1 - q)) * ∑ i, s i ^ 2)) := by
  have hv : 0 ≤ q * (1 - q) := mul_nonneg q0 (by linarith)
  let a : ι → ℝ := fun i => t * θ * s i
  have ha : ∀ i, |a i| ≤ |t| * θ * M := fun i => by
    simp only [a, abs_mul, abs_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left (hs i) (by positivity)
  have e1 : charFun ((Measure.pi fun _ : ι => P).map (wsum ξ q θ s)) t
      = ∏ i, ∫ y, cexp ((a i * (ξ y - q) : ℝ) * I) ∂P := by
    rw [charFun_apply_real, integral_map (measurable_wsum hξ θ s).aemeasurable (by fun_prop)]
    rw [← integral_fintype_prod_eq_prod (fun i (y : S) => cexp ((a i * (ξ y - q) : ℝ) * I))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [wsum, a]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ((Real.exp (-(t ^ 2 * (θ ^ 2 * (q * (1 - q)) * ∑ i, s i ^ 2) / 2)) : ℝ) : ℂ)
      = ∏ i, ((Real.exp (-(a i ^ 2 * (q * (1 - q)) / 2)) : ℝ) : ℂ) := by
    rw [← ofReal_prod, ← Real.exp_sum]
    congr 2
    rw [Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [a]; ring
  rw [e1, e2]
  refine (norm_prod_sub_prod_le _ _ _ (fun i => ?_) fun i => ?_).trans ?_
  · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [Complex.norm_exp_ofReal_mul_I]
    simp
  · rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have : 0 ≤ a i ^ 2 * (q * (1 - q)) := by positivity
    linarith
  · calc ∑ i, ‖∫ y, cexp ((a i * (ξ y - q) : ℝ) * I) ∂P - ((Real.exp (-(a i ^ 2 * (q * (1 - q)) / 2)) : ℝ) : ℂ)‖
        ≤ ∑ i, 2 * (|t| * θ * M) * (a i ^ 2 * (q * (1 - q))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (factor_bound hξ h01 hq q0 q1 ((ha i).trans ht)).trans ?_
          have : |a i| ^ 3 = |a i| * a i ^ 2 := by rw [← sq_abs]; ring
          rw [this]
          have h2 : 0 ≤ a i ^ 2 * (q * (1 - q)) := by positivity
          have := mul_le_mul_of_nonneg_right (ha i) h2
          linarith
      _ = _ := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [a]; ring

end

theorem clt_wsum {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {ξ : ℕ → S → ℝ} {q θ : ℕ → ℝ} {s : ∀ n, ι n → ℝ} {M : ℝ} {v : ℝ≥0}
    (hξ : ∀ n, Measurable (ξ n)) (h01 : ∀ n x, ξ n x = 0 ∨ ξ n x = 1) (hq : ∀ n, ∫ x, ξ n x ∂P = q n)
    (hθ : ∀ n, 0 ≤ θ n) (hs : ∀ n i, |s n i| ≤ M) (hθ0 : Tendsto θ atTop (𝓝 0))
    (hV : Tendsto (fun n => θ n ^ 2 * (q n * (1 - q n)) * ∑ i, s n i ^ 2) atTop (𝓝 (v : ℝ))) (t : ℝ) :
    Tendsto (fun n => charFun ((Measure.pi fun _ : ι n => P).map (wsum (ξ n) (q n) (θ n) (s n))) t) atTop
      (𝓝 (charFun (gaussianReal 0 v) t)) := by
  have q0 : ∀ n, 0 ≤ q n := fun n => by
    rw [← hq n]; refine integral_nonneg fun x => ?_
    rcases h01 n x with h | h <;> simp [h]
  have q1 : ∀ n, q n ≤ 1 := fun n => by
    rw [← hq n]
    calc ∫ x, ξ n x ∂P ≤ ∫ _, (1 : ℝ) ∂P := by
          refine integral_mono (integrable_two (hξ n) (h01 n)) (integrable_const _) fun x => ?_
          rcases h01 n x with h | h <;> simp [h]
      _ = 1 := by simp
  set V : ℕ → ℝ := fun n => θ n ^ 2 * (q n * (1 - q n)) * ∑ i, s n i ^ 2 with hVdef
  have g1 : Tendsto (fun n => |t| * θ n * M) atTop (𝓝 0) := by
    simpa using (hθ0.const_mul |t|).mul_const M
  have g2 : Tendsto (fun n => 2 * (|t| * θ n * M) * (t ^ 2 * V n)) atTop (𝓝 0) := by
    simpa using (g1.const_mul 2).mul (hV.const_mul (t ^ 2))
  have g3 : Tendsto (fun n => ((Real.exp (-(t ^ 2 * V n / 2)) : ℝ) : ℂ)) atTop
      (𝓝 (charFun (gaussianReal 0 v) t)) := by
    have e : charFun (gaussianReal 0 v) t = ((Real.exp (-(t ^ 2 * (v : ℝ) / 2)) : ℝ) : ℂ) := by
      rw [charFun_gaussianReal]; push_cast; congr 1; ring
    rw [e]
    refine (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    exact ((hV.const_mul (t ^ 2)).div_const 2).neg
  have ev : ∀ᶠ n in atTop, |t| * θ n * M ≤ 1 := g1.eventually (Iic_mem_nhds zero_lt_one)
  have g4 : Tendsto (fun n => charFun ((Measure.pi fun _ : ι n => P).map (wsum (ξ n) (q n) (θ n) (s n))) t
      - ((Real.exp (-(t ^ 2 * V n / 2)) : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (ev.mono fun n hn => ?_) g2
    exact charFun_wsum (hξ n) (h01 n) (hq n) (q0 n) (q1 n) (hθ n) (hs n) hn
  simpa using g4.add g3

end PriceOfTable.ZO
