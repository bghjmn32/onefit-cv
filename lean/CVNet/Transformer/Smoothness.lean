import CVNet.TemperateGrowth
/-! # Smoothness of softmax, normalisations and activation functions -/

open Function Finset
open scoped ContDiff

namespace CVNet

section general
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-! ## softmax -/

/-- Log-sum-exp `log ∑_{j ∈ s} exp (g j)`. -/
noncomputable def lse (s : Finset ι) (g : ι → ℝ) : ℝ := Real.log (∑ j ∈ s, Real.exp (g j))

/-- Softmax weights `exp (g i) / ∑_{j ∈ s} exp (g j)` over the index set `s` (the positions that
are not masked); zero for `i ∉ s`. -/
noncomputable def smax [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ s then Real.exp (g i) / ∑ j ∈ s, Real.exp (g j) else 0

theorem tok_sum_exp_pos {s : Finset ι} (hs : s.Nonempty) (g : ι → ℝ) : 0 < ∑ j ∈ s, Real.exp (g j) :=
  sum_pos (fun _ _ => Real.exp_pos _) hs

theorem tok_lse_singleton (a : ι) (g : ι → ℝ) : lse {a} g = g a := by
  unfold lse
  rw [sum_singleton, Real.log_exp]

theorem tok_lse_cons {a : ι} {s : Finset ι} (ha : a ∉ s) (hs : s.Nonempty) (g : ι → ℝ) :
    lse (s.cons a ha) g = lse s g + Real.log (1 + Real.exp (g a - lse s g)) := by
  have hS := tok_sum_exp_pos hs g
  unfold lse
  rw [sum_cons, Real.exp_sub, Real.exp_log hS, ← Real.log_mul hS.ne' (by positivity)]
  congr 1
  field_simp
  ring

theorem tok_temperate_lse {s : Finset ι} (hs : s.Nonempty) {g : ι → E → ℝ} (hg : ∀ j, (g j).HasTemperateGrowth) :
    (fun e => lse s fun j => g j e).HasTemperateGrowth := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [tok_lse_singleton]
    exact hg a
  | cons a s ha hs ih =>
    simp only [tok_lse_cons ha hs]
    exact ih.fun_add (tg_temperate_softplus.comp ((hg a).fun_sub ih))

theorem tok_smax_eq [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) (hs : (s.erase i).Nonempty) (g : ι → ℝ) :
    smax s g i = Real.sigmoid (g i - lse (s.erase i) g) := by
  have hS := tok_sum_exp_pos hs g
  have hsum : ∑ j ∈ s, Real.exp (g j) = Real.exp (g i) + ∑ j ∈ s.erase i, Real.exp (g j) := (add_sum_erase s _ hi).symm
  unfold smax lse
  rw [ite_eq_left hi, hsum, Real.sigmoid_def, neg_sub, Real.exp_sub, Real.exp_log hS]
  have := Real.exp_pos (g i)
  field_simp

theorem tok_temperate_smax [DecidableEq ι] (s : Finset ι) {g : ι → E → ℝ} (hg : ∀ j, (g j).HasTemperateGrowth) (i : ι) :
    (fun e => smax s (fun j => g j e) i).HasTemperateGrowth := by
  by_cases hi : i ∈ s
  · by_cases hs : (s.erase i).Nonempty
    · simp only [tok_smax_eq hi hs]
      exact tg_temperate_sigmoid.comp ((hg i).fun_sub (tok_temperate_lse hs hg))
    · have h1 : s = {i} := by
        rw [not_nonempty_iff_eq_empty] at hs
        rw [← insert_erase hi, hs]
        rfl
      have h2 : ∀ e : E, smax s (fun j => g j e) i = 1 := fun e => by
        subst h1
        unfold smax
        rw [ite_eq_left (mem_singleton_self i), sum_singleton, div_self (Real.exp_pos _).ne']
      simp only [h2]
      exact HasTemperateGrowth.const _
  · have h2 : ∀ e : E, smax s (fun j => g j e) i = 0 := fun e => by unfold smax; rw [ite_eq_right hi]
    simp only [h2]
    exact HasTemperateGrowth.const _

theorem tok_smax_nonneg [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) (i : ι) : 0 ≤ smax s g i := by
  unfold smax
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)
  · exact le_rfl

theorem tok_sum_smax [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty) (g : ι → ℝ) : ∑ i ∈ s, smax s g i = 1 := by
  have h1 : ∀ i ∈ s, smax s g i = Real.exp (g i) / ∑ j ∈ s, Real.exp (g j) := fun i hi => by
    unfold smax; rw [ite_eq_left hi]
  rw [sum_congr rfl h1, ← sum_div, div_self (tok_sum_exp_pos hs g).ne']

theorem tok_temperate_rpow {δ : ℝ} (hδ : 0 < δ) (r : ℝ) (s : Finset ι) {g : ι → E → ℝ}
    (hg : ∀ j, (g j).HasTemperateGrowth) : (fun e => (δ + ∑ j ∈ s, g j e ^ 2) ^ r).HasTemperateGrowth := by
  classical
  have hsq : 0 < √δ := Real.sqrt_pos.2 hδ
  have h1 : (fun e => ∑ j ∈ s.attach, EuclideanSpace.single j ((√δ)⁻¹ * g j e) : E → EuclideanSpace ℝ s).HasTemperateGrowth := by
    refine HasTemperateGrowth.sum fun j _ => ?_
    have e1 : (fun e => EuclideanSpace.single j ((√δ)⁻¹ * g j e) : E → EuclideanSpace ℝ s)
        = fun e => ((√δ)⁻¹ * g j e) • EuclideanSpace.single j (1 : ℝ) := by
      funext e
      ext i
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [e1]
    exact ((HasTemperateGrowth.const _).fun_mul (hg j)).fun_smul (HasTemperateGrowth.const _)
  have h2 := (hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ s) r).comp h1
  have h3 := (HasTemperateGrowth.const (E := E) (δ ^ r)).fun_mul h2
  convert h3 using 1
  funext e
  symm
  have h4 : ‖(∑ j ∈ s.attach, EuclideanSpace.single j ((√δ)⁻¹ * g j e) : EuclideanSpace ℝ s)‖ ^ 2 = δ⁻¹ * ∑ j ∈ s, g j e ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← sum_coe_sort s fun j => g j e ^ 2, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h5 : (∑ i ∈ s.attach, EuclideanSpace.single i ((√δ)⁻¹ * g i e) : EuclideanSpace ℝ s) j = (√δ)⁻¹ * g j e := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · intro h; exact absurd (mem_attach _ _) h
    rw [h5, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hδ.le]
  show δ ^ r * (1 + ‖(∑ j ∈ s.attach, EuclideanSpace.single j ((√δ)⁻¹ * g j e) : EuclideanSpace ℝ s)‖ ^ 2) ^ r = _
  have h6 : 0 ≤ ∑ j ∈ s, g j e ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [h4, ← Real.mul_rpow hδ.le (by positivity)]
  congr 1
  field_simp

variable [Fintype ι]

/-- Average over the coordinates. -/
noncomputable def cmean (g : ι → ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, g i

/-- LayerNorm without gain and bias, `(gᵢ - ḡ) / √(δ + m⁻¹ ∑ (gⱼ - ḡ)²)`, with the stabiliser `δ`
under the square root. -/
noncomputable def layerNorm (δ : ℝ) (g : ι → ℝ) (i : ι) : ℝ :=
  (g i - cmean g) / √(δ + (Fintype.card ι : ℝ)⁻¹ * ∑ j, (g j - cmean g) ^ 2)

/-- RMSNorm without gain, `gᵢ / √(δ + m⁻¹ ∑ gⱼ²)`. -/
noncomputable def rmsNorm (δ : ℝ) (g : ι → ℝ) (i : ι) : ℝ := g i / √(δ + (Fintype.card ι : ℝ)⁻¹ * ∑ j, g j ^ 2)

theorem tok_temperate_cmean {g : ι → E → ℝ} (hg : ∀ j, (g j).HasTemperateGrowth) :
    (fun e => cmean fun j => g j e).HasTemperateGrowth :=
  (HasTemperateGrowth.const _).fun_mul (HasTemperateGrowth.sum fun j _ => hg j)

theorem tok_temperate_rmsNorm {δ : ℝ} (hδ : 0 < δ) {g : ι → E → ℝ} (hg : ∀ j, (g j).HasTemperateGrowth) (i : ι) :
    (fun e => rmsNorm δ (fun j => g j e) i).HasTemperateGrowth := by
  have h1 : ∀ e : E, rmsNorm δ (fun j => g j e) i
      = g i e * (δ + ∑ j, (√((Fintype.card ι : ℝ)⁻¹) * g j e) ^ 2) ^ (-(1 / 2) : ℝ) := by
    intro e
    have h2 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
    have h3 : ∑ j, (√((Fintype.card ι : ℝ)⁻¹) * g j e) ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ j, g j e ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt h2]
    have h4 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j, g j e ^ 2 := mul_nonneg h2 (sum_nonneg fun _ _ => sq_nonneg _)
    unfold rmsNorm
    rw [h3, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  simp only [h1]
  exact (hg i).fun_mul (tok_temperate_rpow hδ _ univ fun j => (HasTemperateGrowth.const _).fun_mul (hg j))

theorem tok_temperate_layerNorm {δ : ℝ} (hδ : 0 < δ) {g : ι → E → ℝ} (hg : ∀ j, (g j).HasTemperateGrowth) (i : ι) :
    (fun e => layerNorm δ (fun j => g j e) i).HasTemperateGrowth := by
  have h1 : ∀ e : E, layerNorm δ (fun j => g j e) i = rmsNorm δ (fun j => g j e - cmean fun j => g j e) i := fun e => rfl
  simp only [h1]
  exact tok_temperate_rmsNorm hδ (g := fun j e => g j e - cmean fun j => g j e)
    (fun j => (hg j).fun_sub (tok_temperate_cmean hg)) i

end general

/-- SiLU, `x · sigmoid x`. -/
noncomputable def silu (x : ℝ) : ℝ := x * Real.sigmoid x
/-- The tanh approximation of GELU; the constants `c = √(2/π)` and `a = 0.044715` may be
arbitrary. -/
noncomputable def geluTanh (c a x : ℝ) : ℝ := 1 / 2 * x * (1 + Real.tanh (c * (x + a * x ^ 3)))
/-- Standard normal density. -/
noncomputable def gpdf (x : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))
/-- Standard normal distribution function, written as `1/2 + ∫₀ˣ φ`, i.e. `(1 + erf (x/√2)) / 2`. -/
noncomputable def gcdf (x : ℝ) : ℝ := 1 / 2 + ∫ t in (0 : ℝ)..x, gpdf t
/-- GELU, `x Φ(x)`. -/
noncomputable def gelu (x : ℝ) : ℝ := x * gcdf x

theorem tok_temperate_silu : silu.HasTemperateGrowth := HasTemperateGrowth.id'.fun_mul tg_temperate_sigmoid

theorem tok_temperate_geluTanh (c a : ℝ) : (geluTanh c a).HasTemperateGrowth :=
  ((HasTemperateGrowth.const (1 / 2 : ℝ)).fun_mul .id').fun_mul ((HasTemperateGrowth.const (1 : ℝ)).fun_add
    (tg_temperate_tanh.comp ((HasTemperateGrowth.const c).fun_mul
      (HasTemperateGrowth.id'.fun_add ((HasTemperateGrowth.const a).fun_mul (HasTemperateGrowth.id'.fun_pow 3))))))

theorem tok_iteratedDeriv_gauss (n : ℕ) : ∃ p : Polynomial ℝ,
    iteratedDeriv n (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) = fun x => p.eval x * Real.exp (-(x ^ 2 / 2)) := by
  induction n with
  | zero => exact ⟨1, by simp [iteratedDeriv_zero]⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Polynomial.derivative p - p * Polynomial.X, ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext x
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1
      norm_num
    have h2 := (p.hasDerivAt x).mul h1.exp
    refine h2.deriv.trans ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    ring

theorem tok_temperate_poly (p : Polynomial ℝ) : (fun x : ℝ => p.eval x).HasTemperateGrowth := by
  simp only [Polynomial.eval_eq_sum_range]
  exact HasTemperateGrowth.sum fun i _ => (HasTemperateGrowth.const _).fun_mul (HasTemperateGrowth.id'.fun_pow i)

theorem tok_temperate_gauss : (fun x : ℝ => Real.exp (-(x ^ 2 / 2))).HasTemperateGrowth := by
  refine ⟨by fun_prop, fun n => ?_⟩
  obtain ⟨p, hp⟩ := tok_iteratedDeriv_gauss n
  obtain ⟨k, C, hC⟩ := (tok_temperate_poly p).2 0
  refine ⟨k, C, fun x => ?_⟩
  have h1 := hC x
  rw [norm_iteratedFDeriv_zero] at h1
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have := sq_nonneg x
  linarith

theorem tok_temperate_gpdf : gpdf.HasTemperateGrowth := (HasTemperateGrowth.const _).fun_mul tok_temperate_gauss

theorem tok_hasDerivAt_gcdf (x : ℝ) : HasDerivAt gcdf (gpdf x) x := by
  have hc : Continuous gpdf := tok_temperate_gpdf.1.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _)
    hc.continuousAt).const_add _

theorem tok_gpdf_abs_le (x : ℝ) : |gpdf x| ≤ (√(2 * Real.pi))⁻¹ := by
  unfold gpdf
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√(2 * Real.pi))⁻¹), abs_of_pos (Real.exp_pos _)]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Real.exp_le_one_iff]
  have := sq_nonneg x
  linarith

theorem tok_temperate_gcdf : gcdf.HasTemperateGrowth := by
  have h0 : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
  refine HasTemperateGrowth.of_fderiv (k := 1) (C := 1 / 2 + (√(2 * Real.pi))⁻¹) ?_
    (fun x => (tok_hasDerivAt_gcdf x).differentiableAt) fun x => ?_
  · have e : fderiv ℝ gcdf = fun x => gpdf x • ContinuousLinearMap.id ℝ ℝ := by
      funext x
      rw [(tok_hasDerivAt_gcdf x).hasFDerivAt.fderiv]
      ext
      simp
    rw [e]
    exact tok_temperate_gpdf.fun_smul (HasTemperateGrowth.const _)
  · have h1 : ‖∫ t in (0 : ℝ)..x, gpdf t‖ ≤ (√(2 * Real.pi))⁻¹ * |x - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => (Real.norm_eq_abs _).trans_le (tok_gpdf_abs_le t)
    rw [sub_zero, Real.norm_eq_abs] at h1
    unfold gcdf
    rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 := abs_nonneg x
    nlinarith

theorem tok_temperate_gelu : gelu.HasTemperateGrowth := HasTemperateGrowth.id'.fun_mul tok_temperate_gcdf

end CVNet
