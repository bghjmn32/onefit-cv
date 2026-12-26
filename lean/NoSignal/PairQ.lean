import NoSignal.PairP

/-! `p` independent features: the joint sine moment of two scores in different folds. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory

section general
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- characteristic number of a real function -/
noncomputable def chr (μ : Measure α) (f : α → ℝ) : ℂ := ∫ w, Complex.exp ((f w : ℂ) * Complex.I) ∂μ

omit [IsProbabilityMeasure μ] in
lemma measurable_cexp {f : α → ℝ} (hf : Measurable f) :
    Measurable fun w => Complex.exp ((f w : ℂ) * Complex.I) :=
  Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hf).mul_const _)

lemma integrable_cexp {f : α → ℝ} (hf : Measurable f) :
    Integrable (fun w => Complex.exp ((f w : ℂ) * Complex.I)) μ :=
  Integrable.of_bound (measurable_cexp hf).aestronglyMeasurable 1
    (ae_of_all _ fun _w => (Complex.norm_exp_ofReal_mul_I _).le)

lemma integrable_cos {f : α → ℝ} (hf : Measurable f) : Integrable (fun w => Real.cos (f w)) μ :=
  Integrable.of_bound (Real.measurable_cos.comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun _w => Real.abs_cos_le_one _)

lemma integrable_sin {f : α → ℝ} (hf : Measurable f) : Integrable (fun w => Real.sin (f w)) μ :=
  Integrable.of_bound (Real.measurable_sin.comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun _w => Real.abs_sin_le_one _)

lemma integrable_cos_mul_sin {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun w => Real.cos (f w) * Real.sin (g w)) μ :=
  Integrable.of_bound ((Real.measurable_cos.comp hf).mul (Real.measurable_sin.comp hg)).aestronglyMeasurable 1
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_sin_le_one _))

lemma integrable_sin_mul_sin {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun w => Real.sin (f w) * Real.sin (g w)) μ :=
  Integrable.of_bound ((Real.measurable_sin.comp hf).mul (Real.measurable_sin.comp hg)).aestronglyMeasurable 1
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (Real.abs_sin_le_one _))

lemma chr_re {f : α → ℝ} (hf : Measurable f) : (chr μ f).re = ∫ w, Real.cos (f w) ∂μ := by
  have := Complex.reCLM.integral_comp_comm (integrable_cexp (μ := μ) hf)
  simp only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re] at this
  exact this.symm

lemma chr_im {f : α → ℝ} (hf : Measurable f) : (chr μ f).im = ∫ w, Real.sin (f w) ∂μ := by
  have := Complex.imCLM.integral_comp_comm (integrable_cexp (μ := μ) hf)
  simp only [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im] at this
  exact this.symm

lemma norm_chr_le (f : α → ℝ) : ‖chr μ f‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun w => (Complex.norm_exp_ofReal_mul_I _).le)).trans ?_
  simp

/-- independent copies multiply characteristic numbers -/
lemma int_cos_sum {f : α → ℝ} (hf : Measurable f) (p : ℕ) :
    ∫ W : Fin p → α, Real.cos (∑ a, f (W a)) ∂Measure.pi (fun _ : Fin p => μ) =
      ((chr μ f) ^ p).re := by
  have hm : Measurable fun W : Fin p → α => ∑ a, f (W a) :=
    Finset.measurable_sum _ fun a _ => hf.comp (measurable_pi_apply a)
  rw [← chr_re hm]
  congr 1
  unfold chr
  have e : ∀ W : Fin p → α, Complex.exp (((∑ a, f (W a) : ℝ) : ℂ) * Complex.I) =
      ∏ a, (fun w => Complex.exp ((f w : ℂ) * Complex.I)) (W a) := by
    intro W
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [e]
  rw [integral_fintype_prod_eq_pow (𝕜 := ℂ) (fun w => Complex.exp ((f w : ℂ) * Complex.I)),
    Fintype.card_fin]

end general

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {fold : ι → κ} {T : κ → (ι → ℝ) → ℝ}

/-- one-feature phase of `u z_i - v z_j` -/
noncomputable def ph (fold : ι → κ) (T : κ → (ι → ℝ) → ℝ) (p : ℕ) (i j : ι) (u v : ℝ)
    (w : ι → ℝ) : ℝ := u / √(p:ℝ) * Ac fold T i w - v / √(p:ℝ) * Ac fold T j w

variable (hν : SymLaw ν) (hT : SelRule fold ν T) {p : ℕ} {τ : ℝ}
include hT

lemma measurable_ph (i j : ι) (u v : ℝ) : Measurable (ph fold T p i j u v) := by
  unfold ph
  exact ((measurable_Ac hT i).const_mul _).sub ((measurable_Ac hT j).const_mul _)

omit hT in
lemma ph_neg (i j : ι) (u v : ℝ) (w : ι → ℝ) : ph fold T p i j u (-v) w =
    u / √(p:ℝ) * Ac fold T i w + v / √(p:ℝ) * Ac fold T j w := by
  unfold ph; ring

include hν
variable {b : ℕ} (hcard : ∀ k, #{i | fold i = k} = b) {i j : ι} (hij : fold i ≠ fold j)
  (hp : 1 ≤ p) (ht : TailBd fold ν T p τ)
include hcard hij hp ht

/-- imaginary part -/
lemma im_le (_hb : 1 ≤ b) (u v : ℝ) : (p:ℝ) * |(chr (colLaw ι ν) (ph fold T p i j u v)).im| ≤
    1 / √(b:ℝ) * (τ * (|u| * |v|) * ((1 + |u|) + (1 + |v|))) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hmi : Measurable fun w => u / √(p:ℝ) * Ac fold T i w := (measurable_Ac hT i).const_mul _
  have hmj : Measurable fun w => v / √(p:ℝ) * Ac fold T j w := (measurable_Ac hT j).const_mul _
  rw [chr_im (measurable_ph hT i j u v)]
  have i1 : Integrable (fun w => Real.cos (v / √(p:ℝ) * Ac fold T j w) *
      Real.sin (u / √(p:ℝ) * Ac fold T i w)) (colLaw ι ν) :=
    integrable_cos_mul_sin hmj hmi
  have i2 : Integrable (fun w => Real.cos (u / √(p:ℝ) * Ac fold T i w) *
      Real.sin (v / √(p:ℝ) * Ac fold T j w)) (colLaw ι ν) :=
    integrable_cos_mul_sin hmi hmj
  have e : ∫ w, Real.sin (ph fold T p i j u v w) ∂colLaw ι ν =
      (∫ w, Real.cos (v / √(p:ℝ) * Ac fold T j w) * Real.sin (u / √(p:ℝ) * Ac fold T i w)
        ∂colLaw ι ν) -
      ∫ w, Real.cos (u / √(p:ℝ) * Ac fold T i w) * Real.sin (v / √(p:ℝ) * Ac fold T j w)
        ∂colLaw ι ν := by
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show Real.sin (u / √(p:ℝ) * Ac fold T i w - v / √(p:ℝ) * Ac fold T j w) =
      Real.cos (v / √(p:ℝ) * Ac fold T j w) * Real.sin (u / √(p:ℝ) * Ac fold T i w) -
      Real.cos (u / √(p:ℝ) * Ac fold T i w) * Real.sin (v / √(p:ℝ) * Ac fold T j w)
    rw [Real.sin_sub]; ring
  rw [e]
  have h1 := c1_le hν hT hcard hij hp u v ht
  have h2 := c1_le hν hT hcard hij.symm hp v u ht
  set J1 := ∫ w, Real.cos (v / √(p:ℝ) * Ac fold T j w) * Real.sin (u / √(p:ℝ) * Ac fold T i w)
    ∂colLaw ι ν
  set J2 := ∫ w, Real.cos (u / √(p:ℝ) * Ac fold T i w) * Real.sin (v / √(p:ℝ) * Ac fold T j w)
    ∂colLaw ι ν
  calc (p:ℝ) * |J1 - J2| ≤ (p:ℝ) * (|J1| + |J2|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) hp0.le
    _ = (p:ℝ) * |J1| + (p:ℝ) * |J2| := mul_add _ _ _
    _ ≤ 1 / √(b:ℝ) * (τ * |v| * (1 + |v|) * |u|) + 1 / √(b:ℝ) * (τ * |u| * (1 + |u|) * |v|) :=
        add_le_add h2 h1
    _ = _ := by ring

/-- real part -/
lemma re_le (_hb : 1 ≤ b) (u v : ℝ) :
    (p:ℝ) * |(chr (colLaw ι ν) (ph fold T p i j u v)).re - Real.exp (-((u ^ 2 + v ^ 2) / (2 * p)))| ≤
      8 * ((τ * |u| * (1 + |u|)) ^ 2 + (τ * |v| * (1 + |v|)) ^ 2) + 1 / b * (|u| * |v|) +
        (u ^ 2 + v ^ 2) ^ 2 / (8 * p) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hs : √(p:ℝ) * √(p:ℝ) = p := Real.mul_self_sqrt hp0.le
  rw [chr_re (measurable_ph hT i j u v)]
  set α := u / √(p:ℝ) with hα
  set β := v / √(p:ℝ) with hβ
  have hαs : α ^ 2 = u ^ 2 / p := by rw [hα, div_pow, sq (√(p:ℝ)), hs]
  have hβs : β ^ 2 = v ^ 2 / p := by rw [hβ, div_pow, sq (√(p:ℝ)), hs]
  have hαβ : α * β = u * v / p := by rw [hα, hβ, div_mul_div_comm, hs]
  have iA := (memLp_Ac hν hT i).integrable_sq
  have iB := (memLp_Ac hν hT j).integrable_sq
  have iAB : Integrable (fun w => Ac fold T i w * Ac fold T j w) (colLaw ι ν) :=
    (memLp_Ac hν hT i).integrable_mul (memLp_Ac hν hT j)
  have iC := integrable_cos (μ := colLaw ι ν) (measurable_ph (p := p) hT i j u v)
  have iM1 := integrable_mm_Ac hν hT α i
  have iM2 := integrable_mm_Ac hν hT β j
  -- quadratic part
  have hq : ∫ w, (1 - (ph fold T p i j u v w) ^ 2 / 2) ∂colLaw ι ν =
      1 - (u ^ 2 + v ^ 2) / (2 * p) + u * v / p * ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν := by
    have e : ∀ w, 1 - (ph fold T p i j u v w) ^ 2 / 2 = 1 + ((-(α ^ 2) / 2) * Ac fold T i w ^ 2 +
        ((-(β ^ 2) / 2) * Ac fold T j w ^ 2 + α * β * (Ac fold T i w * Ac fold T j w))) := by
      intro w; unfold ph; ring
    simp_rw [e]
    have j1 : Integrable (fun w => (-(β ^ 2) / 2) * Ac fold T j w ^ 2 +
      α * β * (Ac fold T i w * Ac fold T j w)) (colLaw ι ν) := (iB.const_mul _).add (iAB.const_mul _)
    have j2 : Integrable (fun w => (-(α ^ 2) / 2) * Ac fold T i w ^ 2 +
      ((-(β ^ 2) / 2) * Ac fold T j w ^ 2 + α * β * (Ac fold T i w * Ac fold T j w))) (colLaw ι ν) :=
      (iA.const_mul _).add j1
    rw [integral_add (integrable_const _) j2, integral_add (iA.const_mul _) j1,
      integral_add (iB.const_mul _) (iAB.const_mul _), integral_const, integral_const_mul,
      integral_const_mul, integral_const_mul, int_Ac_sq hν hT, int_Ac_sq hν hT, hαs, hβs, hαβ]
    simp only [probReal_univ, one_smul]
    ring
  have iQ : Integrable (fun w => 1 - (ph fold T p i j u v w) ^ 2 / 2) (colLaw ι ν) := by
    have e : (fun w => 1 - (ph fold T p i j u v w) ^ 2 / 2) = fun w => 1 +
        ((-(α ^ 2) / 2) * Ac fold T i w ^ 2 +
        ((-(β ^ 2) / 2) * Ac fold T j w ^ 2 + α * β * (Ac fold T i w * Ac fold T j w))) := by
      funext w; unfold ph; ring
    rw [e]
    exact (integrable_const _).add ((iA.const_mul _).add ((iB.const_mul _).add (iAB.const_mul _)))
  have h1 : (p:ℝ) * |∫ w, Real.cos (ph fold T p i j u v w) ∂colLaw ι ν -
      ∫ w, (1 - (ph fold T p i j u v w) ^ 2 / 2) ∂colLaw ι ν| ≤
      8 * ((τ * |u| * (1 + |u|)) ^ 2 + (τ * |v| * (1 + |v|)) ^ 2) := by
    rw [← integral_sub iC iQ]
    have iM : Integrable (fun w => 8 * (mm (α * Ac fold T i w) + mm (β * Ac fold T j w)))
      (colLaw ι ν) := (iM1.add iM2).const_mul _
    have h2 : |∫ w, (Real.cos (ph fold T p i j u v w) - (1 - (ph fold T p i j u v w) ^ 2 / 2))
        ∂colLaw ι ν| ≤ ∫ w, 8 * (mm (α * Ac fold T i w) + mm (β * Ac fold T j w)) ∂colLaw ι ν := by
      refine norm_integral_le_of_norm_le (f := fun w => Real.cos (ph fold T p i j u v w) -
        (1 - (ph fold T p i j u v w) ^ 2 / 2)) iM (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs]
      refine (abs_cos_quad_le _).trans ?_
      have h3 := mm_add_le (α * Ac fold T i w) (-(β * Ac fold T j w))
      rw [mm_neg] at h3
      have h4 : ph fold T p i j u v w = α * Ac fold T i w + -(β * Ac fold T j w) := by
        unfold ph; ring
      rw [h4]; linarith
    calc _ ≤ (p:ℝ) * _ := mul_le_mul_of_nonneg_left h2 hp0.le
      _ = 8 * ((p:ℝ) * (∫ w, mm (α * Ac fold T i w) ∂colLaw ι ν) +
          (p:ℝ) * ∫ w, mm (β * Ac fold T j w) ∂colLaw ι ν) := by
          rw [integral_const_mul, integral_add iM1 iM2]; ring
      _ ≤ _ := by
          have := ht.bd i u
          have := ht.bd j v
          gcongr
  have hcov := cov_abs_le hν hT hcard hij
  set I3 := ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν
  set t := (u ^ 2 + v ^ 2) / (2 * p) with ht'
  have ht0 : 0 ≤ t := by positivity
  have h5 : |Real.exp (-t) - (1 - t)| ≤ t ^ 2 / 2 := by
    have a := Real.one_sub_le_exp_neg t
    have b := exp_neg_le_quad ht0
    rw [abs_of_nonneg (by linarith)]; linarith
  have h6 : (p:ℝ) * |u * v / p * I3| ≤ 1 / b * (|u| * |v|) := by
    rw [abs_mul, abs_div, abs_of_pos hp0, abs_mul]
    calc (p:ℝ) * (|u| * |v| / p * |I3|) = |I3| * (|u| * |v|) := by field_simp
      _ ≤ _ := by gcongr
  have h7 : (p:ℝ) * |Real.exp (-t) - (1 - t)| ≤ (u ^ 2 + v ^ 2) ^ 2 / (8 * p) := by
    calc _ ≤ (p:ℝ) * (t ^ 2 / 2) := mul_le_mul_of_nonneg_left h5 hp0.le
      _ = _ := by rw [ht']; field_simp; ring
  rw [hq] at h1
  have e : ∫ w, Real.cos (ph fold T p i j u v w) ∂colLaw ι ν - Real.exp (-t) =
      (∫ w, Real.cos (ph fold T p i j u v w) ∂colLaw ι ν - (1 - t + u * v / p * I3)) +
        u * v / p * I3 - (Real.exp (-t) - (1 - t)) := by ring
  rw [e]
  calc _ ≤ (p:ℝ) * (|∫ w, Real.cos (ph fold T p i j u v w) ∂colLaw ι ν - (1 - t + u * v / p * I3)| +
        |u * v / p * I3| + |Real.exp (-t) - (1 - t)|) := by
        refine mul_le_mul_of_nonneg_left ?_ hp0.le
        exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = _ := by rw [mul_add, mul_add]
    _ ≤ _ := by gcongr

end NoSignal
