import NoSignal.PairR

/-! From joint sine moments to the covariance of the smoothed signs. -/

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory

/-- a finite constant depending on `δ` only -/
noncomputable def Cd (δ : ℝ) : ℝ := ∫ u : ℝ, (1 + |u|) ^ 4 * Real.exp (-(δ * |u|))

lemma integrable_Cd {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun u : ℝ => (1 + |u|) ^ 4 * Real.exp (-(δ * |u|))) := by
  have i := fun m => integrable_abs_pow_exp m hδ
  have e : (fun u : ℝ => (1 + |u|) ^ 4 * Real.exp (-(δ * |u|))) = fun u =>
      |u| ^ 0 * Real.exp (-(δ * |u|)) + (4 * (|u| ^ 1 * Real.exp (-(δ * |u|))) +
        (6 * (|u| ^ 2 * Real.exp (-(δ * |u|))) + (4 * (|u| ^ 3 * Real.exp (-(δ * |u|))) +
          |u| ^ 4 * Real.exp (-(δ * |u|))))) := by
    funext u; ring
  rw [e]
  exact (i 0).add (((i 1).const_mul 4).add (((i 2).const_mul 6).add (((i 3).const_mul 4).add (i 4))))

lemma Cd_nonneg (δ : ℝ) : 0 ≤ Cd δ := integral_nonneg fun u => by positivity

section general
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {z z' : α → ℝ}
  {δ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- Fubini for the arctangent representation -/
lemma int_psi_psi [SFinite μ] (hz : MemLp z 2 μ) (hz' : MemLp z' 2 μ) (hm : Measurable z)
    (hm' : Measurable z') (hδ : 0 < δ) :
    ∫ w, psi δ (z w) * psi δ (z' w) ∂μ = 1 / Real.pi ^ 2 *
      ∫ u : ℝ × ℝ, (∫ w, Real.sin (u.1 * z w) * Real.sin (u.2 * z' w) ∂μ) / (u.1 * u.2) * damp δ u
        ∂(volume.prod volume) := by
  set F : α → ℝ × ℝ → ℝ := fun w u =>
    (Real.sin (u.1 * z w) / u.1 * Real.exp (-(δ * |u.1|))) *
      (Real.sin (u.2 * z' w) / u.2 * Real.exp (-(δ * |u.2|))) with hF
  have hFm : Measurable (Function.uncurry F) := by
    show Measurable fun q : α × (ℝ × ℝ) =>
      (Real.sin (q.2.1 * z q.1) / q.2.1 * Real.exp (-(δ * |q.2.1|))) *
      (Real.sin (q.2.2 * z' q.1) / q.2.2 * Real.exp (-(δ * |q.2.2|)))
    fun_prop
  have hFi : Integrable (Function.uncurry F) (μ.prod (volume.prod volume)) := by
    have h1 : Integrable (fun w => |z w| * |z' w|) μ := hz.abs.integrable_mul hz'.abs
    refine (h1.mul_prod (integrable_damp hδ)).mono' hFm.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    show |(Real.sin (q.2.1 * z q.1) / q.2.1 * Real.exp (-(δ * |q.2.1|))) *
      (Real.sin (q.2.2 * z' q.1) / q.2.2 * Real.exp (-(δ * |q.2.2|)))| ≤
        |z q.1| * |z' q.1| * (Real.exp (-(δ * |q.2.1|)) * Real.exp (-(δ * |q.2.2|)))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have a1 := abs_sin_div_le q.2.1 (z q.1)
    have a2 := abs_sin_div_le q.2.2 (z' q.1)
    calc _ ≤ (|z q.1| * Real.exp (-(δ * |q.2.1|))) * (|z' q.1| * Real.exp (-(δ * |q.2.2|))) := by
          gcongr
      _ = _ := by ring
  have e1 : ∀ w, psi δ (z w) * psi δ (z' w) =
      1 / Real.pi ^ 2 * ∫ u, F w u ∂(volume.prod volume) := by
    intro w
    rw [hF]
    simp only
    rw [integral_prod_mul (fun u : ℝ => Real.sin (u * z w) / u * Real.exp (-(δ * |u|)))
      (fun u : ℝ => Real.sin (u * z' w) / u * Real.exp (-(δ * |u|))), integral_sin_div hδ,
      integral_sin_div hδ]
    unfold psi; ring
  simp_rw [e1]
  rw [integral_const_mul, integral_integral_swap hFi]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show ∫ w, F w u ∂μ = _ / (u.1 * u.2) * damp δ u
  rw [div_mul_eq_mul_div, mul_div_assoc, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show (Real.sin (u.1 * z w) / u.1 * Real.exp (-(δ * |u.1|))) *
      (Real.sin (u.2 * z' w) / u.2 * Real.exp (-(δ * |u.2|))) =
    Real.sin (u.1 * z w) * Real.sin (u.2 * z' w) * (damp δ u / (u.1 * u.2))
  unfold damp; ring

/-- covariance of the smoothed signs, from a bound on the joint sine moments -/
lemma psi_pair_general (hz : MemLp z 2 μ) (hz' : MemLp z' 2 μ) (hm : Measurable z)
    (hm' : Measurable z') (hδ : 0 < δ) {M B E : ℝ} (hB : 0 ≤ B) (_hE : 0 ≤ E) (hM : |M| ≤ B)
    (h : ∀ u v : ℝ, |∫ w, Real.sin (u * z w) * Real.sin (v * z' w) ∂μ -
      u * v * M * Real.exp (-((u ^ 2 + v ^ 2) / 2))| ≤
        B * (|u| * |v|) * (((1 + |u|) * (1 + |v|)) ^ 4 * E)) :
    |∫ w, psi δ (z w) * psi δ (z' w) ∂μ - 2 / Real.pi * M| ≤
      B * ((E * Cd δ ^ 2 + δ * (4 * √(2 * Real.pi))) / Real.pi ^ 2) := by
  have hpi := Real.pi_pos
  rw [int_psi_psi hz hz' hm hm' hδ]
  set Φ : ℝ × ℝ → ℝ := fun u =>
    (∫ w, Real.sin (u.1 * z w) * Real.sin (u.2 * z' w) ∂μ) / (u.1 * u.2) * damp δ u with hΦ
  have hdom : Integrable (fun u : ℝ × ℝ => B * E * (((1 + |u.1|) ^ 4 * Real.exp (-(δ * |u.1|))) *
      ((1 + |u.2|) ^ 4 * Real.exp (-(δ * |u.2|))))) (volume.prod volume) :=
    ((integrable_Cd hδ).mul_prod (integrable_Cd hδ)).const_mul _
  have hdint : ∫ u : ℝ × ℝ, B * E * (((1 + |u.1|) ^ 4 * Real.exp (-(δ * |u.1|))) *
      ((1 + |u.2|) ^ 4 * Real.exp (-(δ * |u.2|)))) ∂(volume.prod volume) = B * E * Cd δ ^ 2 := by
    rw [integral_const_mul, integral_prod_mul (fun u : ℝ => (1 + |u|) ^ 4 * Real.exp (-(δ * |u|)))
      (fun u : ℝ => (1 + |u|) ^ 4 * Real.exp (-(δ * |u|)))]
    unfold Cd; ring
  have hgi : Integrable (fun u => M * (gq 0 u * damp δ u)) (volume.prod volume) :=
    (integrable_gq_damp (by simp) hδ).const_mul _
  have hpt : ∀ᵐ u : ℝ × ℝ ∂(volume.prod volume), ‖Φ u - M * (gq 0 u * damp δ u)‖ ≤
      B * E * (((1 + |u.1|) ^ 4 * Real.exp (-(δ * |u.1|))) *
      ((1 + |u.2|) ^ 4 * Real.exp (-(δ * |u.2|)))) := by
    filter_upwards [ae_prod_ne_zero] with u hu
    have hu0 : u.1 * u.2 ≠ 0 := mul_ne_zero hu.1 hu.2
    have hu1 : 0 < |u.1| * |u.2| := by rw [← abs_mul]; exact abs_pos.2 hu0
    have hh := h u.1 u.2
    set J := ∫ w, Real.sin (u.1 * z w) * Real.sin (u.2 * z' w) ∂μ
    have e : Φ u - M * (gq 0 u * damp δ u) =
        (J - u.1 * u.2 * M * Real.exp (-((u.1 ^ 2 + u.2 ^ 2) / 2))) / (u.1 * u.2) * damp δ u := by
      have hg : gq 0 u = Real.exp (-((u.1 ^ 2 + u.2 ^ 2) / 2)) := by
        unfold gq; congr 1; ring
      rw [hg]
      show J / (u.1 * u.2) * damp δ u - _ = _
      rw [sub_div, mul_assoc (u.1 * u.2), mul_div_cancel_left₀ _ hu0]; ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (damp_pos δ u), abs_mul u.1 u.2]
    calc _ ≤ (B * (|u.1| * |u.2|) * (((1 + |u.1|) * (1 + |u.2|)) ^ 4 * E)) / (|u.1| * |u.2|) *
          damp δ u := by
          have := (damp_pos δ u).le
          gcongr
      _ = _ := by
          rw [mul_right_comm, mul_div_cancel_right₀ _ hu1.ne']; unfold damp; ring
  have hΦm : AEStronglyMeasurable Φ (volume.prod volume) := by
    have h1 : StronglyMeasurable (Function.uncurry fun (u : ℝ × ℝ) (w : α) =>
        Real.sin (u.1 * z w) * Real.sin (u.2 * z' w)) := by
      refine Measurable.stronglyMeasurable ?_
      show Measurable fun q : (ℝ × ℝ) × α => Real.sin (q.1.1 * z q.2) * Real.sin (q.1.2 * z' q.2)
      fun_prop
    have h2 := h1.integral_prod_right (ν := μ)
    have h3 : Measurable fun u : ℝ × ℝ =>
        ∫ w, Real.sin (u.1 * z w) * Real.sin (u.2 * z' w) ∂μ := h2.measurable
    exact ((h3.div (measurable_fst.mul measurable_snd)).mul (measurable_damp δ)).aestronglyMeasurable
  have hdiff : Integrable (fun u => Φ u - M * (gq 0 u * damp δ u)) (volume.prod volume) :=
    hdom.mono' (hΦm.sub hgi.aestronglyMeasurable) hpt
  have hΦi : Integrable Φ (volume.prod volume) := by
    refine (hdiff.add hgi).congr (ae_of_all _ fun u => ?_)
    show Φ u - M * (gq 0 u * damp δ u) + M * (gq 0 u * damp δ u) = Φ u
    ring
  have b1 : |∫ u, Φ u ∂(volume.prod volume) - M * ∫ u, gq 0 u * damp δ u ∂(volume.prod volume)| ≤
      B * E * Cd δ ^ 2 := by
    rw [← integral_const_mul, ← integral_sub hΦi hgi, ← hdint]
    exact norm_integral_le_of_norm_le hdom hpt
  have b2 := abs_integral_gq_damp_sub (ρ := 0) (by simp) hδ
  have hs1 : √(1 - (0:ℝ) ^ 2) = 1 := by norm_num
  rw [hs1, div_one] at b2
  have hs2 : 4 * √(2 * Real.pi) / (1 - (0:ℝ) ^ 2) = 4 * √(2 * Real.pi) := by norm_num
  rw [hs2] at b2
  set I := ∫ u, Φ u ∂(volume.prod volume)
  set G := ∫ u, gq 0 u * damp δ u ∂(volume.prod volume)
  have e : 1 / Real.pi ^ 2 * I - 2 / Real.pi * M =
      ((I - M * G) + M * (G - 2 * Real.pi)) / Real.pi ^ 2 := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < Real.pi ^ 2), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ B * E * Cd δ ^ 2 + B * (δ * (4 * √(2 * Real.pi))) := by
        refine add_le_add b1 ?_
        rw [abs_mul]
        exact mul_le_mul hM b2 (abs_nonneg _) hB
    _ = _ := by ring

/-- probability-type mass near the origin -/
lemma int_lorentz_le (hm : Measurable z) (hδ : 0 < δ) {E : ℝ}
    (h : ∀ u : ℝ, |∫ w, Real.cos (u * z w) ∂μ - Real.exp (-(u ^ 2 / 2))| ≤ (1 + |u|) ^ 4 * E) :
    ∫ w, δ ^ 2 / (δ ^ 2 + z w ^ 2) ∂μ ≤ δ / 2 * (√(2 * Real.pi) + E * Cd δ) := by
  set F : α → ℝ → ℝ := fun w u => Real.cos (u * z w) * Real.exp (-(δ * |u|)) with hF
  have hFm : Measurable (Function.uncurry F) := by
    show Measurable fun q : α × ℝ => Real.cos (q.2 * z q.1) * Real.exp (-(δ * |q.2|))
    fun_prop
  have hFi : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine ((integrable_const (1:ℝ)).mul_prod (integrable_exp_abs hδ)).mono' hFm.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    show |Real.cos (q.2 * z q.1) * Real.exp (-(δ * |q.2|))| ≤ 1 * Real.exp (-(δ * |q.2|))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (Real.exp_pos _).le
  have e1 : ∀ w, δ ^ 2 / (δ ^ 2 + z w ^ 2) = δ / 2 * ∫ u, F w u := by
    intro w
    rw [hF]; simp only
    rw [integral_cos_exp_abs hδ]; ring
  simp_rw [e1]
  rw [integral_const_mul, integral_integral_swap hFi]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hg : Integrable fun u : ℝ => Real.exp (-(1 / 2) * u ^ 2) := integrable_exp_neg_mul_sq (by norm_num)
  have hgi : ∫ u : ℝ, Real.exp (-(1 / 2) * u ^ 2) = √(2 * Real.pi) := by
    rw [integral_gaussian]; congr 1; ring
  have hC : ∫ u : ℝ, E * ((1 + |u|) ^ 4 * Real.exp (-(δ * |u|))) = E * Cd δ := by
    rw [integral_const_mul]; rfl
  rw [← hgi, ← hC, ← integral_add hg ((integrable_Cd hδ).const_mul _)]
  refine integral_mono hFi.integral_prod_right (hg.add ((integrable_Cd hδ).const_mul _)) fun u => ?_
  show ∫ w, Real.cos (u * z w) * Real.exp (-(δ * |u|)) ∂μ ≤
    Real.exp (-(1 / 2) * u ^ 2) + E * ((1 + |u|) ^ 4 * Real.exp (-(δ * |u|)))
  rw [integral_mul_const]
  have h1 := (abs_le.1 (h u)).2
  have h2 : Real.exp (-(δ * |u|)) ≤ 1 := Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
  have h3 := (Real.exp_pos (-(δ * |u|))).le
  have h4 := Real.exp_pos (-(u ^ 2 / 2))
  have h5 : Real.exp (-(1 / 2) * u ^ 2) = Real.exp (-(u ^ 2 / 2)) := by congr 1; ring
  rw [h5]
  calc _ ≤ (Real.exp (-(u ^ 2 / 2)) + (1 + |u|) ^ 4 * E) * Real.exp (-(δ * |u|)) := by
        gcongr; linarith
    _ = Real.exp (-(u ^ 2 / 2)) * Real.exp (-(δ * |u|)) +
        E * ((1 + |u|) ^ 4 * Real.exp (-(δ * |u|))) := by ring
    _ ≤ Real.exp (-(u ^ 2 / 2)) * 1 + E * ((1 + |u|) ^ 4 * Real.exp (-(δ * |u|))) := by gcongr
    _ = _ := by rw [mul_one]

end general

end NoSignal
