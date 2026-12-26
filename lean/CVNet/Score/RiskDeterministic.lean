import CVNet.Score.IntegralBounds
/-! # Grouped bounds for risks and conditional variances of the folds -/

open MeasureTheory Finset
open CVNet.ScoreAux

namespace CVNet
universe u v w
variable {κ : Const}

namespace Inst
variable (I : Inst.{u} κ)

theorem risk_sum1 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (c : Pt κ.K I.b → ℝ) :
    ∑ r, c r * del r (I.cv.risk I.P x k) B = ∫ ζ, ∑ r, c r * del r (I.ls x k ζ) B ∂I.P := by
  rw [integral_finsetSum _ fun r _ => ((I.am_del1 x k B r).const_mul (c r)).integrable]
  exact Finset.sum_congr rfl fun r _ => by rw [integral_const_mul, I.risk_del1 x k B r]

theorem risk_sum2 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (c : Pt κ.K I.b → ℝ)
    (j : Pt κ.K I.b) :
    ∑ r ∈ univ.erase j, c r * del r (del j (I.cv.risk I.P x k)) B
      = ∫ ζ, ∑ r ∈ univ.erase j, c r * del r (del j (I.ls x k ζ)) B ∂I.P := by
  rw [integral_finsetSum _ fun r _ => ((I.am_del2 x k B r j).const_mul (c r)).integrable]
  exact Finset.sum_congr rfl fun r _ => by rw [integral_const_mul, I.risk_del2 x k B r j]

theorem risk_grp1_det (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) {D ν : ℝ}
    (hD : ∀ c : Pt κ.K I.b → ℝ, ‖∑ r, c r • del r (I.θ x k κ.T) B‖ ≤ D * √(∑ r, c r ^ 2))
    (hν : ∀ r, ‖del r (I.θ x k κ.T) B‖ ≤ ν) (c : Pt κ.K I.b → ℝ) :
    |∑ r, c r * del r (I.cv.risk I.P x k) B|
      ≤ I.A2 x k B * κ.K3 * (D + √I.n * ν ^ 2) * √(∑ r, c r ^ 2) := by
  rw [I.risk_sum1]
  exact abs_integral_le_integral_abs.trans (I.int_grp1 x k B hD hν c)

theorem risk_grp2_det (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) {D M₂ ν₁ ν₂ : ℝ}
    (hD0 : 0 ≤ D) (hν₁0 : 0 ≤ ν₁) (hν₂0 : 0 ≤ ν₂)
    (hν₁ : ∀ r, ‖del r (I.θ x k κ.T) B‖ ≤ ν₁)
    (hν₂ : ∀ r j, r ≠ j → ‖del r (del j (I.θ x k κ.T)) B‖ ≤ ν₂) (c : Pt κ.K I.b → ℝ)
    (hD : ∀ j, ‖∑ r ∈ univ.erase j, c r • del r (I.θ x k κ.T) B‖ ≤ D * √(∑ r, c r ^ 2))
    (hM : √(∑ j, ‖∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B‖ ^ 2)
      ≤ M₂ * √(∑ r, c r ^ 2)) :
    √(∑ j, (∑ r ∈ univ.erase j, c r * del r (del j (I.cv.risk I.P x k)) B) ^ 2)
      ≤ I.A2 x k B * κ.K3 * (M₂ + √I.n * (ν₁ * D + √I.n * ((2 * ν₁ + ν₂) * (ν₂ + ν₁ ^ 2))))
          * √(∑ r, c r ^ 2) := by
  have hA := I.A2_nonneg x k B
  have hK := κ.K3_nonneg
  set s := √(∑ r, c r ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set w := ν₁ * D + √I.n * ((2 * ν₁ + ν₂) * (ν₂ + ν₁ ^ 2)) with hw
  have hw0 : 0 ≤ w := by positivity
  have h1 : ∀ j ∈ (univ : Finset (Pt κ.K I.b)),
      |∑ r ∈ univ.erase j, c r * del r (del j (I.cv.risk I.P x k)) B|
      ≤ (I.A2 x k B * κ.K3) * ‖∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B‖
        + (I.A2 x k B * κ.K3 * w * s) * 1 := fun j _ => by
    rw [I.risk_sum2, mul_one]
    exact abs_integral_le_integral_abs.trans (I.int_grp2 x k B hν₁0 hν₂0 hν₁ hν₂ c j (hD j))
  refine (sqrt_sum_sq_mono univ h1).trans ((sqrt_sum_add_sq_le univ _ _).trans ?_)
  rw [sqrt_sum_const_mul_sq univ (by positivity), sqrt_sum_const_mul_sq univ (by positivity)]
  have h2 : √(∑ _j : Pt κ.K I.b, (1 : ℝ) ^ 2) = √I.n := by
    rw [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_pt]
  rw [h2]
  calc I.A2 x k B * κ.K3 * √(∑ j, ‖∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B‖ ^ 2)
        + I.A2 x k B * κ.K3 * w * s * √I.n
      ≤ I.A2 x k B * κ.K3 * (M₂ * s) + I.A2 x k B * κ.K3 * w * s * √I.n :=
        add_le_add (mul_le_mul_of_nonneg_left hM (by positivity)) le_rfl
    _ = _ := by ring

theorem risk_abs_le (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    |I.cv.risk I.P x k B| ≤ κ.M := by
  rw [I.risk_eq]
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono (I.am_ls x k B).abs.integrable (integrable_const κ.M)
    (fun ζ => I.ls_abs_le x k ζ B)
  simpa using h

theorem int_quad {f : I.Z → ℝ} (hf : AM I.P f) (m : ℝ) :
    ∫ ζ, (f ζ ^ 2 - 2 * m * f ζ + m ^ 2) ∂I.P = (∫ ζ, f ζ ^ 2 ∂I.P) - 2 * m * (∫ ζ, f ζ ∂I.P) + m ^ 2 := by
  have h2 := (hf.pow 2).integrable
  have h1 := (hf.const_mul (2 * m)).integrable
  have h3 : ∫ ζ, (f ζ ^ 2 - 2 * m * f ζ + m ^ 2) ∂I.P
      = (∫ ζ, (f ζ ^ 2 - 2 * m * f ζ) ∂I.P) + ∫ _ζ, m ^ 2 ∂I.P :=
    integral_add (h2.sub h1) (integrable_const _)
  rw [h3, integral_sub h2 h1, integral_const_mul]
  simp

theorem condVar_eq (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    I.cv.condVar I.P x k B = (∫ ζ, I.ls x k ζ B ^ 2 ∂I.P) - I.cv.risk I.P x k B ^ 2 := by
  have h := I.int_quad (I.am_ls x k B) (I.cv.risk I.P x k B)
  rw [← I.risk_eq] at h
  have e : ∀ ζ, (I.cv.φ x k B ζ - I.cv.risk I.P x k B) ^ 2
      = I.ls x k ζ B ^ 2 - 2 * I.cv.risk I.P x k B * I.ls x k ζ B + I.cv.risk I.P x k B ^ 2 := by
    intro ζ; show (I.ls x k ζ B - I.cv.risk I.P x k B) ^ 2 = _; ring
  unfold CVArray.condVar
  simp only [e]
  rw [h]; ring

theorem condVar_del (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (r : Pt κ.K I.b) :
    del r (I.cv.condVar I.P x k) B =
      (∫ ζ, 2 * I.ls x k ζ B * del r (I.ls x k ζ) B ∂I.P) - (∫ ζ, del r (I.ls x k ζ) B ^ 2 ∂I.P)
        - 2 * I.cv.risk I.P x k B * del r (I.cv.risk I.P x k) B
        + del r (I.cv.risk I.P x k) B ^ 2 := by
  have h2 := fun B => ((I.am_ls x k B).pow 2).integrable
  have hd := I.am_del1 x k B r
  have hl := (I.am_ls x k B).const_mul 2
  rw [← integral_sub (hl.mul hd).integrable (hd.pow 2).integrable]
  have e : ∀ ζ, 2 * I.ls x k ζ B * del r (I.ls x k ζ) B - del r (I.ls x k ζ) B ^ 2
      = I.ls x k ζ B ^ 2 - I.ls x k ζ (insert r B) ^ 2 := by
    intro ζ; simp only [del]; ring
  simp only [e]
  rw [integral_sub (h2 _) (h2 _)]
  simp only [del, I.condVar_eq]
  ring

theorem condVar_grp1_det (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) {G ν : ℝ}
    (hG : ∀ c : Pt κ.K I.b → ℝ, ∫ ζ, |∑ r, c r * del r (I.ls x k ζ) B| ∂I.P ≤ G * √(∑ r, c r ^ 2))
    (hν : ∀ r, ‖del r (I.θ x k κ.T) B‖ ≤ ν) (c : Pt κ.K I.b → ℝ) :
    |∑ r, c r * del r (I.cv.condVar I.P x k) B|
      ≤ (4 * κ.M * G + 2 * √I.n * (I.A4 x k B * κ.K3 * ν ^ 2)) * √(∑ r, c r ^ 2) := by
  have hM := κ.one_le_M
  have hK := κ.K3_nonneg
  have hA := I.A4_nonneg x k B
  set s := √(∑ r, c r ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set q := I.A4 x k B * κ.K3 * ν ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hsplit : ∑ r, c r * del r (I.cv.condVar I.P x k) B =
      (∫ ζ, 2 * I.ls x k ζ B * ∑ r, c r * del r (I.ls x k ζ) B ∂I.P)
        - 2 * I.cv.risk I.P x k B * (∑ r, c r * del r (I.cv.risk I.P x k) B)
        + ∑ r, c r * (del r (I.cv.risk I.P x k) B ^ 2 - ∫ ζ, del r (I.ls x k ζ) B ^ 2 ∂I.P) := by
    have h1 : (∫ ζ, 2 * I.ls x k ζ B * ∑ r, c r * del r (I.ls x k ζ) B ∂I.P)
        = ∑ r, c r * ∫ ζ, 2 * I.ls x k ζ B * del r (I.ls x k ζ) B ∂I.P := by
      have e : ∀ ζ, 2 * I.ls x k ζ B * ∑ r, c r * del r (I.ls x k ζ) B
          = ∑ r, c r * (2 * I.ls x k ζ B * del r (I.ls x k ζ) B) := by
        intro ζ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      simp only [e]
      rw [integral_finsetSum _ fun r _ =>
        ((((I.am_ls x k B).const_mul 2).mul (I.am_del1 x k B r)).const_mul (c r)).integrable]
      exact Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [I.condVar_del]; ring
  have hm : AM I.P fun ζ => ∑ r, c r * del r (I.ls x k ζ) B :=
    AM.sum (F := fun r ζ => c r * del r (I.ls x k ζ) B) univ
      fun r _ => (I.am_del1 x k B r).const_mul (c r)
  have p1 : |∫ ζ, 2 * I.ls x k ζ B * ∑ r, c r * del r (I.ls x k ζ) B ∂I.P| ≤ 2 * κ.M * (G * s) := by
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono (((I.am_ls x k B).const_mul 2).mul hm).abs.integrable
      (hm.abs.const_mul (2 * κ.M)).integrable (fun ζ => ?_)
    · refine h.trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hG c) (by linarith)
    · show |2 * I.ls x k ζ B * ∑ r, c r * del r (I.ls x k ζ) B|
        ≤ 2 * κ.M * |∑ r, c r * del r (I.ls x k ζ) B|
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (I.ls_abs_le x k ζ B) (by norm_num)) (abs_nonneg _)
  have hR : |∑ r, c r * del r (I.cv.risk I.P x k) B| ≤ G * s := by
    rw [I.risk_sum1]; exact abs_integral_le_integral_abs.trans (hG c)
  have p2 : |2 * I.cv.risk I.P x k B * (∑ r, c r * del r (I.cv.risk I.P x k) B)|
      ≤ 2 * κ.M * (G * s) := by
    rw [abs_mul, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (I.risk_abs_le x k B) (by norm_num)) hR
      (abs_nonneg _) (by linarith)
  have hsq : ∀ r, |del r (I.cv.risk I.P x k) B ^ 2 - ∫ ζ, del r (I.ls x k ζ) B ^ 2 ∂I.P| ≤ q := by
    intro r
    have h1 := I.int_sq1 x k B r (hν r)
    have h2 : del r (I.cv.risk I.P x k) B ^ 2 ≤ ∫ ζ, del r (I.ls x k ζ) B ^ 2 ∂I.P := by
      rw [I.risk_del1]; exact sq_integral_le (I.am_del1 x k B r)
    have h3 := sq_nonneg (del r (I.cv.risk I.P x k) B)
    rw [abs_le]; constructor <;> linarith
  have p3 : |∑ r, c r * (del r (I.cv.risk I.P x k) B ^ 2 - ∫ ζ, del r (I.ls x k ζ) B ^ 2 ∂I.P)|
      ≤ √I.n * s * q := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ r, |c r * (del r (I.cv.risk I.P x k) B ^ 2 - ∫ ζ, del r (I.ls x k ζ) B ^ 2 ∂I.P)|
        ≤ ∑ r, |c r| * q := Finset.sum_le_sum fun r _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsq r) (abs_nonneg _)
      _ = (∑ r, |c r|) * q := by rw [Finset.sum_mul]
      _ ≤ (√I.n * s) * q :=
          mul_le_mul_of_nonneg_right (sum_abs_le univ c (card_pt I).le) hq0
  have hn : 0 ≤ √I.n * s * q := by positivity
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add p1 p2)) p3).trans ?_)
  nlinarith

end Inst

end CVNet
