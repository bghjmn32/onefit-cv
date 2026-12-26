import NoSignal.ColQ
import NoSignal.Pow

/-! One feature, two points in different folds: size of all mixed trigonometric moments. -/

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory
open PolyPrice (mp_int mp_update)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- smallness of the truncated fourth moment of one summand -/
structure TailBd (fold : ι → κ) (ν : Measure ℝ) (T : κ → (ι → ℝ) → ℝ) (p : ℕ) (τ : ℝ) : Prop where
  nonneg : 0 ≤ τ
  bd : ∀ (i : ι) (u : ℝ), (p:ℝ) * ∫ w, mm (u / √(p:ℝ) * Ac fold T i w) ∂colLaw ι ν ≤
    (τ * |u| * (1 + |u|)) ^ 2

lemma sqrt_cancel {p : ℕ} (hp : 1 ≤ p) (r x y : ℝ) :
    (p:ℝ) * (r * (x / √(p:ℝ) * (y / √(p:ℝ)))) = r * (x * y) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hs : √(p:ℝ) * √(p:ℝ) = p := Real.mul_self_sqrt hp0.le
  calc (p:ℝ) * (r * (x / √(p:ℝ) * (y / √(p:ℝ)))) = r * (x * y) * (p / (√(p:ℝ) * √(p:ℝ))) := by ring
    _ = _ := by rw [hs, div_self hp0.ne', mul_one]

lemma abs_le_of_mm {F : ℝ → ℝ} {α : ℝ} (h : ∀ z, F z ^ 2 ≤ mm (α * z)) (z : ℝ) :
    |F z| ≤ 2 * |α| * |z| := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ 4 * (α * z) ^ 2 := (h z).trans (mm_le_sq _)
    _ = (2 * |α| * |z|) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring

lemma abs_sin_mul_le (β z : ℝ) : |Real.sin (β * z)| ≤ |β| * |z| := by
  rw [← abs_mul]; exact Real.abs_sin_le_abs

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {fold : ι → κ} {T : κ → (ι → ℝ) → ℝ}
variable (hν : SymLaw ν) (hT : SelRule fold ν T) {p : ℕ} {τ : ℝ}
include hν hT

lemma integrable_mm_Ac (α : ℝ) (i : ι) :
    Integrable (fun w => mm (α * Ac fold T i w)) (colLaw ι ν) := by
  refine Integrable.mono' (((memLp_Ac hν hT i).integrable_sq).const_mul (4 * α ^ 2))
    (measurable_mm.comp ((measurable_Ac hT i).const_mul α)).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mm_nonneg _)]
  calc _ ≤ 4 * (α * Ac fold T i w) ^ 2 := mm_le_sq _
    _ = _ := by ring

lemma sqrt_small (hp : 1 ≤ p) (ht : TailBd fold ν T p τ) (i : ι) (u : ℝ) {F : ℝ → ℝ}
    (hF : Measurable F) (h : ∀ z, F z ^ 2 ≤ mm (u / √(p:ℝ) * z)) :
    √(∫ q : (ι → ℝ) × ℝ, F (q.2 * T (fold i) q.1) ^ 2 ∂((colLaw ι ν).prod ν)) ≤
      τ * |u| * (1 + |u|) / √(p:ℝ) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have h0 := ht.nonneg
  rw [← int_F_sq hT i hF]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt hp0.le, le_div_iff₀ hp0, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hp0.le) (ht.bd i u)
  exact integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) (integrable_mm_Ac hν hT _ i)
    (ae_of_all _ fun w => h _)

lemma sqrt_lin (hp : 1 ≤ p) (i : ι) (v : ℝ) {G : ℝ → ℝ} (hG : Measurable G)
    (h : ∀ z, G z ^ 2 ≤ (v / √(p:ℝ) * z) ^ 2) :
    √(∫ q : (ι → ℝ) × ℝ, G (q.2 * T (fold i) q.1) ^ 2 ∂((colLaw ι ν).prod ν)) ≤ |v| / √(p:ℝ) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  rw [← int_F_sq hT i hG]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ ∫ w, (v / √(p:ℝ)) ^ 2 * Ac fold T i w ^ 2 ∂colLaw ι ν := by
        refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _)
          ((memLp_Ac hν hT i).integrable_sq.const_mul _) (ae_of_all _ fun w => ?_)
        have := h (Ac fold T i w)
        simp only
        rwa [mul_pow] at this
    _ = _ := by rw [integral_const_mul, int_Ac_sq hν hT, mul_one, div_pow, div_pow, sq_abs]

section pair
variable {b : ℕ} (hcard : ∀ k, #{i | fold i = k} = b) {i j : ι} (hij : fold i ≠ fold j)
include hcard hij

lemma cov_abs_le : |∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν| ≤ 1 / b := by
  have h := abs_int_odd_odd hν hT hcard hij (F := fun z => z) (G := fun z => z) measurable_id
    measurable_id (c := 1) (c' := 1) (fun z => by rw [one_mul]) (fun z => by rw [one_mul])
    (fun z => rfl) (fun z => rfl)
  rwa [int_prod_sq hν hT, int_prod_sq hν hT, Real.sqrt_one, mul_one, mul_one] at h

variable (hp : 1 ≤ p) (u v : ℝ)
include hp

lemma s1_le : (p:ℝ) * |∫ w, Real.sin (u / √(p:ℝ) * Ac fold T i w) *
    Real.sin (v / √(p:ℝ) * Ac fold T j w) ∂colLaw ι ν| ≤ 1 / b * (|u| * |v|) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have h := abs_int_odd_odd hν hT hcard hij (F := fun z => Real.sin (u / √(p:ℝ) * z))
    (G := fun z => Real.sin (v / √(p:ℝ) * z)) (by fun_prop) (by fun_prop)
    (abs_sin_mul_le _) (abs_sin_mul_le _) (fun z => by rw [mul_neg, Real.sin_neg])
    (fun z => by rw [mul_neg, Real.sin_neg])
  have h1 := sqrt_lin hν hT hp i u (G := fun z => Real.sin (u / √(p:ℝ) * z)) (by fun_prop)
    (fun z => sq_le_sq.2 (Real.abs_sin_le_abs))
  have h2 := sqrt_lin hν hT hp j v (G := fun z => Real.sin (v / √(p:ℝ) * z)) (by fun_prop)
    (fun z => sq_le_sq.2 (Real.abs_sin_le_abs))
  calc _ ≤ (p:ℝ) * (1 / b * (|u| / √(p:ℝ) * (|v| / √(p:ℝ)))) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) hp0.le
        gcongr
    _ = _ := sqrt_cancel hp _ _ _

lemma c1_le (ht : TailBd fold ν T p τ) : (p:ℝ) * |∫ w, Real.cos (u / √(p:ℝ) * Ac fold T i w) *
    Real.sin (v / √(p:ℝ) * Ac fold T j w) ∂colLaw ι ν| ≤
      1 / √(b:ℝ) * (τ * |u| * (1 + |u|) * |v|) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have h0 := ht.nonneg
  have hF : ∀ z, (Real.cos (u / √(p:ℝ) * z) - 1) ^ 2 ≤ mm (u / √(p:ℝ) * z) :=
    fun z => cos_sub_one_sq_le _
  have hcF := abs_le_of_mm (F := fun z => Real.cos (u / √(p:ℝ) * z) - 1) hF
  have h := abs_int_any_odd hν hT hcard hij (F := fun z => Real.cos (u / √(p:ℝ) * z) - 1)
    (G := fun z => Real.sin (v / √(p:ℝ) * z)) (by fun_prop) (by fun_prop)
    hcF (abs_sin_mul_le _) (fun z => by rw [mul_neg, Real.sin_neg])
  have h1 := sqrt_small hν hT hp ht i u (F := fun z => Real.cos (u / √(p:ℝ) * z) - 1) (by fun_prop) hF
  have h2 := sqrt_lin hν hT hp j v (G := fun z => Real.sin (v / √(p:ℝ) * z)) (by fun_prop)
    (fun z => sq_le_sq.2 (Real.abs_sin_le_abs))
  have hsin0 : ∫ w, Real.sin (v / √(p:ℝ) * Ac fold T j w) ∂colLaw ι ν = 0 := by
    have hm : Measurable fun w => Real.sin (v / √(p:ℝ) * Ac fold T j w) :=
      Real.measurable_sin.comp ((measurable_Ac hT j).const_mul _)
    have h3 := int_flip_one hν j hm
    have e : ∀ w : ι → ℝ, Real.sin (v / √(p:ℝ) * Ac fold T j (Function.update w j (-w j))) =
        -Real.sin (v / √(p:ℝ) * Ac fold T j w) := by
      intro w
      unfold Ac
      rw [Function.update_self, hT.blind _ _ _ _ rfl, neg_mul, mul_neg, Real.sin_neg]
    simp_rw [e] at h3
    rw [integral_neg] at h3
    linarith
  have i1 := (memLp_F hν hT (F := fun z => Real.cos (u / √(p:ℝ) * z) - 1) (by fun_prop) hcF
    i).integrable_mul (memLp_F hν hT (F := fun z => Real.sin (v / √(p:ℝ) * z)) (by fun_prop)
    (abs_sin_mul_le _) j)
  have i1' : Integrable (fun w => (Real.cos (u / √(p:ℝ) * Ac fold T i w) - 1) *
    Real.sin (v / √(p:ℝ) * Ac fold T j w)) (colLaw ι ν) := i1
  have i2 : Integrable (fun w => Real.sin (v / √(p:ℝ) * Ac fold T j w)) (colLaw ι ν) :=
    (memLp_F hν hT (F := fun z => Real.sin (v / √(p:ℝ) * z)) (by fun_prop)
      (abs_sin_mul_le _) j).integrable (by norm_num)
  have e : ∫ w, Real.cos (u / √(p:ℝ) * Ac fold T i w) *
      Real.sin (v / √(p:ℝ) * Ac fold T j w) ∂colLaw ι ν =
      ∫ w, (Real.cos (u / √(p:ℝ) * Ac fold T i w) - 1) *
        Real.sin (v / √(p:ℝ) * Ac fold T j w) ∂colLaw ι ν := by
    have := integral_add i1' i2
    rw [hsin0, add_zero] at this
    rw [← this]
    congr 1; funext w; ring
  rw [e]
  calc _ ≤ (p:ℝ) * (1 / √(b:ℝ) * (τ * |u| * (1 + |u|) / √(p:ℝ) * (|v| / √(p:ℝ)))) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) hp0.le
        gcongr
    _ = _ := sqrt_cancel hp _ _ _

lemma s1_sub_le (ht : TailBd fold ν T p τ) : |(p:ℝ) * (∫ w, Real.sin (u / √(p:ℝ) * Ac fold T i w) *
    Real.sin (v / √(p:ℝ) * Ac fold T j w) ∂colLaw ι ν) -
      u * v * ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν| ≤
      1 / b * (τ * |u| * |v| * ((1 + |u|) + (1 + |v|))) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have h0 := ht.nonneg
  set α := u / √(p:ℝ) with hα
  set β := v / √(p:ℝ) with hβ
  have hF : ∀ (α : ℝ) z, (Real.sin (α * z) - α * z) ^ 2 ≤ mm (α * z) := fun α z => sin_sub_sq_le _
  have hcF := fun α => abs_le_of_mm (F := fun z => Real.sin (α * z) - α * z) (hF α)
  have hoF : ∀ (α : ℝ) z, Real.sin (α * -z) - α * -z = -(Real.sin (α * z) - α * z) := by
    intro α z; rw [mul_neg, Real.sin_neg]; ring
  have hcl : ∀ (α : ℝ) z, |α * z| ≤ |α| * |z| := fun α z => (abs_mul _ _).le
  have h1 := abs_int_odd_odd hν hT hcard hij (F := fun z => Real.sin (α * z) - α * z)
    (G := fun z => Real.sin (β * z)) (by fun_prop) (by fun_prop) (hcF α) (abs_sin_mul_le _) (hoF α)
    (fun z => by rw [mul_neg, Real.sin_neg])
  have h2 := abs_int_odd_odd hν hT hcard hij (F := fun z => α * z)
    (G := fun z => Real.sin (β * z) - β * z) (by fun_prop) (by fun_prop) (hcl α) (hcF β)
    (fun z => by ring) (hoF β)
  have a1 := sqrt_small hν hT hp ht i u (F := fun z => Real.sin (α * z) - α * z) (by fun_prop) (hF α)
  have a2 := sqrt_lin hν hT hp j v (G := fun z => Real.sin (β * z)) (by fun_prop)
    (fun z => sq_le_sq.2 (Real.abs_sin_le_abs))
  have a3 := sqrt_lin hν hT hp i u (G := fun z => α * z) (by fun_prop) (fun z => le_rfl)
  have a4 := sqrt_small hν hT hp ht j v (F := fun z => Real.sin (β * z) - β * z) (by fun_prop) (hF β)
  have i1 : Integrable (fun w => (Real.sin (α * Ac fold T i w) - α * Ac fold T i w) *
      Real.sin (β * Ac fold T j w)) (colLaw ι ν) :=
    (memLp_F hν hT (F := fun z => Real.sin (α * z) - α * z) (by fun_prop) (hcF α) i).integrable_mul
      (memLp_F hν hT (F := fun z => Real.sin (β * z)) (by fun_prop) (abs_sin_mul_le _) j)
  have i2 : Integrable (fun w => α * Ac fold T i w *
      (Real.sin (β * Ac fold T j w) - β * Ac fold T j w)) (colLaw ι ν) :=
    (memLp_F hν hT (F := fun z => α * z) (by fun_prop) (hcl α) i).integrable_mul
      (memLp_F hν hT (F := fun z => Real.sin (β * z) - β * z) (by fun_prop) (hcF β) j)
  have i3 : Integrable (fun w => Ac fold T i w * Ac fold T j w) (colLaw ι ν) :=
    (memLp_Ac hν hT i).integrable_mul (memLp_Ac hν hT j)
  have i4 : Integrable (fun w => α * β * (Ac fold T i w * Ac fold T j w)) (colLaw ι ν) :=
    i3.const_mul _
  have e : ∫ w, Real.sin (α * Ac fold T i w) * Real.sin (β * Ac fold T j w) ∂colLaw ι ν =
      (∫ w, (Real.sin (α * Ac fold T i w) - α * Ac fold T i w) *
        Real.sin (β * Ac fold T j w) ∂colLaw ι ν) +
      (∫ w, α * Ac fold T i w * (Real.sin (β * Ac fold T j w) - β * Ac fold T j w) ∂colLaw ι ν) +
      α * β * ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν := by
    have i12 : Integrable (fun w => (Real.sin (α * Ac fold T i w) - α * Ac fold T i w) *
        Real.sin (β * Ac fold T j w) + α * Ac fold T i w *
        (Real.sin (β * Ac fold T j w) - β * Ac fold T j w)) (colLaw ι ν) := i1.add i2
    rw [← integral_const_mul, ← integral_add i1 i2, ← integral_add i12 i4]
    congr 1; funext w; ring
  have e2 : (p:ℝ) * (α * β) = u * v := by
    have := sqrt_cancel hp 1 u v
    rwa [one_mul, one_mul] at this
  rw [e]
  set I1 := ∫ w, (Real.sin (α * Ac fold T i w) - α * Ac fold T i w) *
        Real.sin (β * Ac fold T j w) ∂colLaw ι ν
  set I2 := ∫ w, α * Ac fold T i w * (Real.sin (β * Ac fold T j w) - β * Ac fold T j w) ∂colLaw ι ν
  set I3 := ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν
  have e3 : (p:ℝ) * (I1 + I2 + α * β * I3) - u * v * I3 = p * I1 + p * I2 := by
    rw [← e2]; ring
  rw [e3]
  have b1 : |(p:ℝ) * I1| ≤ 1 / b * (τ * |u| * (1 + |u|) * |v|) := by
    rw [abs_mul, abs_of_pos hp0]
    calc _ ≤ (p:ℝ) * (1 / b * (τ * |u| * (1 + |u|) / √(p:ℝ) * (|v| / √(p:ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hp0.le
          gcongr
      _ = _ := sqrt_cancel hp _ _ _
  have b2 : |(p:ℝ) * I2| ≤ 1 / b * (|u| * (τ * |v| * (1 + |v|))) := by
    rw [abs_mul, abs_of_pos hp0]
    calc _ ≤ (p:ℝ) * (1 / b * (|u| / √(p:ℝ) * (τ * |v| * (1 + |v|) / √(p:ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) hp0.le
          gcongr
      _ = _ := sqrt_cancel hp _ _ _
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add b1 b2
    _ = _ := by ring

end pair

end NoSignal
