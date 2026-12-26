import CVNet.AnyLearner.Studentized.SteinModulus
import CVNet.AnyLearner.Studentized.InverseRoot
/-! # Pointwise expansions of the Stein solution along the leave-one-out differences -/

open Finset

set_option linter.unusedSectionVars false

namespace CVNet.AnyLearner

/-- `1` if `y ≤ z`, else `0`. -/
noncomputable def ind (y z : ℝ) : ℝ := if y ≤ z then 1 else 0

theorem ind_nonneg (y z : ℝ) : 0 ≤ ind y z := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (y z : ℝ) : ind y z ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_mono {y y' z z' : ℝ} (h : y ≤ z → y' ≤ z') : ind y z ≤ ind y' z' := by
  unfold ind
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · exact zero_le_one
  · exact le_rfl

section
variable {t e : ℝ} {g g' : ℝ → ℝ} (H : SteinSol t e g g') (he : 0 < e)
include H he

/-- Moving the statistic from `x` to `x'` at a fixed factor `γ`. -/
theorem shift_bound {γ G r x x' : ℝ} (hγ : 0 < γ) (hγG : γ ≤ G) (hx : |x - x'| ≤ r) :
    |γ * g (x * γ) - γ * g (x' * γ) - γ ^ 2 * (x - x') * g' (x * γ)|
      ≤ G ^ 3 * r ^ 2 * (2 + 3 * G * |x| + 1 / e * ind (gap t e (x * γ)) (G * r)) := by
  have hG : 0 < G := hγ.trans_le hγG
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  have h := H.taylor he (x * γ) (x' * γ)
  set δ := |x' * γ - x * γ| with hδ
  have hδ1 : δ ≤ G * r := by
    rw [hδ, ← sub_mul, abs_mul, abs_of_pos hγ, abs_sub_comm, mul_comm]
    exact mul_le_mul hγG hx (abs_nonneg _) hG.le
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hX : |x * γ| ≤ G * |x| := by
    rw [abs_mul, abs_of_pos hγ, mul_comm]; exact mul_le_mul_of_nonneg_right hγG (abs_nonneg _)
  have h1 : (if gap t e (x * γ) ≤ δ then δ / e else 0) ≤ 1 / e * ind (gap t e (x * γ)) (G * r) * (G * r) := by
    unfold ind
    split_ifs with h2 h3 h3
    · rw [mul_one, one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hδ1 he.le
    · exact absurd (h2.trans hδ1) h3
    · positivity
    · simp
  have h2 : (2 + 3 * |x * γ|) * δ + (if gap t e (x * γ) ≤ δ then δ / e else 0)
      ≤ (2 + 3 * G * |x| + 1 / e * ind (gap t e (x * γ)) (G * r)) * (G * r) := by
    have h3 : (2 + 3 * |x * γ|) * δ ≤ (2 + 3 * G * |x|) * (G * r) :=
      mul_le_mul (by linarith) hδ1 hδ0 (by positivity)
    linarith
  have hi := ind_nonneg (gap t e (x * γ)) (G * r)
  have e1 : γ * g (x * γ) - γ * g (x' * γ) - γ ^ 2 * (x - x') * g' (x * γ)
      = -(γ * (g (x' * γ) - g (x * γ) - g' (x * γ) * (x' * γ - x * γ))) := by ring
  rw [e1, abs_neg, abs_mul, abs_of_pos hγ]
  calc γ * |g (x' * γ) - g (x * γ) - g' (x * γ) * (x' * γ - x * γ)|
      ≤ G * ((2 + 3 * G * |x| + 1 / e * ind (gap t e (x * γ)) (G * r)) * (G * r) * (G * r)) := by
        refine mul_le_mul hγG (h.trans (mul_le_mul h2 hδ1 hδ0 (by positivity))) (abs_nonneg _) hG.le
    _ = _ := by ring

/-- The derivative term: replacing the estimated by the true standard deviation. -/
theorem scale_bound {c S B ℓ R x v : ℝ} (hc : 0 < c) (hS : c ≤ S) (hSB : S ≤ B) (hℓ : 1 ≤ ℓ) (hx : |x| ≤ ℓ)
    (hv : |v - S| ≤ R) :
    |(1 - S * invRoot c v ^ 2) * g' (x * invRoot c v) - (v - S) / S * g' (x * invRoot c S)|
      ≤ 3 * ((1 + 2 * B / c) * (4 / c ^ 2) + 2 / c ^ 2) * R ^ 2
        + 1 / c * R * ((2 + 3 * (ℓ * rootBd c)) * (ℓ * rootBd c ^ 3 * R)
          + ind (gap t e (x * invRoot c S)) (ℓ * rootBd c ^ 3 * R)) := by
  have hS0 : 0 < S := hc.trans_le hS
  have hB0 : 0 < B := hS0.trans_le hSB
  have hG := rootBd_pos hc
  have hR : 0 ≤ R := (abs_nonneg _).trans hv
  have h1 := one_sub_sq_bound hc hS hSB v
  have hσ := invRoot_pos hc S
  have hσ' := invRoot_le hc S
  have hd := invRoot_lip hc v S
  set G := rootBd c with hGd
  set K := (1 + 2 * B / c) * (4 / c ^ 2) + 2 / c ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hsq : (v - S) ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [neg_abs_le (v - S)]) ((le_abs_self _).trans hv)
  have h2 : |x * invRoot c v - x * invRoot c S| ≤ ℓ * G ^ 3 * R := by
    rw [← mul_sub, abs_mul]
    calc |x| * |invRoot c v - invRoot c S| ≤ ℓ * (G ^ 3 * |v - S|) := mul_le_mul hx hd (abs_nonneg _) (by linarith)
      _ ≤ ℓ * (G ^ 3 * R) := by gcongr
      _ = _ := by ring
  have h3 : |x * invRoot c S| ≤ ℓ * G := by
    rw [abs_mul, abs_of_pos hσ]; exact mul_le_mul hx hσ' hσ.le (by linarith)
  have h4 : |g' (x * invRoot c v) - g' (x * invRoot c S)|
      ≤ (2 + 3 * (ℓ * G)) * (ℓ * G ^ 3 * R) + ind (gap t e (x * invRoot c S)) (ℓ * G ^ 3 * R) := by
    refine (H.mod_one _ _).trans (add_le_add (mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)) ?_)
    exact ind_mono fun h => h.trans h2
  have e1 : (1 - S * invRoot c v ^ 2) * g' (x * invRoot c v) - (v - S) / S * g' (x * invRoot c S)
      = (1 - S * invRoot c v ^ 2 - (v - S) / S) * g' (x * invRoot c v)
        + (v - S) / S * (g' (x * invRoot c v) - g' (x * invRoot c S)) := by ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    calc _ ≤ K * (v - S) ^ 2 * 3 := mul_le_mul h1 (H.le' _) (abs_nonneg _) (by positivity)
      _ ≤ K * R ^ 2 * 3 := by gcongr
      _ = _ := by ring
  · rw [abs_mul, abs_div, abs_of_pos hS0]
    refine mul_le_mul ?_ h4 (abs_nonneg _) (by positivity)
    rw [one_div_mul_eq_div]
    exact div_le_div₀ hR hv hc hS

/-- `h y = g y + y g' y`, the derivative of `γ ↦ γ g (x γ)` at `y = x γ`. -/
theorem slope_bound (y : ℝ) : |g y + y * g' y| ≤ 2 + 3 * |y| := by
  refine (abs_add_le _ _).trans (add_le_add (H.le y) ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (H.le' y) (abs_nonneg _)

/-- Moving the variance estimate from `v'` to `v` at a fixed statistic `x'`. The linear term has a
slope that depends on `x'` only. -/
theorem variance_shift_bound {c S ℓ r R x x' v v' : ℝ} (hc : 0 < c) (hS : c ≤ S) (hℓ : 1 ≤ ℓ) (hx' : |x'| ≤ 2 * ℓ)
    (hxx : |x - x'| ≤ r) (hrR : r ≤ R) (hv : |v - S| ≤ R) (hvv : |v - v'| ≤ R) :
    |invRoot c v * g (x' * invRoot c v) - invRoot c v' * g (x' * invRoot c v')
        - -(invRoot c S ^ 3 / 2) * (g (x' * invRoot c S) + x' * invRoot c S * g' (x' * invRoot c S)) * (v - v')|
      ≤ |v - v'| * ((24 * rootBd c ^ 6 + 8 * rootBd c ^ 7 * (2 + 6 * rootBd c)
            + 3 * (2 + 6 * rootBd c) * (rootBd c ^ 5 + rootBd c ^ 3 / c)) * (ℓ ^ 3 * R)
          + 2 * rootBd c ^ 4 * (ℓ * ind (gap t e (x * invRoot c S)) ((4 * rootBd c ^ 3 + rootBd c) * ℓ * R))) := by
  have hG := rootBd_pos hc
  have hR : 0 ≤ R := (abs_nonneg _).trans hv
  have hσ := invRoot_pos hc S
  have hσ' := invRoot_le hc S
  have hv' : |v' - S| ≤ 2 * R := by
    have e1 : v' - S = -(v - v') + (v - S) := by ring
    rw [e1]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith
  have la := invRoot_lip hc v S
  have lb := invRoot_lip hc v' S
  have lab := invRoot_lip hc v v'
  have hexp := invRoot_expand hc hS v v'
  set α := invRoot c v with hα
  set β := invRoot c v' with hβ
  set σ := invRoot c S with hσd
  set G := rootBd c with hGd
  set I := ind (gap t e (x * σ)) ((4 * G ^ 3 + G) * ℓ * R) with hI
  have hI0 : 0 ≤ I := ind_nonneg _ _
  set δ := 4 * G ^ 3 * ℓ * R with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hℓ0 : 0 < ℓ := by linarith
  have hys : |x' * σ| ≤ 2 * ℓ * G := by
    rw [abs_mul, abs_of_pos hσ]; exact mul_le_mul hx' hσ' hσ.le (by linarith)
  have hxs : |x * σ - x' * σ| ≤ G * r := by
    rw [← sub_mul, abs_mul, abs_of_pos hσ, mul_comm]
    exact mul_le_mul hσ' hxx (abs_nonneg _) hG.le
  -- the slope along the segment between the two factors
  have hslope : ∀ a ∈ Set.uIcc β α, |(g (x' * a) + x' * a * g' (x' * a)) - (g (x' * σ) + x' * σ * g' (x' * σ))|
      ≤ 6 * δ + 2 * ℓ * G * ((2 + 6 * (ℓ * G)) * δ + I) := by
    intro a ha
    have h1 : |a - σ| ≤ 2 * G ^ 3 * R := by
      have hu : α ≤ σ + 2 * G ^ 3 * R ∧ σ - 2 * G ^ 3 * R ≤ α := by
        have h2 : G ^ 3 * |v - S| ≤ G ^ 3 * R := by gcongr
        have h3 := abs_le.mp (la.trans h2)
        have h4 : 0 ≤ G ^ 3 * R := by positivity
        constructor <;> linarith [h3.1, h3.2]
      have hl : β ≤ σ + 2 * G ^ 3 * R ∧ σ - 2 * G ^ 3 * R ≤ β := by
        have h2 : G ^ 3 * |v' - S| ≤ G ^ 3 * (2 * R) := by gcongr
        have h3 := abs_le.mp (lb.trans h2)
        constructor <;> linarith [h3.1, h3.2]
      rw [Set.mem_uIcc] at ha
      rw [abs_le]
      rcases ha with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> constructor <;> linarith [hu.1, hu.2, hl.1, hl.2]
    have h2 : |x' * a - x' * σ| ≤ δ := by
      rw [← mul_sub, abs_mul]
      calc |x'| * |a - σ| ≤ 2 * ℓ * (2 * G ^ 3 * R) := mul_le_mul hx' h1 (abs_nonneg _) (by linarith)
        _ = δ := by rw [hδ]; ring
    have h3 : |g' (x' * a) - g' (x' * σ)| ≤ (2 + 6 * (ℓ * G)) * δ + I := by
      refine (H.mod_one _ _).trans (add_le_add (mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)) ?_)
      refine ind_mono fun h => ?_
      refine (gap_le_add t e (x * σ) (x' * σ)).trans ?_
      have h4 : G * r ≤ G * (ℓ * R) := by
        refine mul_le_mul_of_nonneg_left (hrR.trans ?_) hG.le
        exact le_mul_of_one_le_left hR hℓ
      calc gap t e (x' * σ) + |x * σ - x' * σ| ≤ δ + G * (ℓ * R) := add_le_add (h.trans h2) (hxs.trans h4)
        _ = _ := by rw [hδ]; ring
    have h4 := H.lip (x' * σ) (x' * a)
    have e1 : (g (x' * a) + x' * a * g' (x' * a)) - (g (x' * σ) + x' * σ * g' (x' * σ))
        = (g (x' * a) - g (x' * σ)) + ((x' * a - x' * σ) * g' (x' * a) + x' * σ * (g' (x' * a) - g' (x' * σ))) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have h5 : |(x' * a - x' * σ) * g' (x' * a)| ≤ δ * 3 := by
      rw [abs_mul]; exact mul_le_mul h2 (H.le' _) (abs_nonneg _) hδ0
    have h6 : |x' * σ * (g' (x' * a) - g' (x' * σ))| ≤ 2 * ℓ * G * ((2 + 6 * (ℓ * G)) * δ + I) := by
      rw [abs_mul]; exact mul_le_mul hys h3 (abs_nonneg _) (by positivity)
    have h7 := (abs_add_le ((x' * a - x' * σ) * g' (x' * a)) (x' * σ * (g' (x' * a) - g' (x' * σ)))).trans (add_le_add h5 h6)
    linarith
  -- mean value inequality in the factor
  have hmv : |α * g (x' * α) - β * g (x' * β) - (g (x' * σ) + x' * σ * g' (x' * σ)) * (α - β)|
      ≤ (6 * δ + 2 * ℓ * G * ((2 + 6 * (ℓ * G)) * δ + I)) * |α - β| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.uIcc β α)
      (f := fun a => a * g (x' * a) - (g (x' * σ) + x' * σ * g' (x' * σ)) * a)
      (f' := fun a => (g (x' * a) + x' * a * g' (x' * a)) - (g (x' * σ) + x' * σ * g' (x' * σ)))
      (C := 6 * δ + 2 * ℓ * G * ((2 + 6 * (ℓ * G)) * δ + I))
      (fun a _ => by
        have h1 : HasDerivAt (fun a : ℝ => x' * a) x' a := by
          simpa using (hasDerivAt_id a).const_mul x'
        have h2 := (hasDerivAt_id a).mul ((H.deriv (x' * a)).comp a h1)
        have h3 := h2.sub ((hasDerivAt_id a).const_mul (g (x' * σ) + x' * σ * g' (x' * σ)))
        refine (h3.congr_deriv ?_).hasDerivWithinAt
        simp only [Function.comp, id]; ring)
      (fun a ha => by rw [Real.norm_eq_abs]; exact hslope a ha)
      (convex_uIcc β α) Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [Real.norm_eq_abs] at h
    refine le_trans (le_of_eq ?_) h
    congr 1; ring
  have hσs := slope_bound H he (x' * σ)
  have e2 : α * g (x' * α) - β * g (x' * β) - -(σ ^ 3 / 2) * (g (x' * σ) + x' * σ * g' (x' * σ)) * (v - v')
      = (α * g (x' * α) - β * g (x' * β) - (g (x' * σ) + x' * σ * g' (x' * σ)) * (α - β))
        + (g (x' * σ) + x' * σ * g' (x' * σ)) * (α - β + σ ^ 3 / 2 * (v - v')) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  have hD : |v - S| + |v' - S| ≤ 3 * R := by linarith
  have hb1 : (6 * δ + 2 * ℓ * G * ((2 + 6 * (ℓ * G)) * δ + I)) * |α - β|
      ≤ |v - v'| * ((24 * G ^ 6 + 8 * G ^ 7 * (2 + 6 * G)) * (ℓ ^ 3 * R) + 2 * G ^ 4 * (ℓ * I)) := by
    have h1 : 6 * δ + 2 * ℓ * G * ((2 + 6 * (ℓ * G)) * δ + I)
        ≤ (24 * G ^ 3 + 8 * G ^ 4 * (2 + 6 * G)) * (ℓ ^ 3 * R) + 2 * G * (ℓ * I) := by
      have a1 : ℓ * R ≤ ℓ ^ 3 * R := by
        refine mul_le_mul_of_nonneg_right ?_ hR
        calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
          _ ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ (by norm_num)
      have a2 : 2 + 6 * (ℓ * G) ≤ (2 + 6 * G) * ℓ := by nlinarith
      have a3 : 2 * ℓ * G * ((2 + 6 * (ℓ * G)) * δ) ≤ 2 * ℓ * G * ((2 + 6 * G) * ℓ * δ) := by gcongr
      have a4 : 6 * δ ≤ 24 * G ^ 3 * (ℓ ^ 3 * R) := by
        rw [hδ]
        calc 6 * (4 * G ^ 3 * ℓ * R) = 24 * G ^ 3 * (ℓ * R) := by ring
          _ ≤ _ := by gcongr
      calc _ = 6 * δ + 2 * ℓ * G * ((2 + 6 * (ℓ * G)) * δ) + 2 * G * (ℓ * I) := by ring
        _ ≤ 24 * G ^ 3 * (ℓ ^ 3 * R) + 2 * ℓ * G * ((2 + 6 * G) * ℓ * δ) + 2 * G * (ℓ * I) := by linarith
        _ = _ := by rw [hδ]; ring
    calc _ ≤ ((24 * G ^ 3 + 8 * G ^ 4 * (2 + 6 * G)) * (ℓ ^ 3 * R) + 2 * G * (ℓ * I)) * (G ^ 3 * |v - v'|) :=
          mul_le_mul h1 lab (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hb2 : |(g (x' * σ) + x' * σ * g' (x' * σ)) * (α - β + σ ^ 3 / 2 * (v - v'))|
      ≤ |v - v'| * (3 * (2 + 6 * G) * (G ^ 5 + G ^ 3 / c) * (ℓ ^ 3 * R)) := by
    rw [abs_mul]
    have a1 : |g (x' * σ) + x' * σ * g' (x' * σ)| ≤ (2 + 6 * G) * ℓ := by
      refine hσs.trans ?_
      nlinarith
    have a2 : |α - β + σ ^ 3 / 2 * (v - v')| ≤ (G ^ 5 + G ^ 3 / c) * |v - v'| * (3 * R) :=
      hexp.trans (mul_le_mul_of_nonneg_left hD (by positivity))
    have a3 : ℓ * R ≤ ℓ ^ 3 * R := by
      refine mul_le_mul_of_nonneg_right ?_ hR
      calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ 3 := pow_le_pow_right₀ hℓ (by norm_num)
    calc _ ≤ (2 + 6 * G) * ℓ * ((G ^ 5 + G ^ 3 / c) * |v - v'| * (3 * R)) := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
      _ = |v - v'| * (3 * (2 + 6 * G) * (G ^ 5 + G ^ 3 / c)) * (ℓ * R) := by ring
      _ ≤ |v - v'| * (3 * (2 + 6 * G) * (G ^ 5 + G ^ 3 / c)) * (ℓ ^ 3 * R) := by gcongr
      _ = _ := by ring
  refine (add_le_add (hmv.trans hb1) hb2).trans (le_of_eq ?_)
  ring

end

end CVNet.AnyLearner
