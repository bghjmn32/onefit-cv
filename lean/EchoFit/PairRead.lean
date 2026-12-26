import EchoFit.CoreTables
/-! # The form of one pair and its version centred on both sides -/

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

section
variable {b h : ℕ} {A₀ ℓ : ℝ} {φ χ : Finset (Fin b) → Fin b → ℝ}

/-- The trace form of the two tables, both centred over the held-out points. -/
noncomputable def twoSided (φ χ : Finset (Fin b) → Fin b → ℝ) : ℝ := ∑ r, ∑ j, XT φ r j * XT χ j r

/-- Centring the second table as well changes the trace form by at most `ℓ²`. -/
theorem abs_trace_sub_twoSided_le (hb : 0 < b) (_hℓ : 0 ≤ ℓ) (Tφ : Tame φ A₀ ℓ (2 * h)) (Tχ : Tame χ A₀ ℓ (2 * h)) :
    |(∑ r, ∑ j, d1 χ ∅ r j * XT φ r j) - twoSided φ χ| ≤ ℓ ^ 2 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set y : Fin b → ℝ := fun r => (∑ s, d1 χ ∅ r s) / b with hy
  set o : Fin b → ℝ := fun r => ∑ j, XT φ r j with ho
  have e : (∑ r, ∑ j, d1 χ ∅ r j * XT φ r j) - twoSided φ χ = ∑ r, y r * o r := by
    unfold twoSided
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib, ho, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : XT χ j r = d1 χ ∅ r j - y r := rfl
    rw [this]; ring
  have h1 : ∑ r, y r ^ 2 ≤ ℓ ^ 2 / b := by
    have h := transpose_le (M := fun i r => d1 χ ∅ r i) (L := ℓ) (fun c => Tχ.first ∅ (by simp) c) (fun _ => 1 / (b : ℝ))
    have e1 : ∀ r, ∑ s, 1 / (b : ℝ) * d1 χ ∅ r s = y r := fun r => by
      rw [← Finset.mul_sum, hy]; ring
    simp only [e1] at h
    refine h.trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h2 : ∑ r, o r ^ 2 ≤ ℓ ^ 2 * b := by
    have h := Tφ.XT_op hb (fun _ => 1)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact h
  have h3 : (∑ r, y r * o r) ^ 2 ≤ (ℓ ^ 2) ^ 2 := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    calc (∑ r, y r ^ 2) * ∑ r, o r ^ 2 ≤ ℓ ^ 2 / b * (ℓ ^ 2 * b) :=
          mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  rw [e]
  exact abs_le_of_sq_le_sq h3 (by positivity)

/-- The two-sided centring used by the variance estimate, against the form of the pair. -/
theorem pairForm_sub_le {K : ℕ} (hK : 1 ≤ K) (hb : 2 ≤ b) (hℓ : 0 ≤ ℓ) (Tφ : Tame φ A₀ ℓ (2 * h))
    (Tχ : Tame χ A₀ ℓ (2 * h)) :
    |pairForm K φ χ - ((K : ℝ) - 1) / b * (((b : ℝ) / ((b : ℝ) - 1)) ^ 2 * twoSided φ χ)|
      ≤ 20 * ((K : ℝ) - 1) * ℓ ^ 2 / b := by
  have hb0 : 0 < b := by omega
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb' : (0 : ℝ) < b := by linarith
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h1 := abs_trace_sub_twoSided_le (h := h) hb0 hℓ Tφ Tχ
  have h2 := abs_trace_le hb0 Tφ Tχ
  rw [pairForm_eq]
  set t := ∑ r, ∑ j, d1 χ ∅ r j * XT φ r j with ht
  set s := twoSided φ χ with hs
  set γ : ℝ := ((b : ℝ) / ((b : ℝ) - 1)) ^ 2 with hγ
  have hb1 : 0 < (b : ℝ) - 1 := by linarith
  have g1 : 1 ≤ γ := by
    refine one_le_pow₀ ?_
    rw [le_div_iff₀ hb1]; linarith
  have g2 : γ - 1 ≤ 6 / b := by
    rw [hγ, div_pow, div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hb']
    nlinarith [mul_nonneg (sub_nonneg.mpr hb2) (by linarith : (0 : ℝ) ≤ 4 * b - 3)]
  have g3 : γ ≤ 4 := by
    have : 6 / (b : ℝ) ≤ 3 := by rw [div_le_iff₀ hb']; linarith
    linarith
  have h2' : |t| ≤ 2 * ℓ ^ 2 * b := by
    rwa [abs_div, abs_of_pos hb', div_le_iff₀ hb'] at h2
  have e : ((K : ℝ) - 1) * (t / b) - ((K : ℝ) - 1) / b * (γ * s)
      = ((K : ℝ) - 1) / b * (γ * (t - s) - (γ - 1) * t) := by field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((K : ℝ) - 1) / b)]
  have h3 : |γ * (t - s) - (γ - 1) * t| ≤ 20 * ℓ ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ γ), abs_of_nonneg (by linarith : 0 ≤ γ - 1)]
    have a1 : γ * |t - s| ≤ 4 * ℓ ^ 2 + ℓ ^ 2 := by nlinarith [abs_nonneg (t - s), sq_nonneg ℓ]
    have a2 : (γ - 1) * |t| ≤ 6 / b * (2 * ℓ ^ 2 * b) :=
      mul_le_mul g2 h2' (abs_nonneg _) (by positivity)
    have a3 : 6 / (b : ℝ) * (2 * ℓ ^ 2 * b) = 12 * ℓ ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg ℓ]
  calc ((K : ℝ) - 1) / b * |γ * (t - s) - (γ - 1) * t| ≤ ((K : ℝ) - 1) / b * (20 * ℓ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

end

end EchoFit
