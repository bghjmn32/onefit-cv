import EchoFit.CMean
/-! # The first of the two fits

The two statements of `BlockFirst` about a pair of matrices. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkC

variable [Tuning] {A₁ : ℕ}

variable {b h : ℕ} {ℓ : ℝ} {X Y : Fin b → Fin b → ℝ}

/-- **The term with the smoothed absolute value is negligible**, the second statement of `BlockFirst`. -/
theorem second_part (S : Scale A₁ b h ℓ) (M : Mats b ℓ X Y) {lo hi τ : ℝ} (hlo : 0 < lo) (h1 : lo * √((h : ℝ) / b) ≤ τ)
    (h2 : τ ≤ hi * √((h : ℝ) / b)) {Z : ℝ} {ζ : Finset (Fin b) → Fin b → ℝ}
    (hζ : Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => ∑ r, ζ G r ^ 2) ≤ Z * ℓ ^ 2 * (h : ℝ) ^ 2 / b) :
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G =>
        |(∑ r, psi τ (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r) / ((h : ℝ) * (1 - (h : ℝ) / b))|)
      ≤ 2 * ((A₁ * |Z| + 1 + cV lo hi + cM lo) * ℓ ^ 5) / √(h : ℝ) := by
  have hN : 0 < (h : ℝ) * (1 - (h : ℝ) / b) := by linarith [half_le S, S.h_pos]
  have hl := S.ℓ_pos
  have hs := sqrt_h_pos S
  have hc := one_le_cV lo hi
  have hc' : 0 ≤ cM lo := by unfold cM; positivity
  have e : ∀ G, |(∑ r, psi τ (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r) / ((h : ℝ) * (1 - (h : ℝ) / b))|
      = |∑ r, psi τ (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r| / ((h : ℝ) * (1 - (h : ℝ) / b)) :=
    fun G => by rw [abs_div, abs_of_pos hN]
  rw [Ex_congr e, Ex_div_const]
  refine div_size_le S (by positivity) ?_
  have h3 := zeta_le S M (f := psi τ) (psi_lip τ) hζ
  have h4 := TT_abs_sub S M hlo h1 h2
  have h5 := TT_mean S M hlo h1
  set m := Ex (fun _ : Fin b => (h : ℝ) / b) (TT X Y ((h : ℝ) / b) τ)
  have h6 : ∀ G, |∑ r, psi τ (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r|
      ≤ |(∑ r, psi τ (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r)
          - ∑ r, psi τ (SS X ((h : ℝ) / b) G r) * vv Y ((h : ℝ) / b) G r|
        + (|TT X Y ((h : ℝ) / b) τ G - m| + |m|) := by
    intro G
    calc _ = |((∑ r, psi τ (SS X ((h : ℝ) / b) G r + ζ G r) * vv Y ((h : ℝ) / b) G r)
          - ∑ r, psi τ (SS X ((h : ℝ) / b) G r) * vv Y ((h : ℝ) / b) G r) + ((TT X Y ((h : ℝ) / b) τ G - m) + m)| := by
            congr 1; unfold TT; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  refine (Ex_mono (fun _ => S.ratio_nonneg) (fun _ => S.ratio_le_one) h6).trans ?_
  rw [Ex_add, Ex_add, Ex_const]
  have h7 : ℓ ^ 2 ≤ ℓ ^ 5 := pow_le_pow_right₀ S.one_le (by norm_num)
  have h8 : ℓ ^ 3 ≤ ℓ ^ 5 := pow_le_pow_right₀ S.one_le (by norm_num)
  calc _ ≤ (A₁ * |Z| + 1) * ℓ ^ 2 * √(h : ℝ) + (cV lo hi * ℓ ^ 3 * √(h : ℝ) + cM lo * ℓ ^ 5 * √(h : ℝ)) :=
        add_le_add h3 (add_le_add h4 h5)
    _ ≤ (A₁ * |Z| + 1) * ℓ ^ 5 * √(h : ℝ) + (cV lo hi * ℓ ^ 5 * √(h : ℝ) + cM lo * ℓ ^ 5 * √(h : ℝ)) := by gcongr
    _ = _ := by ring

end EchoFit.BlkC

namespace EchoFit
variable [Tuning]
open BlkC

/-- **The first of the two fits.** For two matrices with bounded entries and operator norms and a small error vector, the product form of
the centred indicators reads the trace form up to `ℓ⁵ / √h` in mean, and the term with the smoothed absolute value is at
most `ℓ⁵ / √h` in mean. -/
theorem blockFirst (A₁ : ℕ) (lo hi Z : ℝ) : BlockFirst A₁ lo hi Z := by
  intro hlo
  have hc := one_le_cV lo hi
  have hc' : 0 ≤ cM lo := by unfold cM; positivity
  refine ⟨2 * (A₁ * |Z| + 4 + cV lo hi + cM lo), by positivity, ?_⟩
  intro b h ℓ S X Y hXe hYe hXc hYc τ h1 h2 ζ hζ
  have M : Mats b ℓ X Y := ⟨hXe, hYe, hXc, hYc⟩
  have hl := S.ℓ_pos
  have hs := sqrt_h_pos S
  have h7 : ℓ ^ 2 ≤ ℓ ^ 5 := pow_le_pow_right₀ S.one_le (by norm_num)
  refine ⟨(first_part S M hζ).trans ?_, (second_part S M hlo h1 h2 hζ).trans ?_⟩
  · refine div_le_div_of_nonneg_right ?_ hs.le
    have h8 : (A₁ * |Z| + 4) * ℓ ^ 2 ≤ (A₁ * |Z| + 4 + cV lo hi + cM lo) * ℓ ^ 5 :=
      mul_le_mul (by linarith) h7 (by positivity) (by positivity)
    linarith
  · refine div_le_div_of_nonneg_right ?_ hs.le
    have h8 : (A₁ * |Z| + 1 + cV lo hi + cM lo) * ℓ ^ 5 ≤ (A₁ * |Z| + 4 + cV lo hi + cM lo) * ℓ ^ 5 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

end EchoFit
