import EchoFit.CoreMain
import EchoFit.BLinear
import EchoFit.BMove
import EchoFit.CFirst
import EchoFit.DSecondFinal
import EchoFit.ESharpAll
/-! # The finite core without assumptions

For two set functions with bounded deletion tables, the reading from two extra fits is within `C ℓ⁵ / √h` in mean of the
quantity it should read. The mean is over the random numbers of the algorithm. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit
variable [Tuning]

/-- What the finite core gives for one size: a bound `B` for all pairs of tame set functions. -/
def CoreAt (K b h : ℕ) (A₀ ℓ lo hi B : ℝ) : Prop :=
  ∀ φ χ : Finset (Fin b) → Fin b → ℝ, Tame φ A₀ ℓ (2 * h) → Tame χ A₀ ℓ (2 * h) →
  ∀ τ : ℝ, lo * √((h : ℝ) / b) ≤ τ → τ ≤ hi * √((h : ℝ) / b) →
    ExAlg h φ τ (fun ω G H => |reading K h φ χ τ ω G H - pairForm K φ χ|) ≤ B

/-- **The finite core**, with the rate `ℓ⁵ h^{-1/2}` for all `h ≤ √(A₁ b)`. -/
theorem core_final (A₁ K : ℕ) (hK : 1 ≤ K) (A₀ lo hi : ℝ) (hlo : 0 < lo) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ → CoreAt K b h A₀ ℓ lo hi (C * (ℓ ^ 5 * (1 / √(h : ℝ)))) := by
  obtain ⟨C, hC0, hC⟩ := core_sharp (A₁ := A₁) K hK (blockTail A₁) blockMove (blockLinear A₁ A₀)
    (fun Z => blockFirst A₁ lo hi Z) (blockSecond' A₁ A₀ lo hi) (blockSharp' A₁ A₀ lo hi) hlo
  refine ⟨C * (1 + A₁), by positivity, fun b h ℓ S φ χ hφ hχ τ h1 h2 => (hC b h ℓ S φ χ hφ hχ τ h1 h2).trans ?_⟩
  have hh := S.h_pos
  have h3 : √((h : ℝ) / b) ≤ A₁ * (1 / √(h : ℝ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, S.ratio_le_inv.trans ?_⟩
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hh.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (le_self_pow₀ S.one_le_range two_ne_zero) hh.le
  have h4 : 0 ≤ ℓ ^ 5 := by have := S.ℓ_pos; positivity
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 h4) hC0
  calc C * (ℓ ^ 5 * (1 / √(h : ℝ) + √((h : ℝ) / b)))
      = C * (ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 5 * √((h : ℝ) / b)) := by ring
    _ ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ))) + C * (ℓ ^ 5 * (A₁ * (1 / √(h : ℝ)))) := by linarith
    _ = _ := by ring

end EchoFit
