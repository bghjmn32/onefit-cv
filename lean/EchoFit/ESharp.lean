import EchoFit.EOrth
import EchoFit.EErr
import EchoFit.EStep
/-! # The error of the first-order prediction averages out over the first group

The error of the first-order prediction of the second fit is a sum of remainders against the centred indicators of the
first group. The terms are almost orthogonal, so the mean of its absolute value is `ℓ⁵ h √(h/b)`. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

open BlkE in
/-- **Sharp error of the first-order prediction.** -/
theorem blockSharp (A₁ : ℕ) (A₀ lo hi : ℝ) (hV : BlockMove) (hM : BlockMean A₁ A₀) (hK : KappaLip A₁ A₀) : BlockSharp A₁ A₀ lo hi := by
  intro hlo
  obtain ⟨Cm, hCm, HM⟩ := hM
  obtain ⟨Ck, hCk, HK⟩ := hK.local
  refine ⟨√(cK₀ A₁ lo hi Cm + cK A₁ lo hi Cm Ck) + 2 * √(cK A₁ lo hi Cm Ck), by positivity,
    fun b h ℓ S φ χ hφ hχ τ hτ1 hτ2 ω hω => ?_⟩
  have U : Setup A₁ b h ℓ lo hi τ ω A₀ φ := ⟨S, hlo, hτ1, hτ2, hω, hφ, hV⟩
  have V : RemB h ℓ Cm Ck χ :=
    ⟨fun p hp => HM b h ℓ S χ hχ p hp.nonneg hp.le hp.sum_le, HK b h ℓ S χ hχ, hCm, hCk⟩
  have e : ∀ G : Finset (Fin b), (if G.card ≤ 2 * h then |meanErr h φ χ τ ω G| else 0)
      = |∑ i, dev ((h : ℝ) / b) G i * Lam h φ χ τ ω G i| := fun G => by
    by_cases hG : G.card ≤ 2 * h
    · simp only [Lam, hG, ite_true]
      rw [meanErr_eq φ χ τ ω G (U.c_pos G).ne', abs_neg]
      rfl
    · simp [Lam, hG]
  rw [Ex_congr e]
  have h1 := almost_orthogonal S.ratio_nonneg (S.ratio_le.trans (by norm_num)) (Lam h φ χ τ ω)
    (Lam_sq_le U V) (Lam_step_le U V) (Lam_coord_le U V)
  rw [Fintype.card_fin] at h1
  exact h1.trans (final_arith S (cK₀_nonneg A₁ lo hi hCm) (cK_nonneg A₁ lo hi hCm hCk))

end EchoFit
