import EchoFit.ESize
/-! # The remainders in units of the scale factor: size and change when one point is added

`Lam G` is the remainder vector divided by the scale factor, set to zero when `G` has more than `2h` points. Its squared
norm is at most `ℓ⁶ h³ / b`; adding a point changes it by at most `ℓ¹⁰ h` in squared norm; and so do the coordinates of
the added points, summed over all points. -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkE

variable [Tuning] {A₁ : ℕ}

section Lam
variable {b h : ℕ} {ℓ lo hi τ ω A₀ Cm Ck : ℝ} {φ χ : Finset (Fin b) → Fin b → ℝ}

/-- Remainder in units of the scale factor, for groups of at most `2h` points. -/
noncomputable def Lam (h : ℕ) (φ χ : Finset (Fin b) → Fin b → ℝ) (τ ω : ℝ) (G : Finset (Fin b)) (i : Fin b) : ℝ :=
  if G.card ≤ 2 * h then Rem χ (pG h φ τ ω G) i / cG h φ τ ω G else 0

/-- What is used about the second set function. -/
structure RemB (h : ℕ) (ℓ Cm Ck : ℝ) (χ : Finset (Fin b) → Fin b → ℝ) : Prop where
  mean : ∀ p : Fin b → ℝ, Adm h p → ∑ i, Rem χ p i ^ 2 ≤ Cm * ℓ ^ 2 * (∑ r, p r ^ 2) ^ 2
  kap : KapLip h ℓ Ck χ
  Cm_nonneg : 0 ≤ Cm
  Ck_nonneg : 0 ≤ Ck

/-- Product of the two constants on the weights, times the constant of the range of `h`. -/
noncomputable def cP (A₁ : ℕ) (lo hi : ℝ) : ℝ := A₁ * (cC lo * cW hi)
/-- Constant in the change of the selection probabilities. -/
noncomputable def cD (A₁ : ℕ) (lo hi : ℝ) : ℝ := 2 * (1 + cP A₁ lo hi)
/-- Constant in the size of `Lam`. -/
noncomputable def cK₀ (A₁ : ℕ) (lo hi Cm : ℝ) : ℝ := Cm * cP A₁ lo hi * cW hi
/-- Constant in the changes of `Lam`. -/
noncomputable def cK (A₁ : ℕ) (lo hi Cm Ck : ℝ) : ℝ :=
  4 * cD A₁ lo hi * Ck * cP A₁ lo hi + 4 * cD A₁ lo hi ^ 2 * Ck * cC lo + 2 * Cm * cP A₁ lo hi ^ 2 + A₁ * cK₀ A₁ lo hi Cm

omit [Tuning] in
theorem cP_nonneg (A₁ : ℕ) (lo hi : ℝ) : 0 ≤ cP A₁ lo hi :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (cC_nonneg lo) (cW_nonneg hi))
theorem le_cP (S : Scale A₁ b h ℓ) (lo hi : ℝ) : cC lo * cW hi ≤ cP A₁ lo hi :=
  le_mul_of_one_le_left (mul_nonneg (cC_nonneg lo) (cW_nonneg hi)) S.one_le_range
omit [Tuning] in
theorem cD_nonneg (A₁ : ℕ) (lo hi : ℝ) : 0 ≤ cD A₁ lo hi := by have := cP_nonneg A₁ lo hi; unfold cD; positivity
omit [Tuning] in
theorem cK₀_nonneg (A₁ : ℕ) (lo hi : ℝ) (h : 0 ≤ Cm) : 0 ≤ cK₀ A₁ lo hi Cm :=
  mul_nonneg (mul_nonneg h (cP_nonneg A₁ lo hi)) (cW_nonneg hi)
omit [Tuning] in
theorem cK_nonneg (A₁ : ℕ) (lo hi : ℝ) (h : 0 ≤ Cm) (h' : 0 ≤ Ck) : 0 ≤ cK A₁ lo hi Cm Ck := by
  have h1 := cP_nonneg A₁ lo hi
  have h2 := cD_nonneg A₁ lo hi
  have h3 := cK₀_nonneg A₁ lo hi h
  have h4 := cC_nonneg lo
  unfold cK; positivity

variable (U : Setup A₁ b h ℓ lo hi τ ω A₀ φ) (V : RemB h ℓ Cm Ck χ)
include U V

/-- Size of the remainder. -/
theorem Rem_sq_le {G : Finset (Fin b)} (hG : G.card ≤ 2 * h) :
    ∑ i, Rem χ (pG h φ τ ω G) i ^ 2 ≤ Cm * cP A₁ lo hi ^ 2 * ℓ ^ 6 * (h * ((h : ℝ) / b)) := by
  have hq0 : 0 ≤ (h : ℝ) * ((h : ℝ) / b) := mul_nonneg U.S.h_pos.le U.S.ratio_nonneg
  have h1 := U.p_sq_le hG
  have h2 := pow_le_pow_left₀ (Finset.sum_nonneg fun r (_ : r ∈ univ) => sq_nonneg (pG h φ τ ω G r)) h1 2
  have hC : 0 ≤ Cm * ℓ ^ 2 := mul_nonneg V.Cm_nonneg (sq_nonneg _)
  refine (V.mean _ (U.adm G)).trans ((mul_le_mul_of_nonneg_left h2 hC).trans ?_)
  have h3 : ((h : ℝ) * ((h : ℝ) / b)) ^ 2 ≤ (A₁ : ℝ) ^ 2 * (h * ((h : ℝ) / b)) := by
    have h4 := U.S.mul_ratio_le
    have h5 := U.S.one_le_range
    calc ((h : ℝ) * ((h : ℝ) / b)) ^ 2 = (h : ℝ) * ((h : ℝ) / b) * (h * ((h : ℝ) / b)) := sq _
      _ ≤ (A₁ : ℝ) ^ 2 * (h * ((h : ℝ) / b)) :=
          mul_le_mul_of_nonneg_right (h4.trans (le_self_pow₀ h5 two_ne_zero)) hq0
  calc _ = Cm * (cC lo * cW hi) ^ 2 * ℓ ^ 6 * ((h : ℝ) * ((h : ℝ) / b)) ^ 2 := by ring
    _ ≤ Cm * (cC lo * cW hi) ^ 2 * ℓ ^ 6 * ((A₁ : ℝ) ^ 2 * (h * ((h : ℝ) / b))) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg V.Cm_nonneg (sq_nonneg _)) (pow_nonneg U.S.ℓ_pos.le _))
    _ = _ := by rw [cP]; ring

/-- Squared norm of `Lam`. -/
theorem Lam_sq_le (G : Finset (Fin b)) :
    ∑ i, Lam h φ χ τ ω G i ^ 2 ≤ cK₀ A₁ lo hi Cm * (ℓ ^ 6 * ((h : ℝ) ^ 2 * ((h : ℝ) / b))) := by
  have hrhs : 0 ≤ cK₀ A₁ lo hi Cm * (ℓ ^ 6 * ((h : ℝ) ^ 2 * ((h : ℝ) / b))) :=
    mul_nonneg (cK₀_nonneg A₁ lo hi V.Cm_nonneg) (mul_nonneg (pow_nonneg U.S.ℓ_pos.le _)
      (mul_nonneg (sq_nonneg _) U.S.ratio_nonneg))
  by_cases hG : G.card ≤ 2 * h
  · simp only [Lam, hG, ite_true, div_pow]
    have hc := U.c_pos G
    rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
    refine (V.mean _ (U.adm G)).trans ?_
    have hC : 0 ≤ Cm * ℓ ^ 2 := mul_nonneg V.Cm_nonneg (sq_nonneg _)
    have hw0 : 0 ≤ ∑ r, wG φ τ ω G r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp0 : 0 ≤ ∑ r, pG h φ τ ω G r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc _ = Cm * ℓ ^ 2 * (cG h φ τ ω G ^ 2 * ((∑ r, wG φ τ ω G r ^ 2) * ∑ r, pG h φ τ ω G r ^ 2)) := by
          rw [sq (∑ r, pG h φ τ ω G r ^ 2)]
          conv_lhs => rw [show (∑ r, pG h φ τ ω G r ^ 2) * ∑ r, pG h φ τ ω G r ^ 2
            = (cG h φ τ ω G ^ 2 * ∑ r, wG φ τ ω G r ^ 2) * ∑ r, pG h φ τ ω G r ^ 2 by rw [← Setup.p_sq_eq G]]
          ring
      _ ≤ Cm * ℓ ^ 2 * (cG h φ τ ω G ^ 2 * (cW hi * (ℓ ^ 2 * h)
            * (cC lo * cW hi * (ℓ ^ 2 * (h * ((h : ℝ) / b)))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hC
          exact mul_le_mul (U.w_sq_le hG) (U.p_sq_le hG) hp0 (hw0.trans (U.w_sq_le hG))
      _ = Cm * (cC lo * cW hi) * cW hi * ((cG h φ τ ω G ^ 2) * (ℓ ^ 6 * ((h : ℝ) ^ 2 * ((h : ℝ) / b)))) := by ring
      _ ≤ Cm * cP A₁ lo hi * cW hi * ((cG h φ τ ω G ^ 2) * (ℓ ^ 6 * ((h : ℝ) ^ 2 * ((h : ℝ) / b)))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_cP U.S lo hi) V.Cm_nonneg) (cW_nonneg hi)) ?_
          exact mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg U.S.ℓ_pos.le _) (mul_nonneg (sq_nonneg _) U.S.ratio_nonneg))
      _ = _ := by rw [cK₀]; ring
  · simpa [Lam, hG] using hrhs

omit V in
/-- Two parts of the change of `Lam` when a point is added. -/
theorem Lam_step_sq_le {G : Finset (Fin b)} {v : Fin b} (hG : G.card ≤ 2 * h) (hG' : (insert v G).card ≤ 2 * h)
    (i : Fin b) : (Lam h φ χ τ ω (insert v G) i - Lam h φ χ τ ω G i) ^ 2
      ≤ 2 * ((Rem χ (pG h φ τ ω (insert v G)) i - Rem χ (pG h φ τ ω G) i) ^ 2 / cG h φ τ ω (insert v G) ^ 2)
        + 2 * ((1 / cG h φ τ ω (insert v G) - 1 / cG h φ τ ω G) ^ 2 * Rem χ (pG h φ τ ω G) i ^ 2) := by
  have hc := (U.c_pos G).ne'
  have hc' := (U.c_pos (insert v G)).ne'
  simp only [Lam, hG, hG', ite_true]
  set x := (Rem χ (pG h φ τ ω (insert v G)) i - Rem χ (pG h φ τ ω G) i) / cG h φ τ ω (insert v G) with hx
  set y := (1 / cG h φ τ ω (insert v G) - 1 / cG h φ τ ω G) * Rem χ (pG h φ τ ω G) i with hy
  have e : Rem χ (pG h φ τ ω (insert v G)) i / cG h φ τ ω (insert v G) - Rem χ (pG h φ τ ω G) i / cG h φ τ ω G
      = x + y := by rw [hx, hy]; ring
  rw [e, ← div_pow, ← mul_pow, ← hx, ← hy]
  nlinarith [sq_nonneg (x - y)]

/-- The part coming from the change of the scale factor. -/
theorem scale_part_le {G : Finset (Fin b)} (hG : G.card ≤ 2 * h) (v : Fin b) :
    (1 / cG h φ τ ω (insert v G) - 1 / cG h φ τ ω G) ^ 2 * ∑ i, Rem χ (pG h φ τ ω G) i ^ 2
      ≤ Cm * cP A₁ lo hi ^ 2 * ℓ ^ 8 := by
  have hC : 0 ≤ Cm * cP A₁ lo hi ^ 2 * ℓ ^ 6 :=
    mul_nonneg (mul_nonneg V.Cm_nonneg (sq_nonneg _)) (pow_nonneg U.S.ℓ_pos.le _)
  calc _ ≤ (1 / cG h φ τ ω (insert v G) - 1 / cG h φ τ ω G) ^ 2
          * (Cm * cP A₁ lo hi ^ 2 * ℓ ^ 6 * (h * ((h : ℝ) / b))) :=
        mul_le_mul_of_nonneg_left (Rem_sq_le U V hG) (sq_nonneg _)
    _ = Cm * cP A₁ lo hi ^ 2 * ℓ ^ 6 * ((1 / cG h φ τ ω (insert v G) - 1 / cG h φ τ ω G) ^ 2
          * (h * ((h : ℝ) / b))) := by ring
    _ ≤ Cm * cP A₁ lo hi ^ 2 * ℓ ^ 6 * ℓ ^ 2 := mul_le_mul_of_nonneg_left (U.inv_c_step_sq hG v) hC
    _ = _ := by ring

end Lam

end EchoFit.BlkE
