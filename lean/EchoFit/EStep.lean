import EchoFit.ELam
/-! # Changes of the scaled remainder when one point is added to the first group -/

set_option linter.concreteInstances false

open Finset

namespace EchoFit.BlkE

variable [Tuning] {A₁ : ℕ}

section Step
variable {b h : ℕ} {ℓ lo hi τ ω A₀ Cm Ck : ℝ} {φ χ : Finset (Fin b) → Fin b → ℝ}

theorem Setup.p_sq_le' (U : Setup A₁ b h ℓ lo hi τ ω A₀ φ) {G : Finset (Fin b)} (hG : G.card ≤ 2 * h) :
    ∑ r, pG h φ τ ω G r ^ 2 ≤ cP A₁ lo hi * ℓ ^ 2 := by
  refine (U.p_sq_le hG).trans ?_
  have h1 : ℓ ^ 2 * ((h : ℝ) * ((h : ℝ) / b)) ≤ ℓ ^ 2 * A₁ := mul_le_mul_of_nonneg_left U.S.mul_ratio_le (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (cC_nonneg lo) (cW_nonneg hi))).trans (le_of_eq ?_)
  rw [cP]; ring

theorem Setup.p_step' (U : Setup A₁ b h ℓ lo hi τ ω A₀ φ) {G : Finset (Fin b)} (hG : G.card ≤ 2 * h) (v : Fin b) :
    ∑ r, (pG h φ τ ω (insert v G) r - pG h φ τ ω G r) ^ 2 ≤ cD A₁ lo hi * ℓ ^ 4 * cG h φ τ ω (insert v G) ^ 2 := by
  refine (U.p_step hG v).trans ?_
  have h1 : 2 * (1 + cC lo * cW hi) ≤ cD A₁ lo hi := by unfold cD; linarith [le_cP U.S lo hi]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg U.S.ℓ_pos.le _)) (sq_nonneg _)

variable (U : Setup A₁ b h ℓ lo hi τ ω A₀ φ) (V : RemB h ℓ Cm Ck χ)
include U V

/-- Change of the whole vector. -/
theorem step_all_le {G : Finset (Fin b)} {v : Fin b} (hG : G.card ≤ 2 * h) (hG' : (insert v G).card ≤ 2 * h) :
    ∑ i, (Lam h φ χ τ ω (insert v G) i - Lam h φ χ τ ω G i) ^ 2
      ≤ (4 * cD A₁ lo hi * Ck * cP A₁ lo hi + 2 * Cm * cP A₁ lo hi ^ 2) * ℓ ^ 8 := by
  have hc' := U.c_pos (insert v G)
  have hCk := V.Ck_nonneg
  have hP := cP_nonneg A₁ lo hi
  have hD := cD_nonneg A₁ lo hi
  have hl := U.S.ℓ_pos
  have h1 : (∑ i, (Rem χ (pG h φ τ ω (insert v G)) i - Rem χ (pG h φ τ ω G) i) ^ 2) / cG h φ τ ω (insert v G) ^ 2
      ≤ 2 * cD A₁ lo hi * Ck * cP A₁ lo hi * ℓ ^ 8 := by
    rw [div_le_iff₀ (by positivity)]
    refine (Rem_sub_le V.kap hCk (U.adm (insert v G)) (U.adm G)).trans ?_
    have h2 : ∑ r, (pG h φ τ ω (insert v G) r - pG h φ τ ω G r) ^ 2
        ≤ cD A₁ lo hi * ℓ ^ 4 * cG h φ τ ω (insert v G) ^ 2 := U.p_step' hG v
    have h3 := add_le_add (U.p_sq_le' hG') (U.p_sq_le' hG)
    calc _ ≤ (cD A₁ lo hi * ℓ ^ 4 * cG h φ τ ω (insert v G) ^ 2)
          * (Ck * ℓ ^ 2 * (cP A₁ lo hi * ℓ ^ 2 + cP A₁ lo hi * ℓ ^ 2)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 (by positivity))
            (mul_nonneg (by positivity) (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (by positivity)
      _ = _ := by ring
  have h4 := scale_part_le U V hG v
  refine (Finset.sum_le_sum fun i _ => Lam_step_sq_le U hG hG' i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
  calc _ ≤ 2 * (2 * cD A₁ lo hi * Ck * cP A₁ lo hi * ℓ ^ 8) + 2 * (Cm * cP A₁ lo hi ^ 2 * ℓ ^ 8) := by linarith
    _ = _ := by ring

/-- Change of the coordinate of the added point: the part coming from the remainder. -/
theorem coord_part_le {G : Finset (Fin b)} (hG : G.card ≤ 2 * h) (v : Fin b) :
    (Rem χ (pG h φ τ ω (insert v G)) v - Rem χ (pG h φ τ ω G) v) ^ 2 / cG h φ τ ω (insert v G) ^ 2
      ≤ cD A₁ lo hi * ℓ ^ 4 * (2 * ∑ r, kap χ (pG h φ τ ω G) v r ^ 2
          + 2 * (Ck * ℓ ^ 2 * (cD A₁ lo hi * ℓ ^ 4 * (cC lo * ((h : ℝ) / b))))) := by
  have hc' := U.c_pos (insert v G)
  have hCk := V.Ck_nonneg
  have hD := cD_nonneg A₁ lo hi
  have hl := U.S.ℓ_pos
  have hk0 : 0 ≤ ∑ r, kap χ (pG h φ τ ω G) v r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd0 : 0 ≤ ∑ r, (pG h φ τ ω (insert v G) r - pG h φ τ ω G r) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ r, (pG h φ τ ω (insert v G) r - pG h φ τ ω G r) ^ 2
      ≤ cD A₁ lo hi * ℓ ^ 4 * cG h φ τ ω (insert v G) ^ 2 := U.p_step' hG v
  have h3 : ∑ r, (pG h φ τ ω (insert v G) r - pG h φ τ ω G r) ^ 2
      ≤ cD A₁ lo hi * ℓ ^ 4 * (cC lo * ((h : ℝ) / b)) :=
    h2.trans (mul_le_mul_of_nonneg_left (U.c_sq_le (insert v G)) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  refine (Rem_sub_coord_le V.kap (U.adm (insert v G)) (U.adm G) hCk v).trans ?_
  calc _ ≤ (cD A₁ lo hi * ℓ ^ 4 * cG h φ τ ω (insert v G) ^ 2) * (2 * ∑ r, kap χ (pG h φ τ ω G) v r ^ 2
          + 2 * (Ck * ℓ ^ 2 * (cD A₁ lo hi * ℓ ^ 4 * (cC lo * ((h : ℝ) / b))))) := by
        refine mul_le_mul h2 ?_ (by positivity) (by positivity)
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Ck * ℓ ^ 2)
        linarith
    _ = _ := by ring

/-- Changes of the coordinates of the added points, summed over the points. -/
theorem step_coord_le {G : Finset (Fin b)} (hG : G.card + 1 ≤ 2 * h) :
    ∑ v, (Lam h φ χ τ ω (insert v G) v - Lam h φ χ τ ω G v) ^ 2
      ≤ (4 * cD A₁ lo hi * Ck * cP A₁ lo hi + 4 * cD A₁ lo hi ^ 2 * Ck * cC lo + 2 * Cm * cP A₁ lo hi ^ 2) * (ℓ ^ 10 * h) := by
  have hG0 : G.card ≤ 2 * h := by omega
  have hCk := V.Ck_nonneg
  have hCm := V.Cm_nonneg
  have hP := cP_nonneg A₁ lo hi
  have hD := cD_nonneg A₁ lo hi
  have hC := cC_nonneg lo
  have hl := U.S.ℓ_pos
  have hh := U.S.h_pos
  have hb := U.S.b_pos
  set q : ℝ := (h : ℝ) * ((h : ℝ) / b) with hq
  have hq0 : 0 < q := mul_pos hh U.S.ratio_pos
  have h1 : ∀ v, (Lam h φ χ τ ω (insert v G) v - Lam h φ χ τ ω G v) ^ 2
      ≤ 2 * (cD A₁ lo hi * ℓ ^ 4 * (2 * ∑ r, kap χ (pG h φ τ ω G) v r ^ 2
          + 2 * (Ck * ℓ ^ 2 * (cD A₁ lo hi * ℓ ^ 4 * (cC lo * ((h : ℝ) / b))))))
        + 2 * (ℓ ^ 2 / q * Rem χ (pG h φ τ ω G) v ^ 2) := fun v => by
    refine (Lam_step_sq_le U hG0 ((Finset.card_insert_le v G).trans hG) v).trans ?_
    have h2 : (1 / cG h φ τ ω (insert v G) - 1 / cG h φ τ ω G) ^ 2 ≤ ℓ ^ 2 / q := by
      rw [le_div_iff₀ hq0]; exact U.inv_c_step_sq hG0 v
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Rem χ (pG h φ τ ω G) v))
    linarith [coord_part_le U V hG0 v]
  refine (Finset.sum_le_sum fun v _ => h1 v).trans ?_
  have h4 : ∑ v, ∑ r, kap χ (pG h φ τ ω G) v r ^ 2 ≤ Ck * ℓ ^ 2 * (cP A₁ lo hi * ℓ ^ 2) :=
    (V.kap.sq_le (U.adm G)).trans (mul_le_mul_of_nonneg_left (U.p_sq_le' hG0) (by positivity))
  have h5 : ℓ ^ 2 / q * ∑ v, Rem χ (pG h φ τ ω G) v ^ 2 ≤ Cm * cP A₁ lo hi ^ 2 * ℓ ^ 8 := by
    refine (mul_le_mul_of_nonneg_left (Rem_sq_le U V hG0) (by positivity)).trans (le_of_eq ?_)
    rw [← hq]; field_simp
  have h6 : (b : ℝ) * ((h : ℝ) / b) = h := by field_simp
  have e : ∑ v, (2 * (cD A₁ lo hi * ℓ ^ 4 * (2 * ∑ r, kap χ (pG h φ τ ω G) v r ^ 2
          + 2 * (Ck * ℓ ^ 2 * (cD A₁ lo hi * ℓ ^ 4 * (cC lo * ((h : ℝ) / b))))))
        + 2 * (ℓ ^ 2 / q * Rem χ (pG h φ τ ω G) v ^ 2))
      = 4 * cD A₁ lo hi * ℓ ^ 4 * ∑ v, ∑ r, kap χ (pG h φ τ ω G) v r ^ 2
        + 4 * cD A₁ lo hi ^ 2 * Ck * cC lo * ℓ ^ 10 * (b * ((h : ℝ) / b))
        + 2 * (ℓ ^ 2 / q * ∑ v, Rem χ (pG h φ τ ω G) v ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [e, h6]
  have h7 : ℓ ^ 8 ≤ ℓ ^ 10 * h := by
    have h8 : ℓ ^ 8 ≤ ℓ ^ 10 := pow_le_pow_right₀ U.S.one_le (by norm_num)
    have h9 : (1 : ℝ) ≤ h := by linarith [U.S.h_ge]
    exact h8.trans (le_mul_of_one_le_right (by positivity) h9)
  have h10 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 * cD A₁ lo hi * ℓ ^ 4)
  have h11 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 4 * cD A₁ lo hi * Ck * cP A₁ lo hi + 2 * Cm * cP A₁ lo hi ^ 2)
  calc _ ≤ 4 * cD A₁ lo hi * ℓ ^ 4 * (Ck * ℓ ^ 2 * (cP A₁ lo hi * ℓ ^ 2))
        + 4 * cD A₁ lo hi ^ 2 * Ck * cC lo * ℓ ^ 10 * h + 2 * (Cm * cP A₁ lo hi ^ 2 * ℓ ^ 8) := by linarith
    _ = (4 * cD A₁ lo hi * Ck * cP A₁ lo hi + 2 * Cm * cP A₁ lo hi ^ 2) * ℓ ^ 8
        + 4 * cD A₁ lo hi ^ 2 * Ck * cC lo * (ℓ ^ 10 * h) := by ring
    _ ≤ (4 * cD A₁ lo hi * Ck * cP A₁ lo hi + 2 * Cm * cP A₁ lo hi ^ 2) * (ℓ ^ 10 * h)
        + 4 * cD A₁ lo hi ^ 2 * Ck * cC lo * (ℓ ^ 10 * h) := by linarith
    _ = _ := by ring

omit U V in
/-- When `G` has `2h` points or more, `Lam` vanishes after a new point is added. -/
theorem Lam_step_boundary {G : Finset (Fin b)} (hG : ¬ G.card + 1 ≤ 2 * h) (v i : Fin b) :
    (Lam h φ χ τ ω (insert v G) i - Lam h φ χ τ ω G i) ^ 2 ≤ Lam h φ χ τ ω G i ^ 2 := by
  by_cases hv : v ∈ G
  · rw [Finset.insert_eq_of_mem hv, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  · have h1 : ¬ (insert v G).card ≤ 2 * h := by rw [Finset.card_insert_of_notMem hv]; exact hG
    have h2 : Lam h φ χ τ ω (insert v G) i = 0 := by simp only [Lam, h1, ite_false]
    rw [h2, zero_sub, neg_sq]

theorem Lam_sq_le' (G : Finset (Fin b)) : ∑ i, Lam h φ χ τ ω G i ^ 2 ≤ cK A₁ lo hi Cm Ck * (ℓ ^ 10 * h) := by
  have hCk := V.Ck_nonneg
  have hCm := V.Cm_nonneg
  have hP := cP_nonneg A₁ lo hi
  have hD := cD_nonneg A₁ lo hi
  have hC := cC_nonneg lo
  have hK := cK₀_nonneg A₁ lo hi hCm
  have hl := U.S.ℓ_pos
  have hh := U.S.h_pos
  refine (Lam_sq_le U V G).trans ?_
  have h1 : ℓ ^ 6 * ((h : ℝ) ^ 2 * ((h : ℝ) / b)) ≤ ℓ ^ 10 * (A₁ * h) := by
    have h2 : ℓ ^ 6 ≤ ℓ ^ 10 := pow_le_pow_right₀ U.S.one_le (by norm_num)
    have h3 : (h : ℝ) ^ 2 * ((h : ℝ) / b) ≤ A₁ * h := by
      calc _ = (h : ℝ) * ((h : ℝ) / b) * h := by ring
        _ ≤ A₁ * h := mul_le_mul_of_nonneg_right U.S.mul_ratio_le hh.le
    exact mul_le_mul h2 h3 (mul_nonneg (sq_nonneg _) U.S.ratio_nonneg) (by positivity)
  have h4 : A₁ * cK₀ A₁ lo hi Cm ≤ cK A₁ lo hi Cm Ck := by
    unfold cK
    have : 0 ≤ 4 * cD A₁ lo hi * Ck * cP A₁ lo hi + 4 * cD A₁ lo hi ^ 2 * Ck * cC lo + 2 * Cm * cP A₁ lo hi ^ 2 := by positivity
    linarith
  refine (mul_le_mul_of_nonneg_left h1 hK).trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
  ring

/-- Adding a point changes `Lam` by at most `ℓ¹⁰ h` in squared norm. -/
theorem Lam_step_le (G : Finset (Fin b)) (v : Fin b) :
    ∑ i, (Lam h φ χ τ ω (insert v G) i - Lam h φ χ τ ω G i) ^ 2 ≤ cK A₁ lo hi Cm Ck * (ℓ ^ 10 * h) := by
  by_cases hG : G.card + 1 ≤ 2 * h
  · have hCk := V.Ck_nonneg
    have hCm := V.Cm_nonneg
    have hP := cP_nonneg A₁ lo hi
    have hD := cD_nonneg A₁ lo hi
    have hC := cC_nonneg lo
    have hK := cK₀_nonneg A₁ lo hi hCm
    have hl := U.S.ℓ_pos
    refine (step_all_le U V (by omega) ((Finset.card_insert_le v G).trans hG)).trans ?_
    have h8 : ℓ ^ 8 ≤ ℓ ^ 10 * h := by
      have h9 : ℓ ^ 8 ≤ ℓ ^ 10 := pow_le_pow_right₀ U.S.one_le (by norm_num)
      exact h9.trans (le_mul_of_one_le_right (by positivity) (by linarith [U.S.h_ge]))
    refine mul_le_mul ?_ h8 (by positivity) (cK_nonneg A₁ lo hi hCm hCk)
    unfold cK
    have : 0 ≤ 4 * cD A₁ lo hi ^ 2 * Ck * cC lo := by positivity
    have : 0 ≤ A₁ * cK₀ A₁ lo hi Cm := by positivity
    linarith
  · exact (Finset.sum_le_sum fun i _ => Lam_step_boundary hG v i).trans (Lam_sq_le' U V G)

/-- The changes of the coordinates of the added points have squares summing to at most `ℓ¹⁰ h`. -/
theorem Lam_coord_le (G : Finset (Fin b)) :
    ∑ v, (Lam h φ χ τ ω (insert v G) v - Lam h φ χ τ ω G v) ^ 2 ≤ cK A₁ lo hi Cm Ck * (ℓ ^ 10 * h) := by
  by_cases hG : G.card + 1 ≤ 2 * h
  · refine (step_coord_le U V hG).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg U.S.ℓ_pos.le _) U.S.h_pos.le))
    unfold cK
    linarith [mul_nonneg (Nat.cast_nonneg A₁ : (0 : ℝ) ≤ A₁) (cK₀_nonneg A₁ lo hi V.Cm_nonneg)]
  · exact (Finset.sum_le_sum fun v _ => Lam_step_boundary hG v v).trans (Lam_sq_le' U V G)

end Step

end EchoFit.BlkE
