import CVNet.InfluenceMoment
/-! # The risk of the deployed model against the average risk of the fold models

`deployed_gap`: for every training rule of the class `GDHyp κ` whose folds share the initial parameter and the mass of the batches
(`Balanced`), and whose single samples have the moments `Rp` (`RowHyp`),
`n * E (riskAll - Rbar)^2 ≤ Cgap / b`, with `Cgap` a function of the tables `κ` and `Rp` only.

`gap_ptw` is the pointwise form: one function `gapU` of the sample, of mean at most `capG / n^2` (`gapU_mom`), controls the
difference of the losses at every point. -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

/-- `n ^ 2` times the mean of the controlling function. -/
noncomputable def capG (κ : Const) (Rp : ℕ → ℝ) : ℝ :=
  (capq κ Rp * capE κ Rp) ^ 2 * (4 * (24 * κ.T ^ 2 * capI κ Rp ^ 4 * cap4 κ Rp)) + 6 * cap4 κ Rp
theorem capG_nonneg (κ : Const) (Rp : ℕ → ℝ) : 0 ≤ capG κ Rp := by
  have := capI_nonneg κ Rp; have := cap4_nonneg κ Rp; unfold capG; positivity

namespace Inst
variable {I : Inst.{u} κ} {Rp : ℕ → ℝ} {w : ℕ → Pt κ.K I.b → ℝ} {ω : ℕ → ℝ}

/-! ## The deployed model -/

theorem prun_ball (hR : RowHyp I.S I.P Rp) (hB : I.Balanced) (t : ℕ) (ht : t ≤ κ.T) :
    ‖(I.prun I.mass (I.S.init I.k0) t).1‖ ≤ capR κ Rp κ.T :=
  (fst_le_nrm _).trans ((prun_le hR (I.wts_all hB) (I.hyp.init_le _) t ht).trans (capR_mono κ Rp ht))

variable (I) in
/-- A majorant of `gapErr ^ 2 / 2`. -/
noncomputable def gapM (x : I.Ω) : ℝ :=
  I.errM I.S.allWt I.mass (fun t => (I.prun I.mass (I.S.init I.k0) t).1) x
    + (∑ k, I.errM (I.S.foldWt k) I.mass (fun t => (I.prun I.mass (I.S.init I.k0) t).1) x) / κ.K

theorem K_pos' (κ : Const) : (0 : ℝ) < κ.K := by have := κ.two_le_K; exact_mod_cast (by omega : 0 < κ.K)

theorem gapM_nonneg (x : I.Ω) : 0 ≤ I.gapM x :=
  add_nonneg (errM_nonneg _ x) (div_nonneg (Finset.sum_nonneg fun _ _ => errM_nonneg _ x) (K_pos' κ).le)

theorem gapErr_sq_le (x : I.Ω) : I.gapErr x ^ 2 ≤ 2 * I.gapM x := by
  have hK := K_pos' κ
  unfold gapErr gapM
  obtain ⟨θp, hθp⟩ : ∃ θp : ℕ → I.Θ, θp = fun t => (I.prun I.mass (I.S.init I.k0) t).1 := ⟨_, rfl⟩
  rw [← hθp]
  have e1 := err_sq_le (w := I.S.allWt) (ω := I.mass) θp x
  have e2 : ((∑ k, I.err (I.S.foldWt k) I.mass θp x) / κ.K) ^ 2 ≤ (∑ k, I.errM (I.S.foldWt k) I.mass θp x) / κ.K := by
    have f1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin κ.K))) (f := fun k => I.err (I.S.foldWt k) I.mass θp x)
    rw [Finset.card_univ, Fintype.card_fin] at f1
    have f2 := Finset.sum_le_sum fun (k : Fin κ.K) (_ : k ∈ Finset.univ) => err_sq_le (w := I.S.foldWt k) (ω := I.mass) θp x
    rw [div_pow, div_le_div_iff₀ (by positivity) hK]
    calc _ ≤ (κ.K * ∑ k, I.errM (I.S.foldWt k) I.mass θp x) * κ.K :=
          mul_le_mul_of_nonneg_right (f1.trans (mul_le_mul_of_nonneg_left f2 hK.le)) hK.le
      _ = _ := by ring
  nlinarith [sq_nonneg (I.err I.S.allWt I.mass θp x - (∑ k, I.err (I.S.foldWt k) I.mass θp x) / κ.K)]

theorem gapM_mom (hB : I.Balanced) (hR : RowHyp I.S I.P Rp) : Integrable I.gapM I.law ∧
    ∫ x, I.gapM x ∂I.law ≤ 2 * (24 * κ.T ^ 2 * capI κ Rp ^ 4 * cap4 κ Rp / I.n ^ 2) := by
  have hK := K_pos' κ
  have hp : ∀ t ≤ κ.T, ‖(fun t => (I.prun I.mass (I.S.init I.k0) t).1) t‖ ≤ capR κ Rp κ.T := fun t ht => prun_ball hR hB t ht
  obtain ⟨a1, a2⟩ := errM_mom hR (I.wts_all hB) hp
  have b1 := fun k => (errM_mom hR (I.wts_fold hB k) hp).1
  have b2 := fun k => (errM_mom hR (I.wts_fold hB k) hp).2
  have d1 : Integrable (fun x => (∑ k, I.errM (I.S.foldWt k) I.mass (fun t => (I.prun I.mass (I.S.init I.k0) t).1) x) / κ.K) I.law :=
    (integrable_finsetSum _ fun k _ => b1 k).div_const _
  refine ⟨a1.add d1, ?_⟩
  unfold gapM
  rw [integral_add a1 d1, two_mul]
  refine add_le_add a2 ?_
  rw [integral_div, integral_finsetSum _ fun k _ => b1 k, div_le_iff₀ hK]
  refine (Finset.sum_le_sum fun k _ => b2 k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

variable (I Rp) in
/-- **The controlling function**, of mean at most `capG / n^2`. -/
noncomputable def gapU (x : I.Ω) : ℝ := (capq κ Rp * capE κ Rp) ^ 2 * (2 * I.gapM x) + I.bad x

theorem gapU_left (x : I.Ω) : 0 ≤ (capq κ Rp * capE κ Rp) ^ 2 * (2 * I.gapM x) :=
  mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (gapM_nonneg x))

theorem gapU_nonneg (x : I.Ω) : 0 ≤ I.gapU Rp x := add_nonneg (gapU_left x) (bad_nonneg x)

theorem gapU_int (hB : I.Balanced) (hR : RowHyp I.S I.P Rp) : Integrable (I.gapU Rp) I.law :=
  (((gapM_mom hB hR).1.const_mul 2).const_mul _).add (bad_mom hR).1

theorem gapU_mom (hB : I.Balanced) (hR : RowHyp I.S I.P Rp) : ∫ x, I.gapU Rp x ∂I.law ≤ capG κ Rp / I.n ^ 2 := by
  obtain ⟨a1, a2⟩ := gapM_mom hB hR
  obtain ⟨c1, c2⟩ := bad_mom hR
  have i1 : Integrable (fun x => (capq κ Rp * capE κ Rp) ^ 2 * (2 * I.gapM x)) I.law := (a1.const_mul 2).const_mul _
  unfold gapU
  rw [integral_add i1 c1, integral_const_mul, integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a2 zero_le_two) (sq_nonneg _)) c2).trans (le_of_eq ?_)
  unfold capG
  ring

/-- **One function of the sample controls the difference of the losses at every point**: outside an event where it is at least one,
the loss of the deployed model minus the average loss of the fold models is at most `√(gapU) * siz`. -/
theorem gap_ptw (hB : I.Balanced) (hR : RowHyp I.S I.P Rp) (x : I.Ω) :
    (I.Good Rp x ∧ ∀ ζ, |I.lossAll x ζ - (∑ k, I.cv.φ x k ∅ ζ) / κ.K| ≤ √(I.gapU Rp x) * I.S.siz κ.c ζ) ∨ 1 ≤ I.gapU Rp x := by
  by_cases hx : I.Good Rp x
  · refine Or.inl ⟨hx, fun ζ => ?_⟩
    have h1 := loss_gap hR hB hx ζ
    have h3 : capq κ Rp * capE κ Rp * I.gapErr x ≤ √(I.gapU Rp x) := by
      refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left (gapErr_sq_le x) (sq_nonneg _)).trans (le_add_of_nonneg_right (bad_nonneg x))
    have h4 := mul_le_mul_of_nonneg_right h3 (I.S.siz_nonneg κ.c ζ)
    refine h1.trans (le_trans (le_of_eq ?_) h4)
    ring
  · exact Or.inr ((bad_ge hR hx).trans (le_add_of_nonneg_left (gapU_left x)))

theorem lossAll_int (x : I.Ω) : Integrable (I.lossAll x) I.P := by
  have h1 : Measurable (I.lossAll x) := by
    have h := I.S.meas_score.comp (measurable_id.prodMk (I.S.meas_read (I.parAll x)))
    exact h
  exact (integrable_const κ.M).mono' h1.aestronglyMeasurable (ae_of_all _ fun ζ => I.hyp.score_bdd _ _)

theorem phi_int (x : I.Ω) (k : Fin κ.K) : Integrable (fun ζ => I.cv.φ x k ∅ ζ) I.P := by
  have h1 : Measurable fun ζ => I.cv.φ x k ∅ ζ := by
    have h := (I.cv.meas k ∅).comp (measurable_prodMk_left (x := x))
    exact h
  exact (integrable_const κ.M).mono' h1.aestronglyMeasurable (ae_of_all _ fun ζ => I.hyp.score_bdd _ _)

theorem gap_eq (x : I.Ω) :
    I.riskAll x - I.cv.Rbar I.P x = ∫ ζ, (I.lossAll x ζ - (∑ k, I.cv.φ x k ∅ ζ) / κ.K) ∂I.P := by
  rw [integral_sub (lossAll_int x) ((integrable_finsetSum _ fun k _ => phi_int x k).div_const _), integral_div,
    integral_finsetSum _ fun k _ => phi_int x k]
  rfl

/-- The difference of the losses is at most `2 M`. -/
theorem gap_bdd (x : I.Ω) (ζ : I.Z) : |I.lossAll x ζ - (∑ k, I.cv.φ x k ∅ ζ) / κ.K| ≤ 2 * κ.M := by
  have hK : (0 : ℝ) < κ.K := by have := κ.two_le_K; exact_mod_cast (by omega : 0 < κ.K)
  have h1 : |I.lossAll x ζ| ≤ κ.M := I.hyp.score_bdd _ _
  have h2 : |(∑ k, I.cv.φ x k ∅ ζ) / κ.K| ≤ κ.M := by
    rw [abs_div, abs_of_pos hK, div_le_iff₀ hK]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => (I.hyp.score_bdd _ _ : |I.cv.φ x k ∅ ζ| ≤ κ.M)).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  refine (abs_sub _ _).trans ?_
  linarith

theorem gap_sq_le (hR : RowHyp I.S I.P Rp) {x : I.Ω} {U : ℝ} (hU : 0 ≤ U)
    (h : (I.Good Rp x ∧ ∀ ζ, |I.lossAll x ζ - (∑ k, I.cv.φ x k ∅ ζ) / κ.K| ≤ √U * I.S.siz κ.c ζ) ∨ 1 ≤ U) :
    (I.riskAll x - I.cv.Rbar I.P x) ^ 2 ≤ (capV κ Rp ^ 2 + 4 * κ.M ^ 2) * U := by
  obtain ⟨i1, m1⟩ := I.siz_int Rp hR
  have hV := capV_ge κ Rp
  have hi : Integrable (fun ζ => I.lossAll x ζ - (∑ k, I.cv.φ x k ∅ ζ) / κ.K) I.P :=
    (lossAll_int x).sub ((integrable_finsetSum _ fun k _ => phi_int x k).div_const _)
  rw [gap_eq]
  rcases h with ⟨-, h⟩ | h
  · have h1 : |∫ ζ, (I.lossAll x ζ - (∑ k, I.cv.φ x k ∅ ζ) / κ.K) ∂I.P| ≤ √U * capV κ Rp := by
      refine (abs_integral_le_integral_abs).trans ((integral_mono hi.abs (i1.const_mul (√U)) h).trans ?_)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left m1 (Real.sqrt_nonneg _)
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
    rw [mul_pow, Real.sq_sqrt hU]
    nlinarith [mul_nonneg (sq_nonneg κ.M) hU]
  · have h1 : |∫ ζ, (I.lossAll x ζ - (∑ k, I.cv.φ x k ∅ ζ) / κ.K) ∂I.P| ≤ 2 * κ.M := by
      refine (abs_integral_le_integral_abs).trans ((integral_mono hi.abs (integrable_const (2 * κ.M)) fun ζ => gap_bdd x ζ).trans ?_)
      simp
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
    nlinarith [mul_nonneg (sq_nonneg κ.M) (by linarith : 0 ≤ U - 1), mul_nonneg (sq_nonneg (capV κ Rp)) hU]

/-- The gap with its explicit constant. -/
theorem deployed_gap_explicit (hB : I.Balanced) (hR : RowHyp I.S I.P Rp) :
    I.n * ∫ x, (I.riskAll x - I.cv.Rbar I.P x) ^ 2 ∂I.law ≤ (capV κ Rp ^ 2 + 4 * κ.M ^ 2) * capG κ Rp / I.b := by
  have hn := I.n_pos
  have hb : (0 : ℝ) < I.b := by have := I.two_le_b; exact_mod_cast (by omega : 0 < I.b)
  have hK : (1 : ℝ) ≤ κ.K := by have := κ.two_le_K; exact_mod_cast (by omega : 1 ≤ κ.K)
  have hG := capG_nonneg κ Rp
  have hbn : (I.b : ℝ) ≤ I.n := by unfold Inst.n; nlinarith
  have hc : 0 ≤ capV κ Rp ^ 2 + 4 * κ.M ^ 2 := by positivity
  have h1 : ∫ x, (I.riskAll x - I.cv.Rbar I.P x) ^ 2 ∂I.law ≤ (capV κ Rp ^ 2 + 4 * κ.M ^ 2) * (capG κ Rp / I.n ^ 2) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ((gapU_int hB hR).const_mul (capV κ Rp ^ 2 + 4 * κ.M ^ 2))
      (ae_of_all _ fun x => gap_sq_le hR (gapU_nonneg x) (gap_ptw hB hR x))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (gapU_mom hB hR) hc
  calc _ ≤ I.n * ((capV κ Rp ^ 2 + 4 * κ.M ^ 2) * (capG κ Rp / I.n ^ 2)) := mul_le_mul_of_nonneg_left h1 hn.le
    _ = (capV κ Rp ^ 2 + 4 * κ.M ^ 2) * capG κ Rp / I.n := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hc hG) hb hbn

end Inst

/-- **The deployed model has the same risk as the fold models on average, up to `1/n`.** `Cgap` depends only on the table of
constants `κ` and on the moment table `Rp` of a single sample; the sample size, the dimension, the population and the training rule
are free. -/
theorem deployed_gap (κ : Const) (Rp : ℕ → ℝ) : ∃ Cgap : ℝ, 0 ≤ Cgap ∧ ∀ I : Inst.{u} κ, I.Balanced → RowHyp I.S I.P Rp →
    I.n * ∫ x, (I.riskAll x - I.cv.Rbar I.P x) ^ 2 ∂I.law ≤ Cgap / I.b :=
  ⟨(capV κ Rp ^ 2 + 4 * κ.M ^ 2) * capG κ Rp, mul_nonneg (by positivity) (capG_nonneg κ Rp), fun _ hB hR =>
    Inst.deployed_gap_explicit hB hR⟩

end CVNet
