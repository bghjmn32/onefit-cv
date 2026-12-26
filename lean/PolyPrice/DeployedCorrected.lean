import PolyPrice.DeployedRead
/-! # The corrected centre of Burman (1989)

`Rstar = R̂ + P̂ₙ ℓ(f_n) - K⁻¹ ∑ₖ P̂ₙ ℓ(f_k)`, with `P̂ₙ` the average over all `n` sample points, is the corrected `K`-fold estimate.
`Rstar_sub` is an identity: `Rstar - R(f_n) = (R̂ - R̄) + (P̂ₙ - P)(ℓ(f_n) - K⁻¹ ∑ₖ ℓ(f_k))`.
`deployed_corrected`: for balanced rules whose single samples have the moments `Rp`, the last term is negligible at the scale `1/√n`, so the
reading interval re-centred at `Rstar`, with the same width, covers `R(f_n)` with probability tending to `1-α`.

This is a statement for `n → ∞` with the constants, the moments `Rp` of the readout of one sample included, held fixed: the premise is that these
moments do not depend on the sample size. Nothing is claimed when the feature dimension grows with the sample; there the correction can be too
large. The main theorem `deployed_read` needs no correction of the centre. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace CVNet
universe u

namespace Inst
variable {κ : Const} (I : Inst.{u} κ)

/-- Loss of the deployed model minus the average loss of the fold models, at the point `ζ`. -/
noncomputable def lossGap (x : I.Ω) (ζ : I.Z) : ℝ := I.lossAll x ζ - (∑ k, I.cv.φ x k ∅ ζ) / κ.K

/-- **The corrected centre** (Burman 1989). -/
noncomputable def Rstar (x : I.Ω) : ℝ :=
  I.cv.Rhat x + (∑ s, I.lossAll x (x s)) / I.n - (∑ k, (∑ s, I.cv.φ x k ∅ (x s)) / I.n) / κ.K

/-- `(P̂ₙ - P)` applied to `lossGap`. -/
noncomputable def corr (x : I.Ω) : ℝ := (∑ s, I.lossGap x (x s)) / I.n - ∫ ζ, I.lossGap x ζ ∂I.P

/-- **Exact identity**: the corrected centre misses the deployed risk by the error of `R̂` for `R̄` plus `(P̂ₙ - P)` of the loss gap. -/
theorem Rstar_sub (x : I.Ω) : I.Rstar x - I.riskAll x = (I.cv.Rhat x - I.cv.Rbar I.P x) + I.corr x := by
  have h : I.riskAll x - I.cv.Rbar I.P x = ∫ ζ, I.lossGap x ζ ∂I.P := gap_eq x
  have e : ∑ s, I.lossGap x (x s) = ∑ s, I.lossAll x (x s) - (∑ k, ∑ s, I.cv.φ x k ∅ (x s)) / κ.K := by
    unfold lossGap
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_comm]
  have e2 : (∑ k, (∑ s, I.cv.φ x k ∅ (x s)) / I.n) / κ.K = (∑ k, ∑ s, I.cv.φ x k ∅ (x s)) / κ.K / I.n := by
    rw [← Finset.sum_div, div_right_comm]
  unfold Rstar corr
  rw [e, e2, ← h, sub_div]
  ring

variable {I} {Rp : ℕ → ℝ}

theorem lossGap_int (x : I.Ω) : Integrable (I.lossGap x) I.P :=
  (lossAll_int x).sub ((integrable_finsetSum _ fun k _ => phi_int x k).div_const _)

/-- One function of the sample controls the correction term. -/
theorem corr_ptw (hB : I.Balanced) (hR : RowHyp I.S I.P Rp) (x : I.Ω) :
    |I.corr x| ≤ (1 + 2 * |capV κ Rp| + 4 * κ.M) * √(I.gapU Rp x) := by
  have hn := I.n_pos
  have hM := κ.one_le_M
  have hV := le_abs_self (capV κ Rp)
  have hV0 := abs_nonneg (capV κ Rp)
  have hU := Real.sqrt_nonneg (I.gapU Rp x)
  have hi := lossGap_int (I := I) x
  have card : ((univ : Finset (Pt κ.K I.b)).card : ℝ) = I.n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]; rfl
  unfold corr
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos hn]
  rcases gap_ptw hB hR x with ⟨hx, h⟩ | h
  · obtain ⟨i1, m1⟩ := I.siz_int Rp hR
    have a1 : |∑ s, I.lossGap x (x s)| / I.n ≤ √(I.gapU Rp x) * (1 + capV κ Rp) := by
      rw [div_le_iff₀ hn]
      calc |∑ s, I.lossGap x (x s)| ≤ ∑ s, √(I.gapU Rp x) * I.S.siz κ.c (x s) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => h (x s))
        _ = √(I.gapU Rp x) * ∑ s, I.S.siz κ.c (x s) := by rw [Finset.mul_sum]
        _ ≤ √(I.gapU Rp x) * (I.n * (1 + capV κ Rp)) := mul_le_mul_of_nonneg_left hx hU
        _ = _ := by ring
    have a2 : |∫ ζ, I.lossGap x ζ ∂I.P| ≤ √(I.gapU Rp x) * capV κ Rp := by
      refine (abs_integral_le_integral_abs).trans ((integral_mono hi.abs (i1.const_mul (√(I.gapU Rp x))) h).trans ?_)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left m1 hU
    have a3 := mul_le_mul_of_nonneg_left hV hU
    nlinarith [mul_nonneg hU (by linarith : (0 : ℝ) ≤ κ.M)]
  · have h1 : 1 ≤ √(I.gapU Rp x) := Real.one_le_sqrt.2 h
    have a1 : |∑ s, I.lossGap x (x s)| / I.n ≤ 2 * κ.M := by
      rw [div_le_iff₀ hn]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => gap_bdd x (x s)).trans (le_of_eq ?_))
      rw [Finset.sum_const, nsmul_eq_mul, card]; ring
    have a2 : |∫ ζ, I.lossGap x ζ ∂I.P| ≤ 2 * κ.M := by
      refine (abs_integral_le_integral_abs).trans ((integral_mono hi.abs (integrable_const (2 * κ.M)) fun ζ => gap_bdd x ζ).trans ?_)
      simp
    nlinarith [mul_nonneg hV0 hU, mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 4 * κ.M)]

theorem measurable_corr : Measurable I.corr := by
  have m1 : Measurable fun q : I.Ω × I.Z => I.lossGap q.1 q.2 :=
    I.measurable_lossAll.sub ((Finset.measurable_fun_sum _ fun k _ => I.cv.meas k ∅).div_const _)
  have m2 : ∀ s : Pt κ.K I.b, Measurable fun x : I.Ω => I.lossGap x (x s) := fun s => by
    have h := m1.comp (measurable_id.prodMk (measurable_pi_apply s))
    exact h
  have m3 : Measurable fun x : I.Ω => ∫ ζ, I.lossGap x ζ ∂I.P := (m1.stronglyMeasurable.integral_prod_right').measurable
  exact ((Finset.measurable_fun_sum _ fun s _ => m2 s).div_const _).sub m3

theorem corr_bdd (x : I.Ω) : |I.corr x| ≤ 4 * κ.M := by
  have hn := I.n_pos
  have card : ((univ : Finset (Pt κ.K I.b)).card : ℝ) = I.n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]; rfl
  unfold corr
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos hn]
  have a1 : |∑ s, I.lossGap x (x s)| / I.n ≤ 2 * κ.M := by
    rw [div_le_iff₀ hn]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => gap_bdd x (x s)).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, card]; ring
  have a2 : |∫ ζ, I.lossGap x ζ ∂I.P| ≤ 2 * κ.M := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono (lossGap_int x).abs (integrable_const (2 * κ.M))
      fun ζ => gap_bdd x ζ).trans ?_)
    simp
  linarith

theorem corr_integrable : Integrable I.corr I.law :=
  (integrable_const (4 * κ.M)).mono' measurable_corr.aestronglyMeasurable (ae_of_all _ corr_bdd)

end Inst

/-- **The correction term is of smaller order than `1/√n`.** -/
theorem corr_L1 (κ : Const) (Rp : ℕ → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ, I.Balanced → RowHyp I.S I.P Rp →
    √(I.n) * ∫ x, |I.corr x| ∂I.law ≤ √(C / I.b) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + 2 * |capV κ Rp| + 4 * κ.M := ⟨_, rfl⟩
  have hG := capG_nonneg κ Rp
  refine ⟨c ^ 2 * capG κ Rp, by positivity, fun I hB hR => ?_⟩
  have hn := I.n_pos
  have hb : (0 : ℝ) < I.b := by have := I.two_le_b; exact_mod_cast (by omega : 0 < I.b)
  have hbn : (I.b : ℝ) ≤ I.n := by
    have h1 : (1 : ℝ) ≤ κ.K := by have := κ.two_le_K; exact_mod_cast (by omega : 1 ≤ κ.K)
    unfold Inst.n; nlinarith
  have i2 : Integrable (fun x => I.corr x ^ 2) I.law := by
    refine (integrable_const ((4 * κ.M) ^ 2)).mono' (Inst.measurable_corr.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Inst.corr_bdd x) 2
  have h2 : ∫ x, I.corr x ^ 2 ∂I.law ≤ c ^ 2 * (capG κ Rp / I.n ^ 2) := by
    refine (integral_mono i2 ((Inst.gapU_int hB hR).const_mul (c ^ 2)) fun x => ?_).trans ?_
    · have h3 := pow_le_pow_left₀ (abs_nonneg _) (Inst.corr_ptw hB hR x) 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (Inst.gapU_nonneg x), ← hc] at h3
      exact h3
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (Inst.gapU_mom hB hR) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (abs_mean_le_sqrt Inst.corr_integrable i2) (Real.sqrt_nonneg _)).trans ?_
  rw [← Real.sqrt_mul hn.le]
  refine Real.sqrt_le_sqrt ?_
  calc I.n * ∫ x, I.corr x ^ 2 ∂I.law ≤ I.n * (c ^ 2 * (capG κ Rp / I.n ^ 2)) := mul_le_mul_of_nonneg_left h2 hn.le
    _ = c ^ 2 * capG κ Rp / I.n := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hb hbn

end CVNet

namespace PolyPrice
open CVNet
open PriceOfTable (zq zq_pos_iff)
universe u

/-- Coverage of the deployed risk by the reading interval re-centred at `Rstar`; the width is that of the reading interval. -/
noncomputable def readCoverStar {κ : Const} (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool) (z : ℝ) : ℝ :=
  srcMean h fun a => signMean fun e => I.law.real
    {x | I.Rstar x - z * √(I.Vtr h w all a e x / I.n) ≤ I.riskAll x ∧ I.riskAll x ≤ I.Rstar x + z * √(I.Vtr h w all a e x / I.n)}

/-- **The corrected centre covers the deployed risk too**, uniformly over the balanced rules of the class `κ` whose single samples have the
moments `Rp`, constants free of the sample size: the coverage tends to `1-α` as the sample grows. -/
theorem deployed_corrected (κ : Const) (Rp : ℕ → ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → I.Balanced → RowHyp I.S I.P Rp → ReadOK ρ I.b h w →
      σ ^ 2 ≤ I.cv.s2 I.P → |readCoverStar I h w all (zq (α / 2)) - (1 - α)| ≤ η := by
  obtain ⟨t, ht, H'⟩ := cover_shift.{u} h0 h1 hσ hη
  obtain ⟨N₁, H⟩ := H' κ hρ
  obtain ⟨C, hC, HG⟩ := corr_L1.{u} κ Rp
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge (C / t ^ 2)
  refine ⟨max N₁ N₃, fun I h w all hNb hB hRow hR hs2 => ?_⟩
  have hb3 : N₃ ≤ I.b := (le_max_right _ _).trans hNb
  have hb : (0 : ℝ) < I.b := by have := I.two_le_b; exact_mod_cast (by omega : 0 < I.b)
  have hg : √(I.n) * ∫ x, |(fun x => -I.corr x) x| ∂I.law ≤ t := by
    simp only [abs_neg]
    refine (HG I hB hRow).trans (Real.sqrt_le_iff.2 ⟨ht.le, ?_⟩)
    have h2 : C / t ^ 2 ≤ I.b := hN₃.trans (by exact_mod_cast hb3)
    rw [div_le_iff₀ (by positivity)] at h2
    rw [div_le_iff₀ hb]; linarith
  have e : ∀ x, √(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x) - √(I.n) * (fun x => -I.corr x) x = √(I.n) * (I.Rstar x - I.riskAll x) :=
    fun x => by rw [I.Rstar_sub x]; ring
  refine H I h w all (fun x => -I.corr x) (fun a e => {x | I.Rstar x - zq (α / 2) * √(I.Vtr h w all a e x / I.n) ≤ I.riskAll x ∧
      I.riskAll x ≤ I.Rstar x + zq (α / 2) * √(I.Vtr h w all a e x / I.n)}) ((le_max_left _ _).trans hNb) hR hs2
      Inst.corr_integrable.neg hg (fun a e' x hx => ?_) fun a e' x hx _ => ?_
  · rw [e]; exact (cover_iff I.n_pos _ _ _ _).1 hx
  · rw [e] at hx; exact (cover_iff I.n_pos _ _ _ _).2 hx

end PolyPrice
