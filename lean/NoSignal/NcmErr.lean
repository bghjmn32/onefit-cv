import NoSignal.NcmErrDef

/-! Limit of the explicit error of the nearest class mean theorem. -/

namespace NoSignal
open Filter Topology NetPrice PolyPrice PriceOfTable

lemma ncmRest_eq {L p τ : ℝ} (hL : 0 < L) (hp : 0 < p) (hτ : 0 < τ) :
    ncmRest L p (τ * √(L * p / 2)) = 16 * (1 / L) + 72 / τ ^ 2 * (1 / L) +
      576 / τ ^ 2 * (p / L ^ 2 + c4 * (1 / L * (1 / L)) + 1 / L) + 48 / τ * √(2 * (p / L ^ 2)) := by
  have hu : 0 < √(L * p / 2) := Real.sqrt_pos.2 (by positivity)
  have hu2 : √(L * p / 2) ^ 2 = L * p / 2 := Real.sq_sqrt (by positivity)
  have h4 : √(2 * (p / L ^ 2)) = p * √L / (L * √(L * p / 2)) := by
    have e : (p * √L / (L * √(L * p / 2))) ^ 2 = 2 * (p / L ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, hu2, Real.sq_sqrt hL.le]; field_simp
    rw [← e, Real.sqrt_sq (by positivity)]
  unfold ncmRest
  rw [h4, mul_pow, hu2]
  have t2 : 36 / (L * (τ ^ 2 * (L * p / 2))) * (L * p) = 72 / τ ^ 2 * (1 / L) := by
    field_simp; ring
  have t3 : 144 / (L ^ 2 * (τ ^ 2 * (L * p / 2))) * (L * (2 * (p ^ 2 + c4 * p) + 2 * (L * p))) =
      576 / τ ^ 2 * (p / L ^ 2 + c4 * (1 / L * (1 / L)) + 1 / L) := by
    field_simp; ring
  have t4 : 24 / (L ^ 2 * (τ * √(L * p / 2))) * (√L * (2 * (L * p))) =
      48 / τ * (p * √L / (L * √(L * p / 2))) := by
    field_simp; ring
  rw [t2, t3, t4]
  ring

variable {K : ℕ}

lemma tendsto_ncmErr (hK : 2 ≤ K) {b p : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (hp : Tendsto p atTop atTop) (hpn : Tendsto (fun t => (p t : ℝ) / (b t : ℝ) ^ 2) atTop (𝓝 0))
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun t => ncmErr K (b t) (p t) (trn K (b t) ^ (-(1 / 8) : ℝ)) τ) atTop
      (𝓝 (8 * (τ * √(2 * Real.pi) / 2))) := by
  have hL := tendsto_trn hK hb
  have hLinv : Tendsto (fun t => 1 / trn K (b t)) atTop (𝓝 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp hL
  have hpinv : Tendsto (fun t => 1 / (p t : ℝ)) atTop (𝓝 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hq : Tendsto (fun t => smq K (b t) (p t)) atTop (𝓝 0) := by
    unfold smq
    simpa using (hLinv.add hpinv).const_mul cst
  have h1 : Tendsto (fun t => 16 * cst / (trn K (b t) * (trn K (b t) ^ (-(1 / 8) : ℝ)) ^ 4))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun t => 16 * cst * trn K (b t) ^ (-(1 / 2) : ℝ)) atTop (𝓝 (16 * cst * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp hL).const_mul _
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with t ht
    have e : trn K (b t) * (trn K (b t) ^ (-(1 / 8) : ℝ)) ^ 4 = trn K (b t) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      nth_rw 1 [← Real.rpow_one (trn K (b t))]
      rw [← Real.rpow_add ht]
      norm_num
    rw [e, Real.rpow_neg ht.le]
    exact (div_eq_mul_inv _ _).symm
  have hη : Tendsto (fun t => trn K (b t) ^ (-(1 / 8) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 8)).comp hL
  have h3 : Tendsto (fun t => 8 * (τ * √(2 * Real.pi) / 2 +
      3 * (trn K (b t) ^ (-(1 / 8) : ℝ)) ^ 2 / τ ^ 4)) atTop (𝓝 (8 * (τ * √(2 * Real.pi) / 2))) := by
    have h := ((((hη.pow 2).const_mul 3).div_const (τ ^ 4)).const_add (τ * √(2 * Real.pi) / 2)).const_mul 8
    simpa using h
  have hpL : Tendsto (fun t => (p t : ℝ) / trn K (b t) ^ 2) atTop (𝓝 0) := by
    have h := hpn.mul_const (1 / (((K - 1 : ℕ) : ℝ)) ^ 2)
    rw [zero_mul] at h
    refine h.congr fun t => ?_
    unfold trn
    rw [mul_pow, div_mul_div_comm, mul_one, mul_comm]
  have h4 : Tendsto (fun t => ncmRest (trn K (b t)) (p t) (τ * √(trn K (b t) * p t / 2))) atTop
      (𝓝 0) := by
    have h := (((hLinv.const_mul 16).add (hLinv.const_mul (72 / τ ^ 2))).add
      (((hpL.add ((hLinv.mul hLinv).const_mul c4)).add hLinv).const_mul (576 / τ ^ 2))).add
      ((hpL.const_mul 2).sqrt.const_mul (48 / τ))
    simp only [mul_zero, add_zero, Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0, hp.eventually_ge_atTop 1] with t h5 h6
    have h7 : (0:ℝ) < p t := by exact_mod_cast h6
    exact (ncmRest_eq h5 h7 hτ).symm
  have h := (((hq.const_mul 16).add h1).add h3).add h4
  unfold ncmErr
  simpa using h

end NoSignal
