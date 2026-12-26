import Secret.RawRows
/-! # Raw data: Gram matrix of the block sums and size of the probes -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret
variable {K b d κ : ℕ}

theorem sum_block (m : Fin K) (c : ℝ) : ∑ p : Pt K b, (if p.1 = m then c else 0) = b * c := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_block_mul (m : Fin K) (c : ℝ) (f : Pt K b → ℝ) : ∑ p : Pt K b, (if p.1 = m then c else 0) * f p = c * ∑ i : Fin b, f (m, i) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single m, Finset.mul_sum]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lint_fst {f : (Ux K b d → ℝ) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ q, f q.1 ∂rawN K b d = ∫⁻ y, f y ∂gs (Ux K b d) :=
  (measurePreserving_fst (μ := gs (Ux K b d)) (ν := gs (Pt K b × Fin d))).lintegral_comp hf

theorem lint_snd {f : (Pt K b × Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ q, f q.2 ∂rawN K b d = ∫⁻ y, f y ∂gs (Pt K b × Fin d) :=
  (measurePreserving_snd (μ := gs (Ux K b d)) (ν := gs (Pt K b × Fin d))).lintegral_comp hf

/-- Weights of `g_m`. -/
noncomputable def wg (K b d : ℕ) (m : Fin K) (p : Pt K b) : ℝ := if p.1 = m then (√((b : ℝ) * d))⁻¹ else 0

theorem gv_raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) (m : Fin K) (j : Fin d) : gv (raw q) m j = dot (xw (wg K b d m) j) q.1 := by
  rw [dot_xw]
  exact (sum_block_mul m _ fun p => (raw q p).1 j).symm

theorem inv_sqrt_sq {a : ℝ} (ha : 0 ≤ a) : (√a)⁻¹ * (√a)⁻¹ = a⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt ha]

theorem Gx_wg (S : Big K b d κ) (m p : Fin K) : Gx d (wg K b d m) (wg K b d p) = ((b : ℝ) / d + if m = p then 1 else 0) / d := by
  have hb := S.b1; have hd := S.d1
  have hs := inv_sqrt_sq (a := (b : ℝ) * d) (by positivity)
  unfold Gx wg
  rw [sum_block, sum_block]
  have h1 : ∑ q : Pt K b, ((if q.1 = m then (√((b : ℝ) * d))⁻¹ else 0) * if q.1 = p then (√((b : ℝ) * d))⁻¹ else 0)
      = if m = p then (d : ℝ)⁻¹ else 0 := by
    rw [sum_block_mul]
    by_cases h : m = p
    · subst h
      simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (√((b : ℝ) * d))⁻¹ * (b * (√((b : ℝ) * d))⁻¹) = b * ((√((b : ℝ) * d))⁻¹ * (√((b : ℝ) * d))⁻¹) by ring, hs]
      field_simp
    · simp [h]
  rw [h1, show (b : ℝ) * (√((b : ℝ) * d))⁻¹ * (b * (√((b : ℝ) * d))⁻¹) = b * b * ((√((b : ℝ) * d))⁻¹ * (√((b : ℝ) * d))⁻¹) by ring, hs]
  split_ifs <;> field_simp; ring

theorem measurable_gv (m : Fin K) : Measurable fun x : Pt K b → Raw d => gv x m := by unfold gv; fun_prop
theorem measurable_qv (m : Fin K) : Measurable fun x : Pt K b → Raw d => qv x m := by unfold qv; fun_prop

theorem gram_raw (S : Big K b d κ) {R : ℝ} (hR : 1 ≤ R) (m p : Fin K) :
    (dataLaw K b d).real {x | ¬ |dot (gv x m) (gv x p) - if m = p then 1 else 0| ≤ R / κ} ≤ 12 / R := by
  have hκ := S.κ1; have hd := S.d1; have hb := S.b1
  have hR0 : 0 < R := by linarith
  set δ : ℝ := if m = p then 1 else 0 with hδ
  have hδ1 : 0 ≤ δ ∧ δ ≤ 1 := by rw [hδ]; split_ifs <;> norm_num
  have mF : Measurable fun x : Pt K b → Raw d => (dot (gv x m) (gv x p) - δ) ^ 2 :=
    ((NetPrice.measurable_dot₂ (measurable_gv m) (measurable_gv p)).sub_const δ).pow_const 2
  have key : ∫⁻ q, ENNReal.ofReal ((dot (gv (raw q) m) (gv (raw q) p) - δ) ^ 2) ∂rawN K b d ≤ ENNReal.ofReal (9 / (κ : ℝ) ^ 2) := by
    have e : ∀ q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ), dot (gv (raw q) m) (gv (raw q) p)
        = ∑ j, dot (xw (wg K b d m) j) q.1 * dot (xw (wg K b d p) j) q.1 := fun q =>
      Finset.sum_congr rfl fun j _ => by rw [gv_raw, gv_raw]
    simp only [e]
    rw [lint_fst (f := fun y => ENNReal.ofReal ((∑ j, dot (xw (wg K b d m) j) y * dot (xw (wg K b d p) j) y - δ) ^ 2)) (by fun_prop),
      lint_rows _ _ (dot_xw_xw S.d1' _ _) (dot_xw_xw S.d1' _ _) (dot_xw_xw S.d1' _ _), Gx_wg S, Gx_wg S, Gx_wg S]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ite_true]
    rw [← hδ]
    set β := (b : ℝ) / d with hβ
    have h1 : β ≤ 1 / κ := by rw [hβ, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [S.bd]
    have h0 : 0 ≤ β := by positivity
    have h2 : β ≤ 1 := h1.trans (by rw [div_le_one (by linarith)]; exact hκ)
    have h3 : 1 / (d : ℝ) ≤ 1 / (κ : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) S.sqd
    have e1 : (d : ℝ) * ((β + 1) / d * ((β + 1) / d) + ((β + δ) / d) ^ 2) + (d * ((β + δ) / d) - δ) ^ 2
        = ((β + 1) ^ 2 + (β + δ) ^ 2) * (1 / d) + β ^ 2 := by field_simp; ring
    rw [e1]
    have h4 : (β + 1) ^ 2 + (β + δ) ^ 2 ≤ 8 := by nlinarith [hδ1.1, hδ1.2]
    have h5 : β ^ 2 ≤ 1 / (κ : ℝ) ^ 2 := by
      calc β ^ 2 ≤ (1 / (κ : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = _ := by rw [div_pow, one_pow]
    have h6 : 0 < 1 / (d : ℝ) := by positivity
    calc _ ≤ 8 * (1 / (d : ℝ)) + β ^ 2 := by nlinarith
      _ ≤ 8 * (1 / (κ : ℝ) ^ 2) + 1 / (κ : ℝ) ^ 2 := by linarith
      _ = 9 / (κ : ℝ) ^ 2 := by ring
  have i0 : IsProbabilityMeasure (dataLaw K b d) := isProb_dataLaw
  have h := raw_markov mF (fun x => sq_nonneg _) (by positivity) (s := (R / κ) ^ 2) (by positivity) key
  refine (measureReal_mono fun x hx => ?_).trans (h.trans ?_)
  · intro hc
    exact hx (abs_le_of_sq_le_sq hc (by positivity))
  · rw [div_pow, div_div_div_cancel_right₀ (by positivity), div_le_div_iff₀ (by positivity) hR0]
    nlinarith

/-- Weights of `q_m`. -/
noncomputable def wq (K b d : ℕ) (m : Fin K) (p : Pt K b) : ℝ := if p.1 = m then ((K : ℝ) - 1) * b * ((√((b : ℝ) * d))⁻¹ * (d : ℝ)⁻¹) else 0

theorem qv_raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) (m : Fin K) (j : Fin d) : qv (raw q) m j = dot (yw (wq K b d m) j) q.2 := by
  rw [dot_yw]
  exact (sum_block_mul m _ fun p => q.2 (p, j)).symm

theorem probe_raw (S : Big K b d κ) {R : ℝ} (hR : 1 ≤ R) (m : Fin K) :
    (dataLaw K b d).real {x | ¬ dot (qv x m) (qv x m) ≤ R / (κ : ℝ) ^ 2} ≤ 12 / R := by
  have hκ := S.κ1; have hd := S.d1; have hb := S.b1; have hK := S.K2
  have hR0 : 0 < R := by linarith
  have mF : Measurable fun x : Pt K b → Raw d => dot (qv x m) (qv x m) := NetPrice.measurable_dot₂ (measurable_qv m) (measurable_qv m)
  have key : ∫⁻ q, ENNReal.ofReal (dot (qv (raw q) m) (qv (raw q) m)) ∂rawN K b d ≤ ENNReal.ofReal (1 / (κ : ℝ) ^ 2) := by
    have e : ∀ q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ), dot (qv (raw q) m) (qv (raw q) m) = ∑ j, dot (yw (wq K b d m) j) q.2 ^ 2 := fun q =>
      Finset.sum_congr rfl fun j _ => by rw [qv_raw]; ring
    simp only [e]
    rw [lint_snd (f := fun y => ENNReal.ofReal (∑ j, dot (yw (wq K b d m) j) y ^ 2)) (by fun_prop),
      lint_sum_sq _ fun j => (dot_yw_yw _ _ j j).trans (ite_eq_left rfl)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have h1 : ∑ p : Pt K b, wq K b d m p * wq K b d m p
        = b * (((K : ℝ) - 1) * b * ((√((b : ℝ) * d))⁻¹ * (d : ℝ)⁻¹) * (((K : ℝ) - 1) * b * ((√((b : ℝ) * d))⁻¹ * (d : ℝ)⁻¹))) := by
      unfold wq
      rw [sum_block_mul]
      simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hs := inv_sqrt_sq (a := (b : ℝ) * d) (by positivity)
    rw [h1, show (d : ℝ) * (b * (((K : ℝ) - 1) * b * ((√((b : ℝ) * d))⁻¹ * (d : ℝ)⁻¹) * (((K : ℝ) - 1) * b * ((√((b : ℝ) * d))⁻¹ * (d : ℝ)⁻¹))))
      = d * b * (((K : ℝ) - 1) * b) ^ 2 * (d : ℝ)⁻¹ ^ 2 * ((√((b : ℝ) * d))⁻¹ * (√((b : ℝ) * d))⁻¹) by ring, hs]
    have hL : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
    have hdd := S.hd
    have e2 : ((K : ℝ) - 1) * b = d / κ := by rw [hdd]; field_simp
    rw [e2]
    field_simp
  have h := raw_markov mF (fun x => dot_self_nonneg _) (by positivity) (s := R / (κ : ℝ) ^ 2) (by positivity) key
  refine h.trans ?_
  rw [div_div_div_cancel_right₀ (by positivity)]
  exact div_le_div_of_nonneg_right (by norm_num) hR0.le

end Secret
