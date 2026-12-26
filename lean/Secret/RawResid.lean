import Secret.RawGram
import Secret.RawHeld
/-! # Raw data: the probes reproduce the block sums -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret
variable {K b d κ : ℕ}

/-- Weights of `g_m - M_kᵀ q_m` on the first vectors, a function of the second vectors. -/
noncomputable def wr (k m : Fin K) (y : Pt K b × Fin d → ℝ) (p : Pt K b) : ℝ :=
  wg K b d m p - if p.1 = k then 0 else (((K : ℝ) - 1) * b)⁻¹ * ∑ j, dot (yw (we p) j) y * dot (yw (wq K b d m) j) y

theorem y_raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) (p : Pt K b) (j : Fin d) : (raw q p).2 j = dot (yw (we p) j) q.2 := by
  rw [dot_yw]; simp [we, raw]

theorem resid_eq (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) (k m : Fin K) (j : Fin d) :
    gv (raw q) m j - mkT (raw q) k (qv (raw q) m) j = dot (xw (wr k m q.2) j) q.1 := by
  rw [dot_xw]
  have e : ∀ p, wr k m q.2 p * (raw q p).1 j = wg K b d m p * (raw q p).1 j
      - (if p.1 = k then 0 else (((K : ℝ) - 1) * b)⁻¹ * ∑ j, dot (yw (we p) j) q.2 * dot (yw (wq K b d m) j) q.2) * (raw q p).1 j :=
    fun p => sub_mul _ _ _
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_sub_distrib]
  congr 1
  · rw [gv_raw, dot_xw]
  · unfold mkT
    rw [trainPts_eq, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 = k
    · simp [h]
    · rw [ite_eq_left h, ite_eq_right h]
      have h1 : dot (raw q p).2 (qv (raw q) m) = ∑ j, dot (yw (we p) j) q.2 * dot (yw (wq K b d m) j) q.2 :=
        Finset.sum_congr rfl fun j _ => by rw [y_raw, qv_raw]
      rw [h1, mul_assoc]

theorem measurable_wr (k m : Fin K) (p : Pt K b) : Measurable fun y : Pt K b × Fin d → ℝ => wr k m y p := by
  unfold wr
  split_ifs
  · exact measurable_const
  · fun_prop

theorem measurable_mkTqv (k m : Fin K) : Measurable fun x : Pt K b → Raw d => mkT x k (qv x m) := by
  refine Measurable.of_eval fun j => ?_
  unfold mkT
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun s _ => ?_) _
  exact (NetPrice.measurable_dot₂ (by fun_prop) (measurable_qv m)).mul (by fun_prop)

theorem Gx_self_le (S : Big K b d κ) (a : Pt K b → ℝ) : d * Gx d a a ≤ ∑ p, 3 * d * a p ^ 2 := by
  have hd := S.d1; have hκ := S.κ1; have hK := S.K2; have hb := S.b1
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Pt K b))) (f := a)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h1
  have h0 : 0 ≤ ∑ p, a p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have h2 : (K : ℝ) * b ≤ 2 * d := by
    have h3 : 0 ≤ (K : ℝ) * b := by positivity
    nlinarith [S.nd]
  have e : (d : ℝ) * Gx d a a = (∑ p, a p) ^ 2 + d * ∑ p, a p ^ 2 := by
    unfold Gx
    simp only [← sq]
    field_simp
  rw [e, ← Finset.mul_sum]
  nlinarith

theorem wr_ms (S : Big K b d κ) {k m : Fin K} (hkm : m ≠ k) (p : Pt K b) :
    ∫⁻ y, ENNReal.ofReal (3 * d * wr k m y p ^ 2) ∂gs (Pt K b × Fin d) ≤ ENNReal.ofReal (6 / d) := by
  have hd := S.d1; have hκ := S.κ1; have hK := S.K2; have hb := S.b1
  have hL : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  by_cases h : p.1 = k
  · have h0 : ∀ y : Pt K b × Fin d → ℝ, 3 * (d : ℝ) * wr k m y p ^ 2 = 0 := fun y => by
      unfold wr wg
      rw [ite_eq_left h, ite_eq_right fun he => hkm (he.symm.trans h)]; ring
    simp only [h0, ENNReal.ofReal_zero, lintegral_zero]
    exact zero_le
  · set L := ((K : ℝ) - 1) * b with hLd
    set s := (√((b : ℝ) * d))⁻¹ with hs
    have hs2 : s * s = ((b : ℝ) * d)⁻¹ := inv_sqrt_sq (by positivity)
    set δ : ℝ := if p.1 = m then 1 else 0 with hδ
    have hδ1 : 0 ≤ δ ∧ δ ≤ 1 := by rw [hδ]; split_ifs <;> norm_num
    have hwg : wg K b d m p = s * δ := by unfold wg; rw [hδ]; split_ifs <;> simp [hs]
    have h0 : ∀ y : Pt K b × Fin d → ℝ, 3 * (d : ℝ) * wr k m y p ^ 2
        = 3 * d * L⁻¹ ^ 2 * (∑ j, dot (yw (we p) j) y * dot (yw (wq K b d m) j) y - L * s * δ) ^ 2 := fun y => by
      unfold wr
      rw [ite_eq_right h, hwg]
      have : s * δ = L⁻¹ * (L * s * δ) := by field_simp
      rw [this]; ring
    simp only [h0]
    have hB : ∑ p', wq K b d m p' * wq K b d m p' = b * (L * (s * (d : ℝ)⁻¹)) ^ 2 := by
      unfold wq
      rw [sum_block_mul]
      simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hC : ∑ p', we p p' * wq K b d m p' = L * (s * (d : ℝ)⁻¹) * δ := by
      have : ∑ p', we p p' * wq K b d m p' = wq K b d m p := by simp [we]
      rw [this, hδ]; unfold wq; split_ifs <;> simp [hs, hLd]
    have hA : ∑ p', we p p' * we p p' = (1 : ℝ) := by simp [we]
    rw [lint_cmul _ (by fun_prop) (by positivity), lint_rows _ _ (dot_yw_yw _ _) (dot_yw_yw _ _) (dot_yw_yw _ _),
      ← ENNReal.ofReal_mul (by positivity), hA, hB, hC]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 3 * (d : ℝ) * L⁻¹ ^ 2 * (d * (1 * (b * (L * (s * (d : ℝ)⁻¹)) ^ 2) + (L * (s * (d : ℝ)⁻¹) * δ) ^ 2) + (d * (L * (s * (d : ℝ)⁻¹) * δ) - L * s * δ) ^ 2)
        = 3 * (s * s) * (b + δ ^ 2) := by field_simp; ring
    rw [e1, hs2]
    have h3 : (b : ℝ) + δ ^ 2 ≤ 2 * b := by nlinarith [hδ1.1, hδ1.2]
    calc 3 * ((b : ℝ) * d)⁻¹ * (b + δ ^ 2) ≤ 3 * ((b : ℝ) * d)⁻¹ * (2 * b) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 6 / d := by field_simp; ring

theorem resid_raw (S : Big K b d κ) {R : ℝ} (hR : 1 ≤ R) (k m : Fin K) :
    (dataLaw K b d).real {x | ¬ (m ≠ k → dot (fun j => gv x m j - mkT x k (qv x m) j) (fun j => gv x m j - mkT x k (qv x m) j) ≤ R / κ)} ≤ 12 / R := by
  have hκ := S.κ1; have hd := S.d1; have hb := S.b1; have hK := S.K2
  have hR0 : 0 < R := by linarith
  by_cases hkm : m = k
  · have : {x : Pt K b → Raw d | ¬ (m ≠ k → dot (fun j => gv x m j - mkT x k (qv x m) j) (fun j => gv x m j - mkT x k (qv x m) j) ≤ R / κ)} = ∅ := by
      ext x; simp [hkm]
    rw [this, measureReal_empty]; positivity
  have mg : Measurable fun x : Pt K b → Raw d => fun j => gv x m j - mkT x k (qv x m) j := (measurable_gv m).sub (measurable_mkTqv k m)
  have mF : Measurable fun x : Pt K b → Raw d => dot (fun j => gv x m j - mkT x k (qv x m) j) (fun j => gv x m j - mkT x k (qv x m) j) :=
    NetPrice.measurable_dot₂ mg mg
  have key : ∫⁻ q, ENNReal.ofReal (dot (fun j => gv (raw q) m j - mkT (raw q) k (qv (raw q) m) j)
      (fun j => gv (raw q) m j - mkT (raw q) k (qv (raw q) m) j)) ∂rawN K b d ≤ ENNReal.ofReal (12 / κ) := by
    have mq : Measurable fun q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ) => ENNReal.ofReal (dot (fun j => gv (raw q) m j - mkT (raw q) k (qv (raw q) m) j)
      (fun j => gv (raw q) m j - mkT (raw q) k (qv (raw q) m) j)) := (mF.comp measurable_raw).ennreal_ofReal
    unfold rawN
    rw [lintegral_prod_symm' _ mq]
    have e : ∀ y' : Pt K b × Fin d → ℝ, ∫⁻ y : Ux K b d → ℝ, ENNReal.ofReal (dot (fun j => gv (raw (y, y')) m j - mkT (raw (y, y')) k (qv (raw (y, y')) m) j)
        (fun j => gv (raw (y, y')) m j - mkT (raw (y, y')) k (qv (raw (y, y')) m) j)) ∂gs (Ux K b d) ≤ ENNReal.ofReal (∑ p, 3 * d * wr k m y' p ^ 2) := by
      intro y'
      have e1 : ∀ y : Ux K b d → ℝ, dot (fun j => gv (raw (y, y')) m j - mkT (raw (y, y')) k (qv (raw (y, y')) m) j)
          (fun j => gv (raw (y, y')) m j - mkT (raw (y, y')) k (qv (raw (y, y')) m) j) = ∑ j, dot (xw (wr k m y') j) y ^ 2 := fun y =>
        Finset.sum_congr rfl fun j _ => by beta_reduce; rw [resid_eq]; ring
      simp only [e1]
      rw [lint_sum_sq _ fun j => (dot_xw_xw S.d1' _ _ j j).trans (ite_eq_left rfl)]
      exact ENNReal.ofReal_le_ofReal (Gx_self_le S _)
    refine (lintegral_mono e).trans ?_
    refine (lint_sum_le (gs (Pt K b × Fin d)) (F := fun p y => 3 * d * wr k m y p ^ 2) (fun p => ((measurable_wr k m p).pow_const 2).const_mul _)
      (fun p y => by positivity) (v := 6 / d) (by positivity) (wr_ms S hkm)).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [S.nd]
  have h := raw_markov mF (fun x => dot_self_nonneg _) (by positivity) (s := R / κ) (by positivity) key
  refine le_trans ?_ (h.trans (le_of_eq (by rw [div_div_div_cancel_right₀ (by positivity)])))
  have i0 : IsProbabilityMeasure (dataLaw K b d) := isProb_dataLaw
  exact measureReal_mono fun x hx hc => hx fun _ => hc

end Secret
