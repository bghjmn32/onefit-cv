import Secret.RawRows
/-! # Raw data: held-out directions seen by the training folds -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret
variable {K b d κ : ℕ}

/-- Weights of `f_l`. -/
noncomputable def wf (K b d : ℕ) (l : Fin K) (p : Pt K b) : ℝ :=
  (if p.1 = l then (√((K : ℝ) * b))⁻¹ else 0) - √((K : ℝ) * b) / K * th K b d

theorem sum_blk_ite (m : Fin K) (c : ℝ) : ∑ p : Pt K b, (if p.1 = m then c else 0) = b * c := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fv_raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) (l : Fin K) (j : Fin d) : fv (raw q) l j = dot (xw (wf K b d l) j) q.1 := by
  rw [dot_xw]
  unfold wf fv total
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single l, Finset.mul_sum]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [← Finset.mul_sum]; ring

/-- Indicator weight of one example. -/
def we (p : Pt K b) (p' : Pt K b) : ℝ := if p' = p then 1 else 0

theorem x_raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) (p : Pt K b) (j : Fin d) : (raw q p).1 j = dot (xw (we p) j) q.1 := by
  rw [dot_xw]; simp [we]

section Cov
variable (S : Big K b d κ)
include S

theorem sum_wf (l : Fin K) : ∑ p, wf K b d l p = √((K : ℝ) * b) / K * (d * th K b d) := by
  have hb := S.b1; have hK := S.K2; have hd := S.d1
  have hn : 0 < (K : ℝ) * b := by positivity
  have hr : √((K : ℝ) * b) * √((K : ℝ) * b) = K * b := Real.mul_self_sqrt hn.le
  have hr0 : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn
  unfold wf
  rw [Finset.sum_sub_distrib, sum_blk_ite]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  unfold th
  have e1 : (b : ℝ) * (√((K : ℝ) * b))⁻¹ = √((K : ℝ) * b) / K := by
    rw [← div_eq_mul_inv, div_eq_div_iff hr0.ne' (by positivity)]; linarith
  rw [e1]
  have h3 : (K : ℝ) * b + d ≠ 0 := by positivity
  field_simp
  ring

theorem Gx_we_wf (l : Fin K) (p : Pt K b) (hp : p.1 ≠ l) : Gx d (we p) (wf K b d l) = 0 := by
  have hd := S.d1
  have h1 : ∑ p', we p p' = (1 : ℝ) := by simp [we]
  have h2 : ∑ p', we p p' * wf K b d l p' = wf K b d l p := by simp [we]
  unfold Gx
  rw [h1, h2, sum_wf S]
  unfold wf
  rw [ite_eq_right hp]
  field_simp
  ring

theorem Gx_we (p : Pt K b) : Gx d (we p) (we p) ≤ 2 ∧ 0 ≤ Gx d (we p) (we p) := by
  have hd := S.d1
  have h1 : ∑ p', we p p' = (1 : ℝ) := by simp [we]
  have h2 : ∑ p', we p p' * we p p' = (1 : ℝ) := by simp [we]
  unfold Gx
  rw [h1, h2]
  have h3 : 1 * 1 / (d : ℝ) ≤ 1 := by rw [one_mul]; exact (div_le_one (by linarith)).2 hd
  exact ⟨by linarith, by positivity⟩

theorem Gx_wf (l : Fin K) : Gx d (wf K b d l) (wf K b d l) ≤ 3 ∧ 0 ≤ Gx d (wf K b d l) (wf K b d l) := by
  have hb := S.b1; have hK := S.K2; have hd := S.d1
  have hn : 0 < (K : ℝ) * b := by positivity
  have hr : √((K : ℝ) * b) * √((K : ℝ) * b) = K * b := Real.mul_self_sqrt hn.le
  have hr0 : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn
  have hth : 0 < th K b d := by unfold th; positivity
  have t1 : (K : ℝ) * b * th K b d ≤ 1 := by
    unfold th; rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  have t2 : (d : ℝ) * th K b d ≤ 1 := by
    unfold th; rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  have hKi : (1 : ℝ) / K ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hK
  have h1 : ∑ p, wf K b d l p * wf K b d l p ≤ 2 := by
    have h2 : ∀ p, wf K b d l p * wf K b d l p ≤ 2 * (if p.1 = l then ((K : ℝ) * b)⁻¹ else 0) + 2 * (√((K : ℝ) * b) / K * th K b d) ^ 2 := by
      intro p
      unfold wf
      split_ifs
      · have : ((K : ℝ) * b)⁻¹ = (√((K : ℝ) * b))⁻¹ ^ 2 := by rw [inv_pow, sq, hr]
        rw [this]
        nlinarith [sq_nonneg ((√((K : ℝ) * b))⁻¹ + √((K : ℝ) * b) / K * th K b d)]
      · nlinarith [sq_nonneg (√((K : ℝ) * b) / K * th K b d)]
    refine (Finset.sum_le_sum fun p _ => h2 p).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_blk_ite]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have e1 : 2 * ((b : ℝ) * ((K : ℝ) * b)⁻¹) = 2 * (1 / K) := by field_simp
    have e2 : (K : ℝ) * b * (2 * (√((K : ℝ) * b) / K * th K b d) ^ 2) = 2 * (1 / K) ^ 2 * (K * b * th K b d) ^ 2 := by
      rw [mul_pow, div_pow, sq (√((K : ℝ) * b)), hr]; field_simp
    rw [e1, e2]
    have h3 : (K * b * th K b d) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) t1
    have h4 : (1 / (K : ℝ)) ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (by positivity) hKi 2
      norm_num at this ⊢; linarith
    nlinarith [sq_nonneg (1 / (K : ℝ))]
  have h5 : (√((K : ℝ) * b) / K * (d * th K b d)) * (√((K : ℝ) * b) / K * (d * th K b d)) / d ≤ 1 := by
    have e3 : (√((K : ℝ) * b) / K * (d * th K b d)) * (√((K : ℝ) * b) / K * (d * th K b d)) / d
        = (1 / K) ^ 2 * (K * b * th K b d) * (d * th K b d) := by
      rw [show (√((K : ℝ) * b) / K * (d * th K b d)) * (√((K : ℝ) * b) / K * (d * th K b d)) / d
        = (√((K : ℝ) * b) * √((K : ℝ) * b)) * (1 / K) ^ 2 * (d * th K b d) * (d * th K b d) / d by ring, hr]
      field_simp
    rw [e3]
    have h6 : (1 / (K : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    exact (mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (by positivity) h6).trans t1)).trans t2
  unfold Gx
  rw [sum_wf S]
  refine ⟨by linarith, add_nonneg (div_nonneg (mul_self_nonneg _) (by linarith)) (Finset.sum_nonneg fun p _ => mul_self_nonneg _)⟩

end Cov

/-- Weights of `M_l f_l` on the second vectors, a function of the first vectors. -/
noncomputable def wh (l : Fin K) (y : Ux K b d → ℝ) (p : Pt K b) : ℝ :=
  if p.1 = l then 0 else (((K : ℝ) - 1) * b)⁻¹ * ∑ j, dot (xw (we p) j) y * dot (xw (wf K b d l) j) y

theorem mk_raw (q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ)) (l : Fin K) (j : Fin d) :
    mk (raw q) l (fv (raw q) l) j = dot (yw (wh l q.1) j) q.2 := by
  rw [dot_yw]
  unfold mk wh
  rw [trainPts_eq, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.1 = l
  · simp [h]
  · rw [ite_eq_left h, ite_eq_right h]
    have h1 : dot (raw q p).1 (fv (raw q) l) = ∑ j, dot (xw (we p) j) q.1 * dot (xw (wf K b d l) j) q.1 :=
      Finset.sum_congr rfl fun j _ => by rw [x_raw, fv_raw]
    rw [h1, mul_assoc]
    rfl

theorem measurable_wh (l : Fin K) (p : Pt K b) : Measurable fun y : Ux K b d → ℝ => wh l y p := by
  unfold wh
  split_ifs
  · exact measurable_const
  · fun_prop

theorem measurable_fv (l : Fin K) : Measurable fun x : Pt K b → Raw d => fv x l := by unfold fv total; fun_prop

theorem measurable_mkfv (l : Fin K) : Measurable fun x : Pt K b → Raw d => mk x l (fv x l) := by
  refine Measurable.of_eval fun j => ?_
  unfold mk
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun s _ => ?_) _
  exact (NetPrice.measurable_dot₂ (by fun_prop) (measurable_fv l)).mul (by fun_prop)

theorem held_raw (S : Big K b d κ) {R : ℝ} (hR : 1 ≤ R) (l : Fin K) :
    (dataLaw K b d).real {x | ¬ dot (mk x l (fv x l)) (mk x l (fv x l)) ≤ R * κ * d} ≤ 12 / R := by
  have hκ := S.κ1; have hd := S.d1; have hb := S.b1; have hK := S.K2
  have hR0 : 0 < R := by linarith
  have hL : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  have mF : Measurable fun x : Pt K b → Raw d => dot (mk x l (fv x l)) (mk x l (fv x l)) :=
    NetPrice.measurable_dot₂ (measurable_mkfv l) (measurable_mkfv l)
  have key : ∫⁻ q, ENNReal.ofReal (dot (mk (raw q) l (fv (raw q) l)) (mk (raw q) l (fv (raw q) l))) ∂rawN K b d
      ≤ ENNReal.ofReal (12 * κ * d) := by
    have mq : Measurable fun q : (Ux K b d → ℝ) × (Pt K b × Fin d → ℝ) =>
        ENNReal.ofReal (dot (mk (raw q) l (fv (raw q) l)) (mk (raw q) l (fv (raw q) l))) := (mF.comp measurable_raw).ennreal_ofReal
    unfold rawN
    rw [lintegral_prod _ mq.aemeasurable]
    have e : ∀ y : Ux K b d → ℝ, ∫⁻ y' : Pt K b × Fin d → ℝ, ENNReal.ofReal (dot (mk (raw (y, y')) l (fv (raw (y, y')) l)) (mk (raw (y, y')) l (fv (raw (y, y')) l)))
        ∂gs (Pt K b × Fin d) = ENNReal.ofReal (∑ p, d * (wh l y p) ^ 2) := by
      intro y
      have e1 : ∀ y' : Pt K b × Fin d → ℝ, dot (mk (raw (y, y')) l (fv (raw (y, y')) l)) (mk (raw (y, y')) l (fv (raw (y, y')) l))
          = ∑ j, dot (yw (wh l y) j) y' ^ 2 := fun y' =>
        Finset.sum_congr rfl fun j _ => by rw [mk_raw]; ring
      simp only [e1]
      rw [lint_sum_sq _ fun j => (dot_yw_yw _ _ j j).trans (ite_eq_left rfl), Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [e]
    refine (lint_sum_le (gs (Ux K b d)) (F := fun p y => d * (wh l y p) ^ 2) (fun p => ((measurable_wh l p).pow_const 2).const_mul _)
      (fun p y => by positivity) (v := 6 * (κ : ℝ) ^ 2) (by positivity) fun p => ?_).trans ?_
    · by_cases h : p.1 = l
      · have h0 : ∀ y : Ux K b d → ℝ, (d : ℝ) * (wh l y p) ^ 2 = 0 := fun y => by unfold wh; rw [ite_eq_left h]; ring
        simp only [h0, ENNReal.ofReal_zero, lintegral_zero]
        exact zero_le
      · have h0 : ∀ y : Ux K b d → ℝ, (d : ℝ) * (wh l y p) ^ 2
            = d * (((K : ℝ) - 1) * b)⁻¹ ^ 2 * (∑ j, dot (xw (we p) j) y * dot (xw (wf K b d l) j) y - 0) ^ 2 := fun y => by
          unfold wh; rw [ite_eq_right h]; ring
        simp only [h0]
        rw [lint_cmul _ (by fun_prop) (by positivity),
          lint_rows _ _ (dot_xw_xw S.d1' _ _) (dot_xw_xw S.d1' _ _) (dot_xw_xw S.d1' _ _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Gx_we_wf S l p h]
        obtain ⟨a1, a2⟩ := Gx_we S p
        obtain ⟨c1, c2⟩ := Gx_wf S l
        have h7 : Gx d (we p) (we p) * Gx d (wf K b d l) (wf K b d l) ≤ 6 := by nlinarith
        have e4 : (d : ℝ) * (((K : ℝ) - 1) * b)⁻¹ ^ 2 * (d * 6) = 6 * (κ : ℝ) ^ 2 := by
          have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
          have hb1 : (b : ℝ) ≠ 0 := by linarith
          rw [S.hd]; field_simp
        rw [← e4]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
    · refine ENNReal.ofReal_le_ofReal ?_
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      nlinarith [S.nd]
  have h := raw_markov mF (fun x => dot_self_nonneg _) (by positivity) (s := R * κ * d) (by positivity) key
  refine h.trans (le_of_eq ?_)
  field_simp

end Secret
