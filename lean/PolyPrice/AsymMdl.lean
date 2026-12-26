import PolyPrice.AsymTab
import PolyPrice.AsymVar
import PolyPrice.TrainSet
import PolyPrice.SameD
/-! # The star-shaped pair: scores in sample coordinates -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {m r d b T : ℕ}

/-- `W^{hs} = b⁻¹ ∑_{a} B^{hs}_{(s+1,a)}`. -/
noncomputable def WZ (x : Pt (r + 1) b → Zp m r d) (i : Sl m r) : Fin d → ℝ :=
  fun j => (b : ℝ)⁻¹ * ∑ a, (x (i.2.succ, a)).1.2.1 i j

/-- `v^{hs}`. -/
noncomputable def VZ (x : Pt (r + 1) b → Zp m r d) (i : Sl m r) : Fin d → ℝ :=
  fun j => (b : ℝ)⁻¹ * ∑ a, ((x (0, a)).2.1 i.1 * ∏ s' ∈ univ.erase i.2, dot ((x (0, a)).1.1 (i.1, s')) (WZ x (i.1, s')))
    * (x (0, a)).1.1 i j

/-- Only the first slot is multiplied by `√(r+1)`. -/
noncomputable def sc0 (r : ℕ) (s : Fin r) : ℝ := if (s : ℕ) = 0 then √((r : ℝ) + 1) else 1

lemma prod_sc0 (hr : 1 ≤ r) : ∏ s : Fin r, sc0 r s = √((r : ℝ) + 1) := by
  rw [Finset.prod_eq_single (⟨0, hr⟩ : Fin r)]
  · unfold sc0; exact ite_eq_left rfl
  · intro s _ hs
    unfold sc0
    exact ite_eq_right fun h => hs (Fin.ext h)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Coefficients of `w` in fold `k`: only the central fold has them. -/
noncomputable def WU (k : Fin (r + 1)) (x : Pt (r + 1) b → Zp m r d) : Fs m r d :=
  fun i => if k = 0 then (fun j => sc0 r i.2 * WZ x i j) else 0

/-- Coefficients of `v` in fold `k`: the leaf fold `s + 1` has only slot `s`. -/
noncomputable def VU (k : Fin (r + 1)) (x : Pt (r + 1) b → Zp m r d) : Fs m r d :=
  fun i => if k = i.2.succ then (fun j => √((r : ℝ) + 1) * VZ x i j) else 0

/-- Score of the fold-`k` model at `ζ` before squashing and without `λ p_k`. -/
noncomputable def YU (tau : ℝ) (k : Fin (r + 1)) (x : Pt (r + 1) b → Zp m r d) (ζ : Zp m r d) : ℝ :=
  Yf tau (WU k x) (VU k x) ζ

lemma YU_zero (hr : 1 ≤ r) (tau : ℝ) (x : Pt (r + 1) b → Zp m r d) (ζ : Zp m r d) :
    YU tau 0 x ζ = (√(m : ℝ))⁻¹ * ∑ h, ζ.2.1 h * ∏ s, dot (WZ x (h, s)) (ζ.1.1 (h, s)) + tau * ζ.2.2.1 := by
  unfold YU Yf
  congr 1
  have h1 : ∀ h : Fin m, ζ.2.1 h * ∏ s, dot (WU 0 x (h, s)) (ζ.1.1 (h, s)) + ∑ s, dot (VU 0 x (h, s)) (ζ.1.2.2 (h, s))
      = √((r : ℝ) + 1) * (ζ.2.1 h * ∏ s, dot (WZ x (h, s)) (ζ.1.1 (h, s))) := by
    intro h
    have a1 : ∑ s, dot (VU 0 x (h, s)) (ζ.1.2.2 (h, s)) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      unfold VU
      rw [ite_eq_right (Fin.succ_ne_zero s).symm, dot_zero_left]
    have a2 : ∏ s, dot (WU 0 x (h, s)) (ζ.1.1 (h, s)) = √((r : ℝ) + 1) * ∏ s, dot (WZ x (h, s)) (ζ.1.1 (h, s)) := by
      rw [← prod_sc0 hr, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      unfold WU
      rw [ite_eq_left rfl, dot_smul_left]
    rw [a1, a2]; ring
  simp only [h1]
  rw [← Finset.mul_sum, ← mul_assoc, sq_aux]

lemma YU_succ (_hr : 1 ≤ r) (tau : ℝ) (x : Pt (r + 1) b → Zp m r d) (s : Fin r) (ζ : Zp m r d) :
    YU tau s.succ x ζ = (√(m : ℝ))⁻¹ * ∑ h, dot (VZ x (h, s)) (ζ.1.2.2 (h, s)) + tau * ζ.2.2.1 := by
  unfold YU Yf
  congr 1
  have h1 : ∀ h : Fin m, ζ.2.1 h * ∏ s', dot (WU s.succ x (h, s')) (ζ.1.1 (h, s'))
      + ∑ s', dot (VU s.succ x (h, s')) (ζ.1.2.2 (h, s')) = √((r : ℝ) + 1) * dot (VZ x (h, s)) (ζ.1.2.2 (h, s)) := by
    intro h
    have a1 : ∏ s', dot (WU s.succ x (h, s')) (ζ.1.1 (h, s')) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
      unfold WU
      rw [ite_eq_right (Fin.succ_ne_zero s), dot_zero_left]
    have a2 : ∑ s', dot (VU s.succ x (h, s')) (ζ.1.2.2 (h, s')) = √((r : ℝ) + 1) * dot (VZ x (h, s)) (ζ.1.2.2 (h, s)) := by
      rw [Finset.sum_eq_single s]
      · unfold VU; rw [ite_eq_left rfl, dot_smul_left]
      · intro s' _ hs'
        unfold VU
        rw [ite_eq_right fun e => hs' (Fin.succ_injective _ e).symm, dot_zero_left]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [a1, a2, mul_zero, zero_add]
  simp only [h1]
  rw [← Finset.mul_sum, ← mul_assoc, sq_aux]

lemma YU_YA (hr : 1 ≤ r) (tau : ℝ) (x : Pt (r + 1) b → Zc m r d T) (k : Fin (r + 1)) (z : Zc m r d T) :
    YU tau k (fun p => (x p).1) z.1 = YA x k z + tau * z.1.2.2.1 := by
  refine Fin.cases ?_ (fun s => ?_) k
  · rw [YU_zero hr, YA_zero]
    congr 2
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun s _ => dot_comm _ _
  · rw [YU_succ hr, YA_succ]
    congr 2
    exact Finset.sum_congr rfl fun h _ => dot_comm _ _

lemma WZ_congr {x x' : Pt (r + 1) b → Zp m r d} (i : Sl m r) (h : ∀ a, x (i.2.succ, a) = x' (i.2.succ, a)) :
    WZ x i = WZ x' i := by
  funext j; unfold WZ; simp only [h]

lemma YU_congr (tau : ℝ) (k : Fin (r + 1)) {x x' : Pt (r + 1) b → Zp m r d} (h : ∀ p, p.1 ≠ k → x p = x' p) :
    YU tau k x = YU tau k x' := by
  have h1 : WU k x = WU k x' := by
    funext i
    unfold WU
    by_cases hk : k = 0
    · rw [ite_eq_left hk, ite_eq_left hk]
      have := WZ_congr i fun a => h (i.2.succ, a) (by rw [hk]; exact Fin.succ_ne_zero _)
      rw [this]
    · rw [ite_eq_right hk, ite_eq_right hk]
  have h2 : VU k x = VU k x' := by
    funext i
    unfold VU
    by_cases hk : k = i.2.succ
    · rw [ite_eq_left hk, ite_eq_left hk]
      have e0 : ∀ a, x (0, a) = x' (0, a) := fun a => h (0, a) (by rw [hk]; exact (Fin.succ_ne_zero _).symm)
      have e1 : ∀ s' ∈ univ.erase i.2, WZ x (i.1, s') = WZ x' (i.1, s') := fun s' hs' =>
        WZ_congr (i.1, s') fun a => h (s'.succ, a) (by
          rw [hk]; exact fun e => (Finset.mem_erase.1 hs').1 (Fin.succ_injective _ e))
      have e2 : VZ x i = VZ x' i := by
        funext j
        unfold VZ
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [e0 a, Finset.prod_congr rfl fun s' hs' => by rw [e1 s' hs']]
      rw [e2]
    · rw [ite_eq_right hk, ite_eq_right hk]
  funext ζ; unfold YU; rw [h1, h2]

lemma tx_tk (lam : ℝ) (k : Fin (r + 1)) (x : Pt (r + 1) b → Zp m r d) :
    tx lam k x = lam * tk k fun a => (x a).2.2.2 := by
  unfold tx; rw [trainPts_empty]; rfl

lemma tx_congr (lam : ℝ) (k : Fin (r + 1)) {x x' : Pt (r + 1) b → Zp m r d} (h : ∀ p, p.1 ≠ k → x p = x' p) :
    tx lam k x = tx lam k x' := by
  rw [tx_tk, tx_tk]
  congr 1
  unfold tk
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  show (x a).2.2.2 = (x' a).2.2.2
  rw [h a (Finset.mem_filter.1 ha).2]

lemma measurable_WZ (i : Sl m r) : Measurable fun x : Pt (r + 1) b → Zp m r d => WZ x i := by
  unfold WZ
  refine Measurable.of_eval fun j => (Finset.measurable_fun_sum _ fun a _ => ?_).const_mul _
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply ((i.2.succ, a) : Pt (r + 1) b))))))

lemma measurable_VZ (i : Sl m r) : Measurable fun x : Pt (r + 1) b → Zp m r d => VZ x i := by
  have mA : ∀ (a : Pt (r + 1) b) (i : Sl m r), Measurable fun x : Pt (r + 1) b → Zp m r d => (x a).1.1 i := fun a i =>
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply a)))
  have mg : ∀ (a : Pt (r + 1) b) (h : Fin m), Measurable fun x : Pt (r + 1) b → Zp m r d => (x a).2.1 h := fun a h =>
    (measurable_pi_apply h).comp (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply a)))
  unfold VZ
  refine Measurable.of_eval fun j => (Finset.measurable_fun_sum _ fun a _ => ?_).const_mul _
  exact ((mg (0, a) i.1).mul (Finset.measurable_fun_prod _ fun s' _ => measurable_dot₂ (mA (0, a) _) (measurable_WZ _))).mul
    ((measurable_pi_apply j).comp (mA (0, a) i))

lemma measurable_WU (k : Fin (r + 1)) (i : Sl m r) : Measurable fun x : Pt (r + 1) b → Zp m r d => WU k x i := by
  unfold WU
  by_cases hk : k = 0
  · simp only [hk, ite_true]
    exact Measurable.of_eval fun j => ((measurable_pi_apply j).comp (measurable_WZ i)).const_mul _
  · simp only [hk, ite_false]; exact measurable_const

lemma measurable_VU (k : Fin (r + 1)) (i : Sl m r) : Measurable fun x : Pt (r + 1) b → Zp m r d => VU k x i := by
  unfold VU
  by_cases hk : k = i.2.succ
  · simp only [hk, ite_true]
    exact Measurable.of_eval fun j => ((measurable_pi_apply j).comp (measurable_VZ i)).const_mul _
  · simp only [hk, ite_false]; exact measurable_const

lemma measurable_YU (tau : ℝ) (k : Fin (r + 1)) :
    Measurable fun q : (Pt (r + 1) b → Zp m r d) × Zp m r d => YU tau k q.1 q.2 := by
  have mW : ∀ i, Measurable fun q : (Pt (r + 1) b → Zp m r d) × Zp m r d => WU k q.1 i := fun i =>
    (measurable_WU k i).comp measurable_fst
  have mV : ∀ i, Measurable fun q : (Pt (r + 1) b → Zp m r d) × Zp m r d => VU k q.1 i := fun i =>
    (measurable_VU k i).comp measurable_fst
  have mA : ∀ i, Measurable fun q : (Pt (r + 1) b → Zp m r d) × Zp m r d => q.2.1.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have mB : ∀ i, Measurable fun q : (Pt (r + 1) b → Zp m r d) × Zp m r d => q.2.1.2.2 i := fun i =>
    (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have mg : ∀ h, Measurable fun q : (Pt (r + 1) b → Zp m r d) × Zp m r d => q.2.2.1 h := fun h =>
    (measurable_pi_apply h).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have mx : Measurable fun q : (Pt (r + 1) b → Zp m r d) × Zp m r d => q.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have m5 : Measurable fun q : (Pt (r + 1) b → Zp m r d) × Zp m r d => ∑ h, (q.2.2.1 h * ∏ s, dot (WU k q.1 (h, s)) (q.2.1.1 (h, s))
      + ∑ s, dot (VU k q.1 (h, s)) (q.2.1.2.2 (h, s))) := Finset.measurable_fun_sum _ fun h _ =>
    ((mg h).mul (Finset.measurable_fun_prod _ fun s _ => measurable_dot₂ (mW _) (mA _))).add
      (Finset.measurable_fun_sum _ fun s _ => measurable_dot₂ (mV _) (mB _))
  exact (m5.const_mul _).add (mx.const_mul _)

/-- Sets the deleted points to zero. -/
noncomputable def dl (B : Finset (Pt (r + 1) b)) (x : Pt (r + 1) b → Zp m r d) (p : Pt (r + 1) b) : Zp m r d :=
  if p ∈ B then 0 else x p

lemma dl_empty (x : Pt (r + 1) b → Zp m r d) : dl ∅ x = x := by funext p; unfold dl; simp

lemma measurable_dl (B : Finset (Pt (r + 1) b)) : Measurable (dl B : (Pt (r + 1) b → Zp m r d) → _) := by
  refine Measurable.of_eval fun p => ?_
  unfold dl
  by_cases h : p ∈ B
  · simp only [h, ite_true]; exact measurable_const
  · simp only [h, ite_false]; exact measurable_pi_apply p

/-- The array of losses at step `T` as a function of the original samples only; deleted points
are set to zero (used only without deletions). -/
noncomputable def cvS (H tau lam : ℝ) (m r d b : ℕ) : CVArray (Zp m r d) (r + 1) b where
  φ x k B z := sq H (YU tau k (dl B x) z + tx lam k (dl B x))
  reads k B B' x x' h1 h2 := by
    have h : ∀ p, p.1 ≠ k → dl B x p = dl B' x' p := by
      intro p hp
      unfold dl
      by_cases hB : p ∈ B
      · rw [ite_eq_left hB, ite_eq_left ((h1 p hp).1 hB)]
      · rw [ite_eq_right hB, ite_eq_right fun h' => hB ((h1 p hp).2 h'), h2 p hp hB]
    funext z
    rw [YU_congr tau k h, tx_congr lam k h]
  meas k B := (measurable_sq H).comp (((measurable_YU tau k).comp
    (((measurable_dl B).comp measurable_fst).prodMk measurable_snd)).add ((measurable_tx lam k).comp ((measurable_dl B).comp measurable_fst)))

lemma phiS (H tau lam : ℝ) (x : Pt (r + 1) b → Zp m r d) (k : Fin (r + 1)) (ζ : Zp m r d) :
    (cvS H tau lam m r d b).φ x k ∅ ζ = sq H (YU tau k x ζ + tx lam k x) := by
  show sq H (YU tau k (dl ∅ x) ζ + tx lam k (dl ∅ x)) = _
  rw [dl_empty]

lemma bddS {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (x : Pt (r + 1) b → Zp m r d) (k : Fin (r + 1)) (B : Finset (Pt (r + 1) b))
    (ζ : Zp m r d) : |(cvS H tau lam m r d b).φ x k B ζ| ≤ H := abs_sq_le hH _

theorem phiA_cvS {M : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b) (hT : r ≤ T) (hM : T * r < M) (H tau lam : ℝ) (x : Pt (r + 1) b → Zc m r d T)
    (k : Fin (r + 1)) (z : Zc m r d T) :
    ((specA H tau lam m r d b M T).toCV T).φ x k ∅ z = (cvS H tau lam m r d b).φ (fun p => (x p).1) k ∅ z.1 := by
  rw [phiA_last hr hb hT hM, phiS, YU_YA (by omega) tau x k z, tx_tk]
  congr 1
  ring

variable {hd : Bool} {kap : ℝ}

lemma cw2_self (_hb : 1 ≤ b) : cw 2 b b = (b : ℝ)⁻¹ := by
  unfold cw
  rw [Lr_two, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg b)]

lemma WZ_smp (hb : 1 ≤ b) (f : Fl (r + 1) b m r b) (i : Sl m r) : WZ (smp hd kap f) i = Ws f.1 i := by
  funext j; unfold WZ Ws; rw [cw2_self hb]; rfl

lemma VZ_smp (hb : 1 ≤ b) (f : Fl (r + 1) b m r b) (i : Sl m r) : VZ (smp hd kap f) i = VS f i := by
  funext j; unfold VZ VS
  rw [cw2_self hb]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∏ s' ∈ univ.erase i.2, dot ((smp hd kap f (0, a)).1.1 (i.1, s')) (WZ (smp hd kap f) (i.1, s'))
      = ∏ s' ∈ univ.erase i.2, yS f.1 i.1 s' a := by
    refine Finset.prod_congr rfl fun s' _ => ?_
    rw [WZ_smp hb, dot_comm]; rfl
  rw [h1]; rfl

lemma YU_smp (hr : 1 ≤ r) (hb : 1 ≤ b) (tau lam kap : ℝ) (hd : Bool) (f : Fl (r + 1) b m r b) (p : Pt (r + 1) b) :
    YU tau p.1 (smp hd kap f) (smp hd kap f p) + lam * tk p.1 (rh kap f) = tabS hd tau lam kap f p := by
  unfold tabS
  congr 1
  obtain ⟨k, i⟩ := p
  refine Fin.cases ?_ (fun s => ?_) k
  · rw [TS_zero]
    show YU tau 0 (smp hd kap f) (smp hd kap f (0, i)) = _
    rw [YU_zero hr]
    simp only [WZ_smp hb]
    rfl
  · rw [TS_succ, lYs_succ]
    show YU tau s.succ (smp hd kap f) (smp hd kap f (s.succ, i)) = _
    rw [YU_succ hr]
    simp only [VZ_smp hb]
    cases hd <;> rfl

lemma sum_YU (hr : 1 ≤ r) (hb : 1 ≤ b) (tau lam : ℝ) (f : Fl (r + 1) b m r b) :
    ∑ p : Pt (r + 1) b, YU tau p.1 (smp hd kap f) (smp hd kap f p)
      = (((r + 1 : ℕ) : ℝ) * b) * (mn (tabS hd tau lam kap f) - tgt lam kap f) := by
  have hK : 2 ≤ r + 1 := by omega
  have hn := nr_pos hK hb
  have hK0 : (((r + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have e1 : ∀ p : Pt (r + 1) b, YU tau p.1 (smp hd kap f) (smp hd kap f p) = tabS hd tau lam kap f p - lam * tk p.1 (rh kap f) := by
    intro p
    rw [← YU_smp hr hb tau lam kap hd f p]; ring
  have e2 : ∑ p : Pt (r + 1) b, lam * tk p.1 (rh kap f) = (((r + 1 : ℕ) : ℝ) * b) * (lam * mn (rh kap f)) := by
    rw [← mean_tk hK hb, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
  simp only [e1]
  rw [Finset.sum_sub_distrib, e2]
  unfold tgt mn
  rw [mul_sub, mul_inv_cancel_left₀ hn.ne']

end
end PolyPrice.Asym
