import CVNet.Reading.SignError
import CVNet.StatD
import CVNet.PooledReading.LinearError
import CVNet.PooledReading.SourceError
import CVNet.TraceMain
/-! # Foldwise reading: a first rate, and the statistical term -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

/-- The table of true deletion differences after leave-one-out centring. -/
noncomputable def ddot (I : Inst.{u} κ) (x : I.Ω) (i j : Pt κ.K I.b) : ℝ := center (I.cv.delTable x) i j

theorem bm_ddot (I : Inst.{u} κ) (i j : Pt κ.K I.b) : BM fun x : I.Ω => ddot I x i j :=
  I.cv.bm_center (cond_bdd κ I) i j

theorem am_ddot (I : Inst.{u} κ) (i j : Pt κ.K I.b) : AM I.law fun x : I.Ω => ddot I x i j := am_of_bm (bm_ddot I i j)

theorem am_Qc (I : Inst.{u} κ) : AM I.law fun x : I.Ω => Qform (ddot I x) :=
  am_of_bm (I.cv.bm_Qcenter (cond_bdd κ I))

theorem Qc_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ,
    ∫ x, |Qform (ddot I x) - I.cv.Cn I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε) := by
  have hK := κ.two_le_K
  obtain ⟨C₀, hC₀1, hS⟩ := stab_of_training.{u} κ hε
  obtain ⟨C₂, hC₂, hQ⟩ := Qdelta_L2.{u} κ.K hK κ.M
  have hC₀ : 0 ≤ C₀ := by linarith
  refine ⟨(4 * κ.K + 1) * C₀ + (C₂ + 1) / 2 * C₀, by positivity, fun I => ?_⟩
  have hM := (hS I).bdd
  have bQ : BM fun x : I.Ω => Qform (ddot I x) := I.cv.bm_Qcenter hM
  have hn : 0 < I.n := I.n_pos
  have hs0 : 0 < √(I.n) := Real.sqrt_pos.mpr hn
  have hs2 : √(I.n) ^ 2 = I.n := Real.sq_sqrt hn.le
  have h1 : ∫ x, |Qform (ddot I x) - Qform (I.cv.Delta I.P x)| ∂I.law
      ≤ (4 * κ.K + 1) * (C₀ * I.n ^ ε) / √(I.n) := I.cv.integral_Qcenter_sub I.P hK I.two_le_b (hS I)
  have h2 : ∫ x, |Qform (I.cv.Delta I.P x) - I.cv.Cn I.P| ∂I.law ≤ (C₂ + 1) / 2 * (C₀ * I.n ^ ε) / √(I.n) := by
    have h3 : ∫ x, (Qform (I.cv.Delta I.P x) - I.cv.Cn I.P) ^ 2 ∂I.law ≤ C₂ * (C₀ * I.n ^ ε) / I.n :=
      hQ I.b I.Z I.P I.cv (C₀ * I.n ^ ε) I.two_le_b (hS I)
    refine (integral_abs_le_of_sq ((I.cv.bm_QΔ I.P hM).sub (BM.const _)) hs0).trans ?_
    have h4 := mul_le_mul_of_nonneg_left h3 hs0.le
    have e0 : ∀ s n a : ℝ, 0 < s → s ^ 2 = n → s * (C₂ * a / n) = C₂ * (a / s) := by
      intro s n a hs h; rw [← h]; field_simp
    have e := e0 _ _ (C₀ * I.n ^ ε) hs0 hs2
    have h5 : 1 / √(I.n) ≤ C₀ * I.n ^ ε / √(I.n) := div_le_div_of_nonneg_right (hS I).one_le hs0.le
    have e' : (C₂ + 1) / 2 * (C₀ * I.n ^ ε) / √(I.n)
        = (C₂ * (C₀ * I.n ^ ε / √(I.n)) + C₀ * I.n ^ ε / √(I.n)) / 2 := by ring
    rw [e']
    linarith
  have b1 := (bQ.sub (I.cv.bm_QΔ I.P hM)).abs
  have b2 := ((I.cv.bm_QΔ I.P hM).sub (BM.const (I.cv.Cn I.P))).abs
  have h3 := integral_mono (μ := I.law) (bQ.sub (BM.const (I.cv.Cn I.P))).abs.integrable (b1.add b2).integrable
    fun x => abs_sub_le (Qform (ddot I x)) (Qform (I.cv.Delta I.P x)) (I.cv.Cn I.P)
  rw [integral_add b1.integrable b2.integrable] at h3
  refine h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [← wid_rate I ((4 * κ.K + 1) * C₀ + (C₂ + 1) / 2 * C₀) ε]
  change _ = _ / √(I.n)
  ring

theorem del_max : ∃ m : (I : Inst.{u} κ) → Unit → I.Ω → ℝ, Dom m (-1 / 2) ∧ (∀ I r x, 0 ≤ m I r x) ∧
    ∀ (I : Inst.{u} κ) (i j : Pt κ.K I.b) (x : I.Ω), |I.cv.delTable x i j| ≤ m I () x := by
  obtain ⟨m, hm, h0, hle⟩ := Dom.exists_max (F := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b) 2 1
    (fun I => CondsAux.card_le_two I)
    (X := fun I (_ : Unit) (p : Pt κ.K I.b × Pt κ.K I.b) x => I.cv.delTable x p.1 p.2)
    ((tbl_delTable_dom (κ := κ)).reindex fun I (q : Unit × (Pt κ.K I.b × Pt κ.K I.b)) => q.2)
  exact ⟨m, hm, h0, fun I i j x => hle I () (i, j) x⟩

theorem ddot_abs_le (I : Inst.{u} κ) {x : I.Ω} {m : ℝ} (h : ∀ i j, |I.cv.delTable x i j| ≤ m) (i j : Pt κ.K I.b) :
    |ddot I x i j| ≤ 2 * m :=
  center_abs_le I.two_le_b (fun u => I.cv.delTable x (i.1, u) j) (fun _ => h _ _) i.2

theorem err_max : ∃ m : (I : Inst.{u} κ) → FIx I → I.Ω → ℝ, Dom m (-1 / 2) ∧ (∀ I q x, 0 ≤ m I q x) ∧
    ∀ (I : Inst.{u} κ) (q : FIx I) (i j : Pt κ.K I.b) (x : I.Ω), j.2 ∈ q.a j.1 →
      |I.S.dfold κ.T x q.a i j - I.cv.delTable x i j| ≤ √((q.h : ℝ) / I.b) * m I q x := by
  classical
  have h : Dom (ι := fun I : Inst.{u} κ => FIx I × (Pt κ.K I.b × Pt κ.K I.b))
      (fun I q x => if q.2.1.1 ≠ q.2.2.1 ∧ q.2.2 ∈ srcPts q.1.a then
        (I.S.dfold κ.T x q.1.a q.2.1 q.2.2 - I.cv.delTable x q.2.1 q.2.2) / √((q.1.h : ℝ) / I.b) else 0) (-1 / 2) := by
    refine CondsAux.dom_of_cases (tbl_dtil_sub_dom (κ := κ)) ?_
    rintro I ⟨q, i, j⟩
    by_cases hc : i.1 ≠ j.1 ∧ j ∈ srcPts q.a
    · right
      refine ⟨⟨q.src, ⟨(i, j), hc⟩⟩, fun x => ?_⟩
      simp only [ite_eq_left hc]
      exact le_rfl
    · left
      intro x
      simp only [ite_eq_right hc]
  obtain ⟨m, hm, h0, hle⟩ := Dom.exists_max (F := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b) 2 1
    (fun I => CondsAux.card_le_two I)
    (X := fun I (q : FIx I) (p : Pt κ.K I.b × Pt κ.K I.b) x =>
      if p.1.1 ≠ p.2.1 ∧ p.2 ∈ srcPts q.a then
        (I.S.dfold κ.T x q.a p.1 p.2 - I.cv.delTable x p.1 p.2) / √((q.h : ℝ) / I.b) else 0) h
  refine ⟨m, hm, h0, fun I q i j x hj => ?_⟩
  have hs : 0 < √((q.h : ℝ) / I.b) := q.src.tbl_sqrt_ratio_pos
  by_cases hij : i.1 = j.1
  · have e : I.cv.delTable x i j = 0 := by unfold CVArray.delTable; exact ite_eq_left hij
    rw [dfold_same I x q.a hij, e, sub_zero, abs_zero]
    exact mul_nonneg hs.le (h0 I q x)
  · have h1 := hle I q (i, j) x
    simp only [ite_eq_left (show i.1 ≠ j.1 ∧ j ∈ srcPts q.a from ⟨hij, tbl_mem_srcPts.2 hj⟩)] at h1
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, mul_comm (m I q x)] at h1
    exact h1

/-- Sampled version of `Q(P_b d)`. -/
noncomputable def QAc (I : Inst.{u} κ) (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (x : I.Ω) : ℝ :=
  (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
    ∑ i ∈ a k, ∑ j ∈ a l, ddot I x (k, i) (l, j) * ddot I x (l, j) (k, i)

theorem am_QAc (I : Inst.{u} κ) (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) : AM I.law fun x : I.Ω => QAc I h a x := by
  unfold QAc
  refine AM.const_mul (AM.sum _ fun k _ => AM.sum _ fun l _ => ?_) _
  by_cases hkl : k = l
  · simp only [hkl, ite_true]; exact AM.const 0
  · simp only [hkl, ite_false]
    exact AM.sum _ fun i _ => AM.sum _ fun j _ => (am_ddot I _ _).mul (am_ddot I _ _)

theorem QAc_eq (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (a : Fin κ.K → Finset (Fin I.b)) (x : I.Ω) :
    QAc I h a x = ((κ.K : ℝ) * I.b)⁻¹ * (((I.b : ℝ) / h) ^ 2 * ∑ i ∈ srcPts a, ∑ j ∈ srcPts a,
      if i.1 = j.1 then 0 else ddot I x i j * ddot I x j i) := by
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hb0 : (I.b : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos (one_le_b_real I)).ne'
  have hK : (κ.K : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le two_pos κ.two_le_K).ne'
  have e : ∑ i ∈ srcPts a, ∑ j ∈ srcPts a, (if i.1 = j.1 then 0 else ddot I x i j * ddot I x j i)
      = ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
          ∑ i ∈ a k, ∑ j ∈ a l, ddot I x (k, i) (l, j) * ddot I x (l, j) (k, i) := by
    rw [sum_srcPts]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun i _ => sum_srcPts a (fun j => if k = j.1 then 0 else ddot I x (k, i) j * ddot I x j (k, i)),
      sum_comm]
    refine sum_congr rfl fun l _ => ?_
    by_cases hkl : k = l
    · simp [hkl]
    · simp [hkl]
  rw [e]
  have e2 : (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) = ((κ.K : ℝ) * I.b)⁻¹ * ((I.b : ℝ) / h) ^ 2 := by
    field_simp
  unfold QAc
  rw [e2, mul_assoc]

theorem design_pt (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) (x : I.Ω) {m : ℝ}
    (hm : ∀ i j, |I.cv.delTable x i j| ≤ m) :
    srcMean h (fun a => |QAc I h a x - Qform (ddot I x)|) ≤ 1 / √(h : ℝ) * (8 * (I.n * m ^ 2)) := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hK : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have hn : 0 < I.n := I.n_pos
  have hneq : I.n = (κ.K : ℝ) * I.b := rfl
  set s : ℝ := √(h : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hh0
  have hs2 : s ^ 2 = h := Real.sq_sqrt hh0.le
  have h0 := src_var (K := κ.K) (b := I.b) hh hb (fun i j => ddot I x i j * ddot I x j i)
  have hsq : srcMean h (fun a => (QAc I h a x - Qform (ddot I x)) ^ 2) ≤ (1 / s * (8 * (I.n * m ^ 2))) ^ 2 := by
    have e : ∀ a : Fin κ.K → Finset (Fin I.b), (QAc I h a x - Qform (ddot I x)) ^ 2
        = (((κ.K : ℝ) * I.b) ^ 2)⁻¹ * (((I.b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a,
            if i.1 = j.1 then 0 else ddot I x i j * ddot I x j i)
          - ∑ i, ∑ j, if i.1 = j.1 then 0 else ddot I x i j * ddot I x j i) ^ 2 := by
      intro a
      have hg : ∀ A B c t : ℝ, (c⁻¹ * (t * A) - B / c) ^ 2 = (c ^ 2)⁻¹ * (t * A - B) ^ 2 := by
        intro A B c t
        rw [div_eq_inv_mul, ← mul_sub, mul_pow, inv_pow]
      rw [QAc_eq I hh]
      exact hg _ _ _ _
    simp only [e]
    rw [srcMean_eq, avg_const_mul, ← srcMean_eq]
    have h1 : ∑ i : Pt κ.K I.b, ∑ j : Pt κ.K I.b, (if i.1 = j.1 then 0 else (ddot I x i j * ddot I x j i) ^ 2)
        ≤ I.n * (I.n * (4 * m ^ 2) ^ 2) := by
      refine (sum_le_sum (g := fun _ => I.n * (4 * m ^ 2) ^ 2) fun i _ => ?_).trans (le_of_eq ?_)
      · refine (sum_le_sum (g := fun _ => (4 * m ^ 2) ^ 2) fun j _ => ?_).trans (le_of_eq ?_)
        · split_ifs
          · positivity
          · have a1 := ddot_abs_le I hm i j
            have a2 := ddot_abs_le I hm j i
            rw [← sq_abs, abs_mul]
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            calc _ ≤ 2 * m * (2 * m) := mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1)
              _ = _ := by ring
        · rw [sum_const, card_univ, nsmul_eq_mul, CondsAux.card_pt]
      · rw [sum_const, card_univ, nsmul_eq_mul, CondsAux.card_pt]
    refine (mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
      (by positivity)).trans (le_of_eq ?_)
    rw [hneq, ← hs2]
    field_simp
    ring
  have h2 : srcMean h (fun a => |QAc I h a x - Qform (ddot I x)|)
      ≤ √(srcMean h fun a => (QAc I h a x - Qform (ddot I x)) ^ 2) :=
    dsg_avg_abs_le_sqrt (srcs κ.K I.b h) fun a => QAc I h a x - Qform (ddot I x)
  refine h2.trans ((Real.sqrt_le_sqrt hsq).trans (le_of_eq ?_))
  exact Real.sqrt_sq (by positivity)

theorem line_pt (I : Inst.{u} κ) (q : FIx I) (x : I.Ω) {m m' e : ℝ} (he : 0 ≤ e)
    (hm : ∀ i j, |I.cv.delTable x i j| ≤ m) (hm' : ∀ i j : Pt κ.K I.b, j.2 ∈ q.a j.1 → |I.S.dfold κ.T x q.a i j| ≤ m')
    (hd : ∀ i j : Pt κ.K I.b, j.2 ∈ q.a j.1 → |I.S.dfold κ.T x q.a i j - I.cv.delTable x i j| ≤ e) :
    |I.S.ChatFold κ.T q.h x q.a - QAc I q.h q.a x| ≤ e * (4 * (I.n * (m + m'))) := by
  have hh0 : (0 : ℝ) < q.h := by exact_mod_cast q.one_le
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hK : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have hm0 : 0 ≤ m := by
    have i₀ : Pt κ.K I.b := (⟨0, lt_of_lt_of_le two_pos κ.two_le_K⟩, ⟨0, lt_of_lt_of_le two_pos I.two_le_b⟩)
    exact (abs_nonneg _).trans (hm i₀ i₀)
  have hm0' : 0 ≤ m' := by
    have l₀ : Fin κ.K := ⟨0, lt_of_lt_of_le two_pos κ.two_le_K⟩
    obtain ⟨j, hj⟩ : (q.a l₀).Nonempty := card_pos.1 (by rw [q.card_a]; exact q.one_le)
    exact (abs_nonneg _).trans (hm' (l₀, j) (l₀, j) hj)
  have hc : ∀ i j : Pt κ.K I.b, j.2 ∈ q.a j.1 → |I.S.dcen κ.T x q.a i j - ddot I x i j| ≤ 2 * e := by
    intro i j hj
    have h1 := center_abs_le I.two_le_b
      (fun u => I.S.dfold κ.T x q.a (i.1, u) j - I.cv.delTable x (i.1, u) j) (fun u => hd (i.1, u) j hj) i.2
    refine (le_of_eq ?_).trans h1
    congr 1
    unfold GDSpec.dcen ddot center
    rw [sum_sub_distrib]
    ring
  have hterm : ∀ i j : Pt κ.K I.b, i.2 ∈ q.a i.1 → j.2 ∈ q.a j.1 →
      |I.S.dcen κ.T x q.a i j * I.S.dcen κ.T x q.a j i - ddot I x i j * ddot I x j i| ≤ e * (4 * (m + m')) := by
    intro i j hi hj
    have a1 := hc i j hj
    have a2 := hc j i hi
    have a3 : |I.S.dcen κ.T x q.a j i| ≤ 2 * m' :=
      center_abs_le I.two_le_b (fun u => I.S.dfold κ.T x q.a (j.1, u) i) (fun u => hm' (j.1, u) i hi) j.2
    have a4 := ddot_abs_le I hm i j
    have e1 : I.S.dcen κ.T x q.a i j * I.S.dcen κ.T x q.a j i - ddot I x i j * ddot I x j i
        = (I.S.dcen κ.T x q.a i j - ddot I x i j) * I.S.dcen κ.T x q.a j i
          + ddot I x i j * (I.S.dcen κ.T x q.a j i - ddot I x j i) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 2 * e * (2 * m') + 2 * m * (2 * e) :=
          add_le_add (mul_le_mul a1 a3 (abs_nonneg _) (by positivity)) (mul_le_mul a4 a2 (abs_nonneg _) (by positivity))
      _ = _ := by ring
  unfold GDSpec.ChatFold QAc
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← sum_sub_distrib]
  have hS : |∑ k : Fin κ.K, ((∑ l : Fin κ.K, if k = l then 0 else
        ∑ i ∈ q.a k, ∑ j ∈ q.a l, I.S.dcen κ.T x q.a (k, i) (l, j) * I.S.dcen κ.T x q.a (l, j) (k, i))
      - ∑ l : Fin κ.K, if k = l then 0 else ∑ i ∈ q.a k, ∑ j ∈ q.a l, ddot I x (k, i) (l, j) * ddot I x (l, j) (k, i))|
      ≤ κ.K * (κ.K * (q.h * (q.h * (e * (4 * (m + m')))))) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => κ.K * (q.h * (q.h * (e * (4 * (m + m')))))) fun k _ => ?_).trans (le_of_eq ?_)
    · rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g := fun _ => q.h * (q.h * (e * (4 * (m + m'))))) fun l _ => ?_).trans (le_of_eq ?_)
      · by_cases hkl : k = l
        · simp only [hkl, ite_true, sub_zero, abs_zero]; positivity
        · simp only [hkl, ite_false]
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_sum (g := fun _ => q.h * (e * (4 * (m + m')))) fun i hi => ?_).trans (le_of_eq ?_)
          · rw [← sum_sub_distrib]
            refine (abs_sum_le_sum_abs _ _).trans ?_
            refine (sum_le_sum (g := fun _ => e * (4 * (m + m'))) fun j hj => hterm (k, i) (l, j) hi hj).trans
              (le_of_eq ?_)
            rw [sum_const, nsmul_eq_mul, q.card_a l]
          · rw [sum_const, nsmul_eq_mul, q.card_a k]
      · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans (le_of_eq ?_)
  have hneq : I.n = (κ.K : ℝ) * I.b := rfl
  rw [hneq]
  field_simp

theorem base_core (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - Qform (ddot I x)| ∂I.law)
        ≤ C * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) := by
  classical
  obtain ⟨m, hm, hm0, hmle⟩ := del_max (κ := κ)
  obtain ⟨m', hm', hm0', hmle'⟩ := dfold_max (κ := κ)
  obtain ⟨e, he, he0, hele⟩ := err_max (κ := κ)
  have hF : Dom (ι := fun I : Inst.{u} κ => FIx I)
      (fun I q x => (√((q.h : ℝ) / I.b))⁻¹ * |I.S.ChatFold κ.T q.h x q.a - QAc I q.h q.a x|) 0 := by
    have h1 := (he.mul ((Dom.grp_n_dom (κ := κ) (ι := fun I => FIx I)).mul
      ((hm.reindex fun _ _ => ()).add hm'))).cexp (show (-1 / 2 : ℝ) + (1 + -1 / 2) = 0 by norm_num)
    refine (h1.grp_const_mul 4).of_le (fun I q x => by positivity) fun I q x => ?_
    have hr : 0 < √((q.h : ℝ) / I.b) := q.src.tbl_sqrt_ratio_pos
    have h2 := line_pt I q x (m := m I () x) (m' := m' I q x) (e := √((q.h : ℝ) / I.b) * e I q x)
      (mul_nonneg hr.le (he0 I q x)) (fun i j => hmle I i j x) (fun i j hj => hmle' I q i j x hj)
      (fun i j hj => hele I q i j x hj)
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hr.le)).trans (le_of_eq ?_)
    field_simp
  obtain ⟨C₁, hC₁0, hC₁⟩ := hF.moment 1 hε
  have hG : Dom (ι := fun I : Inst.{u} κ => {h : ℕ // 1 ≤ h ∧ h ≤ I.b})
      (fun I h x => √(h.1 : ℝ) * srcMean h.1 (fun a => |QAc I h.1 a x - Qform (ddot I x)|)) 0 := by
    have h1 := ((Dom.grp_n_dom (κ := κ) (ι := fun I : Inst.{u} κ => {h : ℕ // 1 ≤ h ∧ h ≤ I.b})).mul
      ((hm.reindex fun _ _ => ()).pow 2)).cexp (show (1 : ℝ) + ((2 : ℕ) : ℝ) * (-1 / 2) = 0 by norm_num)
    refine (h1.grp_const_mul 8).of_le (fun I h x => ?_) fun I h x => ?_
    · exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
    · have hs0 : 0 < √(h.1 : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h.2.1)
      have h2 := design_pt I h.2.1 h.2.2 x (fun i j => hmle I i j x)
      refine (mul_le_mul_of_nonneg_left h2 hs0.le).trans (le_of_eq ?_)
      field_simp
  obtain ⟨C₂, hC₂0, hC₂⟩ := hG.moment 1 hε
  refine ⟨C₁ + C₂, by positivity, fun I h hh hb => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hN : 0 ≤ I.n ^ ε := Real.rpow_nonneg hn.le _
  have hs0 : 0 < √(h : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hh)
  have e0 : I.n ^ (ε + ((1 : ℕ) : ℝ) * 0) = I.n ^ ε := by norm_num
  have h1 : ∀ a ∈ srcs κ.K I.b h, ∫ x, |I.S.ChatFold κ.T h x a - QAc I h a x| ∂I.law
      ≤ C₁ * I.n ^ ε * √((h : ℝ) / I.b) := by
    intro a ha
    let q : FIx I := ⟨h, a, hh, hb, mem_srcs.1 ha⟩
    have hr : 0 < √((h : ℝ) / I.b) := q.src.tbl_sqrt_ratio_pos
    have h2 := hC₁ I q
    have h3 : ∀ x : I.Ω, |(√((q.h : ℝ) / I.b))⁻¹ * (|I.S.ChatFold κ.T q.h x q.a - QAc I q.h q.a x|)| ^ 1
        = (√((h : ℝ) / I.b))⁻¹ * |I.S.ChatFold κ.T h x a - QAc I h a x| := fun x => by
      rw [pow_one, abs_of_nonneg (by positivity)]
    simp only [h3] at h2
    rw [integral_const_mul, e0, inv_mul_le_iff₀ hr] at h2
    exact h2.trans (le_of_eq (mul_comm _ _))
  have h2 : srcMean h (fun a => ∫ x, |QAc I h a x - Qform (ddot I x)| ∂I.law) ≤ C₂ * I.n ^ ε * (1 / √(h : ℝ)) := by
    have h3 := hC₂ I ⟨h, hh, hb⟩
    have h4 : ∀ x : I.Ω, |√(h : ℝ) * srcMean h (fun a => |QAc I h a x - Qform (ddot I x)|)| ^ 1
        = √(h : ℝ) * srcMean h (fun a => |QAc I h a x - Qform (ddot I x)|) := fun x => by
      rw [pow_one, abs_of_nonneg]
      exact mul_nonneg hs0.le (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
    simp only [h4] at h3
    rw [integral_const_mul, e0] at h3
    have h5 : srcMean h (fun a => ∫ x, |QAc I h a x - Qform (ddot I x)| ∂I.law)
        = ∫ x, srcMean h (fun a => |QAc I h a x - Qform (ddot I x)|) ∂I.law := by
      simp only [srcMean_eq]
      exact avg_integral _ _ fun a _ => (am_sub (am_QAc I h a) (am_Qc I)).abs.integrable
    rw [h5, mul_one_div, le_div_iff₀ hs0, mul_comm]
    exact h3
  calc srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - Qform (ddot I x)| ∂I.law)
      ≤ srcMean h (fun a => C₁ * I.n ^ ε * √((h : ℝ) / I.b) + ∫ x, |QAc I h a x - Qform (ddot I x)| ∂I.law) := by
        rw [srcMean_eq, srcMean_eq]
        refine avg_mono fun a ha => ?_
        have b1 := am_sub (am_ChatFold (⟨h, a, hh, hb, mem_srcs.1 ha⟩ : FIx I)) (am_QAc I h a)
        have b2 := am_sub (am_QAc I h a) (am_Qc I)
        have h3 := int_abs_add_le b1 b2
        simp only [sub_add_sub_cancel] at h3
        exact h3.trans (add_le_add (h1 a ha) le_rfl)
    _ = C₁ * I.n ^ ε * √((h : ℝ) / I.b) + srcMean h (fun a => ∫ x, |QAc I h a x - Qform (ddot I x)| ∂I.law) := by
        simp only [srcMean_eq]
        rw [avg_add, avg_const (srcs_nonempty hb)]
    _ ≤ C₁ * I.n ^ ε * √((h : ℝ) / I.b) + C₂ * I.n ^ ε * (1 / √(h : ℝ)) := add_le_add le_rfl h2
    _ ≤ (C₁ + C₂) * I.n ^ ε * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) := by
        have e1 : 0 ≤ C₂ * I.n ^ ε * √((h : ℝ) / I.b) := by positivity
        have e2 : 0 ≤ C₁ * I.n ^ ε * (1 / √(h : ℝ)) := by positivity
        nlinarith

end Reading
end CVNet
