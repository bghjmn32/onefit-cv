import PolyPrice.AsymMdl
import PolyPrice.TrainStat
/-! # The star-shaped pair: true variance, within-fold variance and mean risk -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Asym
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {m r d b : ℕ} {hd : Bool} {kap : ℝ}

lemma mo_WZ (i : Sl m r) (j : Fin d) : Mo (sampleLaw (r + 1) b (popP hd kap m r d)) fun x => WZ x i j :=
  (Mo.sum _ fun a => mo_xB (i.2.succ, a) i j).cmul _

lemma mo_VZ (i : Sl m r) (j : Fin d) : Mo (sampleLaw (r + 1) b (popP hd kap m r d)) fun x => VZ x i j :=
  (Mo.sum _ fun a => ((mo_xg (0, a) i.1).mul (Mo.prod _ fun _ => Mo.dotm (mo_xA (0, a) _) (mo_WZ _))).mul (mo_xA (0, a) i j)).cmul _

lemma mo_WU (k : Fin (r + 1)) (i : Sl m r) (j : Fin d) : Mo (sampleLaw (r + 1) b (popP hd kap m r d)) fun x => WU k x i j := by
  by_cases hk : k = 0
  · have e : (fun x : Pt (r + 1) b → Zp m r d => WU k x i j) = fun x => sc0 r i.2 * WZ x i j := by
      funext x; unfold WU; rw [ite_eq_left hk]
    rw [e]; exact (mo_WZ i j).cmul _
  · have e : (fun x : Pt (r + 1) b → Zp m r d => WU k x i j) = fun _ => 0 := by
      funext x; unfold WU; rw [ite_eq_right hk]; rfl
    rw [e]; exact Mo.const _

lemma mo_VU (k : Fin (r + 1)) (i : Sl m r) (j : Fin d) : Mo (sampleLaw (r + 1) b (popP hd kap m r d)) fun x => VU k x i j := by
  by_cases hk : k = i.2.succ
  · have e : (fun x : Pt (r + 1) b → Zp m r d => VU k x i j) = fun x => √((r : ℝ) + 1) * VZ x i j := by
      funext x; unfold VU; rw [ite_eq_left hk]
    rw [e]; exact (mo_VZ i j).cmul _
  · have e : (fun x : Pt (r + 1) b → Zp m r d => VU k x i j) = fun _ => 0 := by
      funext x; unfold VU; rw [ite_eq_right hk]; rfl
    rw [e]; exact Mo.const _

lemma mo_YU (tau : ℝ) (k : Fin (r + 1)) : Mo ((sampleLaw (r + 1) b (popP hd kap m r d)).prod (popP hd kap m r d))
    fun q => YU tau k q.1 q.2 :=
  mo_Yf tau (fun i j => (mo_WU k i j).fst) (fun i j => (mo_VU k i j).fst) (fun i j => (mo_zA i j).snd)
    (fun i j => (mo_zBe i j).snd) (fun h => (mo_zg h).snd) mo_zx.snd

lemma mo_plZ (h : Fin m) : Mo (sampleLaw (r + 1) b (popP hd kap m r d)) fun x => pl (WZ x) h :=
  Mo.prod _ fun s => Mo.dotm (mo_WZ (h, s)) (mo_WZ (h, s))
lemma mo_vlZ (i : Sl m r) : Mo (sampleLaw (r + 1) b (popP hd kap m r d)) fun x => dot (VZ x i) (VZ x i) :=
  Mo.dotm (mo_VZ i) (mo_VZ i)
lemma mo_plU (k : Fin (r + 1)) (h : Fin m) : Mo (sampleLaw (r + 1) b (popP hd kap m r d)) fun x => pl (WU k x) h :=
  Mo.prod _ fun s => Mo.dotm (mo_WU k (h, s)) (mo_WU k (h, s))
lemma mo_vlU (k : Fin (r + 1)) (i : Sl m r) : Mo (sampleLaw (r + 1) b (popP hd kap m r d)) fun x => dot (VU k x i) (VU k x i) :=
  Mo.dotm (mo_VU k i) (mo_VU k i)

lemma Ws_pj (f : Fl (r + 1) b m r d) (h : Fin m) (s : Fin r) : Ws f.1 (h, s) = wv (cw 2 b d) ((pj f).1.2.1 (h, s)) 0 := by
  funext j
  unfold Ws wv
  rw [sum_two fun a => (pj f).1.2.1 (h, s) a j]
  rfl

lemma len_xS (hr : 1 ≤ r) : ∃ C : ℝ, ∀ (m b : ℕ), 1 ≤ b → ∀ (hd : Bool) (kap : ℝ),
    (∀ h : Fin m, ∫ x, pl (WZ x) h ∂sampleLaw (r + 1) b (popP hd kap m r b) = 1 ∧
        ∫ x, pl (WZ x) h ^ 2 ∂sampleLaw (r + 1) b (popP hd kap m r b) ≤ C) ∧
      ∀ i : Sl m r, ∫ x, dot (VZ x i) (VZ x i) ∂sampleLaw (r + 1) b (popP hd kap m r b) = 1 ∧
        ∫ x, dot (VZ x i) (VZ x i) ^ 2 ∂sampleLaw (r + 1) b (popP hd kap m r b) ≤ C := by
  obtain ⟨C, hC⟩ := len_mom 2 r le_rfl hr
  refine ⟨C, fun m b hb hd kap => ⟨fun h => ?_, fun i => ?_⟩⟩
  · obtain ⟨h1, h2, -⟩ := hC m b b hb hb h 0
    obtain ⟨G, hG⟩ : ∃ G : Fl 2 b m r b → ℝ, G = fun f => ∏ s, dot (wv (cw 2 b b) (f.1.2.1 (h, s)) 0) (wv (cw 2 b b) (f.1.2.1 (h, s)) 0) :=
      ⟨_, rfl⟩
    have mG : Measurable G := by
      rw [hG]; exact Finset.measurable_fun_prod _ fun s _ => by unfold wv dot; fun_prop
    have eG : ∀ f : Fl (r + 1) b m r b, pl (WZ (smp hd kap f)) h = G (pj f) := by
      intro f
      rw [hG]
      unfold pl
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [WZ_smp hb, Ws_pj]
    have a1 : ∫ f, G f ∂flM 2 b m r b = 1 := by rw [hG]; exact h1
    have a2 : ∫ f, G f ^ 2 ∂flM 2 b m r b ≤ C := by rw [hG]; exact h2
    have e1 := mp_int (mp_smp (K := r + 1) (b := b) (m := m) (r := r) (d := b) hd kap) (mo_plZ h).aes
    have e2 := mp_int (mp_smp (K := r + 1) (b := b) (m := m) (r := r) (d := b) hd kap) ((mo_plZ h).pow 2).aes
    simp only [eG] at e1 e2
    have e3 := mp_int (mp_pj (b := b) (m := m) (d := b) hr) mG.aestronglyMeasurable
    have e4 := mp_int (mp_pj (b := b) (m := m) (d := b) hr) (F := fun f => G f ^ 2) (mG.pow_const 2).aestronglyMeasurable
    exact ⟨e1.symm.trans (e3.trans a1), (e2.symm.trans e4).trans_le a2⟩
  · obtain ⟨-, -, h3⟩ := hC m b b hb hb i.1 0
    obtain ⟨h1, h2⟩ := h3 i.2
    obtain ⟨G, hG⟩ : ∃ G : Fl 2 b m r b → ℝ, G = fun f => dot (vv f i.1 i.2 0) (vv f i.1 i.2 0) := ⟨_, rfl⟩
    have mG : Measurable G := by
      have q1 : ∀ (s : Fin r) (q : Pt 2 b), Measurable fun f : Fl 2 b m r b => yy f i.1 s 0 q := fun s q => by
        unfold yy wv dot; fun_prop
      have q2 : Measurable fun f : Fl 2 b m r b => vv f i.1 i.2 0 := Measurable.of_eval fun j => by
        unfold vv
        refine (Finset.measurable_fun_sum _ fun a _ => ?_).const_mul _
        exact ((by fun_prop : Measurable fun f : Fl 2 b m r b => f.2.1 i.1 a).mul
          (Finset.measurable_fun_prod _ fun s' _ => q1 s' a)).mul (by fun_prop)
      rw [hG]; exact measurable_dot₂ q2 q2
    have eG : ∀ f : Fl (r + 1) b m r b, dot (VZ (smp hd kap f) i) (VZ (smp hd kap f) i) = G (pj f) := by
      intro f
      rw [hG, VZ_smp hb, VS_pj]
    have a1 : ∫ f, G f ∂flM 2 b m r b = 1 := by rw [hG]; exact h1
    have a2 : ∫ f, G f ^ 2 ∂flM 2 b m r b ≤ C := by rw [hG]; exact h2
    have e1 := mp_int (mp_smp (K := r + 1) (b := b) (m := m) (r := r) (d := b) hd kap) (mo_vlZ i).aes
    have e2 := mp_int (mp_smp (K := r + 1) (b := b) (m := m) (r := r) (d := b) hd kap) ((mo_vlZ i).pow 2).aes
    simp only [eG] at e1 e2
    have e3 := mp_int (mp_pj (b := b) (m := m) (d := b) hr) mG.aestronglyMeasurable
    have e4 := mp_int (mp_pj (b := b) (m := m) (d := b) hr) (F := fun f => G f ^ 2) (mG.pow_const 2).aestronglyMeasurable
    exact ⟨e1.symm.trans (e3.trans a1), (e2.symm.trans e4).trans_le a2⟩

lemma pl_WU (hr : 1 ≤ r) (k : Fin (r + 1)) (x : Pt (r + 1) b → Zp m r d) (h : Fin m) :
    pl (WU k x) h = (if k = 0 then (r : ℝ) + 1 else 0) * pl (WZ x) h := by
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    unfold pl
    have e : ∀ s, dot (WU k x (h, s)) (WU k x (h, s)) = (sc0 r s * sc0 r s) * dot (WZ x (h, s)) (WZ x (h, s)) := by
      intro s; unfold WU; rw [ite_eq_left hk, dot_smul_left, dot_smul_right, mul_assoc]
    simp only [e]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_sc0 hr, Real.mul_self_sqrt (by positivity)]
  · rw [ite_eq_right hk, zero_mul]
    unfold pl
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hr⟩) ?_
    unfold WU; rw [ite_eq_right hk, dot_zero_left]

lemma vl_VU (k : Fin (r + 1)) (x : Pt (r + 1) b → Zp m r d) (i : Sl m r) :
    dot (VU k x i) (VU k x i) = (if k = i.2.succ then (r : ℝ) + 1 else 0) * dot (VZ x i) (VZ x i) := by
  unfold VU
  by_cases hk : k = i.2.succ
  · rw [ite_eq_left hk, ite_eq_left hk, dot_smul_left, dot_smul_right, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
  · rw [ite_eq_right hk, ite_eq_right hk, dot_zero_left, zero_mul]

lemma sum_ind (k : Fin (r + 1)) (c : ℝ) :
    ∑ _h : Fin m, (if k = 0 then c else 0) + ∑ i : Sl m r, (if k = i.2.succ then c else 0) = m * c := by
  rw [Fintype.sum_prod_type]
  refine Fin.cases ?_ (fun s => ?_) k
  · have e : ∀ s : Fin r, (if (0 : Fin (r + 1)) = s.succ then c else 0) = 0 := fun s => ite_eq_right (Fin.succ_ne_zero s).symm
    simp [e]
  · have e : ∀ s' : Fin r, (if s.succ = s'.succ then c else 0) = if s = s' then c else 0 := fun s' => by
      by_cases h : s = s'
      · rw [ite_eq_left h, ite_eq_left (by rw [h])]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (Fin.succ_injective _ h')]
    simp [Fin.succ_ne_zero]

theorem mdl_S (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (tau lam : ℝ), tau ^ 2 ≤ 1 → ∀ b : ℕ, 1 ≤ b →
    ∀ (hd : Bool) (kap : ℝ), kap ^ 2 ≤ 1 →
      Mdl (popP hd kap m r b) (YU (b := b) tau) (tx (K := r + 1) (b := b) lam) (C4 C lam m r) (2 * lam ^ 2) (1 + tau ^ 2) := by
  obtain ⟨C, hC⟩ := len_xS (r := r) hr
  refine ⟨((r : ℝ) + 1) ^ 2 * |C|, by positivity, fun m hm tau lam ht b hb hd kap hk => ?_⟩
  have hK : 2 ≤ r + 1 := by omega
  have hm4 := one_le_m4
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hCa := le_abs_self C
  obtain ⟨C', hC'⟩ : ∃ C', C' = ((r : ℝ) + 1) ^ 2 * |C| := ⟨_, rfl⟩
  have hC0 : 0 ≤ C' := by rw [hC']; positivity
  rw [← hC']
  have hp : 0 ≤ m4 ^ r := by positivity
  obtain ⟨hl1, hl2⟩ := hC m b hb hd kap
  have w1 : ∀ k h, ∫ x, pl (WU k x) h ∂sampleLaw (r + 1) b (popP hd kap m r b) = if k = 0 then (r : ℝ) + 1 else 0 := by
    intro k h
    simp only [pl_WU hr k]
    rw [integral_const_mul, (hl1 h).1, mul_one]
  have w2 : ∀ k h, ∫ x, pl (WU k x) h ^ 2 ∂sampleLaw (r + 1) b (popP hd kap m r b) ≤ C' := by
    intro k h
    simp only [pl_WU hr k, mul_pow]
    rw [integral_const_mul]
    have q := (hl1 h).2
    have q0 : 0 ≤ ∫ x, pl (WZ x) h ^ 2 ∂sampleLaw (r + 1) b (popP hd kap m r b) := integral_nonneg fun x => sq_nonneg _
    have q1 : (if k = 0 then (r : ℝ) + 1 else 0) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 := by split_ifs <;> [exact le_rfl; (rw [zero_pow (by norm_num)]; positivity)]
    rw [hC']
    exact mul_le_mul q1 (q.trans hCa) q0 (by positivity)
  have v1 : ∀ k (i : Sl m r), ∫ x, dot (VU k x i) (VU k x i) ∂sampleLaw (r + 1) b (popP hd kap m r b)
      = if k = i.2.succ then (r : ℝ) + 1 else 0 := by
    intro k i
    simp only [vl_VU k]
    rw [integral_const_mul, (hl2 i).1, mul_one]
  have v2 : ∀ k (i : Sl m r), ∫ x, dot (VU k x i) (VU k x i) ^ 2 ∂sampleLaw (r + 1) b (popP hd kap m r b) ≤ C' := by
    intro k i
    simp only [vl_VU k, mul_pow]
    rw [integral_const_mul]
    have q := (hl2 i).2
    have q0 : 0 ≤ ∫ x, dot (VZ x i) (VZ x i) ^ 2 ∂sampleLaw (r + 1) b (popP hd kap m r b) := integral_nonneg fun x => sq_nonneg _
    have q1 : (if k = i.2.succ then (r : ℝ) + 1 else 0) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 := by
      split_ifs <;> [exact le_rfl; (rw [zero_pow (by norm_num)]; positivity)]
    rw [hC']
    exact mul_le_mul q1 (q.trans hCa) q0 (by positivity)
  refine
    { mY := measurable_YU tau
      mt := measurable_tx lam
      oY := mo_YU tau
      oYx := fun k x => mo_Yf_z tau _ _
      ot := mo_tx hk lam
      loc := fun k x p ζ hp => YU_congr tau k fun q hq => Function.update_of_ne (fun e => hq (by rw [e, hp])) _ _
      sym := fun k x => Yf_sym hd kap tau _ _
      Y4 := fun k => ?_
      t4 := fun k => (tx_mom hK hb hk lam k).2.trans ?_
      t2 := fun k => (tx_mom hK hb hk lam k).1
      Y2 := fun k => ?_ }
  · have o4 := (mo_YU (hd := hd) (kap := kap) (m := m) (r := r) (d := b) (b := b) tau k).pow 4
    rw [integral_prod _ o4.int]
    have iB1 : Integrable (fun x : Pt (r + 1) b → Zp m r b => ∑ i, dot (VU k x i) (VU k x i) ^ 2) (sampleLaw (r + 1) b (popP hd kap m r b)) :=
      (Mo.sum _ fun i => (mo_vlU k i).pow 2).int
    have iB2 : Integrable (fun x : Pt (r + 1) b → Zp m r b => ∑ h, pl (WU k x) h ^ 2) (sampleLaw (r + 1) b (popP hd kap m r b)) :=
      (Mo.sum _ fun h => (mo_plU k h).pow 2).int
    have iB3 : Integrable (fun x : Pt (r + 1) b → Zp m r b => (m : ℝ) * r * ∑ i, dot (VU k x i) (VU k x i) ^ 2
        + m * m4 ^ r * ∑ h, pl (WU k x) h ^ 2) (sampleLaw (r + 1) b (popP hd kap m r b)) := (iB1.const_mul _).add (iB2.const_mul _)
    have iB4 : Integrable (fun x : Pt (r + 1) b → Zp m r b => (m : ℝ) * r * ∑ i, dot (VU k x i) (VU k x i) ^ 2
        + m * m4 ^ r * ∑ h, pl (WU k x) h ^ 2 + 1) (sampleLaw (r + 1) b (popP hd kap m r b)) := iB3.add (integrable_const _)
    refine (integral_mono o4.int.integral_prod_left (iB4.const_mul (3 * m4))
      fun x => int_Yf_four_le hm ht (WU k x) (VU k x)).trans ?_
    rw [integral_const_mul, integral_add iB3 (integrable_const _), integral_add (iB1.const_mul _) (iB2.const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => ((mo_vlU k i).pow 2).int,
      integral_finsetSum _ fun h _ => ((mo_plU k h).pow 2).int]
    simp only [integral_const, probReal_univ, one_smul]
    have s1 : ∑ i : Sl m r, ∫ x, dot (VU k x i) (VU k x i) ^ 2 ∂sampleLaw (r + 1) b (popP hd kap m r b) ≤ m * r * C' := by
      refine (Finset.sum_le_sum fun i _ => v2 k i).trans (le_of_eq ?_)
      simp
    have s2 : ∑ h : Fin m, ∫ x, pl (WU k x) h ^ 2 ∂sampleLaw (r + 1) b (popP hd kap m r b) ≤ m * C' := by
      refine (Finset.sum_le_sum fun h _ => w2 k h).trans (le_of_eq ?_)
      simp
    have s3 := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ m * r)
    have s4 := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ m * m4 ^ r)
    have s5 : 0 ≤ m4 * lam ^ 4 := by positivity
    unfold C4
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add s3 s4) le_rfl) (by positivity)).trans ?_
    linarith
  · unfold C4
    have : 0 ≤ 3 * m4 * ((m : ℝ) * r * (m * r * C') + m * m4 ^ r * (m * C') + 1) := by positivity
    linarith
  · have o2 := (mo_YU (hd := hd) (kap := kap) (m := m) (r := r) (d := b) (b := b) tau k).pow 2
    rw [integral_prod _ o2.int]
    have e : ∀ x : Pt (r + 1) b → Zp m r b, ∫ ζ, YU tau k x ζ ^ 2 ∂popP hd kap m r b
        = an m r ^ 2 * (∑ h, pl (WU k x) h + ∑ i, dot (VU k x i) (VU k x i)) + tau ^ 2 := fun x => int_Yf_two tau _ _
    simp only [e]
    have i1 : Integrable (fun x : Pt (r + 1) b → Zp m r b => ∑ h, pl (WU k x) h) (sampleLaw (r + 1) b (popP hd kap m r b)) :=
      (Mo.sum _ fun h => mo_plU k h).int
    have i2 : Integrable (fun x : Pt (r + 1) b → Zp m r b => ∑ i, dot (VU k x i) (VU k x i)) (sampleLaw (r + 1) b (popP hd kap m r b)) :=
      (Mo.sum _ fun i => mo_vlU k i).int
    have i3 : Integrable (fun x : Pt (r + 1) b → Zp m r b => ∑ h, pl (WU k x) h + ∑ i, dot (VU k x i) (VU k x i))
        (sampleLaw (r + 1) b (popP hd kap m r b)) := i1.add i2
    rw [integral_add (i3.const_mul _) (integrable_const _), integral_const_mul, integral_add i1 i2,
      integral_finsetSum _ fun h _ => (mo_plU k h).int, integral_finsetSum _ fun i _ => (mo_vlU k i).int]
    simp only [w1, v1, integral_const, probReal_univ, one_smul]
    rw [sum_ind, an_sq]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hr0 : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- The intended true variance of a population: `1 + τ² + r` for the hard one, `1 + τ²` for the
easy one. -/
noncomputable def sS (hd : Bool) (r : ℕ) (tau : ℝ) : ℝ := 1 + tau ^ 2 + if hd then (r : ℝ) else 0

theorem stat_S (hr : 1 ≤ r) {m : ℕ} (hm : 1 ≤ m) {tau : ℝ} (ht : tau ^ 2 ≤ 1) (lam : ℝ) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ b : ℕ, 1 ≤ b → ∀ (hd : Bool) (kap : ℝ), kap ^ 2 ≤ 1 → ∀ H : ℝ, 1 ≤ H →
      |(cvS H tau lam m r b b).s2 (popP hd kap m r b) - sS hd r tau| ≤ (sS hd r tau + 32 * ((r + 1 : ℕ) : ℝ) * C₄) / H ∧
      |(cvS H tau lam m r b b).Dn (popP hd kap m r b) - (1 + tau ^ 2)| ≤ (1 + tau ^ 2 + 32 * C₄) / H ∧
      Integrable (fun f => |(cvS H tau lam m r b b).Rbar (popP hd kap m r b) (smp hd kap f) - tgt lam kap f|) (flM (r + 1) b m r b) ∧
      √(((r + 1 : ℕ) : ℝ) * b) * ∫ f, |(cvS H tau lam m r b b).Rbar (popP hd kap m r b) (smp hd kap f)
          - tgt lam kap f| ∂flM (r + 1) b m r b ≤ (6 * lam ^ 2 + C₄) / H := by
  obtain ⟨C, hC0, hC⟩ := mdl_S (r := r) hr
  have hm4 := one_le_m4
  have hK : 2 ≤ r + 1 := by omega
  refine ⟨C4 C lam m r, by unfold C4; positivity, fun b hb hd kap hk H hH => ?_⟩
  have hH0 : 0 < H := by linarith
  have hn := nr_pos hK hb
  have M := hC m hm tau lam ht b hb hd kap hk
  have hφ := fun x k ζ => phiS (m := m) (r := r) (d := b) (b := b) H tau lam x k ζ
  have hM := fun x k B ζ => bddS (m := m) (r := r) (d := b) (b := b) hH0 tau lam x k B ζ
  have mpS := mp_smp (K := r + 1) (b := b) (m := m) (r := r) (d := b) hd kap
  have hV : (∫ x, (∑ p : Pt (r + 1) b, YU tau p.1 x (x p)) ^ 2 ∂sampleLaw (r + 1) b (popP hd kap m r b)) / (((r + 1 : ℕ) : ℝ) * b)
      = sS hd r tau := by
    rw [← mp_int mpS (M.U_L2.integrable_sq).aestronglyMeasurable]
    simp only [sum_YU hr hb tau lam]
    rw [← integral_div]
    have e : ∀ f : Fl (r + 1) b m r b, ((((r + 1 : ℕ) : ℝ) * b) * (mn (tabS hd tau lam kap f) - tgt lam kap f)) ^ 2 / (((r + 1 : ℕ) : ℝ) * b)
        = (((r + 1 : ℕ) : ℝ) * b) * (mn (tabS hd tau lam kap f) - tgt lam kap f) ^ 2 := fun f => by field_simp
    simp only [e]
    exact var_S hr hm hb le_rfl hd tau lam kap
  have h1 := M.s2_near hφ hM hH hK hb
  rw [hV] at h1
  have h2 := M.Dn_near hφ hM hH hK
  obtain ⟨i3, h3⟩ := M.Rbar_near hφ hM hH hK hb
  have e : ∀ f : Fl (r + 1) b m r b, (∑ k, tx lam k (smp hd kap f)) / ((r + 1 : ℕ) : ℝ) = tgt lam kap f := by
    intro f
    simp only [tx_smp]
    rw [← Finset.mul_sum]
    unfold tgt
    rw [← mean_tk hK hb]; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · have := (mpS.integrable_comp i3.aestronglyMeasurable).2 i3
    refine this.congr (ae_of_all _ fun f => ?_)
    simp only [Function.comp, e]
  · rw [← mp_int mpS i3.aestronglyMeasurable] at h3
    simp only [e] at h3
    refine h3.trans (le_of_eq ?_)
    ring

end
end PolyPrice.Asym
