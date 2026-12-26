import PolyPrice.TrainMdl
import PolyPrice.TrainAbs2
import PolyPrice.Len
/-! # True variance, within-fold variance and mean risk of the two populations -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet PolyPrice

section
variable {m r d K b : ℕ} {hd : Bool} {kap : ℝ}

lemma mo_xA (a : Pt K b) (i : Sl m r) (j : Fin d) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => (x a).1.1 i j :=
  (mo_zA i j).pi a
lemma mo_xB (a : Pt K b) (i : Sl m r) (j : Fin d) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => (x a).1.2.1 i j :=
  (mo_zB i j).pi a
lemma mo_xg (a : Pt K b) (h : Fin m) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => (x a).2.1 h := (mo_zg h).pi a
lemma mo_xr (hk : kap ^ 2 ≤ 1) (a : Pt K b) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => (x a).2.2.2 :=
  (mo_zr hk).pi a

lemma mo_Wx (k : Fin K) (i : Sl m r) (j : Fin d) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => Wx k x i j :=
  (Mo.sum _ fun a => mo_xB a i j).cmul _
lemma mo_Vx (k : Fin K) (i : Sl m r) (j : Fin d) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => Vx k x i j :=
  (Mo.sum _ fun a => ((mo_xg a i.1).mul (Mo.prod _ fun _ => Mo.dotm (mo_xA a _) (mo_Wx k _))).mul (mo_xA a i j)).cmul _
lemma mo_tx (hk : kap ^ 2 ≤ 1) (lam : ℝ) (k : Fin K) : Mo (sampleLaw K b (popP hd kap m r d)) (tx lam k) :=
  ((Mo.sum _ fun a => mo_xr hk a).cmul _).cmul _

lemma mo_Yx (tau : ℝ) (k : Fin K) : Mo ((sampleLaw K b (popP hd kap m r d)).prod (popP hd kap m r d))
    fun q => Yx tau k q.1 q.2 :=
  mo_Yf tau (fun i j => (mo_Wx k i j).fst) (fun i j => (mo_Vx k i j).fst) (fun i j => (mo_zA i j).snd)
    (fun i j => (mo_zBe i j).snd) (fun h => (mo_zg h).snd) mo_zx.snd

lemma mp_smp (hd : Bool) (kap : ℝ) : MeasurePreserving (smp hd kap) (flM K b m r d) (sampleLaw K b (popP hd kap m r d)) :=
  ⟨measurable_smp hd kap, map_smp hd kap⟩

lemma Wx_smp (hcw : cw K b d = (Lr K b)⁻¹) (f : Fl K b m r d) (k : Fin K) : Wx k (smp hd kap f) = wk f k :=
  wS_smp hcw hd kap f k
lemma Vx_smp (hcw : cw K b d = (Lr K b)⁻¹) (f : Fl K b m r d) (k : Fin K) : Vx k (smp hd kap f) = vk f k :=
  vS_smp hcw hd kap f k
lemma tx_smp (lam : ℝ) (f : Fl K b m r d) (k : Fin K) : tx lam k (smp hd kap f) = lam * tk k (rh kap f) := by
  unfold tx; rw [pS_smp]

lemma mo_pl (k : Fin K) (h : Fin m) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => pl (Wx k x) h :=
  Mo.prod _ fun s => Mo.dotm (mo_Wx k (h, s)) (mo_Wx k (h, s))
lemma mo_vl (k : Fin K) (i : Sl m r) : Mo (sampleLaw K b (popP hd kap m r d)) fun x => dot (Vx k x i) (Vx k x i) :=
  Mo.dotm (mo_Vx k i) (mo_Vx k i)

lemma len_x (hK : 2 ≤ K) (hr : 1 ≤ r) : ∃ C : ℝ, ∀ (m b d : ℕ), 1 ≤ b → 1 ≤ d → cw K b d = (Lr K b)⁻¹ → ∀ (hd : Bool) (kap : ℝ)
    (k : Fin K), (∀ h : Fin m, ∫ x, pl (Wx k x) h ∂sampleLaw K b (popP hd kap m r d) = 1 ∧
        ∫ x, pl (Wx k x) h ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ C) ∧
      ∀ i : Sl m r, ∫ x, dot (Vx k x i) (Vx k x i) ∂sampleLaw K b (popP hd kap m r d) = 1 ∧
        ∫ x, dot (Vx k x i) (Vx k x i) ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ C := by
  obtain ⟨C, hC⟩ := len_mom K r hK hr
  refine ⟨C, fun m b d hb hd0 hcw hd kap k => ⟨fun h => ?_, fun i => ?_⟩⟩
  · obtain ⟨h1, h2, -⟩ := hC m b d hb hd0 h k
    have e1 := mp_int (mp_smp (K := K) (b := b) (m := m) (r := r) (d := d) hd kap) (mo_pl k h).aes
    have e2 := mp_int (mp_smp (K := K) (b := b) (m := m) (r := r) (d := d) hd kap) ((mo_pl k h).pow 2).aes
    simp only [Wx_smp hcw] at e1 e2
    exact ⟨e1.symm.trans h1, e2.symm.trans_le h2⟩
  · obtain ⟨-, -, h3⟩ := hC m b d hb hd0 i.1 k
    obtain ⟨h1, h2⟩ := h3 i.2
    have e1 := mp_int (mp_smp (K := K) (b := b) (m := m) (r := r) (d := d) hd kap) (mo_vl k i).aes
    have e2 := mp_int (mp_smp (K := K) (b := b) (m := m) (r := r) (d := d) hd kap) ((mo_vl k i).pow 2).aes
    simp only [Vx_smp hcw] at e1 e2
    exact ⟨e1.symm.trans h1, e2.symm.trans_le h2⟩

lemma mp_rhoV (hd : Bool) (hk : kap ^ 2 ≤ 1) : MeasurePreserving (fun (x : Pt K b → Zp m r d) a => (x a).2.2.2)
    (sampleLaw K b (popP hd kap m r d)) (gs (Pt K b)) :=
  measurePreserving_pi (fun _ => popP hd kap m r d) (fun _ => gaussianReal 0 1) fun _ => mp_rho hd hk

/-- Coefficients of `λ p_k` as a linear form in the label vector. -/
noncomputable def ut (lam : ℝ) (k : Fin K) (a : Pt K b) : ℝ := lam * (Lr K b)⁻¹ * if a.1 ≠ k then 1 else 0

lemma tx_dot (lam : ℝ) (k : Fin K) (x : Pt K b → Zp m r d) : tx lam k x = dot (ut lam k) fun a => (x a).2.2.2 := by
  unfold tx pS ut NetPrice.dot
  rw [trainPts_empty, Finset.sum_filter, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a.1 = k <;> simp [h]

lemma ut_sq (hK : 2 ≤ K) (hb : 1 ≤ b) (lam : ℝ) (k : Fin K) : dot (ut (b := b) lam k) (ut lam k) = lam ^ 2 / Lr K b := by
  have hL := Lr_pos hK hb
  have e : ∀ a : Pt K b, ut lam k a * ut lam k a = lam ^ 2 * ((Lr K b)⁻¹) ^ 2 * if a.1 ≠ k then 1 else 0 := by
    intro a; unfold ut; split_ifs <;> ring
  unfold NetPrice.dot
  simp only [e]
  rw [← Finset.mul_sum, ← Finset.sum_filter, card_off hK]
  field_simp

lemma tx_mom (hK : 2 ≤ K) (hb : 1 ≤ b) (hk : kap ^ 2 ≤ 1) (lam : ℝ) (k : Fin K) :
    ((K : ℝ) * b) * ∫ x, tx lam k x ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ 2 * lam ^ 2 ∧
      ∫ x, tx lam k x ^ 4 ∂sampleLaw K b (popP hd kap m r d) ≤ m4 * lam ^ 4 := by
  have hL := Lr_pos hK hb
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hL1 : 1 ≤ Lr K b := by unfold Lr; nlinarith
  have hm4 := one_le_m4
  have e1 := mp_int (mp_rhoV (m := m) (r := r) (d := d) (K := K) (b := b) hd hk) ((mo_dot (ut lam k)).pow 2).aes
  have e2 := mp_int (mp_rhoV (m := m) (r := r) (d := d) (K := K) (b := b) hd hk) ((mo_dot (ut lam k)).pow 4).aes
  simp only [← tx_dot] at e1 e2
  rw [integral_dot_sq, ut_sq hK hb] at e1
  rw [integral_dot_four, ut_sq hK hb] at e2
  constructor
  · rw [e1, ← mul_div_assoc, div_le_iff₀ hL]
    unfold Lr
    nlinarith [sq_nonneg lam, mul_nonneg (sq_nonneg lam) (by linarith : (0 : ℝ) ≤ b),
      mul_nonneg (mul_nonneg (sq_nonneg lam) (by linarith : (0 : ℝ) ≤ b)) (by linarith : (0 : ℝ) ≤ (K : ℝ) - 2)]
  · rw [e2]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h1 : lam ^ 2 / Lr K b ≤ lam ^ 2 := div_le_self (sq_nonneg _) hL1
    calc (lam ^ 2 / Lr K b) ^ 2 ≤ (lam ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = lam ^ 4 := by ring

/-- Fourth-moment constant. -/
noncomputable def C4 (C lam : ℝ) (m r : ℕ) : ℝ :=
  3 * m4 * ((m : ℝ) * r * (m * r * C) + m * m4 ^ r * (m * C) + 1) + m4 * lam ^ 4

theorem mdl_pop (hK : 2 ≤ K) (hr : 1 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (tau lam : ℝ), tau ^ 2 ≤ 1 → ∀ (b d : ℕ),
    1 ≤ b → 1 ≤ d → cw K b d = (Lr K b)⁻¹ → ∀ (hd : Bool) (kap : ℝ), kap ^ 2 ≤ 1 →
      Mdl (popP hd kap m r d) (Yx (K := K) (b := b) tau) (tx lam) (C4 C lam m r) (2 * lam ^ 2) (1 + tau ^ 2) := by
  obtain ⟨C, hC⟩ := len_x (K := K) (r := r) hK hr
  refine ⟨|C|, abs_nonneg C, fun m hm tau lam ht b d hb hd0 hcw hd kap hk => ?_⟩
  have hm4 := one_le_m4
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hCa := le_abs_self C
  have hC0 := abs_nonneg C
  have hp : 0 ≤ m4 ^ r := by positivity
  have hx : 0 ≤ (m : ℝ) * r * (m * r * |C|) + m * m4 ^ r * (m * |C|) + 1 := by positivity
  have hl := hC m b d hb hd0 hcw hd kap
  refine
    { mY := measurable_Yx tau
      mt := measurable_tx lam
      oY := mo_Yx tau
      oYx := fun k x => mo_Yf_z tau _ _
      ot := mo_tx hk lam
      loc := loc_Yx tau
      sym := fun k x => Yf_sym hd kap tau _ _
      Y4 := fun k => ?_
      t4 := fun k => (tx_mom hK hb hk lam k).2.trans ?_
      t2 := fun k => (tx_mom hK hb hk lam k).1
      Y2 := fun k => ?_ }
  · have o4 := (mo_Yx (hd := hd) (kap := kap) (m := m) (r := r) (d := d) (K := K) (b := b) tau k).pow 4
    rw [integral_prod _ o4.int]
    have iB1 : Integrable (fun x : Pt K b → Zp m r d => ∑ i, dot (Vx k x i) (Vx k x i) ^ 2) (sampleLaw K b (popP hd kap m r d)) :=
      (Mo.sum _ fun i => (mo_vl k i).pow 2).int
    have iB2 : Integrable (fun x : Pt K b → Zp m r d => ∑ h, pl (Wx k x) h ^ 2) (sampleLaw K b (popP hd kap m r d)) :=
      (Mo.sum _ fun h => (mo_pl k h).pow 2).int
    have iB3 : Integrable (fun x : Pt K b → Zp m r d => (m : ℝ) * r * ∑ i, dot (Vx k x i) (Vx k x i) ^ 2
        + m * m4 ^ r * ∑ h, pl (Wx k x) h ^ 2) (sampleLaw K b (popP hd kap m r d)) := (iB1.const_mul _).add (iB2.const_mul _)
    have iB4 : Integrable (fun x : Pt K b → Zp m r d => (m : ℝ) * r * ∑ i, dot (Vx k x i) (Vx k x i) ^ 2
        + m * m4 ^ r * ∑ h, pl (Wx k x) h ^ 2 + 1) (sampleLaw K b (popP hd kap m r d)) := iB3.add (integrable_const _)
    refine (integral_mono o4.int.integral_prod_left (iB4.const_mul (3 * m4))
      fun x => int_Yf_four_le hm ht (Wx k x) (Vx k x)).trans ?_
    rw [integral_const_mul, integral_add iB3 (integrable_const _), integral_add (iB1.const_mul _) (iB2.const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => ((mo_vl k i).pow 2).int,
      integral_finsetSum _ fun h _ => ((mo_pl k h).pow 2).int]
    simp only [integral_const, probReal_univ, one_smul]
    have s1 : ∑ i : Sl m r, ∫ x, dot (Vx k x i) (Vx k x i) ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ m * r * |C| := by
      refine (Finset.sum_le_sum fun i _ => (((hl k).2 i).2.trans hCa)).trans (le_of_eq ?_)
      simp
    have s2 : ∑ h : Fin m, ∫ x, pl (Wx k x) h ^ 2 ∂sampleLaw K b (popP hd kap m r d) ≤ m * |C| := by
      refine (Finset.sum_le_sum fun h _ => (((hl k).1 h).2.trans hCa)).trans (le_of_eq ?_)
      simp
    have s3 := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ m * r)
    have s4 := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ m * m4 ^ r)
    have s5 : 0 ≤ m4 * lam ^ 4 := by positivity
    unfold C4
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add s3 s4) le_rfl) (by positivity)).trans ?_
    linarith
  · unfold C4
    have : 0 ≤ 3 * m4 * ((m : ℝ) * r * (m * r * |C|) + m * m4 ^ r * (m * |C|) + 1) := by positivity
    linarith
  · have o2 := (mo_Yx (hd := hd) (kap := kap) (m := m) (r := r) (d := d) (K := K) (b := b) tau k).pow 2
    rw [integral_prod _ o2.int]
    have e : ∀ x : Pt K b → Zp m r d, ∫ ζ, Yx tau k x ζ ^ 2 ∂popP hd kap m r d
        = an m r ^ 2 * (∑ h, pl (Wx k x) h + ∑ i, dot (Vx k x i) (Vx k x i)) + tau ^ 2 := fun x => int_Yf_two tau _ _
    simp only [e]
    have i1 : Integrable (fun x : Pt K b → Zp m r d => ∑ h, pl (Wx k x) h) (sampleLaw K b (popP hd kap m r d)) :=
      (Mo.sum _ fun h => mo_pl k h).int
    have i2 : Integrable (fun x : Pt K b → Zp m r d => ∑ i, dot (Vx k x i) (Vx k x i)) (sampleLaw K b (popP hd kap m r d)) :=
      (Mo.sum _ fun i => mo_vl k i).int
    have i3 : Integrable (fun x : Pt K b → Zp m r d => ∑ h, pl (Wx k x) h + ∑ i, dot (Vx k x i) (Vx k x i))
        (sampleLaw K b (popP hd kap m r d)) := i1.add i2
    rw [integral_add (i3.const_mul _) (integrable_const _), integral_const_mul, integral_add i1 i2,
      integral_finsetSum _ fun h _ => (mo_pl k h).int, integral_finsetSum _ fun i _ => (mo_vl k i).int]
    simp only [((hl k).1 _).1, ((hl k).2 _).1, integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul, mul_one, an_sq]
    push_cast
    field_simp
    ring

/-- The intended true variance of a population: `1 + τ² + c_r` for the hard one, `1 + τ²` for the
easy one. -/
noncomputable def sTar (hd : Bool) (K r : ℕ) (tau : ℝ) : ℝ := 1 + tau ^ 2 + if hd then cr K r else 0

lemma sum_Yx (hK : 2 ≤ K) (hb : 1 ≤ b) (hcw : cw K b d = (Lr K b)⁻¹) (tau lam : ℝ) (f : Fl K b m r d) :
    ∑ p : Pt K b, Yx tau p.1 (smp hd kap f) (smp hd kap f p)
      = ((K : ℝ) * b) * (mn (tab hd tau lam kap f) - tgt lam kap f) := by
  have hn := nr_pos hK hb
  have hK0 : (K : ℝ) ≠ 0 := by have : 0 < K := by omega
                               exact_mod_cast this.ne'
  have e1 : ∀ p : Pt K b, Yx tau p.1 (smp hd kap f) (smp hd kap f p) = tab hd tau lam kap f p - lam * tk p.1 (rh kap f) := by
    intro p
    rw [← Yf_smp tau lam kap hd f p]
    unfold Yx
    rw [Wx_smp hcw, Vx_smp hcw]; ring
  have e2 : ∑ p : Pt K b, lam * tk p.1 (rh kap f) = ((K : ℝ) * b) * (lam * mn (rh kap f)) := by
    rw [← mean_tk hK hb, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    field_simp
  simp only [e1]
  rw [Finset.sum_sub_distrib, e2]
  unfold tgt mn
  rw [mul_sub, mul_inv_cancel_left₀ hn.ne']

theorem stat_all (var : VarStmt) (hK : 2 ≤ K) (hr : 1 ≤ r) {m : ℕ} (hm : 1 ≤ m) {tau : ℝ} (ht : tau ^ 2 ≤ 1) (lam : ℝ) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ (b T : ℕ), 1 ≤ b → stp r ≤ T → ∀ (hd : Bool) (kap : ℝ), 0 ≤ kap → kap ≤ 1 → ∀ H : ℝ, 1 ≤ H →
      |((specP H tau lam m r ((K - 1) * b) K b).toCV T).s2 (popP hd kap m r ((K - 1) * b)) - sTar hd K r tau|
          ≤ (sTar hd K r tau + 32 * K * C₄) / H ∧
      |((specP H tau lam m r ((K - 1) * b) K b).toCV T).Dn (popP hd kap m r ((K - 1) * b)) - (1 + tau ^ 2)|
          ≤ (1 + tau ^ 2 + 32 * C₄) / H ∧
      Integrable (fun f => |((specP H tau lam m r ((K - 1) * b) K b).toCV T).Rbar (popP hd kap m r ((K - 1) * b)) (smp hd kap f)
          - tgt lam kap f|) (flM K b m r ((K - 1) * b)) ∧
      √((K : ℝ) * b) * ∫ f, |((specP H tau lam m r ((K - 1) * b) K b).toCV T).Rbar (popP hd kap m r ((K - 1) * b)) (smp hd kap f)
          - tgt lam kap f| ∂flM K b m r ((K - 1) * b) ≤ (6 * lam ^ 2 + C₄) / H := by
  obtain ⟨C, hC0, hC⟩ := mdl_pop (K := K) (r := r) hK hr
  have hm4 := one_le_m4
  refine ⟨C4 C lam m r, by unfold C4; positivity, fun b T hb hT hd kap hk0 hk1 H hH => ?_⟩
  have hH0 : 0 < H := by linarith
  have hd0 : 1 ≤ (K - 1) * b := Nat.mul_pos (by omega) hb
  have hcw := cw_eq hK hb
  have hk : kap ^ 2 ≤ 1 := pow_le_one₀ hk0 hk1
  have hn := nr_pos hK hb
  have M := hC m hm tau lam ht b ((K - 1) * b) hb hd0 hcw hd kap hk
  have hφ := fun x k ζ => phi_x (K := K) (b := b) (m := m) (d := (K - 1) * b) hr H tau lam hT x k ζ
  have hM := fun x k B ζ => bdd_x (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) hH0 tau lam T x k B ζ
  have mpS := mp_smp (K := K) (b := b) (m := m) (r := r) (d := (K - 1) * b) hd kap
  have hV : (∫ x, (∑ p : Pt K b, Yx tau p.1 x (x p)) ^ 2 ∂sampleLaw K b (popP hd kap m r ((K - 1) * b))) / ((K : ℝ) * b)
      = sTar hd K r tau := by
    rw [← mp_int mpS (M.U_L2.integrable_sq).aestronglyMeasurable]
    simp only [sum_Yx hK hb hcw tau lam]
    rw [← integral_div]
    have e : ∀ f : Fl K b m r ((K - 1) * b), (((K : ℝ) * b) * (mn (tab hd tau lam kap f) - tgt lam kap f)) ^ 2 / ((K : ℝ) * b)
        = ((K : ℝ) * b) * (mn (tab hd tau lam kap f) - tgt lam kap f) ^ 2 := fun f => by field_simp
    simp only [e]
    have hv := var K r m b ((K - 1) * b) hK hr hm hb hd0 tau lam kap hk0 hk1
    unfold sTar
    cases hd
    · simpa using hv.2
    · simpa using hv.1
  have h1 := M.s2_near hφ hM hH hK hb
  rw [hV] at h1
  have h2 := M.Dn_near hφ hM hH hK
  obtain ⟨i3, h3⟩ := M.Rbar_near hφ hM hH hK hb
  have e : ∀ f : Fl K b m r ((K - 1) * b), (∑ k, tx lam k (smp hd kap f)) / (K : ℝ) = tgt lam kap f := by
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
end PolyPrice.Train
