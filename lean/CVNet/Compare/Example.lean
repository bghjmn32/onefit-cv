import CVNet.Compare.Corollaries
/-! # The comparison of two training rules has instances -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

namespace Witness
section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ι : E ≃ₗᵢ[ℝ] ℝ)

/-- The training rule with two parameters: step size `a` at step 0 and weight `w` of `V` in the
score; `a = w = 1` is `toySpec`. -/
noncomputable def toy2 (K b : ℕ) (a w : ℝ) : GDSpec Sgn2.{u} E E K b :=
  { toySpec ι K b with
    lr := fun t => if t = 0 then a else 0
    score := fun s e => 1 / 2 + (w * sgn s.v + sgn s.u * Real.sin (ι e)) / 4
    meas_score := by
      have h2 : Measurable fun s : Sgn2.{u} => sgn s.u := Measurable.of_discrete
      have h3 : Measurable fun s : Sgn2.{u} => w * sgn s.v := Measurable.of_discrete
      have h4 : Measurable fun q : Sgn2.{u} × E => Real.sin (ι q.2) :=
        Real.measurable_sin.comp (ι.continuous.measurable.comp measurable_snd)
      exact (((h3.comp measurable_fst).add ((h2.comp measurable_fst).mul h4)).div_const 4).const_add _ }

variable {K b : ℕ}

theorem toy2_par (a w : ℝ) (x : Pt K b → Sgn2.{u}) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    ι ((toy2 ι K b a w).par x k B (t + 1)) = a * avgU x k B := by
  induction t with
  | zero =>
    have hadj : ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.adjoint_id
    simp only [GDSpec.par, GDSpec.run, GDSpec.gsum, toy2, toySpec, hadj, ContinuousLinearMap.id_apply, map_zero,
      Real.cos_zero, mul_one, ite_true, one_smul, zero_smul, smul_zero, zero_add, neg_zero, sub_zero, zero_sub, map_neg,
      Finset.sum_neg_distrib, smul_neg, neg_neg, map_smul, map_sum, LinearIsometryEquiv.apply_symm_apply,
      smul_eq_mul, avgU]
  | succ t ih =>
    rw [← ih]
    congr 1
    show (toy2 ι K b a w).keep (t + 1) • ((toy2 ι K b a w).run x k B (t + 1)).1
        - (toy2 ι K b a w).lr (t + 1) • _ - (toy2 ι K b a w).ext (t + 1) • _ = ((toy2 ι K b a w).run x k B (t + 1)).1
    simp [toy2, toySpec]

theorem toy2_hyp (κ : Const) (K b : ℕ) {a w : ℝ} (ha : |a| ≤ 1) (hw : |w| ≤ 1) (hK : K = κ.K) :
    GDHyp (toy2 ι K b a w) fair κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp := by
  subst hK
  have hA := κ.one_le_A
  have hC := κ.one_le_C
  have hM := κ.one_le_M
  have h0 := toy_hyp.{u} ι κ b
  have hgrow : ∀ e : E, 1 ≤ κ.C * (1 + ‖e‖) ^ κ.c := fun e =>
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith [norm_nonneg e]))
  have hsc : ∀ (s : Sgn2.{u}) (r : ℝ), |1 / 2 + (w * sgn s.v + sgn s.u * Real.sin r) / 4| ≤ 1 := by
    intro s r
    have h1 : |w * sgn s.v| ≤ 1 := by rw [abs_mul, abs_sgn, mul_one]; exact hw
    have h2 : |sgn s.u * Real.sin r| ≤ 1 := by rw [abs_mul, abs_sgn, one_mul]; exact Real.abs_sin_le_one r
    have h3 := abs_le.mp h1
    have h4 := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith
  exact
    { init_le := h0.init_le
      keep_le := h0.keep_le
      mom_le := h0.mom_le
      lr_le := fun t _ => by
        show |if t = 0 then a else 0| ≤ κ.A
        split_ifs
        · linarith
        · rw [abs_zero]; linarith
      ext_le := h0.ext_le
      wt_le := h0.wt_le
      grad_smooth := h0.grad_smooth
      grad_le := h0.grad_le
      score_smooth := fun s =>
        (contDiff_const.add ((contDiff_const.add (contDiff_const.mul Real.contDiff_sin)).div_const 4)).comp ι.contDiff
      score_le := fun s e i _ => by
        have h1 : (toy2 ι κ.K b a w).score s
            = (fun r => (1 / 2 + w * sgn s.v / 4) + sgn s.u / 4 * Real.sin r) ∘ ι := by
          funext e
          simp only [toy2, Function.comp]; ring
        rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        refine le_trans ?_ (hgrow e)
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [iteratedDeriv_zero, Real.norm_eq_abs]
          have h2 := hsc s (ι e)
          rwa [show 1 / 2 + (w * sgn s.v + sgn s.u * Real.sin (ι e)) / 4
            = 1 / 2 + w * sgn s.v / 4 + sgn s.u / 4 * Real.sin (ι e) by ring] at h2
        · rw [iteratedDeriv_const_add hi, iteratedDeriv_const_mul_field, norm_mul, norm_div, Real.norm_eq_abs, abs_sgn,
            Real.norm_eq_abs]
          have h3 := Real.abs_iteratedDeriv_sin_le_one i (ι e)
          have h4 : |(4 : ℝ)| = 4 := by norm_num
          rw [h4, Real.norm_eq_abs]
          linarith
      score_bdd := fun s e => (hsc s (ι e)).trans hM
      dir_int := h0.dir_int
      dir_mom := h0.dir_mom
      op_int := h0.op_int
      op_mom := h0.op_mom }

theorem toy2_loss (a w : ℝ) (T : ℕ) (x : Pt K b → Sgn2.{u}) (p : Pt K b) (B : Finset (Pt K b)) :
    ((toy2 ι K b a w).toCV T).loss x p B
      = 1 / 2 + (w * sgn (x p).v + sgn (x p).u * Real.sin (ι ((toy2 ι K b a w).par x p.1 B T))) / 4 := rfl

theorem toy2_risk (a w : ℝ) (T : ℕ) (x : Pt K b → Sgn2.{u}) (k : Fin K) (B : Finset (Pt K b)) :
    ((toy2 ι K b a w).toCV T).risk fair x k B = 1 / 2 := by
  have h : ((toy2 ι K b a w).toCV T).risk fair x k B
      = ∫ s : Sgn2.{u}, (1 / 2 + (w * sgn s.v + sgn s.u * Real.sin (ι ((toy2 ι K b a w).par x k B T))) / 4) ∂fair := rfl
  rw [h, integral_fair]
  simp [sgn]
  ring

theorem toy2_Rbar (hK : 2 ≤ K) (a w : ℝ) (T : ℕ) (x : Pt K b → Sgn2.{u}) :
    ((toy2 ι K b a w).toCV T).Rbar fair x = 1 / 2 := by
  have hK' : (K : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ K := by exact_mod_cast hK
                               linarith
  unfold CVArray.Rbar
  simp only [toy2_risk, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem toy2_par_flip (a w : ℝ) (T : ℕ) (x : Pt K b → Sgn2.{u}) (k : Fin K) (B : Finset (Pt K b)) :
    ι ((toy2 ι K b a w).par (fun p => flipV (x p)) k B T) = ι ((toy2 ι K b a w).par x k B T) := by
  cases T with
  | zero => rfl
  | succ t => simp only [toy2_par, avgU, flipV]

theorem toy2_delTable_ne (hK : 2 ≤ K) (hb : 2 ≤ b) {a : ℝ} (ha : |a| ≤ 1) (ha0 : a ≠ 0) (w : ℝ) {T : ℕ} (hT : 0 < T)
    (x : Pt K b → Sgn2.{u}) (p q : Pt K b) (hpq : p.1 ≠ q.1) :
    ((toy2 ι K b a w).toCV T).delTable x p q ≠ 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
  unfold CVArray.delTable
  rw [ite_eq_right hpq, toy2_loss, toy2_loss]
  simp only [toy2_par]
  intro h
  have h1 : sgn (x p).u * (Real.sin (a * avgU x p.1 ∅) - Real.sin (a * avgU x p.1 {q})) = 0 := by linarith
  have h2 : Real.sin (a * avgU x p.1 ∅) = Real.sin (a * avgU x p.1 {q}) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (sgn_ne_zero _))
  have hmem : ∀ B, a * avgU x p.1 B ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro B
    have h3 : |a * avgU x p.1 B| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg a, abs_nonneg (avgU x p.1 B), abs_avgU_le hK hb x p.1 B]
    have h4 := abs_le.mp h3
    have h5 := Real.pi_gt_three
    constructor <;> linarith [h4.1, h4.2]
  have h5 := mul_left_cancel₀ ha0 (Real.injOn_sin (hmem ∅) (hmem {q}) h2)
  have h6 := avgU_sub x p.1 q (Ne.symm hpq)
  rw [h5, sub_self] at h6
  exact (mul_ne_zero (inv_ne_zero hL.ne') (sgn_ne_zero _)) h6.symm

theorem sq_sumV_add_ge (c : ℝ) {R : (Pt K b → Sgn2.{u}) → ℝ} (hm : Measurable R) {D : ℝ} (hbd : ∀ x, |R x| ≤ D)
    (hflip : ∀ x, R (fun p => flipV (x p)) = R x) :
    c ^ 2 * ((K : ℝ) * b) ≤ ∫ x, (c * sumV x + R x) ^ 2 ∂sampleLaw K b fair.{u} := by
  have hmV : Measurable (sumV : (Pt K b → Sgn2.{u}) → ℝ) := Finset.measurable_fun_sum _ fun p _ =>
    (Measurable.of_discrete : Measurable fun s : Sgn2.{u} => sgn s.v).comp (measurable_pi_apply p)
  have hbV : ∀ x : Pt K b → Sgn2.{u}, |sumV x| ≤ (K : ℝ) * b := fun x => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp [abs_sgn]
  have hbcV : ∀ x : Pt K b → Sgn2.{u}, |c * sumV x| ≤ |c| * ((K : ℝ) * b) := fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbV x) (abs_nonneg c)
  have hint : ∀ (f : (Pt K b → Sgn2.{u}) → ℝ) (D' : ℝ), Measurable f → (∀ x, |f x| ≤ D') →
      Integrable (fun x => f x ^ 2) (sampleLaw K b fair) := fun f D' hf hB =>
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (D' ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2)
  have h1 : ∫ x, (c * sumV x + R x) ^ 2 ∂sampleLaw K b fair
      = ∫ x, (-(c * sumV x) + R x) ^ 2 ∂sampleLaw K b fair := by
    have hmp : MeasurePreserving (fun (x : Pt K b → Sgn2.{u}) p => flipV (x p)) (sampleLaw K b fair) (sampleLaw K b fair) :=
      measurePreserving_pi (fun _ => fair) (fun _ => fair) fun _ => measurePreserving_flipV
    have h2 := integral_map (μ := sampleLaw K b fair.{u}) hmp.measurable.aemeasurable
      (f := fun x => (c * sumV x + R x) ^ 2) (((hmV.const_mul c).add hm).pow_const 2).aestronglyMeasurable
    rw [hmp.map_eq] at h2
    rw [h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h3 : sumV (fun p => flipV (x p)) = -sumV x := by
      simp only [sumV, flipV, sgn_not, sum_neg_distrib]
    simp only [h3, hflip, mul_neg]
  have h4 : ∫ x, (c * sumV x + R x) ^ 2 ∂sampleLaw K b fair + ∫ x, (-(c * sumV x) + R x) ^ 2 ∂sampleLaw K b fair
      = 2 * ∫ x, (c * sumV x) ^ 2 ∂sampleLaw K b fair + 2 * ∫ x, (R x) ^ 2 ∂sampleLaw K b fair := by
    rw [← integral_add, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only; ring
    · exact (hint _ _ (hmV.const_mul c) hbcV).const_mul 2
    · exact (hint _ _ hm hbd).const_mul 2
    · exact hint _ (|c| * ((K : ℝ) * b) + D) ((hmV.const_mul c).add hm) fun x =>
        (abs_add_le _ _).trans (add_le_add (hbcV x) (hbd x))
    · exact hint _ (|c| * ((K : ℝ) * b) + D) ((hmV.const_mul c).neg.add hm) fun x =>
        (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (hbcV x) (hbd x))
  have h5 : 0 ≤ ∫ x, (R x) ^ 2 ∂sampleLaw K b fair := integral_nonneg fun x => sq_nonneg _
  have h6 : ∫ x, (c * sumV x) ^ 2 ∂sampleLaw K b fair.{u} = c ^ 2 * ((K : ℝ) * b) := by
    simp only [mul_pow]
    rw [integral_const_mul, integral_sumV_sq]
  rw [h6] at h4
  linarith

theorem toy2_sub_s2_ge (hK : 2 ≤ K) (hb : 2 ≤ b) (a a' : ℝ) (T T' : ℕ) :
    1 / 4 ≤ (((toy2 ι K b a 1).toCV T).sub ((toy2 ι K b a' (-1)).toCV T')).s2 fair := by
  have hn : 0 < (K : ℝ) * b := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  set R : (Pt K b → Sgn2.{u}) → ℝ := fun x => ∑ p, sgn (x p).u *
    (Real.sin (ι ((toy2 ι K b a 1).par x p.1 ∅ T)) - Real.sin (ι ((toy2 ι K b a' (-1)).par x p.1 ∅ T'))) with hR
  have hmθ : ∀ (a w : ℝ) (T : ℕ) k, Measurable fun x : Pt K b → Sgn2.{u} => ι ((toy2 ι K b a w).par x k ∅ T) := fun a w T k =>
    ι.continuous.measurable.comp ((toy2 ι K b a w).measurable_run k ∅ T).fst
  have hmR : Measurable R := Finset.measurable_fun_sum _ fun p _ =>
    ((Measurable.of_discrete : Measurable fun s : Sgn2.{u} => sgn s.u).comp (measurable_pi_apply p)).mul
      ((Real.measurable_sin.comp (hmθ a 1 T p.1)).sub (Real.measurable_sin.comp (hmθ a' (-1) T' p.1)))
  have hbR : ∀ x, |R x| ≤ 2 * ((K : ℝ) * b) := fun x => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun p _ => ?_ : _ ≤ ∑ _p : Pt K b, (2 : ℝ)).trans (by simp; linarith)
    rw [abs_mul, abs_sgn, one_mul]
    refine (abs_sub _ _).trans ?_
    linarith [Real.abs_sin_le_one (ι ((toy2 ι K b a 1).par x p.1 ∅ T)),
      Real.abs_sin_le_one (ι ((toy2 ι K b a' (-1)).par x p.1 ∅ T'))]
  have hfl : ∀ x, R (fun p => flipV (x p)) = R x := fun x => by
    simp only [hR, toy2_par_flip]
    rfl
  have h1 := sq_sumV_add_ge.{u} (K := K) (b := b) 2 hmR hbR hfl
  have hA : ∀ x k D ζ, |((toy2 ι K b a 1).toCV T).φ x k D ζ| ≤ 1 := fun x k D ζ => by
    have h2 : |sgn ζ.u * Real.sin (ι ((toy2 ι K b a 1).par x k D T))| ≤ 1 := by
      rw [abs_mul, abs_sgn, one_mul]; exact Real.abs_sin_le_one _
    have h3 := abs_le.mp h2
    have h4 := abs_le.mp (abs_sgn ζ.v).le
    show |1 / 2 + (1 * sgn ζ.v + sgn ζ.u * Real.sin (ι ((toy2 ι K b a 1).par x k D T))) / 4| ≤ 1
    rw [abs_le]; constructor <;> linarith
  have hB : ∀ x k D ζ, |((toy2 ι K b a' (-1)).toCV T').φ x k D ζ| ≤ 1 := fun x k D ζ => by
    have h2 : |sgn ζ.u * Real.sin (ι ((toy2 ι K b a' (-1)).par x k D T'))| ≤ 1 := by
      rw [abs_mul, abs_sgn, one_mul]; exact Real.abs_sin_le_one _
    have h3 := abs_le.mp h2
    have h4 := abs_le.mp (abs_sgn ζ.v).le
    show |1 / 2 + (-1 * sgn ζ.v + sgn ζ.u * Real.sin (ι ((toy2 ι K b a' (-1)).par x k D T'))) / 4| ≤ 1
    rw [abs_le]; constructor <;> linarith
  have hd : ∀ x, (((toy2 ι K b a 1).toCV T).sub ((toy2 ι K b a' (-1)).toCV T')).Rhat x
      - (((toy2 ι K b a 1).toCV T).sub ((toy2 ι K b a' (-1)).toCV T')).Rbar fair x
      = (2 * sumV x + R x) / (4 * ((K : ℝ) * b)) := fun x => by
    rw [CVArray.sub_Rbar _ _ fair hA hB x, toy2_Rbar ι hK, toy2_Rbar ι hK, sub_self, sub_zero]
    have h2 : ∑ p, (((toy2 ι K b a 1).toCV T).sub ((toy2 ι K b a' (-1)).toCV T')).loss x p ∅
        = (2 * sumV x + R x) / 4 := by
      simp only [CVArray.sub_loss, toy2_loss, sumV, hR]
      rw [mul_sum, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun p _ => by ring
    rw [CVArray.Rhat, h2]
    field_simp
  have h3 : (((toy2 ι K b a 1).toCV T).sub ((toy2 ι K b a' (-1)).toCV T')).s2 fair
      = (∫ x, (2 * sumV x + R x) ^ 2 ∂sampleLaw K b fair) / (16 * ((K : ℝ) * b)) := by
    unfold CVArray.s2
    simp only [hd, div_pow]
    rw [integral_div]
    field_simp
    ring
  rw [h3, le_div_iff₀ (by positivity)]
  linarith

end

/-- First rule: step size 1 and weight 1 of `V`. Second rule: step size 1/2 and weight -1 of `V`. -/
noncomputable def toyDuel (κ₁ κ₂ : Const) (b : ℕ) (hb : 2 ≤ b) : Duel.{u} κ₁ κ₂ where
  b := b
  two_le_b := hb
  Z := Sgn2.{u}
  Θ := EuclideanSpace ℝ PUnit.{u + 1}
  E := EuclideanSpace ℝ PUnit.{u + 1}
  P := fair
  S := toy2 lineIso κ₁.K b 1 1
  hyp := toy2_hyp lineIso κ₁ κ₁.K b (by norm_num) (by norm_num) rfl
  Θ' := EuclideanSpace ℝ PUnit.{u + 1}
  E' := EuclideanSpace ℝ PUnit.{u + 1}
  S' := toy2 lineIso κ₁.K b (1 / 2) (-1)
  hyp' := toy2_hyp lineIso { κ₂ with K := κ₁.K, two_le_K := κ₁.two_le_K } κ₁.K b
    (by rw [abs_of_pos] <;> norm_num) (by norm_num) rfl

end Witness

theorem exists_nondegenerate_duel (κ₁ κ₂ : Const) (b : ℕ) (hb : 2 ≤ b) :
    ∃ J : Duel.{u} κ₁ κ₂, J.b = b ∧ (1 / 4 : ℝ) ≤ J.diff.s2 J.P ∧
      (0 < κ₁.T → ∀ (x : J.Ω) (p q : Pt κ₁.K J.b), p.1 ≠ q.1 → J.cvA.delTable x p q ≠ 0) ∧
      (0 < κ₂.T → ∀ (x : J.Ω) (p q : Pt κ₁.K J.b), p.1 ≠ q.1 → J.cvB.delTable x p q ≠ 0) :=
  ⟨Witness.toyDuel κ₁ κ₂ b hb, rfl, Witness.toy2_sub_s2_ge Witness.lineIso κ₁.two_le_K hb 1 (1 / 2) κ₁.T κ₂.T,
    fun hT x p q hpq => Witness.toy2_delTable_ne Witness.lineIso κ₁.two_le_K hb (by norm_num) (by norm_num) 1 hT x p q hpq,
    fun hT x p q hpq => Witness.toy2_delTable_ne Witness.lineIso κ₁.two_le_K hb (by rw [abs_of_pos] <;> norm_num) (by norm_num) (-1) hT
      x p q hpq⟩

end CVNet
