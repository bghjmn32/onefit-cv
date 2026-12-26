import PubRecord.Bi
/-! # Two different rules side by side satisfy the hypotheses -/
open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace PubRecord
open CVNet

section
variable {Z Z' Θ E Θ' E' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ'] [FiniteDimensional ℝ Θ'] [MeasurableSpace Θ'] [BorelSpace Θ']
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {K b : ℕ}

theorem bi_stackNorm_le (S : GDSpec Z Θ E K b) (S' : GDSpec Z' Θ' E' K b) (c d : ℝ) (x : Pt K b → Z × Z') :
    stackNorm (bi S S' c d).read x ≤ stackNorm S.read (fun p => (x p).1) + stackNorm S'.read (fun p => (x p).2) :=
  pair_stackNorm_le (Z := Z × Z') (fun z => S.read z.1) (fun z => S'.read z.2) x

theorem bi_hyp {κ : Const} {S : GDSpec Z Θ E K b} {S' : GDSpec Z' Θ' E' K b} {P₁ : Measure Z} {P₂ : Measure Z'} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : GDHyp S P₁ κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp) (h₂ : GDHyp S' P₂ κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp) {c d : ℝ}
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    GDHyp (bi S S' c d) (P₁.prod P₂) κ.dbl.T κ.dbl.A κ.dbl.C₀ κ.dbl.C κ.dbl.M κ.dbl.c κ.dbl.Cp := by
  have hC1 := κ.one_le_C
  have hrd : ∀ (q : ℕ) (z : Z × Z') (a : WithLp 2 (Θ × Θ')), ‖(bi S S' c d).read z a‖ ^ q
      ≤ 2 ^ q * (‖S.read z.1 a.fst‖ ^ q + ‖S'.read z.2 a.snd‖ ^ q) := fun q z a =>
    (pow_le_pow_left₀ (norm_nonneg _) (Two.norm_le_add _) q).trans
      (add_pow_le_two _ _ (norm_nonneg _) (norm_nonneg _) q)
  have i1 : ∀ (q : ℕ) (a : Θ), Integrable (fun z : Z × Z' => ‖S.read z.1 a‖ ^ q) (P₁.prod P₂) := fun q a =>
    (h₁.dir_int q a).comp_fst P₂
  have i2 : ∀ (q : ℕ) (a : Θ'), Integrable (fun z : Z × Z' => ‖S'.read z.2 a‖ ^ q) (P₁.prod P₂) := fun q a =>
    (h₂.dir_int q a).comp_snd P₁
  have hdom : ∀ (q : ℕ) (a : WithLp 2 (Θ × Θ')), Integrable
      (fun z : Z × Z' => 2 ^ q * (‖S.read z.1 a.fst‖ ^ q + ‖S'.read z.2 a.snd‖ ^ q)) (P₁.prod P₂) := fun q a =>
    ((i1 q a.fst).add (i2 q a.snd)).const_mul _
  have hdint : ∀ (q : ℕ) (a : WithLp 2 (Θ × Θ')), Integrable (fun z => ‖(bi S S' c d).read z a‖ ^ q) (P₁.prod P₂) := by
    intro q a
    refine (hdom q a).mono' (((bi S S' c d).meas_read a).norm.pow_const q).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hrd q z a
  have mp1 := mp_sample (measurePreserving_fst (μ := P₁) (ν := P₂)) K b
  have mp2 := mp_sample (measurePreserving_snd (μ := P₁) (ν := P₂)) K b
  have hmX : Measurable fun x : Pt K b → Z × Z' => stackNorm (bi S S' c d).read x :=
    measurable_stackNorm_of _ fun a => ((bi S S' c d).meas_read a).norm
  have hopt : ∀ (q : ℕ) (x : Pt K b → Z × Z'), stackNorm (bi S S' c d).read x ^ q
      ≤ 2 ^ q * (stackNorm S.read (fun p => (x p).1) ^ q + stackNorm S'.read (fun p => (x p).2) ^ q) := fun q x =>
    (pow_le_pow_left₀ (stackNorm_nonneg _ _) (bi_stackNorm_le S S' c d x) q).trans
      (add_pow_le_two _ _ (stackNorm_nonneg _ _) (stackNorm_nonneg _ _) q)
  have j1 : ∀ q : ℕ, Integrable (fun x : Pt K b → Z × Z' => stackNorm S.read (fun p => (x p).1) ^ q)
      (sampleLaw K b (P₁.prod P₂)) := fun q => mp1.integrable_comp_of_integrable (h₁.op_int q)
  have j2 : ∀ q : ℕ, Integrable (fun x : Pt K b → Z × Z' => stackNorm S'.read (fun p => (x p).2) ^ q)
      (sampleLaw K b (P₁.prod P₂)) := fun q => mp2.integrable_comp_of_integrable (h₂.op_int q)
  have hodom : ∀ q : ℕ, Integrable (fun x : Pt K b → Z × Z' =>
      2 ^ q * (stackNorm S.read (fun p => (x p).1) ^ q + stackNorm S'.read (fun p => (x p).2) ^ q))
      (sampleLaw K b (P₁.prod P₂)) := fun q => ((j1 q).add (j2 q)).const_mul _
  have hoint : ∀ q : ℕ, Integrable (fun x : Pt K b → Z × Z' => stackNorm (bi S S' c d).read x ^ q)
      (sampleLaw K b (P₁.prod P₂)) := fun q => by
    refine (hodom q).mono' (hmX.pow_const q).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (stackNorm_nonneg _ _) q)]
    exact hopt q x
  have e1 : ∀ q : ℕ, ∫ x, stackNorm S.read (fun p => (x p).1) ^ q ∂sampleLaw K b (P₁.prod P₂)
      = ∫ x, stackNorm S.read x ^ q ∂sampleLaw K b P₁ := fun q => by
    rw [← mp1.map_eq, integral_map mp1.measurable.aemeasurable
      (by rw [mp1.map_eq]; exact (h₁.op_int q).aestronglyMeasurable)]
  have e2 : ∀ q : ℕ, ∫ x, stackNorm S'.read (fun p => (x p).2) ^ q ∂sampleLaw K b (P₁.prod P₂)
      = ∫ x, stackNorm S'.read x ^ q ∂sampleLaw K b P₂ := fun q => by
    rw [← mp2.map_eq, integral_map mp2.measurable.aemeasurable
      (by rw [mp2.map_eq]; exact (h₂.op_int q).aestronglyMeasurable)]
  have hg1 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (E × E') => S.grad z (Two.fstL E E' e) := fun z =>
    (h₁.grad_smooth z).comp (Two.fstL E E').contDiff
  have hg2 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (E × E') => S'.grad z (Two.sndL E E' e) := fun z =>
    (h₂.grad_smooth z).comp (Two.sndL E E').contDiff
  have hgl : ∀ z, (bi S S' c d).grad z = fun e => Two.inl E E' (S.grad z.1 (Two.fstL E E' e)) + Two.inr E E' (S'.grad z.2 (Two.sndL E E' e)) :=
    fun z => by
      funext e
      refine Two.ext' ?_ ?_
      · show S.grad z.1 e.fst = S.grad z.1 e.fst + 0
        rw [add_zero]
      · show S'.grad z.2 e.snd = 0 + S'.grad z.2 e.snd
        rw [zero_add]
  have hs1 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (E × E') => c * S.score z (Two.fstL E E' e) := fun z =>
    contDiff_const.mul ((h₁.score_smooth z).comp (Two.fstL E E').contDiff)
  have hs2 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (E × E') => d * S'.score z (Two.sndL E E' e) := fun z =>
    contDiff_const.mul ((h₂.score_smooth z).comp (Two.sndL E E').contDiff)
  have hcst : ∀ (a : ℝ), |a| ≤ 1 → ∀ (f : WithLp 2 (E × E') → ℝ), ContDiff ℝ 3 f → ∀ i ≤ 3, ∀ (e : WithLp 2 (E × E')) (R : ℝ),
      ‖iteratedFDeriv ℝ i f e‖ ≤ R → ‖iteratedFDeriv ℝ i (fun e => a * f e) e‖ ≤ R := fun a ha f hf i hi e R hR => by
    have h := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := a) (hf.contDiffAt.of_le (x := e) (by exact_mod_cast hi : (i : WithTop ℕ∞) ≤ 3))
    have h' : iteratedFDeriv ℝ i (fun e => a * f e) e = a • iteratedFDeriv ℝ i f e := h
    rw [h', norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hR
  exact
    { init_le := fun k => (Two.norm_le_add _).trans (by
        show ‖S.init k‖ + ‖S'.init k‖ ≤ 2 * κ.C₀
        linarith [h₁.init_le k, h₂.init_le k])
      keep_le := h₁.keep_le
      mom_le := h₁.mom_le
      lr_le := h₁.lr_le
      ext_le := h₁.ext_le
      wt_le := h₁.wt_le
      grad_smooth := fun z => by
        rw [hgl]; exact ((Two.inl E E').contDiff.comp (hg1 z.1)).add ((Two.inr E E').contDiff.comp (hg2 z.2))
      grad_le := fun z e i hi => by
        have h3 := poly_comp_right (h₁.grad_smooth z.1) (by linarith) (h₁.grad_le z.1) (Two.fstL E E') le_rfl Two.opNorm_fstL_le hi e
        have h4 := norm_iter_comp_left_le (hg1 z.1) (Two.inl E E') Two.opNorm_inl_le hi e h3
        have h5 := poly_comp_right (h₂.grad_smooth z.2) (by linarith) (h₂.grad_le z.2) (Two.sndL E E') le_rfl Two.opNorm_sndL_le hi e
        have h6 := norm_iter_comp_left_le (hg2 z.2) (Two.inr E E') Two.opNorm_inr_le hi e h5
        have h7 : iteratedFDeriv ℝ i ((bi S S' c d).grad z) e
            = iteratedFDeriv ℝ i (fun e => Two.inl E E' (S.grad z.1 (Two.fstL E E' e))) e
              + iteratedFDeriv ℝ i (fun e => Two.inr E E' (S'.grad z.2 (Two.sndL E E' e))) e := by
          rw [hgl]
          exact iteratedFDeriv_add_apply ((((Two.inl E E').contDiff.comp (hg1 z.1)).of_le (by exact_mod_cast hi)).contDiffAt)
            ((((Two.inr E E').contDiff.comp (hg2 z.2)).of_le (by exact_mod_cast hi)).contDiffAt)
        rw [h7]
        refine (norm_add_le _ _).trans ((add_le_add h4 h6).trans (le_of_eq ?_))
        show _ = 2 * κ.C * (1 + ‖e‖) ^ κ.c
        ring
      score_smooth := fun z => (hs1 z.1).add (hs2 z.2)
      score_le := fun z e i hi => by
        have h3 := poly_comp_right (h₁.score_smooth z.1) (by linarith) (h₁.score_le z.1) (Two.fstL E E') le_rfl Two.opNorm_fstL_le hi e
        have h5 := poly_comp_right (h₂.score_smooth z.2) (by linarith) (h₂.score_le z.2) (Two.sndL E E') le_rfl Two.opNorm_sndL_le hi e
        have h4 := hcst c hc _ ((h₁.score_smooth z.1).comp (Two.fstL E E').contDiff) i hi e _ h3
        have h6 := hcst d hd _ ((h₂.score_smooth z.2).comp (Two.sndL E E').contDiff) i hi e _ h5
        have h7 : iteratedFDeriv ℝ i ((bi S S' c d).score z) e
            = iteratedFDeriv ℝ i (fun e : WithLp 2 (E × E') => c * S.score z.1 (Two.fstL E E' e)) e
              + iteratedFDeriv ℝ i (fun e : WithLp 2 (E × E') => d * S'.score z.2 (Two.sndL E E' e)) e :=
          iteratedFDeriv_add_apply (((hs1 z.1).of_le (by exact_mod_cast hi)).contDiffAt)
            (((hs2 z.2).of_le (by exact_mod_cast hi)).contDiffAt)
        rw [h7]
        refine (norm_add_le _ _).trans ((add_le_add h4 h6).trans (le_of_eq ?_))
        show _ = 2 * κ.C * (1 + ‖e‖) ^ κ.c
        ring
      score_bdd := fun z e => by
        show |c * S.score z.1 e.fst + d * S'.score z.2 e.snd| ≤ 2 * κ.M
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h3 := mul_le_mul hc (h₁.score_bdd z.1 e.fst) (abs_nonneg _) zero_le_one
        have h4 := mul_le_mul hd (h₂.score_bdd z.2 e.snd) (abs_nonneg _) zero_le_one
        linarith
      dir_int := hdint
      dir_mom := fun q a => by
        refine (integral_mono (hdint q a) (hdom q a) fun z => hrd q z a).trans ?_
        rw [integral_const_mul, integral_add (i1 q a.fst) (i2 q a.snd)]
        have k1 : ∫ z : Z × Z', ‖S.read z.1 a.fst‖ ^ q ∂P₁.prod P₂ = ∫ z, ‖S.read z a.fst‖ ^ q ∂P₁ := by
          rw [integral_fun_fst (fun z => ‖S.read z a.fst‖ ^ q)]; simp
        have k2 : ∫ z : Z × Z', ‖S'.read z.2 a.snd‖ ^ q ∂P₁.prod P₂ = ∫ z, ‖S'.read z a.snd‖ ^ q ∂P₂ := by
          rw [integral_fun_snd (fun z => ‖S'.read z a.snd‖ ^ q)]; simp
        rw [k1, k2]
        have h3 := (h₁.dir_mom q a.fst).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (Two.norm_fst_le a) q) (zero_le_one.trans (κ.one_le_Cp q)))
        have h4 := (h₂.dir_mom q a.snd).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (Two.norm_snd_le a) q) (zero_le_one.trans (κ.one_le_Cp q)))
        calc (2 : ℝ) ^ q * ((∫ z, ‖S.read z a.fst‖ ^ q ∂P₁) + ∫ z, ‖S'.read z a.snd‖ ^ q ∂P₂)
            ≤ 2 ^ q * (κ.Cp q * ‖a‖ ^ q + κ.Cp q * ‖a‖ ^ q) :=
              mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)
          _ = 2 ^ q * (κ.Cp q + κ.Cp q) * ‖a‖ ^ q := by ring
      op_int := hoint
      op_mom := fun q => by
        refine (integral_mono (hoint q) (hodom q) (hopt q)).trans ?_
        rw [integral_const_mul, integral_add (j1 q) (j2 q), e1 q, e2 q]
        calc (2 : ℝ) ^ q * ((∫ x, stackNorm S.read x ^ q ∂sampleLaw K b P₁) + ∫ x, stackNorm S'.read x ^ q ∂sampleLaw K b P₂)
            ≤ 2 ^ q * (κ.Cp q * √((K : ℝ) * b) ^ q + κ.Cp q * √((K : ℝ) * b) ^ q) :=
              mul_le_mul_of_nonneg_left (add_le_add (h₁.op_mom q) (h₂.op_mom q)) (by positivity)
          _ = 2 ^ q * (κ.Cp q + κ.Cp q) * √((K : ℝ) * b) ^ q := by ring }

end
end PubRecord
