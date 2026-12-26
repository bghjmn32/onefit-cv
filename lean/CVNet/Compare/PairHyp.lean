import CVNet.Compare.Pair
import CVNet.Multistep.Hyp
/-! # Two training runs side by side satisfy the hypotheses -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

/-- Conditions on the joint score: measurable, three times continuously differentiable,
derivatives of order zero to three of polynomial growth, bounded. -/
structure ScoreHyp {Z V : Type*} [MeasurableSpace Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    (H : Z → V → ℝ) (C M : ℝ) (c : ℕ) : Prop where
  meas : Measurable (Function.uncurry H)
  smooth : ∀ z, ContDiff ℝ 3 (H z)
  le : ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (H z) e‖ ≤ C * (1 + ‖e‖) ^ c
  bdd : ∀ z e, |H z e| ≤ M

/-- Combines two sets of structural constants. `K` is taken from `κ₁` (both sides use the same
folds); `CH, MH, cH` are the constants of the joint score. -/
noncomputable def Const.pair (κ₁ κ₂ : Const) (CH MH : ℝ) (cH : ℕ) (hC : 1 ≤ CH) (hM : 1 ≤ MH) : Const :=
  have h1 := κ₁.one_le_A
  have h2 := κ₂.one_le_A
  { K := κ₁.K
    T := κ₁.T + κ₂.T
    c := max (max κ₁.c κ₂.c) cH
    A := (4 * κ₁.A) ^ (2 * κ₁.T + 1) + (4 * κ₂.A) ^ (2 * κ₂.T + 1)
    C₀ := κ₁.A ^ κ₁.T * κ₁.C₀ + κ₂.A ^ κ₂.T * κ₂.C₀
    C := max (max κ₁.C κ₂.C) CH
    M := MH
    Cp := fun q => 2 ^ q * (κ₁.Cp q + κ₂.Cp q)
    two_le_K := κ₁.two_le_K
    one_le_A := by
      have h3 : (1 : ℝ) ≤ (4 * κ₁.A) ^ (2 * κ₁.T + 1) := one_le_pow₀ (by linarith)
      have h4 : (0 : ℝ) ≤ (4 * κ₂.A) ^ (2 * κ₂.T + 1) := by positivity
      linarith
    one_le_C₀ := by
      have h3 : (1 : ℝ) ≤ κ₁.A ^ κ₁.T * κ₁.C₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) κ₁.one_le_C₀
      have h4 : (1 : ℝ) ≤ κ₂.A ^ κ₂.T * κ₂.C₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2) κ₂.one_le_C₀
      linarith
    one_le_C := hC.trans (le_max_right _ _)
    one_le_M := hM
    one_le_Cp := fun q => one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [κ₁.one_le_Cp q, κ₂.one_le_Cp q]) }

theorem poly_mono {C C' r : ℝ} {c c' : ℕ} (hC : 0 ≤ C) (hCC : C ≤ C') (hcc : c ≤ c') (hr : 0 ≤ r) :
    C * (1 + r) ^ c ≤ C' * (1 + r) ^ c' :=
  mul_le_mul hCC (pow_le_pow_right₀ (by linarith) hcc) (by positivity) (hC.trans hCC)

section
variable {Z Θ₁ E₁ Θ₂ E₂ : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ₁] [InnerProductSpace ℝ Θ₁] [FiniteDimensional ℝ Θ₁] [MeasurableSpace Θ₁] [BorelSpace Θ₁]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup Θ₂] [InnerProductSpace ℝ Θ₂] [FiniteDimensional ℝ Θ₂] [MeasurableSpace Θ₂] [BorelSpace Θ₂]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  {K b : ℕ}

theorem pair_stackNorm_le (R₁ : Z → Θ₁ →L[ℝ] E₁) (R₂ : Z → Θ₂ →L[ℝ] E₂) (x : Pt K b → Z) :
    stackNorm (fun z => Two.map (R₁ z) (R₂ z)) x ≤ stackNorm R₁ x + stackNorm R₂ x := by
  have hX := stackNorm_nonneg R₁ x
  have hY := stackNorm_nonneg R₂ x
  refine stackNorm_le_of _ _ fun a ha => ?_
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : ∑ s, ‖Two.map (R₁ (x s)) (R₂ (x s)) a‖ ^ 2 = ∑ s, ‖R₁ (x s) a.fst‖ ^ 2 + ∑ s, ‖R₂ (x s) a.snd‖ ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => Two.norm_sq _
  have h2 := stack_sq_le R₁ x a.fst
  have h3 := stack_sq_le R₂ x a.snd
  have h4 : ‖a.fst‖ ^ 2 + ‖a.snd‖ ^ 2 ≤ 1 := by rw [← Two.norm_sq]; exact pow_le_one₀ (norm_nonneg a) ha
  rw [h1]
  have h5 : stackNorm R₁ x ^ 2 * ‖a.fst‖ ^ 2 ≤ stackNorm R₁ x ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖a.snd‖]) (sq_nonneg _)
  have h6 : stackNorm R₂ x ^ 2 * ‖a.snd‖ ^ 2 ≤ stackNorm R₂ x ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖a.fst‖]) (sq_nonneg _)
  nlinarith [mul_nonneg hX hY]

theorem pairM_hyp {κ₁ κ₂ : Const} {S₁ : GDSpec Z Θ₁ E₁ K b} {S₂ : GDSpec Z Θ₂ E₂ K b} {P : Measure Z}
    [IsProbabilityMeasure P] (h₁ : GDHyp S₁ P κ₁.T κ₁.A κ₁.C₀ κ₁.C κ₁.M κ₁.c κ₁.Cp)
    (h₂ : GDHyp S₂ P κ₂.T κ₂.A κ₂.C₀ κ₂.C κ₂.M κ₂.c κ₂.Cp) {H : Z → WithLp 2 (E₁ × E₂) → ℝ} {CH MH : ℝ} {cH : ℕ}
    (hC : 1 ≤ CH) (hM : 1 ≤ MH) (hH : ScoreHyp H CH MH cH) :
    MHyp (pairM S₁ S₂ κ₁.T H hH.meas) P (κ₁.pair κ₂ CH MH cH hC hM).T (κ₁.pair κ₂ CH MH cH hC hM).A
      (κ₁.pair κ₂ CH MH cH hC hM).C₀ (κ₁.pair κ₂ CH MH cH hC hM).C (κ₁.pair κ₂ CH MH cH hC hM).M
      (κ₁.pair κ₂ CH MH cH hC hM).c (κ₁.pair κ₂ CH MH cH hC hM).Cp := by
  have hA1 := κ₁.one_le_A
  have hA2 := κ₂.one_le_A
  have hC1 := κ₁.one_le_C
  have hC2 := κ₂.one_le_C
  have hA1p : (0 : ℝ) ≤ (4 * κ₁.A) ^ (2 * κ₁.T + 1) := by positivity
  have hA2p : (0 : ℝ) ≤ (4 * κ₂.A) ^ (2 * κ₂.T + 1) := by positivity
  have hrd : ∀ (q : ℕ) (z : Z) (a : WithLp 2 (Θ₁ × Θ₂)), ‖Two.map (S₁.read z) (S₂.read z) a‖ ^ q
      ≤ 2 ^ q * (‖S₁.read z a.fst‖ ^ q + ‖S₂.read z a.snd‖ ^ q) := fun q z a =>
    (pow_le_pow_left₀ (norm_nonneg _) (Two.norm_le_add _) q).trans
      (add_pow_le_two _ _ (norm_nonneg _) (norm_nonneg _) q)
  have hdom : ∀ (q : ℕ) (a : WithLp 2 (Θ₁ × Θ₂)), Integrable
      (fun z => 2 ^ q * (‖S₁.read z a.fst‖ ^ q + ‖S₂.read z a.snd‖ ^ q)) P := fun q a =>
    ((h₁.dir_int q a.fst).add (h₂.dir_int q a.snd)).const_mul _
  have hdint : ∀ (q : ℕ) (a : WithLp 2 (Θ₁ × Θ₂)), Integrable (fun z => ‖(pairM S₁ S₂ κ₁.T H hH.meas).read z a‖ ^ q) P := by
    intro q a
    refine (hdom q a).mono' (((pairM S₁ S₂ κ₁.T H hH.meas).meas_read a).norm.pow_const q).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hrd q z a
  have hmX : Measurable fun x : Pt K b → Z => stackNorm (pairM S₁ S₂ κ₁.T H hH.meas).read x :=
    measurable_stackNorm_of _ fun a => ((pairM S₁ S₂ κ₁.T H hH.meas).meas_read a).norm
  have hopt : ∀ (q : ℕ) (x : Pt K b → Z), stackNorm (pairM S₁ S₂ κ₁.T H hH.meas).read x ^ q
      ≤ 2 ^ q * (stackNorm S₁.read x ^ q + stackNorm S₂.read x ^ q) := fun q x =>
    (pow_le_pow_left₀ (stackNorm_nonneg _ _) (pair_stackNorm_le S₁.read S₂.read x) q).trans
      (add_pow_le_two _ _ (stackNorm_nonneg _ _) (stackNorm_nonneg _ _) q)
  have hodom : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => 2 ^ q * (stackNorm S₁.read x ^ q + stackNorm S₂.read x ^ q))
      (sampleLaw K b P) := fun q => ((h₁.op_int q).add (h₂.op_int q)).const_mul _
  have hoint : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => stackNorm (pairM S₁ S₂ κ₁.T H hH.meas).read x ^ q)
      (sampleLaw K b P) := fun q => by
    refine (hodom q).mono' (hmX.pow_const q).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (stackNorm_nonneg _ _) q)]
    exact hopt q x
  have hg1 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (E₁ × E₂) => S₁.grad z (Two.fstL E₁ E₂ e) := fun z =>
    (h₁.grad_smooth z).comp (Two.fstL E₁ E₂).contDiff
  have hg2 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (E₁ × E₂) => S₂.grad z (Two.sndL E₁ E₂ e) := fun z =>
    (h₂.grad_smooth z).comp (Two.sndL E₁ E₂).contDiff
  have hgl : ∀ {t : ℕ}, t < κ₁.T → ∀ z, (pairM S₁ S₂ κ₁.T H hH.meas).grad t z
      = fun e => Two.inl E₁ E₂ (S₁.grad z (Two.fstL E₁ E₂ e)) := fun {t} ht z => by
    funext e; simp only [pairM, ht, ite_true]
  have hgr : ∀ {t : ℕ}, ¬ t < κ₁.T → ∀ z, (pairM S₁ S₂ κ₁.T H hH.meas).grad t z
      = fun e => Two.inr E₁ E₂ (S₂.grad z (Two.sndL E₁ E₂ e)) := fun {t} ht z => by
    funext e; simp only [pairM, ht, ite_false]
  exact
    { base_le := fun k j hj => by
        refine (Two.norm_le_add _).trans ?_
        show ‖S₁.alph (min j κ₁.T) • S₁.init k‖ + ‖S₂.alph (j - κ₁.T) • S₂.init k‖ ≤ _
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine add_le_add ?_ ?_
        · exact mul_le_mul (GDSpec.abs_alph_le hA1 h₁.keep_le (min_le_right _ _)) (h₁.init_le k) (norm_nonneg _) (by positivity)
        · exact mul_le_mul (GDSpec.abs_alph_le hA2 h₂.keep_le (by
            have : j ≤ κ₁.T + κ₂.T := hj
            omega)) (h₂.init_le k) (norm_nonneg _) (by positivity)
      coef_le := fun j hj r _ => by
        have hj' : j ≤ κ₁.T + κ₂.T := hj
        show |if r < κ₁.T then S₁.chi (min j κ₁.T) r else S₂.chi (j - κ₁.T) (r - κ₁.T)|
          ≤ (4 * κ₁.A) ^ (2 * κ₁.T + 1) + (4 * κ₂.A) ^ (2 * κ₂.T + 1)
        split_ifs with hr
        · have h3 := GDSpec.abs_chi_le hA1 h₁.keep_le h₁.mom_le h₁.lr_le h₁.ext_le (min_le_right j κ₁.T) r
          have h4 : (4 * κ₁.A) ^ (2 * κ₁.T) ≤ (4 * κ₁.A) ^ (2 * κ₁.T + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
          linarith
        · have h3 := GDSpec.abs_chi_le hA2 h₂.keep_le h₂.mom_le h₂.lr_le h₂.ext_le (show j - κ₁.T ≤ κ₂.T by omega) (r - κ₁.T)
          have h4 : (4 * κ₂.A) ^ (2 * κ₂.T) ≤ (4 * κ₂.A) ^ (2 * κ₂.T + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
          linarith
      wt_le := fun k t ht s => by
        have ht' : t < κ₁.T + κ₂.T := ht
        show |if t < κ₁.T then S₁.wt k t s else S₂.wt k (t - κ₁.T) s|
          ≤ (4 * κ₁.A) ^ (2 * κ₁.T + 1) + (4 * κ₂.A) ^ (2 * κ₂.T + 1)
        have h3 : κ₁.A ≤ (4 * κ₁.A) ^ (2 * κ₁.T + 1) :=
          (show κ₁.A ≤ 4 * κ₁.A by linarith).trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _))
        have h4 : κ₂.A ≤ (4 * κ₂.A) ^ (2 * κ₂.T + 1) :=
          (show κ₂.A ≤ 4 * κ₂.A by linarith).trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _))
        split_ifs with hr
        · linarith [h₁.wt_le k t hr s]
        · linarith [h₂.wt_le k (t - κ₁.T) (by omega) s]
      grad_smooth := fun t z => by
        by_cases ht : t < κ₁.T
        · rw [hgl ht]; exact (Two.inl E₁ E₂).contDiff.comp (hg1 z)
        · rw [hgr ht]; exact (Two.inr E₁ E₂).contDiff.comp (hg2 z)
      grad_le := fun t _ z e i hi => by
        by_cases ht : t < κ₁.T
        · rw [hgl ht]
          have h3 := poly_comp_right (h₁.grad_smooth z) (by linarith) (h₁.grad_le z) (Two.fstL E₁ E₂) le_rfl Two.opNorm_fstL_le hi e
          have h4 := norm_iter_comp_left_le (hg1 z) (Two.inl E₁ E₂) Two.opNorm_inl_le hi e h3
          refine h4.trans (le_trans (le_of_eq (by ring)) (poly_mono (C := κ₁.C) (c := κ₁.c) (by linarith)
            ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg e)))
        · rw [hgr ht]
          have h3 := poly_comp_right (h₂.grad_smooth z) (by linarith) (h₂.grad_le z) (Two.sndL E₁ E₂) le_rfl Two.opNorm_sndL_le hi e
          have h4 := norm_iter_comp_left_le (hg2 z) (Two.inr E₁ E₂) Two.opNorm_inr_le hi e h3
          refine h4.trans (le_trans (le_of_eq (by ring)) (poly_mono (C := κ₂.C) (c := κ₂.c) (by linarith)
            ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg e)))
      score_smooth := hH.smooth
      score_le := fun z e i hi => (hH.le z e i hi).trans
        (poly_mono (by linarith) (le_max_right _ _) (le_max_right _ _) (norm_nonneg e))
      score_bdd := hH.bdd
      dir_int := hdint
      dir_mom := fun q a => by
        refine (integral_mono (hdint q a) (hdom q a) fun z => hrd q z a).trans ?_
        rw [integral_const_mul, integral_add (h₁.dir_int q a.fst) (h₂.dir_int q a.snd)]
        have h3 := (h₁.dir_mom q a.fst).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (Two.norm_fst_le a) q) (zero_le_one.trans (κ₁.one_le_Cp q)))
        have h4 := (h₂.dir_mom q a.snd).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (Two.norm_snd_le a) q) (zero_le_one.trans (κ₂.one_le_Cp q)))
        calc (2 : ℝ) ^ q * ((∫ z, ‖S₁.read z a.fst‖ ^ q ∂P) + ∫ z, ‖S₂.read z a.snd‖ ^ q ∂P)
            ≤ 2 ^ q * (κ₁.Cp q * ‖a‖ ^ q + κ₂.Cp q * ‖a‖ ^ q) :=
              mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)
          _ = 2 ^ q * (κ₁.Cp q + κ₂.Cp q) * ‖a‖ ^ q := by ring
      op_int := hoint
      op_mom := fun q => by
        refine (integral_mono (hoint q) (hodom q) (hopt q)).trans ?_
        rw [integral_const_mul, integral_add (h₁.op_int q) (h₂.op_int q)]
        calc (2 : ℝ) ^ q * ((∫ x, stackNorm S₁.read x ^ q ∂sampleLaw K b P) + ∫ x, stackNorm S₂.read x ^ q ∂sampleLaw K b P)
            ≤ 2 ^ q * (κ₁.Cp q * √((K : ℝ) * b) ^ q + κ₂.Cp q * √((K : ℝ) * b) ^ q) :=
              mul_le_mul_of_nonneg_left (add_le_add (h₁.op_mom q) (h₂.op_mom q)) (by positivity)
          _ = 2 ^ q * (κ₁.Cp q + κ₂.Cp q) * √((K : ℝ) * b) ^ q := by ring }

end
end CVNet
