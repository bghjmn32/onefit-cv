import PubRecord.CapPub
/-! # One training step: comparing two runs costs `√2` -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

/-- The combined constants: one step, the others expressed through the constants of the two
learners. -/
noncomputable def oneC (κ₁ κ₂ : Const) (CH MH : ℝ) (cH : ℕ) (hC : 1 ≤ CH) (hM : 1 ≤ MH) : Const :=
  have h1 := κ₁.one_le_A
  have h2 := κ₂.one_le_A
  have h3 := κ₁.one_le_C₀
  have h4 := κ₂.one_le_C₀
  have h5 := κ₁.one_le_C
  have h6 := κ₂.one_le_C
  { K := κ₁.K
    T := 1
    c := max (max κ₁.c κ₂.c) cH
    A := 1
    C₀ := κ₁.A * κ₁.C₀ + κ₂.A * κ₂.C₀
    C := 2 * κ₁.A * κ₁.C + 2 * κ₂.A * κ₂.C + CH
    M := MH
    Cp := (κ₁.pair κ₂ CH MH cH hC hM).Cp
    two_le_K := κ₁.two_le_K
    one_le_A := le_rfl
    one_le_C₀ := by nlinarith
    one_le_C := by
      have a1 : 0 ≤ 2 * κ₁.A * κ₁.C := by positivity
      have a2 : 0 ≤ 2 * κ₂.A * κ₂.C := by positivity
      linarith
    one_le_M := hM
    one_le_Cp := (κ₁.pair κ₂ CH MH cH hC hM).one_le_Cp }

section
variable {Z Θ₁ E₁ Θ₂ E₂ : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ₁] [InnerProductSpace ℝ Θ₁] [FiniteDimensional ℝ Θ₁] [MeasurableSpace Θ₁] [BorelSpace Θ₁]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup Θ₂] [InnerProductSpace ℝ Θ₂] [FiniteDimensional ℝ Θ₂] [MeasurableSpace Θ₂] [BorelSpace Θ₂]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  {K b : ℕ}

/-- Both learners take one step at the same time. Parameters and readouts are direct sums, the
gradient map is (step size + extra step size) times gradient on each side, the gradient is
evaluated at the two initial values, and the end point is (decay factor times initial value)
minus the gradient sum of this step. -/
noncomputable def pair1 (S₁ : GDSpec Z Θ₁ E₁ K b) (S₂ : GDSpec Z Θ₂ E₂ K b) (H : Z → WithLp 2 (E₁ × E₂) → ℝ)
    (hH : Measurable (Function.uncurry H)) : MSpec Z (WithLp 2 (Θ₁ × Θ₂)) (WithLp 2 (E₁ × E₂)) K b where
  read z := Two.map (S₁.read z) (S₂.read z)
  grad _ z e := ((S₁.lr 0 + S₁.ext 0) • Two.inl E₁ E₂) (S₁.grad z (Two.fstL E₁ E₂ e))
    + ((S₂.lr 0 + S₂.ext 0) • Two.inr E₁ E₂) (S₂.grad z (Two.sndL E₁ E₂ e))
  score := H
  base k j := if j = 0 then WithLp.toLp 2 (S₁.init k, S₂.init k)
    else WithLp.toLp 2 (S₁.keep 0 • S₁.init k, S₂.keep 0 • S₂.init k)
  coef _ _ := -1
  wt _ _ _ := 1
  meas_read ϑ := (WithLp.measurable_toLp 2 _).comp ((S₁.meas_read ϑ.fst).prodMk (S₂.meas_read ϑ.snd))
  meas_grad _ := by
    have h1 : Measurable fun q : Z × WithLp 2 (E₁ × E₂) =>
        ((S₁.lr 0 + S₁.ext 0) • Two.inl E₁ E₂) (S₁.grad q.1 (Two.fstL E₁ E₂ q.2)) :=
      ((S₁.lr 0 + S₁.ext 0) • Two.inl E₁ E₂).continuous.measurable.comp
        (S₁.meas_grad.comp (measurable_fst.prodMk ((Two.fstL E₁ E₂).continuous.measurable.comp measurable_snd)))
    have h2 : Measurable fun q : Z × WithLp 2 (E₁ × E₂) =>
        ((S₂.lr 0 + S₂.ext 0) • Two.inr E₁ E₂) (S₂.grad q.1 (Two.sndL E₁ E₂ q.2)) :=
      ((S₂.lr 0 + S₂.ext 0) • Two.inr E₁ E₂).continuous.measurable.comp
        (S₂.meas_grad.comp (measurable_fst.prodMk ((Two.sndL E₁ E₂).continuous.measurable.comp measurable_snd)))
    exact h1.add h2
  meas_score := hH

variable (S₁ : GDSpec Z Θ₁ E₁ K b) (S₂ : GDSpec Z Θ₂ E₂ K b) (H : Z → WithLp 2 (E₁ × E₂) → ℝ)
  (hH : Measurable (Function.uncurry H)) (x : CVNet.Pt K b → Z) (k : Fin K) (B : Finset (CVNet.Pt K b))

lemma par_one {Θ E : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (S : GDSpec Z Θ E K b) (hw : ∀ k t s, S.wt k t s = 1) :
    S.par x k B 1 = S.keep 0 • S.init k - (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B,
      (S.lr 0 + S.ext 0) • (ContinuousLinearMap.adjoint (S.read (x s))) (S.grad (x s) (S.read (x s) (S.init k))) := by
  have h : S.par x k B 1 = S.keep 0 • S.init k - S.lr 0 • (S.mom 0 • (0 : Θ) + S.gsum x k B 0 (S.init k))
      - S.ext 0 • S.gsum x k B 0 (S.init k) := rfl
  have h2 : (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B, (S.lr 0 + S.ext 0) •
      (ContinuousLinearMap.adjoint (S.read (x s))) (S.grad (x s) (S.read (x s) (S.init k)))
      = (S.lr 0 + S.ext 0) • S.gsum x k B 0 (S.init k) := by
    unfold GDSpec.gsum
    rw [← Finset.smul_sum, smul_comm]
    simp only [hw, one_smul]
  rw [h, h2]
  module

theorem pair1_pt (h₁ : ∀ k t s, S₁.wt k t s = 1) (h₂ : ∀ k t s, S₂.wt k t s = 1) :
    (pair1 S₁ S₂ H hH).pt x k B 1 = WithLp.toLp 2 (S₁.par x k B 1, S₂.par x k B 1) := by
  have h0 : (pair1 S₁ S₂ H hH).pt x k B 0 = WithLp.toLp 2 (S₁.init k, S₂.init k) := rfl
  have hb : (pair1 S₁ S₂ H hH).base k 1 = WithLp.toLp 2 (S₁.keep 0 • S₁.init k, S₂.keep 0 • S₂.init k) := rfl
  have hg : ∀ s : CVNet.Pt K b, (pair1 S₁ S₂ H hH).wt k 0 s • (ContinuousLinearMap.adjoint ((pair1 S₁ S₂ H hH).read (x s)))
        ((pair1 S₁ S₂ H hH).grad 0 (x s) ((pair1 S₁ S₂ H hH).read (x s) (WithLp.toLp 2 (S₁.init k, S₂.init k))))
      = WithLp.toLp 2
        ((S₁.lr 0 + S₁.ext 0) • (ContinuousLinearMap.adjoint (S₁.read (x s))) (S₁.grad (x s) (S₁.read (x s) (S₁.init k))),
          (S₂.lr 0 + S₂.ext 0) • (ContinuousLinearMap.adjoint (S₂.read (x s))) (S₂.grad (x s) (S₂.read (x s) (S₂.init k)))) := by
    intro s
    show (1 : ℝ) • (ContinuousLinearMap.adjoint (Two.map (S₁.read (x s)) (S₂.read (x s)))) _ = _
    rw [one_smul, Two.adjoint_map]
    refine Two.ext' ?_ ?_
    · show (ContinuousLinearMap.adjoint (S₁.read (x s)))
          ((S₁.lr 0 + S₁.ext 0) • S₁.grad (x s) (S₁.read (x s) (S₁.init k)) + (S₂.lr 0 + S₂.ext 0) • (0 : E₁)) = _
      rw [smul_zero, add_zero, map_smul]
      rfl
    · show (ContinuousLinearMap.adjoint (S₂.read (x s)))
          ((S₁.lr 0 + S₁.ext 0) • (0 : E₂) + (S₂.lr 0 + S₂.ext 0) • S₂.grad (x s) (S₂.read (x s) (S₂.init k))) = _
      rw [smul_zero, zero_add, map_smul]
      rfl
  rw [MSpec.pt_eq, sum_range_one, h0, hb]
  unfold MSpec.gsum
  simp only [hg]
  refine Two.ext' ?_ ?_
  · rw [Two.fst_add']
    show S₁.keep 0 • S₁.init k + (-1 : ℝ) • ((((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B, WithLp.toLp 2 _).fst = S₁.par x k B 1
    rw [par_one x k B S₁ h₁, WithLp.smul_fst, Two.fst_sum, neg_one_smul]
    exact (sub_eq_add_neg _ _).symm
  · rw [Two.snd_add']
    show S₂.keep 0 • S₂.init k + (-1 : ℝ) • ((((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B, WithLp.toLp 2 _).snd = S₂.par x k B 1
    rw [par_one x k B S₂ h₂, WithLp.smul_snd, Two.snd_sum, neg_one_smul]
    exact (sub_eq_add_neg _ _).symm

theorem pair1_phi (h₁ : ∀ k t s, S₁.wt k t s = 1) (h₂ : ∀ k t s, S₂.wt k t s = 1) (ζ : Z) :
    (pair1 S₁ S₂ H hH).phi 1 x k B ζ = H ζ (WithLp.toLp 2 (S₁.read ζ (S₁.par x k B 1), S₂.read ζ (S₂.par x k B 1))) := by
  show H ζ (Two.map (S₁.read ζ) (S₂.read ζ) ((pair1 S₁ S₂ H hH).pt x k B 1)) = _
  rw [pair1_pt S₁ S₂ H hH x k B h₁ h₂]
  rfl

theorem pair1_hyp {κ₁ κ₂ : Const} (hT₁ : 0 < κ₁.T) (hT₂ : 0 < κ₂.T) {S₁ : GDSpec Z Θ₁ E₁ K b} {S₂ : GDSpec Z Θ₂ E₂ K b}
    {P : Measure Z} [IsProbabilityMeasure P] (h₁ : GDHyp S₁ P κ₁.T κ₁.A κ₁.C₀ κ₁.C κ₁.M κ₁.c κ₁.Cp)
    (h₂ : GDHyp S₂ P κ₂.T κ₂.A κ₂.C₀ κ₂.C κ₂.M κ₂.c κ₂.Cp) {H : Z → WithLp 2 (E₁ × E₂) → ℝ} {CH MH : ℝ} {cH : ℕ}
    (hC : 1 ≤ CH) (hM : 1 ≤ MH) (hH : ScoreHyp H CH MH cH) :
    MHyp (pair1 S₁ S₂ H hH.meas) P (oneC κ₁ κ₂ CH MH cH hC hM).T (oneC κ₁ κ₂ CH MH cH hC hM).A
      (oneC κ₁ κ₂ CH MH cH hC hM).C₀ (oneC κ₁ κ₂ CH MH cH hC hM).C (oneC κ₁ κ₂ CH MH cH hC hM).M
      (oneC κ₁ κ₂ CH MH cH hC hM).c (oneC κ₁ κ₂ CH MH cH hC hM).Cp := by
  have hA1 := κ₁.one_le_A
  have hA2 := κ₂.one_le_A
  have hC1 := κ₁.one_le_C
  have hC2 := κ₂.one_le_C
  have hC3 := κ₁.one_le_C₀
  have hC4 := κ₂.one_le_C₀
  have old := pairM_hyp h₁ h₂ hC hM hH
  have hg1 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (E₁ × E₂) => S₁.grad z (Two.fstL E₁ E₂ e) := fun z =>
    (h₁.grad_smooth z).comp (Two.fstL E₁ E₂).contDiff
  have hg2 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (E₁ × E₂) => S₂.grad z (Two.sndL E₁ E₂ e) := fun z =>
    (h₂.grad_smooth z).comp (Two.sndL E₁ E₂).contDiff
  have hG1 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (E₁ × E₂) =>
      ((S₁.lr 0 + S₁.ext 0) • Two.inl E₁ E₂) (S₁.grad z (Two.fstL E₁ E₂ e)) := fun z =>
    ((S₁.lr 0 + S₁.ext 0) • Two.inl E₁ E₂).contDiff.comp (hg1 z)
  have hG2 : ∀ z, ContDiff ℝ 3 fun e : WithLp 2 (E₁ × E₂) =>
      ((S₂.lr 0 + S₂.ext 0) • Two.inr E₁ E₂) (S₂.grad z (Two.sndL E₁ E₂ e)) := fun z =>
    ((S₂.lr 0 + S₂.ext 0) • Two.inr E₁ E₂).contDiff.comp (hg2 z)
  have c1 : |S₁.lr 0 + S₁.ext 0| ≤ 2 * κ₁.A := (abs_add_le _ _).trans (by linarith [h₁.lr_le 0 hT₁, h₁.ext_le 0 hT₁])
  have c2 : |S₂.lr 0 + S₂.ext 0| ≤ 2 * κ₂.A := (abs_add_le _ _).trans (by linarith [h₂.lr_le 0 hT₂, h₂.ext_le 0 hT₂])
  have n1 : ‖(S₁.lr 0 + S₁.ext 0) • Two.inl E₁ E₂‖ ≤ 2 * κ₁.A :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      show ‖(S₁.lr 0 + S₁.ext 0) • Two.inl E₁ E₂ v‖ ≤ 2 * κ₁.A * ‖v‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul c1 ((Two.norm_le_add _).trans (by simp)) (norm_nonneg _) (by positivity)
  have n2 : ‖(S₂.lr 0 + S₂.ext 0) • Two.inr E₁ E₂‖ ≤ 2 * κ₂.A :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      show ‖(S₂.lr 0 + S₂.ext 0) • Two.inr E₁ E₂ v‖ ≤ 2 * κ₂.A * ‖v‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul c2 ((Two.norm_le_add _).trans (by simp)) (norm_nonneg _) (by positivity)
  exact
    { base_le := fun k j _ => by
        show ‖(if j = 0 then WithLp.toLp 2 (S₁.init k, S₂.init k)
          else WithLp.toLp 2 (S₁.keep 0 • S₁.init k, S₂.keep 0 • S₂.init k) : WithLp 2 (Θ₁ × Θ₂))‖ ≤ κ₁.A * κ₁.C₀ + κ₂.A * κ₂.C₀
        have i1 := h₁.init_le k
        have i2 := h₂.init_le k
        split_ifs
        · refine (Two.norm_le_add _).trans ?_
          show ‖S₁.init k‖ + ‖S₂.init k‖ ≤ _
          nlinarith
        · refine (Two.norm_le_add _).trans ?_
          show ‖S₁.keep 0 • S₁.init k‖ + ‖S₂.keep 0 • S₂.init k‖ ≤ _
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul (h₁.keep_le 0 hT₁) i1 (norm_nonneg _) (by linarith))
            (mul_le_mul (h₂.keep_le 0 hT₂) i2 (norm_nonneg _) (by linarith))
      coef_le := fun j _ r _ => by show |(-1 : ℝ)| ≤ 1; norm_num
      wt_le := fun k t _ s => by show |(1 : ℝ)| ≤ 1; norm_num
      grad_smooth := fun _ z => (hG1 z).add (hG2 z)
      grad_le := fun _ _ z e i hi => by
        have h3 := poly_comp_right (h₁.grad_smooth z) (by linarith) (h₁.grad_le z) (Two.fstL E₁ E₂) le_rfl Two.opNorm_fstL_le hi e
        have h4 := norm_iter_comp_left_le (hg1 z) ((S₁.lr 0 + S₁.ext 0) • Two.inl E₁ E₂) n1 hi e h3
        have h5 := poly_comp_right (h₂.grad_smooth z) (by linarith) (h₂.grad_le z) (Two.sndL E₁ E₂) le_rfl Two.opNorm_sndL_le hi e
        have h6 := norm_iter_comp_left_le (hg2 z) ((S₂.lr 0 + S₂.ext 0) • Two.inr E₁ E₂) n2 hi e h5
        have e1 : iteratedFDeriv ℝ i ((pair1 S₁ S₂ H hH.meas).grad 0 z) e
            = iteratedFDeriv ℝ i (fun e : WithLp 2 (E₁ × E₂) =>
                ((S₁.lr 0 + S₁.ext 0) • Two.inl E₁ E₂) (S₁.grad z (Two.fstL E₁ E₂ e))) e
              + iteratedFDeriv ℝ i (fun e : WithLp 2 (E₁ × E₂) =>
                ((S₂.lr 0 + S₂.ext 0) • Two.inr E₁ E₂) (S₂.grad z (Two.sndL E₁ E₂ e))) e :=
          iteratedFDeriv_add_apply (((hG1 z).of_le (by exact_mod_cast hi)).contDiffAt)
            (((hG2 z).of_le (by exact_mod_cast hi)).contDiffAt)
        show ‖iteratedFDeriv ℝ i ((pair1 S₁ S₂ H hH.meas).grad 0 z) e‖
          ≤ (2 * κ₁.A * κ₁.C + 2 * κ₂.A * κ₂.C + CH) * (1 + ‖e‖) ^ max (max κ₁.c κ₂.c) cH
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        have p1 : κ₁.C * (1 + ‖e‖) ^ κ₁.c ≤ κ₁.C * (1 + ‖e‖) ^ max (max κ₁.c κ₂.c) cH :=
          poly_mono (by linarith) le_rfl ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg e)
        have p2 : κ₂.C * (1 + ‖e‖) ^ κ₂.c ≤ κ₂.C * (1 + ‖e‖) ^ max (max κ₁.c κ₂.c) cH :=
          poly_mono (by linarith) le_rfl ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg e)
        have p3 : 0 ≤ CH * (1 + ‖e‖) ^ max (max κ₁.c κ₂.c) cH := by positivity
        have q1 := mul_le_mul_of_nonneg_left p1 (show 0 ≤ 2 * κ₁.A by linarith)
        have q2 := mul_le_mul_of_nonneg_left p2 (show 0 ≤ 2 * κ₂.A by linarith)
        simp only [one_pow, one_mul] at h4 h6
        nlinarith
      score_smooth := hH.smooth
      score_le := fun z e i hi => (hH.le z e i hi).trans
        (poly_mono (by linarith) (by
          show CH ≤ 2 * κ₁.A * κ₁.C + 2 * κ₂.A * κ₂.C + CH
          have a1 : 0 ≤ 2 * κ₁.A * κ₁.C := by positivity
          have a2 : 0 ≤ 2 * κ₂.A * κ₂.C := by positivity
          linarith) (le_max_right _ _) (norm_nonneg e))
      score_bdd := hH.bdd
      dir_int := old.dir_int
      dir_mom := old.dir_mom
      op_int := old.op_int
      op_mom := old.op_mom }
end

section
variable {κ₁ κ₂ : Const}

/-- A pair of runs with one training step each and any joint score is again an instance with one
training step. -/
noncomputable def oneMInst (hT₁ : κ₁.T = 1) (hT₂ : κ₂.T = 1) (J : Duel.{u} κ₁ κ₂) (H : J.Z → WithLp 2 (J.E × J.E') → ℝ)
    {CH MH : ℝ} {cH : ℕ} (hC : 1 ≤ CH) (hM : 1 ≤ MH) (hH : ScoreHyp H CH MH cH) : MInst.{u} (oneC κ₁ κ₂ CH MH cH hC hM) where
  b := J.b
  two_le_b := J.two_le_b
  Z := J.Z
  Θ := WithLp 2 (J.Θ × J.Θ')
  E := WithLp 2 (J.E × J.E')
  P := J.P
  S := pair1 J.S J.S' H hH.meas
  hyp := pair1_hyp (by omega) (by omega) J.hyp J.hyp' hC hM hH

theorem oneMInst_cv (hT₁ : κ₁.T = 1) (hT₂ : κ₂.T = 1) (J : Duel.{u} κ₁ κ₂) (H : J.Z → WithLp 2 (J.E × J.E') → ℝ)
    {CH MH : ℝ} {cH : ℕ} (hC : 1 ≤ CH) (hM : 1 ≤ MH) (hH : ScoreHyp H CH MH cH) (h₁ : ∀ k t s, J.S.wt k t s = 1)
    (h₂ : ∀ k t s, J.S'.wt k t s = 1) : (oneMInst hT₁ hT₂ J H hC hM hH).cv = J.joint H hH := by
  refine CVArray.ext_phi fun x k B ζ => ?_
  rw [J.joint_phi H hH x k B ζ, hT₁, hT₂]
  exact pair1_phi J.S J.S' H hH.meas x k B h₁ h₂ ζ

theorem one_joint_cn (hT₁ : κ₁.T = 1) (hT₂ : κ₂.T = 1) {CH MH : ℝ} (cH : ℕ) (hC : 1 ≤ CH) (hM : 1 ≤ MH) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Duel.{u} κ₁ κ₂) (H : J.Z → WithLp 2 (J.E × J.E') → ℝ) (hH : ScoreHyp H CH MH cH),
      (∀ k t s, J.S.wt k t s = 1) → (∀ k t s, J.S'.wt k t s = 1) →
        (J.joint H hH).Cn J.P ≤ (J.joint H hH).Dn J.P + C * J.n ^ (-(1 / 2) + ε) := by
  obtain ⟨C, h0, h⟩ := NetPrice.one_step_cn.{u} (κ := (oneC κ₁ κ₂ CH MH cH hC hM).multi) rfl hε
  refine ⟨C, h0, fun J H hH h₁ h₂ => ?_⟩
  have h3 := h (oneMInst hT₁ hT₂ J H hC hM hH).toInst
  rw [(oneMInst hT₁ hT₂ J H hC hM hH).toInst_cv, oneMInst_cv hT₁ hT₂ J H hC hM hH h₁ h₂] at h3
  exact h3
end

end PubRecord
