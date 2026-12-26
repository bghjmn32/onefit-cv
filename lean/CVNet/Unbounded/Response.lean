import CVNet.Unbounded.AugmentResponse
import CVNet.Unbounded.Bars
/-! # The main theorems for an unbounded response -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- The hypotheses of the main reading theorem when the response `y z` may occur in the growth
bounds; `y` need not be bounded, only its moments of all orders are. -/
structure LHypR (S : LSpec Z Θ E K b) (P : Measure Z) (y : Z → ℝ) (T : ℕ) (A C₀ C : ℝ) (c : ℕ) (Cp : ℕ → ℝ) : Prop where
  init_le : ∀ k, ‖S.init k‖ ≤ C₀
  α_le : ∀ t < T, ∀ τ ≤ t, |S.α t τ| ≤ A
  β_le : ∀ t < T, ∀ τ ≤ t, |S.β t τ| ≤ A
  γ_le : ∀ t < T, ∀ τ ≤ t, |S.γ t τ| ≤ A
  wt_le : ∀ k, ∀ t < T, ∀ s, |S.wt k t s| ≤ A
  grad_smooth : ∀ t z, ContDiff ℝ 3 (S.grad t z)
  grad_le : ∀ t < T, ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.grad t z) e‖ ≤ C * (1 + |y z| + ‖e‖) ^ c
  score_smooth : ∀ z, ContDiff ℝ 3 (S.score z)
  score_le : ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.score z) e‖ ≤ C * (1 + |y z| + ‖e‖) ^ c
  dir_int : ∀ (q : ℕ) (ϑ : Θ), Integrable (fun z => ‖S.read z ϑ‖ ^ q) P
  dir_mom : ∀ (q : ℕ) (ϑ : Θ), ∫ z, ‖S.read z ϑ‖ ^ q ∂P ≤ Cp q * ‖ϑ‖ ^ q
  op_int : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => stackNorm S.read x ^ q) (sampleLaw K b P)
  op_mom : ∀ q : ℕ, ∫ x, stackNorm S.read x ^ q ∂sampleLaw K b P ≤ Cp q * √((K : ℝ) * b) ^ q
  resp_meas : Measurable y
  resp_int : ∀ q : ℕ, Integrable (fun z => |y z| ^ q) P
  resp_mom : ∀ q : ℕ, ∫ z, |y z| ^ q ∂P ≤ Cp q

namespace LSpec

theorem toM_hypR (κ : ConstP) {S : LSpec Z Θ E K b} {P : Measure Z} {y : Z → ℝ} (h : LHypR S P y κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) :
    MHypR (S.toM κ.T) P y κ.hist.T κ.hist.A κ.hist.C₀ κ.hist.C κ.hist.c κ.hist.Cp := by
  have hA := κ.one_le_A
  have hT : (0 : ℝ) ≤ κ.T := Nat.cast_nonneg _
  have hX1 : (1 : ℝ) ≤ 2 * ((κ.T : ℝ) + 1) * κ.A := by nlinarith
  have hpow : ∀ t ≤ κ.T + 1, (2 * ((κ.T : ℝ) + 1) * κ.A) ^ t ≤ κ.histX := fun t ht => pow_le_pow_right₀ hX1 ht
  exact
    { base_le := fun k j hj => by
        show ‖(if j = κ.T then unA S.α κ.T else qA S.α S.γ j) • S.init k‖ ≤ κ.histX * κ.C₀
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul ?_ (h.init_le k) (norm_nonneg _) (zero_le_one.trans κ.one_le_histX)
        split_ifs with h1
        · exact (abs_unA_le hA rfl h.α_le le_rfl).trans (hpow _ (Nat.le_succ _))
        · have h2 : j < κ.T := lt_of_le_of_ne hj h1
          exact (abs_qA_le hA rfl h.α_le h.γ_le h2).trans (hpow _ (by omega))
      coef_le := fun j hj r _ => by
        show |if j = κ.T then unC S.α S.β r κ.T else qC S.α S.β S.γ r j| ≤ κ.histX
        split_ifs with h1
        · exact (abs_unC_le hA rfl h.α_le h.β_le r le_rfl).trans (hpow _ (Nat.le_succ _))
        · have h2 : j < κ.T := lt_of_le_of_ne hj h1
          exact (abs_qC_le hA rfl h.α_le h.β_le h.γ_le r h2).trans (hpow _ (by omega))
      wt_le := fun k t ht s => by
        have h1 : κ.A ≤ (2 * ((κ.T : ℝ) + 1) * κ.A) ^ 1 := by rw [pow_one]; nlinarith
        exact (h.wt_le k t ht s).trans (h1.trans (hpow 1 (by omega)))
      grad_smooth := h.grad_smooth
      grad_le := h.grad_le
      score_smooth := h.score_smooth
      score_le := h.score_le
      dir_int := h.dir_int
      dir_mom := h.dir_mom
      op_int := h.op_int
      op_mom := h.op_mom
      resp_meas := h.resp_meas
      resp_int := h.resp_int
      resp_mom := h.resp_mom }

/-- Adds a scalar coordinate to the parameters (initial value 1, training gradient identically
zero) and a component `y z · θ_aux` to the readout; history weights and sample weights are
unchanged. -/
noncomputable def aug (S : LSpec Z Θ E K b) {y : Z → ℝ} (hy : Measurable y) : LSpec Z (WithLp 2 (Θ × ℝ)) (WithLp 2 (E × ℝ)) K b where
  read z := Two.map (S.read z) (y z • ContinuousLinearMap.id ℝ ℝ)
  grad t z e := Two.inl E ℝ (bmp (e.snd - y z) • S.grad t z e.fst)
  score z e := bmp (e.snd - y z) • S.score z e.fst
  init k := WithLp.toLp 2 (S.init k, 1)
  α := S.α
  β := S.β
  γ := S.γ
  wt := S.wt
  meas_read := ((S.toM 0).aug hy).meas_read
  meas_grad := ((S.toM 0).aug hy).meas_grad
  meas_score := ((S.toM 0).aug hy).meas_score

theorem aug_toM (S : LSpec Z Θ E K b) {y : Z → ℝ} (hy : Measurable y) (hα : ∀ t, ∑ τ ∈ range (t + 1), S.α t τ = 1)
    (hγ : ∀ t, ∑ τ ∈ range (t + 1), S.γ t τ = 1) (T : ℕ) : (S.aug hy).toM T = (S.toM T).aug hy := by
  have h1 : ∀ t, unA S.α t = 1 := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      cases t with
      | zero => exact unA_zero S.α
      | succ t =>
        rw [unA_succ, ← hα t]
        exact sum_congr rfl fun τ hτ => by rw [ih τ (mem_range.mp hτ), mul_one]
  have h2 : ∀ t, qA S.α S.γ t = 1 := by
    intro t
    unfold qA
    rw [← hγ t]
    exact sum_congr rfl fun τ _ => by rw [h1 τ, mul_one]
  have h3 : ((S.aug hy).toM T).base = ((S.toM T).aug hy).base := by
    funext k j
    show (if j = T then unA S.α T else qA S.α S.γ j) • (WithLp.toLp 2 (S.init k, (1 : ℝ)) : WithLp 2 (Θ × ℝ))
      = WithLp.toLp 2 ((if j = T then unA S.α T else qA S.α S.γ j) • S.init k, (1 : ℝ))
    simp only [h1, h2, ite_self, one_smul]
  exact congrArg (fun f => { (S.toM T).aug hy with base := f }) h3

theorem aug_toCV (S : LSpec Z Θ E K b) {y : Z → ℝ} (hy : Measurable y) (hα : ∀ t, ∑ τ ∈ range (t + 1), S.α t τ = 1)
    (hγ : ∀ t, ∑ τ ∈ range (t + 1), S.γ t τ = 1) (T : ℕ) : (S.aug hy).toCV T = S.toCV T := by
  rw [← toM_toCV, S.aug_toM hy hα hγ, MSpec.aug_toCV, toM_toCV]

end LSpec
end

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem LHypR.aug (κ : ConstP) {b : ℕ} (hb : 2 ≤ b) {S : LSpec Z Θ E κ.K b} {P : Measure Z} [IsProbabilityMeasure P] {y : Z → ℝ}
    (h : LHypR S P y κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) :
    LHypP (S.aug h.resp_meas) P κ.resp.T κ.resp.A κ.resp.C₀ κ.resp.C κ.resp.c κ.resp.Cp := by
  have h1 := MHypR.aug κ.hist hb (LSpec.toM_hypR κ h)
  exact
    { init_le := fun k => by
        refine (Two.norm_le_add _).trans (add_le_add (h.init_le k) ?_)
        show ‖(1 : ℝ)‖ ≤ 1
        rw [norm_one]
      α_le := h.α_le
      β_le := h.β_le
      γ_le := h.γ_le
      wt_le := h.wt_le
      grad_smooth := h1.grad_smooth
      grad_le := h1.grad_le
      score_smooth := h1.score_smooth
      score_le := h1.score_le
      dir_int := h1.dir_int
      dir_mom := h1.dir_mom
      op_int := h1.op_int
      op_mom := h1.op_mom }

end

/-- A problem instance for the linear-history training rule with a response `y` that may be
unbounded. -/
structure LInstR (κ : ConstP) : Type (u + 1) where
  b : ℕ
  two_le_b : 2 ≤ b
  Z : Type u
  Θ : Type u
  E : Type u
  [mZ : MeasurableSpace Z]
  [nΘ : NormedAddCommGroup Θ]
  [iΘ : InnerProductSpace ℝ Θ]
  [fΘ : FiniteDimensional ℝ Θ]
  [mΘ : MeasurableSpace Θ]
  [bΘ : BorelSpace Θ]
  [nE : NormedAddCommGroup E]
  [iE : InnerProductSpace ℝ E]
  [fE : FiniteDimensional ℝ E]
  [mE : MeasurableSpace E]
  [bE : BorelSpace E]
  P : Measure Z
  [hP : IsProbabilityMeasure P]
  S : LSpec Z Θ E κ.K b
  y : Z → ℝ
  hyp : LHypR S P y κ.T κ.A κ.C₀ κ.C κ.c κ.Cp

attribute [instance] LInstR.mZ LInstR.nΘ LInstR.iΘ LInstR.fΘ LInstR.mΘ LInstR.bΘ LInstR.nE LInstR.iE LInstR.fE LInstR.mE
  LInstR.bE LInstR.hP

namespace LInstR
variable {κ : ConstP} (I : LInstR.{u} κ)

/-- Law of the sample: `n = K b` independent identically distributed points. -/
noncomputable abbrev law : Measure (Pt κ.K I.b → I.Z) := sampleLaw κ.K I.b I.P
/-- `n = K b`. -/
noncomputable def n : ℝ := (κ.K : ℝ) * I.b
/-- The `K`-fold procedure. -/
noncomputable def cv : CVArray I.Z κ.K I.b := I.S.toCV κ.T

/-- Unrolls the history weights and then moves the response into the readout; the rows of the
history weights need not sum to 1. -/
noncomputable def toMInstP : MInstP.{u} κ.hist.resp where
  b := I.b
  two_le_b := I.two_le_b
  Z := I.Z
  Θ := WithLp 2 (I.Θ × ℝ)
  E := WithLp 2 (I.E × ℝ)
  P := I.P
  S := (I.S.toM κ.T).aug I.hyp.resp_meas
  hyp := MHypR.aug κ.hist I.two_le_b (LSpec.toM_hypR κ I.hyp)

theorem toMInstP_cv : I.toMInstP.cv = I.cv :=
  ((I.S.toM κ.T).aug_toCV I.hyp.resp_meas κ.T).trans (I.S.toM_toCV κ.T)

theorem toMInstP_dfold : I.toMInstP.S.dfold κ.hist.resp.T = I.S.dfold κ.T := by
  have hg : ∀ t z, Differentiable ℝ (I.S.grad t z) := fun t z => (I.hyp.grad_smooth t z).differentiable (by norm_num)
  have hs : ∀ z, Differentiable ℝ (I.S.score z) := fun z => (I.hyp.score_smooth z).differentiable (by norm_num)
  refine ((I.S.toM κ.T).aug_dfold I.hyp.resp_meas hg hs κ.T).trans ?_
  funext x a
  exact I.S.toM_dfold κ.T hg hs x a

theorem n_pos : 0 < I.n := I.toMInstP.n_pos

end LInstR

/-- An instance without a response is an instance with response `y = 0`, with the same constants. -/
noncomputable def LInstP.toR {κ : ConstP} (I : LInstP.{u} κ) : LInstR.{u} κ where
  b := I.b
  two_le_b := I.two_le_b
  Z := I.Z
  Θ := I.Θ
  E := I.E
  P := I.P
  S := I.S
  y := fun _ => 0
  hyp :=
    { init_le := I.hyp.init_le
      α_le := I.hyp.α_le
      β_le := I.hyp.β_le
      γ_le := I.hyp.γ_le
      wt_le := I.hyp.wt_le
      grad_smooth := I.hyp.grad_smooth
      grad_le := fun t ht z e i hi => by rw [abs_zero, add_zero]; exact I.hyp.grad_le t ht z e i hi
      score_smooth := I.hyp.score_smooth
      score_le := fun z e i hi => by rw [abs_zero, add_zero]; exact I.hyp.score_le z e i hi
      dir_int := I.hyp.dir_int
      dir_mom := I.hyp.dir_mom
      op_int := I.hyp.op_int
      op_mom := I.hyp.op_mom
      resp_meas := measurable_const
      resp_int := fun _ => integrable_const _
      resp_mom := fun q => by
        rw [integral_const, probReal_univ, one_smul, abs_zero]
        exact (pow_le_one₀ le_rfl zero_le_one).trans (κ.one_le_Cp q) }

theorem LInstP.toR_cv {κ : ConstP} (I : LInstP.{u} κ) : I.toR.cv = I.cv := rfl

/-- The main theorem for an unbounded response. Training follows the linear-history rule,
tangents follow the tangent recursion, and the estimators are `Ĉ_h`, `Ĉ_h^ξ` and `V̂` with
deletion and retraining. The gradient of the training loss and the score may depend on the
response `y z`; their derivatives of orders zero to three are at most `C (1 + |y z| + ‖e‖)^c`,
and `y` only needs bounded moments of all orders, so regression with squared loss and Gaussian
noise is included. Constants and thresholds depend on the table `κ` only. (1) `E|V̂ - s²| ≤ C
n^{-1/2+ε}`, and for `1 ≤ h ≤ b` the error of the reading from a single training pass is at most
`C n^ε (h/n + h^{-1/2} + n^{-1/2})`. (2) For `b ≥ N` and `s² ≥ σ²` four conclusions hold together
for both readings from a single training pass (`b^τ ≤ h ≤ b^{1-τ}`) and for deletion and
retraining: the coverage is within `η` of `1 - α`, and the ratio of widths differs from 1 by at
most `η` in mean absolute value. -/
theorem trace_reading_history_rad_response (κ : ConstP) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ I : LInstR.{u} κ,
      (Integrable (fun x => I.cv.Vhat x) I.law ∧ ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε)) ∧
      ∀ h : ℕ, 1 ≤ h → h ≤ I.b →
        ReadRad I.cv I.P (I.S.dfold κ.T) h (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : LInstR.{u} κ,
      N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → BarsOK I.cv I.P (I.S.dfold κ.T) τ z α η) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C₁, hC₁0, h1⟩ := MInstP.vhat_L1.{u} κ.hist.resp hε
    obtain ⟨C₂, hC₂0, h2⟩ := MInstP.readRad.{u} κ.hist.resp hε
    refine ⟨C₁ + C₂, by positivity, fun I => ?_⟩
    have hn : 0 < I.n := I.n_pos
    have e1 := h1 I.toMInstP
    rw [I.toMInstP_cv] at e1
    refine ⟨⟨e1.1, e1.2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn.le _))⟩, fun h hh hb => ?_⟩
    have r := h2 I.toMInstP h hh hb
    rw [I.toMInstP_cv, I.toMInstP_dfold] at r
    have hle : C₂ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
        ≤ (C₁ + C₂) * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn.le _)) (by positivity)
    exact ⟨r.chat.trans hle, r.var.trans hle, r.varSign.trans hle, r.intChat, r.intChatSign, r.int, r.intSign⟩
  · obtain ⟨N, hN⟩ := MInstP.bars_ok.{u} κ.hist.resp hσ hz hτ hη
    refine ⟨N, fun I hb hs => ?_⟩
    have h := hN I.toMInstP hb (by rw [I.toMInstP_cv]; exact hs)
    rw [I.toMInstP_cv, I.toMInstP_dfold] at h
    exact h

end CVNet
