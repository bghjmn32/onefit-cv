import CVNet.Reading.AsTable
import CVNet.Reading.History
/-! # Main theorem for general linear history updates -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section bounds
variable {α β γ : ℕ → ℕ → ℝ} {A X : ℝ} {T : ℕ}

theorem abs_sum_hist_le {f g : ℕ → ℝ} {t : ℕ} (hA : 0 ≤ A) (hX : 1 ≤ X) (hg : ∀ τ ≤ t, |g τ| ≤ A) (hf : ∀ τ ≤ t, |f τ| ≤ X ^ τ) :
    |∑ τ ∈ range (t + 1), g τ * f τ| ≤ (t + 1) * A * X ^ t := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ τ ∈ range (t + 1), |g τ * f τ| ≤ A * X ^ t := fun τ hτ => by
    have h2 := Nat.lt_succ_iff.1 (mem_range.1 hτ)
    rw [abs_mul]
    exact mul_le_mul (hg τ h2) ((hf τ h2).trans (pow_le_pow_right₀ hX h2)) (abs_nonneg _) hA
  refine (sum_le_sum h1).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem abs_unA_le (hA : 1 ≤ A) (hX : X = 2 * (T + 1) * A) (hα : ∀ t < T, ∀ τ ≤ t, |α t τ| ≤ A) {t : ℕ} (ht : t ≤ T) :
    |unA α t| ≤ X ^ t := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rw [unA_zero]; norm_num
    | succ t =>
      have h1 : t < T := ht
      rw [unA_succ]
      refine (abs_sum_hist_le (by linarith) hX1 (hα t h1) fun τ hτ => ih τ (Nat.lt_succ_of_le hτ) (hτ.trans h1.le)).trans ?_
      rw [pow_succ, mul_comm (X ^ t)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h2 : (t : ℝ) + 1 ≤ T := by exact_mod_cast h1
      rw [hX]; nlinarith

theorem abs_unC_le (hA : 1 ≤ A) (hX : X = 2 * (T + 1) * A) (hα : ∀ t < T, ∀ τ ≤ t, |α t τ| ≤ A)
    (hβ : ∀ t < T, ∀ τ ≤ t, |β t τ| ≤ A) (r : ℕ) {t : ℕ} (ht : t ≤ T) : |unC α β r t| ≤ X ^ t := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rw [unC_zero]; norm_num
    | succ t =>
      have h1 : t < T := ht
      have h3 := abs_sum_hist_le (by linarith : (0 : ℝ) ≤ A) hX1 (hα t h1)
        fun τ hτ => ih τ (Nat.lt_succ_of_le hτ) (hτ.trans h1.le)
      have h4 : |if r < t + 1 then β t r else 0| ≤ A := by
        split_ifs with h5
        · exact hβ t h1 r (Nat.lt_succ_iff.1 h5)
        · rw [abs_zero]; linarith
      have h6 : 1 ≤ X ^ t := one_le_pow₀ hX1
      have h2 : (t : ℝ) + 1 ≤ T := by exact_mod_cast h1
      rw [unC_succ]
      refine (abs_sub _ _).trans ((add_le_add h3 h4).trans ?_)
      have h7 : A ≤ A * X ^ t := le_mul_of_one_le_right (by linarith) h6
      have h8 : ((t : ℝ) + 1) * A * X ^ t + A * X ^ t ≤ X * X ^ t := by
        have h9 : ((t : ℝ) + 1) * A + A ≤ X := by rw [hX]; nlinarith
        calc ((t : ℝ) + 1) * A * X ^ t + A * X ^ t = (((t : ℝ) + 1) * A + A) * X ^ t := by ring
          _ ≤ X * X ^ t := mul_le_mul_of_nonneg_right h9 (by positivity)
      rw [pow_succ, mul_comm (X ^ t)]
      linarith

theorem abs_qA_le (hA : 1 ≤ A) (hX : X = 2 * (T + 1) * A) (hα : ∀ t < T, ∀ τ ≤ t, |α t τ| ≤ A)
    (hγ : ∀ t < T, ∀ τ ≤ t, |γ t τ| ≤ A) {t : ℕ} (ht : t < T) : |qA α γ t| ≤ X ^ (t + 1) := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith
  refine (abs_sum_hist_le (by linarith) hX1 (hγ t ht) fun τ hτ => abs_unA_le hA hX hα (hτ.trans ht.le)).trans ?_
  rw [pow_succ, mul_comm (X ^ t)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 : (t : ℝ) + 1 ≤ T := by exact_mod_cast ht
  rw [hX]; nlinarith

theorem abs_qC_le (hA : 1 ≤ A) (hX : X = 2 * (T + 1) * A) (hα : ∀ t < T, ∀ τ ≤ t, |α t τ| ≤ A)
    (hβ : ∀ t < T, ∀ τ ≤ t, |β t τ| ≤ A) (hγ : ∀ t < T, ∀ τ ≤ t, |γ t τ| ≤ A) (r : ℕ) {t : ℕ} (ht : t < T) :
    |qC α β γ r t| ≤ X ^ (t + 1) := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith
  refine (abs_sum_hist_le (by linarith) hX1 (hγ t ht) fun τ hτ => abs_unC_le hA hX hα hβ r (hτ.trans ht.le)).trans ?_
  rw [pow_succ, mul_comm (X ^ t)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 : (t : ℝ) + 1 ≤ T := by exact_mod_cast ht
  rw [hX]; nlinarith

end bounds

/-- Growth factor `(2 (T+1) A)^{T+1}` caused by unrolling the history weights. -/
noncomputable def Const.histX (κ : Const) : ℝ := (2 * ((κ.T : ℝ) + 1) * κ.A) ^ (κ.T + 1)

theorem Const.one_le_histX (κ : Const) : 1 ≤ κ.histX := by
  have hA := κ.one_le_A
  have hT : (0 : ℝ) ≤ κ.T := Nat.cast_nonneg _
  exact one_le_pow₀ (by nlinarith)

/-- Constants after unrolling the history weights: `A ↦ X`, `C₀ ↦ X C₀` with `X = (2 (T+1)
A)^{T+1}`; the others are unchanged. -/
noncomputable def Const.hist (κ : Const) : Const :=
  { K := κ.K
    T := κ.T
    c := κ.c
    A := κ.histX
    C₀ := κ.histX * κ.C₀
    C := κ.C
    M := κ.M
    Cp := κ.Cp
    two_le_K := κ.two_le_K
    one_le_A := κ.one_le_histX
    one_le_C₀ := one_le_mul_of_one_le_of_one_le κ.one_le_histX κ.one_le_C₀
    one_le_C := κ.one_le_C
    one_le_M := κ.one_le_M
    one_le_Cp := κ.one_le_Cp }

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- The hypotheses of the main reading theorem. First five: the initial value and the four weight
tables are uniformly bounded, for `t < T` and `τ ≤ t` only. Middle five: the gradient map at one
sample and the evaluation loss are three times continuously differentiable with derivatives of
polynomial growth, and the evaluation loss is bounded. Last four: all directional moments of the
features and all moments of the operator norm of the data matrix (true for sub-Gaussian features
with `d ≤ C₀ n`, see `tanh_network_history`). -/
structure LHyp (S : LSpec Z Θ E K b) (P : Measure Z) (T : ℕ) (A C₀ C M : ℝ) (c : ℕ) (Cp : ℕ → ℝ) : Prop where
  init_le : ∀ k, ‖S.init k‖ ≤ C₀
  α_le : ∀ t < T, ∀ τ ≤ t, |S.α t τ| ≤ A
  β_le : ∀ t < T, ∀ τ ≤ t, |S.β t τ| ≤ A
  γ_le : ∀ t < T, ∀ τ ≤ t, |S.γ t τ| ≤ A
  wt_le : ∀ k, ∀ t < T, ∀ s, |S.wt k t s| ≤ A
  grad_smooth : ∀ t z, ContDiff ℝ 3 (S.grad t z)
  grad_le : ∀ t < T, ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.grad t z) e‖ ≤ C * (1 + ‖e‖) ^ c
  score_smooth : ∀ z, ContDiff ℝ 3 (S.score z)
  score_le : ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.score z) e‖ ≤ C * (1 + ‖e‖) ^ c
  score_bdd : ∀ z e, |S.score z e| ≤ M
  dir_int : ∀ (q : ℕ) (ϑ : Θ), Integrable (fun z => ‖S.read z ϑ‖ ^ q) P
  dir_mom : ∀ (q : ℕ) (ϑ : Θ), ∫ z, ‖S.read z ϑ‖ ^ q ∂P ≤ Cp q * ‖ϑ‖ ^ q
  op_int : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => stackNorm S.read x ^ q) (sampleLaw K b P)
  op_mom : ∀ q : ℕ, ∫ x, stackNorm S.read x ^ q ∂sampleLaw K b P ≤ Cp q * √((K : ℝ) * b) ^ q

namespace LSpec

/-- The `K`-fold procedure of a history update: loss at the test point of the model trained for
`T` steps with the points `D` deleted. -/
noncomputable def toCV (S : LSpec Z Θ E K b) (T : ℕ) : CVArray Z K b where
  φ := S.phi T
  reads := by
    have h : ((S.toM T).toCV T).φ = S.phi T := by funext x k D ζ; exact S.toM_phi T x k D ζ
    rw [← h]
    exact ((S.toM T).toCV T).reads
  meas := by
    have h : ((S.toM T).toCV T).φ = S.phi T := by funext x k D ζ; exact S.toM_phi T x k D ζ
    rw [← h]
    exact ((S.toM T).toCV T).meas

theorem toM_toCV (S : LSpec Z Θ E K b) (T : ℕ) : (S.toM T).toCV T = S.toCV T :=
  CVArray.ext_phi fun x k D ζ => S.toM_phi T x k D ζ

theorem toM_hyp (κ : Const) {S : LSpec Z Θ E K b} {P : Measure Z} (h : LHyp S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp) :
    MHyp (S.toM κ.T) P κ.hist.T κ.hist.A κ.hist.C₀ κ.hist.C κ.hist.M κ.hist.c κ.hist.Cp := by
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
      score_bdd := h.score_bdd
      dir_int := h.dir_int
      dir_mom := h.dir_mom
      op_int := h.op_int
      op_mom := h.op_mom }

end LSpec
end

/-- A problem instance for history updates: fold size `b ≥ 2`, sample space, parameter space,
readout space, sample law and training rule are arbitrary; all instances share the constants `κ`. -/
structure LInst (κ : Const) : Type (u + 1) where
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
  hyp : LHyp S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp

attribute [instance] LInst.mZ LInst.nΘ LInst.iΘ LInst.fΘ LInst.mΘ LInst.bΘ LInst.nE LInst.iE LInst.fE LInst.mE
  LInst.bE LInst.hP

namespace LInst
variable {κ : Const} (I : LInst.{u} κ)

/-- Law of the sample: `n = K b` independent identically distributed points. -/
noncomputable abbrev law : Measure (Pt κ.K I.b → I.Z) := sampleLaw κ.K I.b I.P
/-- `n = K b`. -/
noncomputable def n : ℝ := (κ.K : ℝ) * I.b
/-- The `K`-fold procedure. -/
noncomputable def cv : CVArray I.Z κ.K I.b := I.S.toCV κ.T

/-- The deterministic readout estimator: `Ĉ_h = b²/(h² n) ∑_{k≠l} ∑_{i∈A_k, j∈A_l} Δ̇_ij
Δ̇_ji`. -/
noncomputable def Chat (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (x : Pt κ.K I.b → I.Z) : ℝ :=
  (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
    ∑ i ∈ a k, ∑ j ∈ a l, center (I.S.dfold κ.T x a) (k, i) (l, j) * center (I.S.dfold κ.T x a) (l, j) (k, i)

/-- `Ĉ_h^ξ` with one independent set of signs `ξ_j^{(k,l)} = sg (e k (l, j))` for every ordered
fold pair. For one sign per source, see `ChatRad`. -/
noncomputable def ChatXi (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (e : PairSigns κ.K I.b) (x : Pt κ.K I.b → I.Z) : ℝ :=
  (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
    ∑ i ∈ a k, (∑ j ∈ a l, sg (e k (l, j)) * center (I.S.dfold κ.T x a) (k, i) (l, j))
      * (∑ j ∈ a l, sg (e k (l, j)) * center (I.S.dfold κ.T x a) (l, j) (k, i))

/-- The form used in the implementation: every unordered fold pair once and doubled, with one set
of signs used in both directions. -/
noncomputable def ChatXiOnce (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (e : PairSigns κ.K I.b) (x : Pt κ.K I.b → I.Z) : ℝ :=
  (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k < l then
    2 * ∑ i ∈ a k, (∑ j ∈ a l, sg (e k (l, j)) * center (I.S.dfold κ.T x a) (k, i) (l, j))
      * (∑ j ∈ a l, sg (e k (l, j)) * center (I.S.dfold κ.T x a) (l, j) (k, i)) else 0

/-- The instance of a linear multistep method obtained by unrolling the history weights. -/
noncomputable def toMInst : MInst.{u} κ.hist where
  b := I.b
  two_le_b := I.two_le_b
  Z := I.Z
  Θ := I.Θ
  E := I.E
  P := I.P
  S := I.S.toM κ.T
  hyp := LSpec.toM_hyp κ I.hyp

theorem toMInst_cv : I.toMInst.cv = I.cv := I.S.toM_toCV κ.T

theorem toMInst_dfold : I.toMInst.S.dfold κ.hist.T = I.S.dfold κ.T := by
  funext x a
  exact I.S.toM_dfold κ.T (fun t z => (I.hyp.grad_smooth t z).differentiable (by norm_num))
    (fun z => (I.hyp.score_smooth z).differentiable (by norm_num)) x a

end LInst

namespace Reading

theorem readErr_linst (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : LInst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
    ReadErr I.cv I.P (I.S.dfold κ.T) h (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) := by
  obtain ⟨C, hC0, hC⟩ := readErr_minst.{u} κ.hist hε
  refine ⟨C, hC0, fun I h hh hb => ?_⟩
  have h1 := hC I.toMInst h hh hb
  rw [I.toMInst_cv, I.toMInst_dfold] at h1
  exact h1

theorem readCov_linst (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ}
    (hη : 0 < η) : ∃ N : ℕ, ∀ (I : LInst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P → ReadCov I.cv I.P (I.S.dfold κ.T) h z α η := by
  obtain ⟨N, hN⟩ := readCov_minst.{u} κ.hist hσ hz hτ hη
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  have h3 := hN I.toMInst h hb h1 h2 (by rw [I.toMInst_cv]; exact hs)
  rw [I.toMInst_cv, I.toMInst_dfold] at h3
  exact h3

end Reading

theorem trace_reading_history (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (I : LInst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.Chat h a x - I.cv.Cn I.P| ∂I.law)
          + srcMean h (fun a => pairSignMean fun e => ∫ x, |I.ChatXi h a e x - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.Chat h a x - I.cv.Cn I.P| ∂I.law)
          + srcMean h (fun a => pairSignMean fun e => ∫ x, |I.ChatXiOnce h a e x - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.cv.Dhat x + I.Chat h a x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => pairSignMean fun e => ∫ x, |I.cv.Dhat x + I.ChatXi h a e x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => pairSignMean fun e => ∫ x, |I.cv.Dhat x + I.ChatXiOnce h a e x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (I : LInst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
        σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.Chat h a x)}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => pairSignMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.ChatXi h a e x)}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => pairSignMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.ChatXiOnce h a e x)}) - (1 - α)|
            ≤ η) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, _, hC⟩ := Reading.readErr_linst.{u} κ hε
    refine ⟨C, fun I h hh hb => ?_⟩
    have h1 := hC I h hh hb
    exact ⟨h1.chat, h1.chatOnce, h1.var, h1.varSign, h1.varOnce⟩
  · obtain ⟨N, hN⟩ := Reading.readCov_linst.{u} κ hσ hz hτ hη
    refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
    have h3 := hN I h hb h1 h2 hs
    exact ⟨h3.det, h3.sign, h3.once⟩

theorem trace_reading_history_two_thirds (κ : Const) {ε c₁ c₂ : ℝ} (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : LInst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      c₁ * I.n ^ (2 / 3 : ℝ) ≤ h → (h : ℝ) ≤ c₂ * I.n ^ (2 / 3 : ℝ) →
        srcMean h (fun a => ∫ x, |I.Chat h a x - I.cv.Cn I.P| ∂I.law)
            + srcMean h (fun a => pairSignMean fun e => ∫ x, |I.ChatXi h a e x - I.cv.Cn I.P| ∂I.law)
          ≤ C * I.n ^ (-(1 / 3 : ℝ) + ε) ∧
        srcMean h (fun a => ∫ x, |I.cv.Dhat x + I.Chat h a x - I.cv.s2 I.P| ∂I.law) ≤ C * I.n ^ (-(1 / 3 : ℝ) + ε) ∧
        srcMean h (fun a => pairSignMean fun e => ∫ x, |I.cv.Dhat x + I.ChatXi h a e x - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ (-(1 / 3 : ℝ) + ε) := by
  obtain ⟨C, hC0, hC⟩ := Reading.readErr_linst.{u} κ hε
  refine ⟨C * (c₂ + 1 / √c₁ + 1), by positivity, fun I h hh hb h1 h2 => ?_⟩
  have hn1 : 1 ≤ I.n := by
    have h3 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
    have h4 : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
    show (1 : ℝ) ≤ (κ.K : ℝ) * I.b
    nlinarith
  have hn : 0 < I.n := lt_of_lt_of_le one_pos hn1
  have hr := Reading.rate_two_thirds hn1 hc₁ h1 h2
  have key : C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
      ≤ C * (c₂ + 1 / √c₁ + 1) * I.n ^ (-(1 / 3 : ℝ) + ε) := by
    rw [Real.rpow_add hn]
    calc C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
        ≤ C * I.n ^ ε * ((c₂ + 1 / √c₁ + 1) * I.n ^ (-(1 / 3) : ℝ)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring
  have h5 := hC I h hh hb
  exact ⟨h5.chat.trans key, h5.var.trans key, h5.varSign.trans key⟩

end CVNet
