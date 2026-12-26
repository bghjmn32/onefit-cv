import CVNet.Reading.HistoryMain
import CVNet.Reading.WellDefined
import CVNet.Reading.SignUnbiased
import CVNet.NonemptyClass
/-! # General linear history updates: momentum, a non-degenerate instance, integrability -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section mom
variable (mom : ℕ → ℝ)

/-- Coefficient `∏_{s=τ+1}^{t} mom s` of the gradient of step `τ` in the momentum at step `t`. -/
noncomputable def momProd (t τ : ℕ) : ℝ := ∏ s ∈ Ico (τ + 1) (t + 1), mom s

theorem momProd_self (t : ℕ) : momProd mom t t = 1 := by
  unfold momProd
  rw [Ico_self, prod_empty]

theorem momProd_succ {t τ : ℕ} (h : τ ≤ t) : momProd mom (t + 1) τ = mom (t + 1) * momProd mom t τ := by
  unfold momProd
  rw [prod_Ico_succ_top (by omega), mul_comm]

theorem abs_momProd_le {A : ℝ} {T : ℕ} (hA : 1 ≤ A) (h : ∀ t < T, |mom t| ≤ A) {t τ : ℕ} (ht : t < T) :
    |momProd mom t τ| ≤ A ^ T := by
  unfold momProd
  rw [abs_prod]
  have h1 : ∏ s ∈ Ico (τ + 1) (t + 1), |mom s| ≤ ∏ _s ∈ Ico (τ + 1) (t + 1), A :=
    prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s hs => h s (by have := (mem_Ico.1 hs).2; omega)
  rw [prod_const, Nat.card_Ico] at h1
  exact h1.trans (pow_le_pow_right₀ hA (by omega))

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem mom_unroll {m g : ℕ → V} (h0 : m 0 = 0) (h : ∀ t, m (t + 1) = mom t • m t + g t) (t : ℕ) :
    m (t + 1) = ∑ τ ∈ range (t + 1), momProd mom t τ • g τ := by
  induction t with
  | zero => rw [h 0, h0, smul_zero, zero_add, sum_range_one, momProd_self, one_smul]
  | succ t ih =>
    rw [h (t + 1), ih, sum_range_succ _ (t + 1), momProd_self, one_smul, smul_sum]
    congr 1
    refine sum_congr rfl fun τ hτ => ?_
    rw [smul_smul, momProd_succ mom (Nat.lt_succ_iff.1 (mem_range.1 hτ))]

theorem sum_ite_last (c : ℝ) (p : ℕ → V) (t : ℕ) : ∑ τ ∈ range (t + 1), (if τ = t then c else 0) • p τ = c • p t := by
  rw [sum_eq_single t]
  · rw [ite_eq_left rfl]
  · intro τ _ hτ; rw [ite_eq_right hτ, zero_smul]
  · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self t)) h

theorem mom_rec_hist {p m g : ℕ → V} (keep lr ext : ℕ → ℝ) (h0 : m 0 = 0) (h1 : ∀ t, m (t + 1) = mom t • m t + g t)
    (h2 : ∀ t, p (t + 1) = keep t • p t - lr t • m (t + 1) - ext t • g t) (t : ℕ) :
    p (t + 1) = ∑ τ ∈ range (t + 1), (if τ = t then keep t else 0) • p τ
      - ∑ τ ∈ range (t + 1), (lr t * momProd mom t τ + if τ = t then ext t else 0) • g τ := by
  have e2 : ∑ τ ∈ range (t + 1), (lr t * momProd mom t τ + if τ = t then ext t else 0) • g τ
      = lr t • ∑ τ ∈ range (t + 1), momProd mom t τ • g τ + ext t • g t := by
    simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum]
    rw [sum_ite_last]
  rw [h2, mom_unroll mom h0 h1 t, sum_ite_last, e2, sub_sub]

end mom

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- History weights of `θ_{t+1} = keep_t θ_t - lr_t m_{t+1} - ext_t g_t`, `m_{t+1} = mom_t m_t +
g_t`: `α_{t,τ} = 1{τ=t} keep_t`, `γ_{t,τ} = 1{τ=t}`, `β_{t,τ} = lr_t ∏_{s=τ+1}^t mom_s + 1{τ=t}
ext_t`. -/
noncomputable def toL : LSpec Z Θ E K b where
  read := S.read
  grad _ := S.grad
  score := S.score
  init := S.init
  α t τ := if τ = t then S.keep t else 0
  β t τ := S.lr t * momProd S.mom t τ + if τ = t then S.ext t else 0
  γ t τ := if τ = t then 1 else 0
  wt := S.wt
  meas_read := S.meas_read
  meas_grad _ := S.meas_grad
  meas_score := S.meas_score

theorem toL_theta (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) : S.toL.theta x k D t = S.par x k D t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rw [LSpec.theta_zero]; rfl
    | succ t =>
      have hq : ∀ τ ≤ t, S.toL.query x k D τ = S.par x k D τ := by
        intro τ hτ
        have h1 : S.toL.query x k D τ = ∑ u ∈ range (τ + 1), (if u = τ then (1 : ℝ) else 0) • S.toL.theta x k D u := rfl
        rw [h1, sum_ite_last, one_smul, ih τ (Nat.lt_succ_of_le hτ)]
      have h2 := mom_rec_hist (p := fun t => S.par x k D t) (m := fun t => (S.run x k D t).2)
        (g := fun t => S.gsum x k D t (S.par x k D t)) S.mom S.keep S.lr S.ext rfl (fun _ => rfl) (fun _ => rfl) t
      rw [LSpec.theta_succ]
      refine Eq.trans ?_ h2.symm
      congr 1
      · refine sum_congr rfl fun τ hτ => ?_
        rw [ih τ (mem_range.1 hτ)]
        rfl
      · refine sum_congr rfl fun τ hτ => ?_
        rw [hq τ (Nat.lt_succ_iff.1 (mem_range.1 hτ)), div_eq_mul_inv, mul_smul]
        rfl

theorem toL_query (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) : S.toL.query x k D t = S.par x k D t := by
  have h1 : S.toL.query x k D t = ∑ u ∈ range (t + 1), (if u = t then (1 : ℝ) else 0) • S.toL.theta x k D u := rfl
  rw [h1, sum_ite_last, one_smul, toL_theta]

theorem toL_tan (hg : ∀ z, Differentiable ℝ (S.grad z)) (x : Pt K b → Z) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b)
    (t : ℕ) : S.toL.tan x k R j t = (S.tan 1 x k R j t).1 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => rw [LSpec.tan_zero]; rfl
    | succ t =>
      have h2 := mom_rec_hist (p := fun t => (S.tan 1 x k R j t).1) (m := fun t => (S.tan 1 x k R j t).2)
        (g := fun t => (1 : ℝ) • S.curv x k R t (S.tan 1 x k R j t).1 + S.force x k t j)
        S.mom S.keep S.lr S.ext rfl (fun _ => rfl) (fun _ => rfl) t
      rw [LSpec.tan_succ]
      refine Eq.trans ?_ h2.symm
      congr 1
      · refine sum_congr rfl fun τ hτ => ?_
        rw [ih τ (mem_range.1 hτ)]
        rfl
      · refine sum_congr rfl fun τ hτ => ?_
        have h3 : ∑ u ∈ range (τ + 1), S.toL.γ τ u • S.toL.tan x k R j u = (S.tan 1 x k R j τ).1 := by
          have h4 : ∑ u ∈ range (τ + 1), S.toL.γ τ u • S.toL.tan x k R j u
              = ∑ u ∈ range (τ + 1), (if u = τ then (1 : ℝ) else 0) • S.toL.tan x k R j u := rfl
          rw [h4, sum_ite_last, one_smul, ih τ (mem_range.1 hτ)]
        rw [h3, S.toL_query, div_eq_mul_inv, mul_smul, one_smul, add_comm (S.curv x k R τ _)]
        show S.toL.β t τ • (((K : ℝ) - 1) * b)⁻¹ • (_ + _) = S.toL.β t τ • (_ + _)
        rw [smul_add (((K : ℝ) - 1) * b)⁻¹]
        congr 1
        congr 1
        unfold curv
        congr 1
        refine sum_congr rfl fun s _ => ?_
        rw [S.toL.hess_eq (t := τ) (z := x s) (hg (x s))]
        rfl

theorem toL_dfold (hg : ∀ z, Differentiable ℝ (S.grad z)) (hs : ∀ z, Differentiable ℝ (S.score z)) (T : ℕ) (x : Pt K b → Z)
    (a : Fin K → Finset (Fin b)) : S.toL.dfold T x a = S.dfold T x a := by
  funext i j
  unfold LSpec.dfold GDSpec.dfold GDSpec.dtil
  by_cases hij : i.1 = j.1
  · simp only [hij, ite_true]
  · simp only [hij, ite_false]
    rw [S.toL_theta, S.toL_tan hg, ← GDSpec.remSet_false, S.toL.inner_gradient_loss (hs (x i))]
    rfl

theorem toL_toCV (T : ℕ) : S.toL.toCV T = S.toCV T :=
  CVArray.ext_phi fun x k D ζ => by
    show S.toL.loss ζ (S.toL.theta x k D T) = S.score ζ (S.read ζ (S.par x k D T))
    rw [S.toL_theta]
    rfl

end GDSpec
end

/-- Constants of gradient descent with momentum written as a linear-history rule: `A ↦ 2
A^{T+1}`, the others are unchanged. -/
noncomputable def Const.gdL (κ : Const) : Const :=
  { K := κ.K
    T := κ.T
    c := κ.c
    A := 2 * κ.A ^ (κ.T + 1)
    C₀ := κ.C₀
    C := κ.C
    M := κ.M
    Cp := κ.Cp
    two_le_K := κ.two_le_K
    one_le_A := by have := one_le_pow₀ (n := κ.T + 1) κ.one_le_A; linarith
    one_le_C₀ := κ.one_le_C₀
    one_le_C := κ.one_le_C
    one_le_M := κ.one_le_M
    one_le_Cp := κ.one_le_Cp }

namespace Inst
variable {κ : Const} (I : Inst.{u} κ)

theorem toL_hyp : LHyp I.S.toL I.P κ.gdL.T κ.gdL.A κ.gdL.C₀ κ.gdL.C κ.gdL.M κ.gdL.c κ.gdL.Cp := by
  have hA := κ.one_le_A
  have hA0 : 0 ≤ κ.A := by linarith
  have h1 : 1 ≤ κ.A ^ κ.T := one_le_pow₀ hA
  have h2 : κ.A ^ (κ.T + 1) = κ.A * κ.A ^ κ.T := by rw [pow_succ, mul_comm]
  have h3 : κ.A ≤ κ.A * κ.A ^ κ.T := le_mul_of_one_le_right hA0 h1
  have h4 : κ.A ≤ 2 * κ.A ^ (κ.T + 1) := by rw [h2]; linarith
  have h5 : (0 : ℝ) ≤ 2 * κ.A ^ (κ.T + 1) := by linarith
  exact
    { init_le := I.hyp.init_le
      α_le := fun t ht τ _ => by
        show |if τ = t then I.S.keep t else 0| ≤ 2 * κ.A ^ (κ.T + 1)
        split_ifs
        · exact (I.hyp.keep_le t ht).trans h4
        · rwa [abs_zero]
      β_le := fun t ht τ _ => by
        show |I.S.lr t * momProd I.S.mom t τ + if τ = t then I.S.ext t else 0| ≤ 2 * κ.A ^ (κ.T + 1)
        have h6 : |I.S.lr t * momProd I.S.mom t τ| ≤ κ.A * κ.A ^ κ.T := by
          rw [abs_mul]
          exact mul_le_mul (I.hyp.lr_le t ht) (abs_momProd_le I.S.mom hA I.hyp.mom_le ht) (abs_nonneg _) hA0
        have h7 : |if τ = t then I.S.ext t else 0| ≤ κ.A := by
          split_ifs
          · exact I.hyp.ext_le t ht
          · rwa [abs_zero]
        refine (abs_add_le _ _).trans ((add_le_add h6 h7).trans ?_)
        rw [h2]; linarith
      γ_le := fun t _ τ _ => by
        show |if τ = t then (1 : ℝ) else 0| ≤ 2 * κ.A ^ (κ.T + 1)
        split_ifs
        · rw [abs_one]; linarith
        · rwa [abs_zero]
      wt_le := fun k t ht s => (I.hyp.wt_le k t ht s).trans h4
      grad_smooth := fun _ => I.hyp.grad_smooth
      grad_le := fun _ _ => I.hyp.grad_le
      score_smooth := I.hyp.score_smooth
      score_le := I.hyp.score_le
      score_bdd := I.hyp.score_bdd
      dir_int := I.hyp.dir_int
      dir_mom := I.hyp.dir_mom
      op_int := I.hyp.op_int
      op_mom := I.hyp.op_mom }

/-- Every instance of the main theorem is an instance of a history update. -/
noncomputable def toLInst : LInst.{u} κ.gdL where
  b := I.b
  two_le_b := I.two_le_b
  Z := I.Z
  Θ := I.Θ
  E := I.E
  P := I.P
  S := I.S.toL
  hyp := I.toL_hyp

theorem toLInst_cv : I.toLInst.cv = I.cv := I.S.toL_toCV κ.T

theorem toLInst_dfold : I.toLInst.S.dfold κ.gdL.T = I.S.dfold κ.T := by
  funext x a
  exact I.S.toL_dfold (fun z => (I.hyp.grad_smooth z).differentiable (by norm_num))
    (fun z => (I.hyp.score_smooth z).differentiable (by norm_num)) κ.T x a

end Inst

theorem exists_nondegenerate_linst (κ : Const) (N : ℕ) :
    ∃ I : LInst.{u} κ.gdL, N ≤ I.b ∧ (1 / 16 : ℝ) ≤ I.cv.s2 I.P := by
  obtain ⟨I, h1, h2, -⟩ := exists_nondegenerate_inst.{u} κ (max N 2) (le_max_right _ _)
  refine ⟨I.toLInst, ?_, ?_⟩
  · show N ≤ I.b
    rw [h1]
    exact le_max_left _ _
  · rw [I.toLInst_cv]
    exact h2

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- The four statistics are measurable with all absolute moments finite, and the three coverage
events are measurable. -/
structure ReadWell (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (a : Fin K → Finset (Fin b))
    (e : PairSigns K b) : Prop where
  chat : Measurable (fun x => chatOf h a (D x a)) ∧
    ∀ q : ℕ, Integrable (fun x => |chatOf h a (D x a)| ^ q) (sampleLaw K b P)
  var : Measurable (fun x => A.Dhat x + chatOf h a (D x a)) ∧
    ∀ q : ℕ, Integrable (fun x => |A.Dhat x + chatOf h a (D x a)| ^ q) (sampleLaw K b P)
  varSign : Measurable (fun x => A.Dhat x + chatSignOf h a e (D x a)) ∧
    ∀ q : ℕ, Integrable (fun x => |A.Dhat x + chatSignOf h a e (D x a)| ^ q) (sampleLaw K b P)
  varOnce : Measurable (fun x => A.Dhat x + chatOnceOf h a e (D x a)) ∧
    ∀ q : ℕ, Integrable (fun x => |A.Dhat x + chatOnceOf h a e (D x a)| ^ q) (sampleLaw K b P)
  cover : ∀ z : ℝ,
    MeasurableSet {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatOf h a (D x a))} ∧
    MeasurableSet {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatSignOf h a e (D x a))} ∧
    MeasurableSet {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatOnceOf h a e (D x a))}

end

theorem trace_reading_history_wellposed {κ : Const} (I : LInst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b)
    {a : Fin κ.K → Finset (Fin I.b)} (ha : ∀ k, (a k).card = h) (e : PairSigns κ.K I.b) :
    ReadWell I.cv I.P (I.S.dfold κ.T) h a e := by
  have h1 : ReadWell I.toMInst.toInst.cv I.P (I.toMInst.toInst.S.dfold κ.hist.multi.T) h a e := by
    obtain ⟨w1, w2, w3, w4, w5, -⟩ := trace_reading_fold_wellposed I.toMInst.toInst hh hb ha e
    exact ⟨w1, w2, w3, w4, w5⟩
  rw [MInst.toInst_cv, MInst.toInst_dfold, LInst.toMInst_cv, LInst.toMInst_dfold] at h1
  exact h1

section
variable {K b : ℕ}

theorem pairSignMean_chatSignOf (h : ℕ) (a : Fin K → Finset (Fin b)) (D : Pt K b → Pt K b → ℝ) :
    pairSignMean (fun e => chatSignOf h a e D) = chatOf h a D := by
  unfold chatSignOf chatOf
  rw [Reading.pairSignMean_const_mul, Reading.pairSignMean_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Reading.pairSignMean_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp only [hkl, ite_true]; exact Reading.pairSignMean_const 0
  · simp only [hkl, ite_false]
    rw [Reading.pairSignMean_one k fun e : Pt K b → Bool =>
      ∑ i ∈ a k, (∑ j ∈ a l, sg (e (l, j)) * center D (k, i) (l, j))
        * (∑ j ∈ a l, sg (e (l, j)) * center D (l, j) (k, i))]
    exact Reading.pair_sign_mean l (a k) (a l) (fun i j => center D (k, i) (l, j)) fun j i => center D (l, j) (k, i)

theorem pairSignMean_chatOnceOf (h : ℕ) (a : Fin K → Finset (Fin b)) (D : Pt K b → Pt K b → ℝ) :
    pairSignMean (fun e => chatOnceOf h a e D) = chatOf h a D := by
  have h0 : chatOf h a D = (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k < l then
      2 * ∑ i ∈ a k, ∑ j ∈ a l, center D (k, i) (l, j) * center D (l, j) (k, i) else 0 := by
    unfold chatOf
    rw [Reading.sum_ordered_eq (fun k l => ∑ i ∈ a k, ∑ j ∈ a l, center D (k, i) (l, j) * center D (l, j) (k, i))]
    intro k l
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_comm _ _
  rw [h0]
  unfold chatOnceOf
  rw [Reading.pairSignMean_const_mul, Reading.pairSignMean_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Reading.pairSignMean_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases hkl : k < l
  · simp only [hkl, ite_true]
    rw [Reading.pairSignMean_const_mul, Reading.pairSignMean_one k fun e : Pt K b → Bool =>
      ∑ i ∈ a k, (∑ j ∈ a l, sg (e (l, j)) * center D (k, i) (l, j))
        * (∑ j ∈ a l, sg (e (l, j)) * center D (l, j) (k, i))]
    congr 1
    exact Reading.pair_sign_mean l (a k) (a l) (fun i j => center D (k, i) (l, j)) fun j i => center D (l, j) (k, i)
  · simp only [hkl, ite_false]; exact Reading.pairSignMean_const 0

end

namespace LInst
variable {κ : Const} (I : LInst.{u} κ)

theorem pairSignMean_ChatXi (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (x : Pt κ.K I.b → I.Z) :
    pairSignMean (fun e => I.ChatXi h a e x) = I.Chat h a x := pairSignMean_chatSignOf h a _

theorem pairSignMean_ChatXiOnce (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (x : Pt κ.K I.b → I.Z) :
    pairSignMean (fun e => I.ChatXiOnce h a e x) = I.Chat h a x := pairSignMean_chatOnceOf h a _

end LInst

end CVNet
