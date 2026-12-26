import CVNet.Unbounded.Refit
import CVNet.Reading.Rademacher
/-! # General linear history updates with an unbounded score -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace LSpec

theorem toM_hypP (κ : ConstP) {S : LSpec Z Θ E K b} {P : Measure Z} (h : LHypP S P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) :
    MHypP (S.toM κ.T) P κ.hist.T κ.hist.A κ.hist.C₀ κ.hist.C κ.hist.c κ.hist.Cp := by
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
      op_mom := h.op_mom }

end LSpec
end

/-- A problem instance for the linear-history training rule without a bound on the evaluation
score; fold size, sample space, parameter space, readout space, sample law and training rule are
arbitrary, and all instances share the constants `κ`. -/
structure LInstP (κ : ConstP) : Type (u + 1) where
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
  hyp : LHypP S P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp

attribute [instance] LInstP.mZ LInstP.nΘ LInstP.iΘ LInstP.fΘ LInstP.mΘ LInstP.bΘ LInstP.nE LInstP.iE LInstP.fE LInstP.mE
  LInstP.bE LInstP.hP

namespace LInstP
variable {κ : ConstP} (I : LInstP.{u} κ)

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

/-- The single-sign estimator `Ĉ_h^ξ`: `ξ_j = sg (ξ (l, j))` for `j ∈ A_l`, one sign
per source shared by all fold pairs. -/
noncomputable def ChatRad (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) (x : Pt κ.K I.b → I.Z) : ℝ :=
  (I.b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((κ.K : ℝ) * I.b)) * ∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else
    ∑ i ∈ a k, (∑ j ∈ a l, sg (ξ (l, j)) * center (I.S.dfold κ.T x a) (k, i) (l, j))
      * (∑ j ∈ a l, sg (ξ (l, j)) * center (I.S.dfold κ.T x a) (l, j) (k, i))

/-- The instance of a linear multistep method obtained by unrolling the history weights. -/
noncomputable def toMInstP : MInstP.{u} κ.hist where
  b := I.b
  two_le_b := I.two_le_b
  Z := I.Z
  Θ := I.Θ
  E := I.E
  P := I.P
  S := I.S.toM κ.T
  hyp := LSpec.toM_hypP κ I.hyp

theorem toMInstP_cv : I.toMInstP.cv = I.cv := I.S.toM_toCV κ.T

theorem toMInstP_dfold : I.toMInstP.S.dfold κ.hist.T = I.S.dfold κ.T := by
  funext x a
  exact I.S.toM_dfold κ.T (fun t z => (I.hyp.grad_smooth t z).differentiable (by norm_num))
    (fun z => (I.hyp.score_smooth z).differentiable (by norm_num)) x a

theorem n_pos : 0 < I.n := by
  have h3 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have h4 : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
  show (0 : ℝ) < (κ.K : ℝ) * I.b
  nlinarith

theorem one_le_n : 1 ≤ I.n := by
  have h3 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have h4 : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
  show (1 : ℝ) ≤ (κ.K : ℝ) * I.b
  nlinarith

end LInstP

/-- An instance with bounded evaluation score is an instance of the new class (the constants
forget `M`). -/
noncomputable def LInst.toP {κ : Const} (I : LInst.{u} κ) : LInstP.{u} κ.toP where
  b := I.b
  two_le_b := I.two_le_b
  Z := I.Z
  Θ := I.Θ
  E := I.E
  P := I.P
  S := I.S
  hyp := I.hyp.toP

theorem LInst.toP_cv {κ : Const} (I : LInst.{u} κ) : I.toP.cv = I.cv := rfl

theorem LInst.toP_Chat {κ : Const} (I : LInst.{u} κ) : I.toP.Chat = I.Chat := rfl

theorem LInst.toP_ChatRad {κ : Const} (I : LInst.{u} κ) : I.toP.ChatRad = I.ChatRad := rfl

/-- The same embedding at the level of linear multistep methods. -/
noncomputable def MInst.toP {κ : Const} (I : MInst.{u} κ) : MInstP.{u} κ.toP where
  b := I.b
  two_le_b := I.two_le_b
  Z := I.Z
  Θ := I.Θ
  E := I.E
  P := I.P
  S := I.S
  hyp := I.hyp.toP

theorem MInst.toP_cv {κ : Const} (I : MInst.{u} κ) : I.toP.cv = I.cv := rfl

theorem multistep_history_unbounded (κ : ConstP) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ I : LInstP.{u} κ, Integrable (fun x => I.cv.Vhat x) I.law ∧
      ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε)) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : LInstP.{u} κ,
      N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
        |I.law.real {x | I.cv.Rbar I.P x ∈ I.cv.ci z x} - (1 - α)| ≤ η) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz η hη => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := MInstP.vhat_L1.{u} κ.hist hε
    refine ⟨C, hC0, fun I => ?_⟩
    have h := hC I.toMInstP
    rw [I.toMInstP_cv] at h
    exact h
  · obtain ⟨N, hN⟩ := MInstP.cover_vhat.{u} κ.hist hσ hz hη
    refine ⟨N, fun I hb hs => ?_⟩
    have h := hN I.toMInstP hb (by rw [I.toMInstP_cv]; exact hs)
    rw [I.toMInstP_cv] at h
    rw [← show I.cv.cover I.P z = I.law.real {x | I.cv.Rbar I.P x ∈ I.cv.ci z x} from I.cv.cover_eq_ci I.P I.n_pos z]
    exact h

end CVNet
