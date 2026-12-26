import CVNet.Unbounded.Cutoff
/-! # Instances with an unbounded evaluation score, and their truncations -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

/-- Structural constants without the bound `M` on the evaluation score. -/
structure ConstP where
  K : ℕ
  T : ℕ
  c : ℕ
  A : ℝ
  C₀ : ℝ
  C : ℝ
  Cp : ℕ → ℝ
  two_le_K : 2 ≤ K
  one_le_A : 1 ≤ A
  one_le_C₀ : 1 ≤ C₀
  one_le_C : 1 ≤ C
  one_le_Cp : ∀ q, 1 ≤ Cp q

/-- Forgets the bound on the evaluation score. -/
def Const.toP (κ : Const) : ConstP where
  K := κ.K
  T := κ.T
  c := κ.c
  A := κ.A
  C₀ := κ.C₀
  C := κ.C
  Cp := κ.Cp
  two_le_K := κ.two_le_K
  one_le_A := κ.one_le_A
  one_le_C₀ := κ.one_le_C₀
  one_le_C := κ.one_le_C
  one_le_Cp := κ.one_le_Cp

/-- Constants after the cutoff: growth exponent `3c`, growth constant `6 · cutC · C³`, bound `2`
on the evaluation score, the others unchanged; independent of the cutoff level. -/
noncomputable def ConstP.cut (κ : ConstP) : Const where
  K := κ.K
  T := κ.T
  c := 3 * κ.c
  A := κ.A
  C₀ := κ.C₀
  C := 6 * cutC * κ.C ^ 3
  M := 2
  Cp := κ.Cp
  two_le_K := κ.two_le_K
  one_le_A := κ.one_le_A
  one_le_C₀ := κ.one_le_C₀
  one_le_C := one_le_mul_of_one_le_of_one_le (by linarith [one_le_cutC]) (one_le_pow₀ κ.one_le_C)
  one_le_M := by norm_num
  one_le_Cp := κ.one_le_Cp

/-- Constants after unrolling the history weights (as in `Const.hist`). -/
noncomputable def ConstP.histX (κ : ConstP) : ℝ := (2 * ((κ.T : ℝ) + 1) * κ.A) ^ (κ.T + 1)

theorem ConstP.one_le_histX (κ : ConstP) : 1 ≤ κ.histX := by
  have hA := κ.one_le_A
  have hT : (0 : ℝ) ≤ κ.T := Nat.cast_nonneg _
  exact one_le_pow₀ (by nlinarith)

noncomputable def ConstP.hist (κ : ConstP) : ConstP where
  K := κ.K
  T := κ.T
  c := κ.c
  A := κ.histX
  C₀ := κ.histX * κ.C₀
  C := κ.C
  Cp := κ.Cp
  two_le_K := κ.two_le_K
  one_le_A := κ.one_le_histX
  one_le_C₀ := one_le_mul_of_one_le_of_one_le κ.one_le_histX κ.one_le_C₀
  one_le_C := κ.one_le_C
  one_le_Cp := κ.one_le_Cp

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- Hypotheses for linear multistep methods without a bound on the evaluation score. -/
structure MHypP (S : MSpec Z Θ E K b) (P : Measure Z) (T : ℕ) (A C₀ C : ℝ) (c : ℕ) (Cp : ℕ → ℝ) : Prop where
  base_le : ∀ k, ∀ j ≤ T, ‖S.base k j‖ ≤ C₀
  coef_le : ∀ j ≤ T, ∀ r < j, |S.coef j r| ≤ A
  wt_le : ∀ k, ∀ t < T, ∀ s, |S.wt k t s| ≤ A
  grad_smooth : ∀ t z, ContDiff ℝ 3 (S.grad t z)
  grad_le : ∀ t < T, ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.grad t z) e‖ ≤ C * (1 + ‖e‖) ^ c
  score_smooth : ∀ z, ContDiff ℝ 3 (S.score z)
  score_le : ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.score z) e‖ ≤ C * (1 + ‖e‖) ^ c
  dir_int : ∀ (q : ℕ) (ϑ : Θ), Integrable (fun z => ‖S.read z ϑ‖ ^ q) P
  dir_mom : ∀ (q : ℕ) (ϑ : Θ), ∫ z, ‖S.read z ϑ‖ ^ q ∂P ≤ Cp q * ‖ϑ‖ ^ q
  op_int : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => stackNorm S.read x ^ q) (sampleLaw K b P)
  op_mom : ∀ q : ℕ, ∫ x, stackNorm S.read x ^ q ∂sampleLaw K b P ≤ Cp q * √((K : ℝ) * b) ^ q

/-- Hypotheses of the main reading theorem without a bound on the evaluation score: it is enough
that the derivatives of order zero to three of the score grow at most polynomially (squared and
logistic loss included). -/
structure LHypP (S : LSpec Z Θ E K b) (P : Measure Z) (T : ℕ) (A C₀ C : ℝ) (c : ℕ) (Cp : ℕ → ℝ) : Prop where
  init_le : ∀ k, ‖S.init k‖ ≤ C₀
  α_le : ∀ t < T, ∀ τ ≤ t, |S.α t τ| ≤ A
  β_le : ∀ t < T, ∀ τ ≤ t, |S.β t τ| ≤ A
  γ_le : ∀ t < T, ∀ τ ≤ t, |S.γ t τ| ≤ A
  wt_le : ∀ k, ∀ t < T, ∀ s, |S.wt k t s| ≤ A
  grad_smooth : ∀ t z, ContDiff ℝ 3 (S.grad t z)
  grad_le : ∀ t < T, ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.grad t z) e‖ ≤ C * (1 + ‖e‖) ^ c
  score_smooth : ∀ z, ContDiff ℝ 3 (S.score z)
  score_le : ∀ z e, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (S.score z) e‖ ≤ C * (1 + ‖e‖) ^ c
  dir_int : ∀ (q : ℕ) (ϑ : Θ), Integrable (fun z => ‖S.read z ϑ‖ ^ q) P
  dir_mom : ∀ (q : ℕ) (ϑ : Θ), ∫ z, ‖S.read z ϑ‖ ^ q ∂P ≤ Cp q * ‖ϑ‖ ^ q
  op_int : ∀ q : ℕ, Integrable (fun x : Pt K b → Z => stackNorm S.read x ^ q) (sampleLaw K b P)
  op_mom : ∀ q : ℕ, ∫ x, stackNorm S.read x ^ q ∂sampleLaw K b P ≤ Cp q * √((K : ℝ) * b) ^ q

theorem MHyp.toP {S : MSpec Z Θ E K b} {P : Measure Z} {T : ℕ} {A C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ}
    (h : MHyp S P T A C₀ C M c Cp) : MHypP S P T A C₀ C c Cp :=
  ⟨h.base_le, h.coef_le, h.wt_le, h.grad_smooth, h.grad_le, h.score_smooth, h.score_le, h.dir_int, h.dir_mom, h.op_int, h.op_mom⟩

theorem LHyp.toP {S : LSpec Z Θ E K b} {P : Measure Z} {T : ℕ} {A C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ}
    (h : LHyp S P T A C₀ C M c Cp) : LHypP S P T A C₀ C c Cp :=
  ⟨h.init_le, h.α_le, h.β_le, h.γ_le, h.wt_le, h.grad_smooth, h.grad_le, h.score_smooth, h.score_le, h.dir_int, h.dir_mom,
    h.op_int, h.op_mom⟩

namespace MSpec
variable (S : MSpec Z Θ E K b)

/-- Replaces the evaluation score by `cutφ (e / m)`; training is unchanged. -/
noncomputable def cut (m : ℝ) : MSpec Z Θ E K b :=
  { S with
    score := fun z e => cutφ (S.score z e / m)
    meas_score := (cutφ_contDiff 0).continuous.measurable.comp (S.meas_score.div_const m) }

theorem cut_acc (m : ℝ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (S.cut m).acc x k B t = S.acc x k B t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    show (S.cut m).acc x k B t j + (if t < j then S.coef j t else 0) • S.gsum x k B t ((S.cut m).acc x k B t t) = _
    rw [ih]; rfl

theorem cut_pt (m : ℝ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) : (S.cut m).pt x k B t = S.pt x k B t := by
  unfold pt; rw [cut_acc]

theorem cut_phi (m : ℝ) (T : ℕ) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z) :
    (S.cut m).phi T x k B ζ = cutφ (S.phi T x k B ζ / m) := by
  unfold phi; rw [cut_pt]; rfl

theorem cut_accD (m : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    (S.cut m).accD x k G j t = S.accD x k G j t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    unfold accD
    rw [ih]
    have h1 : (S.cut m).force x k t j = S.force x k t j := by unfold force; rw [cut_pt]; rfl
    have h2 : ∀ ϑ, (S.cut m).curv x k G t ϑ = S.curv x k G t ϑ := fun ϑ => by unfold curv; rw [cut_pt]; rfl
    rw [h1, h2]; rfl

theorem cut_tan (m : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    (S.cut m).tan x k G j t = S.tan x k G j t := by
  unfold tan; rw [cut_accD]

theorem cut_hyp (κ : ConstP) {S : MSpec Z Θ E K b} {P : Measure Z} (h : MHypP S P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp) {m : ℝ} (hm : 1 ≤ m) :
    MHyp (S.cut m) P κ.cut.T κ.cut.A κ.cut.C₀ κ.cut.C κ.cut.M κ.cut.c κ.cut.Cp :=
  { base_le := h.base_le
    coef_le := h.coef_le
    wt_le := h.wt_le
    grad_smooth := h.grad_smooth
    grad_le := fun t ht z e i hi => (h.grad_le t ht z e i hi).trans (by
      have hc := one_le_cutC
      have hC := κ.one_le_C
      have h1 : (1 : ℝ) ≤ 1 + ‖e‖ := by linarith [norm_nonneg e]
      have h2 : κ.C ≤ κ.C ^ 3 := le_self_pow₀ hC (by norm_num)
      have h3 : κ.C ^ 3 ≤ 6 * cutC * κ.C ^ 3 := le_mul_of_one_le_left (by positivity) (by linarith)
      exact mul_le_mul (h2.trans h3) (pow_le_pow_right₀ h1 (by show κ.c ≤ 3 * κ.c; omega)) (by positivity)
        ((zero_le_one.trans hC).trans (h2.trans h3)))
    score_smooth := fun z => (cutφ_contDiff 3).comp ((h.score_smooth z).div_const m)
    score_le := fun z e i hi => cut_score_le (h.score_smooth z) κ.one_le_C (fun e i hi => h.score_le z e i hi) hm e hi
    score_bdd := fun z e => abs_cutφ_le_two _
    dir_int := h.dir_int
    dir_mom := h.dir_mom
    op_int := h.op_int
    op_mom := h.op_mom }

end MSpec
end

/-- A problem instance for linear multistep methods without a bound on the evaluation score. -/
structure MInstP (κ : ConstP) : Type (u + 1) where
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
  S : MSpec Z Θ E κ.K b
  hyp : MHypP S P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp

attribute [instance] MInstP.mZ MInstP.nΘ MInstP.iΘ MInstP.fΘ MInstP.mΘ MInstP.bΘ MInstP.nE MInstP.iE MInstP.fE MInstP.mE
  MInstP.bE MInstP.hP

namespace MInstP
variable {κ : ConstP} (I : MInstP.{u} κ)

/-- Sample space. -/
abbrev Ω := Pt κ.K I.b → I.Z
/-- Law of the sample. -/
noncomputable abbrev law : Measure I.Ω := sampleLaw κ.K I.b I.P
/-- `n = K b`. -/
noncomputable def n : ℝ := (κ.K : ℝ) * I.b
/-- The `K`-fold procedure. -/
noncomputable def cv : CVArray I.Z κ.K I.b := I.S.toCV κ.T

/-- The evaluation score smoothly cut off at level `m` and divided by `m`, which puts the
instance into the bounded class. -/
noncomputable def cut (m : ℝ) (hm : 1 ≤ m) : MInst.{u} κ.cut where
  b := I.b
  two_le_b := I.two_le_b
  Z := I.Z
  Θ := I.Θ
  E := I.E
  P := I.P
  S := I.S.cut m
  hyp := MSpec.cut_hyp κ I.hyp hm

theorem cut_phi (m : ℝ) (hm : 1 ≤ m) (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    (I.cut m hm).cv.φ x k B ζ = cutφ (I.cv.φ x k B ζ / m) := I.S.cut_phi m κ.T x k B ζ

end MInstP

end CVNet
