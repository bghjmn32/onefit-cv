import PubRecord.DblHyp
import PolyPrice.Path
import CVNet.Compare.PairHyp
/-! # Enlarging the table of constants -/
open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K b : ℕ}

theorem hyp_mono {S : GDSpec Z Θ E K b} {P : Measure Z} {T : ℕ} {A C₀ C M C₀' C' M' : ℝ} {c c' : ℕ} {Cp Cp' : ℕ → ℝ}
    (h : GDHyp S P T A C₀ C M c Cp) (h0 : C₀ ≤ C₀') (h1 : 0 ≤ C) (h2 : C ≤ C') (h3 : M ≤ M') (h4 : c ≤ c') (h5 : ∀ q, Cp q ≤ Cp' q) :
    GDHyp S P T A C₀' C' M' c' Cp' :=
  { init_le := fun k => (h.init_le k).trans h0
    keep_le := h.keep_le
    mom_le := h.mom_le
    lr_le := h.lr_le
    ext_le := h.ext_le
    wt_le := h.wt_le
    grad_smooth := h.grad_smooth
    grad_le := fun z e i hi => (h.grad_le z e i hi).trans (poly_mono h1 h2 h4 (norm_nonneg e))
    score_smooth := h.score_smooth
    score_le := fun z e i hi => (h.score_le z e i hi).trans (poly_mono h1 h2 h4 (norm_nonneg e))
    score_bdd := fun z e => (h.score_bdd z e).trans h3
    dir_int := h.dir_int
    dir_mom := fun q ϑ => (h.dir_mom q ϑ).trans (mul_le_mul_of_nonneg_right (h5 q) (by positivity))
    op_int := h.op_int
    op_mom := fun q => (h.op_mom q).trans (mul_le_mul_of_nonneg_right (h5 q) (by positivity)) }

end

/-- A wider set of constants (without folds, steps and coefficient bounds). -/
structure Wide where
  c : ℕ
  C₀ : ℝ
  C : ℝ
  M : ℝ
  Cp : ℕ → ℝ
  one_le_C₀ : 1 ≤ C₀
  one_le_C : 1 ≤ C
  one_le_M : 1 ≤ M
  one_le_Cp : ∀ q, 1 ≤ Cp q

/-- Folds, steps and coefficient bounds from `κ`, the other constants from `w`. -/
def wide (κ : Const) (w : Wide) : Const where
  K := κ.K
  T := κ.T
  c := w.c
  A := κ.A
  C₀ := w.C₀
  C := w.C
  M := w.M
  Cp := w.Cp
  two_le_K := κ.two_le_K
  one_le_A := κ.one_le_A
  one_le_C₀ := w.one_le_C₀
  one_le_C := w.one_le_C
  one_le_M := w.one_le_M
  one_le_Cp := w.one_le_Cp

/-- `w` is at least as wide as `κ`. -/
structure Wide.Ge (w : Wide) (κ : Const) : Prop where
  c : κ.c ≤ w.c
  C₀ : κ.C₀ ≤ w.C₀
  C : κ.C ≤ w.C
  M : κ.M ≤ w.M
  Cp : ∀ q, κ.Cp q ≤ w.Cp q

/-- Entrywise maximum of two tables of constants. -/
noncomputable def Wide.of (κ₁ κ₂ : Const) : Wide where
  c := max κ₁.c κ₂.c
  C₀ := max κ₁.C₀ κ₂.C₀
  C := max κ₁.C κ₂.C
  M := max κ₁.M κ₂.M
  Cp q := max (κ₁.Cp q) (κ₂.Cp q)
  one_le_C₀ := κ₁.one_le_C₀.trans (le_max_left _ _)
  one_le_C := κ₁.one_le_C.trans (le_max_left _ _)
  one_le_M := κ₁.one_le_M.trans (le_max_left _ _)
  one_le_Cp q := (κ₁.one_le_Cp q).trans (le_max_left _ _)

lemma Wide.of_left (κ₁ κ₂ : Const) : (Wide.of κ₁ κ₂).Ge κ₁ :=
  ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_max_left _ _, fun _ => le_max_left _ _⟩
lemma Wide.of_right (κ₁ κ₂ : Const) : (Wide.of κ₁ κ₂).Ge κ₂ :=
  ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, fun _ => le_max_right _ _⟩

section
variable {κ : Const} {b : ℕ} (D : Duo κ b) {w : Wide} (hw : w.Ge κ)

/-- Puts a hard example into a wider table of constants. -/
def widen : Duo (wide κ w) b where
  two_le_b := D.two_le_b
  Z := D.Z
  Θ := D.Θ
  E := D.E
  S := D.S
  PH := D.PH
  PE := D.PE
  hypH := hyp_mono D.hypH hw.C₀ (zero_le_one.trans κ.one_le_C) hw.C hw.M hw.c hw.Cp
  hypE := hyp_mono D.hypE hw.C₀ (zero_le_one.trans κ.one_le_C) hw.C hw.M hw.c hw.Cp
  trainLoss := D.trainLoss
  isGrad := D.isGrad
  fullBatch := D.fullBatch
  sameInit := D.sameInit
  noMomentum := D.noMomentum
  noDecay := D.noDecay

lemma widen_s2H : (widen D hw).s2H = D.s2H := rfl
lemma widen_s2E : (widen D hw).s2E = D.s2E := rfl
lemma widen_dH : (widen D hw).dH = D.dH := rfl
lemma widen_dE : (widen D hw).dE = D.dE := rfl

lemma widen_pays {α δ q : ℝ} (h : PathPays.{v} D α δ q) : PathPays.{v} (widen D hw) α δ q := h

lemma widen_tv {e : ℝ} (h : TVLe (D.hard.law.map (pathTbl D.hard)) (D.easy.law.map (pathTbl D.easy)) e) :
    TVLe ((widen D hw).hard.law.map (pathTbl (widen D hw).hard)) ((widen D hw).easy.law.map (pathTbl (widen D hw).easy)) e := h

end
end PubRecord
