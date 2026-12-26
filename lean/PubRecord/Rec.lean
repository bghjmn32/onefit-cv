import PubRecord.TangQ
import PubRecord.Pub
import CVNet.TraceMain
/-! # A public record with `2Kh` additional numbers per run -/
open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace PubRecord
open CVNet

/-- The public record of one run. `a` is the public source design, `loss` the held-out losses
that are published anyway, and `be`, `al` are the two additional columns, indexed by the sources. -/
structure Rec {K b : ℕ} (a : Fin K → Finset (Fin b)) where
  loss : Pt K b → ℝ
  be : ↥(srcPts a) → ℝ
  al : ↥(srcPts a) → ℝ

theorem card_extra {K b h : ℕ} {a : Fin K → Finset (Fin b)} (ha : a ∈ srcs K b h) :
    Fintype.card (↥(srcPts a) ⊕ ↥(srcPts a)) = 2 * (K * h) := by
  have h1 : ((srcPts a).card : ℝ) = (K : ℝ) * h := Pooled.card_srcPts (Pooled.mem_srcs.1 ha)
  have h2 : (srcPts a).card = K * h := by exact_mod_cast h1
  rw [Fintype.card_sum, Fintype.card_coe, h2, two_mul]

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K b : ℕ}

/-- The record published after one cross-validation with `T` steps of the rule `S` on the sample
`x`. It uses only the `K` training trajectories of this run (`GDSpec.dtil` is a first-order
reading along these trajectories, without retraining), the public sources `a` and the signs `e`. -/
noncomputable def recOf (S : GDSpec Z Θ E K b) (T : ℕ) (w : ℝ) (all : Bool) (x : Pt K b → Z)
    (a : Fin K → Finset (Fin b)) (e : Pt K b → Bool) : Rec a where
  loss p := (S.toCV T).loss x p ∅
  be i := ∑ j ∈ srcPts a, sg (e j) * S.dtil T w all x a i j
  al i := ∑ j ∈ srcPts a, sg (e j) * S.dtil T w all x a j i
end

namespace Rec
variable {K b : ℕ} {a : Fin K → Finset (Fin b)} (r s : Rec a)

/-- Difference of the two cross-validation losses, `R̂¹ - R̂²`. -/
noncomputable def mean : ℝ := (∑ p, (r.loss p - s.loss p)) / ((K : ℝ) * b)

/-- Variance estimate for the difference: the within-fold sample variance of the difference of
the two loss columns plus `(b/h)²/n · ∑_{i ∈ A} (β¹_i - β²_i)(α¹_i - α²_i)`. -/
noncomputable def var (h : ℕ) : ℝ :=
  (∑ k : Fin K, (∑ i : Fin b, ((r.loss (k, i) - s.loss (k, i)) - (∑ u : Fin b, (r.loss (k, u) - s.loss (k, u))) / b) ^ 2)
      / ((b : ℝ) - 1)) / K
    + ((b : ℝ) / h) ^ 2 * (∑ i, (r.be i - s.be i) * (r.al i - s.al i)) / ((K : ℝ) * b)

/-- Half-width `z √(V̂/n)` of the interval. -/
noncomputable def half (h : ℕ) (z : ℝ) : ℝ := z * √(r.var s h / ((K : ℝ) * b))
end Rec

universe u
section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) (h : ℕ) (w : ℝ) (all : Bool) (a : Fin κ₁.K → Finset (Fin J.b))
  (e : Pt κ₁.K J.b → Bool) (x : Pt κ₁.K J.b → J.Z)

/-- The public record of the first run. -/
noncomputable abbrev recA : Rec a := recOf J.S κ₁.T w all x a e
/-- The public record of the second run. -/
noncomputable abbrev recB : Rec a := recOf J.S' κ₂.T w all x a e

theorem chatSign_diff : J.toInstDiff.S.ChatSign (κ₁.duel κ₂).T h w all x a e
    = ((J.b : ℝ) / h) ^ 2 * (∑ i, ((recA J w all a e x).be i - (recB J w all a e x).be i)
        * ((recA J w all a e x).al i - (recB J w all a e x).al i)) / ((κ₁.K : ℝ) * J.b) := by
  have h1 : ∀ i, ∑ j ∈ srcPts a, sg (e j) * J.toInstDiff.S.dtil (κ₁.duel κ₂).T w all x a i j
      = (∑ j ∈ srcPts a, sg (e j) * J.S.dtil κ₁.T w all x a i j) - ∑ j ∈ srcPts a, sg (e j) * J.S'.dtil κ₂.T w all x a i j := by
    intro i
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [diff_dtil J w all x a i j, mul_sub]
  have h2 : ∀ i, ∑ j ∈ srcPts a, sg (e j) * J.toInstDiff.S.dtil (κ₁.duel κ₂).T w all x a j i
      = (∑ j ∈ srcPts a, sg (e j) * J.S.dtil κ₁.T w all x a j i) - ∑ j ∈ srcPts a, sg (e j) * J.S'.dtil κ₂.T w all x a j i := by
    intro i
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [diff_dtil J w all x a j i, mul_sub]
  have h3 : ∑ i ∈ srcPts a, (∑ j ∈ srcPts a, sg (e j) * J.toInstDiff.S.dtil (κ₁.duel κ₂).T w all x a i j)
        * (∑ j ∈ srcPts a, sg (e j) * J.toInstDiff.S.dtil (κ₁.duel κ₂).T w all x a j i)
      = ∑ i, ((recA J w all a e x).be i - (recB J w all a e x).be i) * ((recA J w all a e x).al i - (recB J w all a e x).al i) := by
    refine (sum_congr rfl fun i _ => congrArg₂ (· * ·) (h1 i) (h2 i)).trans ?_
    exact (Finset.sum_coe_sort (srcPts a) fun i =>
      ((∑ j ∈ srcPts a, sg (e j) * J.S.dtil κ₁.T w all x a i j) - ∑ j ∈ srcPts a, sg (e j) * J.S'.dtil κ₂.T w all x a i j)
        * ((∑ j ∈ srcPts a, sg (e j) * J.S.dtil κ₁.T w all x a j i) - ∑ j ∈ srcPts a, sg (e j) * J.S'.dtil κ₂.T w all x a j i)).symm
  exact congrArg (fun s => ((J.b : ℝ) / h) ^ 2 * s / ((κ₁.K : ℝ) * J.b)) h3

theorem vtr_diff : J.toInstDiff.Vtr h w all a e x = (recA J w all a e x).var (recB J w all a e x) h := by
  have h1 : J.toInstDiff.cv.Dhat x = J.diff.Dhat x := by rw [J.toInstDiff_cv]; rfl
  exact congrArg₂ (· + ·) h1 (chatSign_diff J h w all a e x)

theorem rhat_diff : J.toInstDiff.cv.Rhat x = (recA J w all a e x).mean (recB J w all a e x) := by
  rw [J.toInstDiff_cv]; rfl

theorem rbar_diff : J.toInstDiff.cv.Rbar J.toInstDiff.P x = gap J x := by
  have h1 : J.toInstDiff.cv.Rbar J.toInstDiff.P x = J.diff.Rbar J.P x := by rw [J.toInstDiff_cv]; rfl
  rw [h1, J.diff_Rbar]; rfl

theorem s2_toInstDiff : J.toInstDiff.cv.s2 J.toInstDiff.P = J.diff.s2 J.P := by rw [J.toInstDiff_cv]; rfl
end

end PubRecord
