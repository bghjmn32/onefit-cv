import PubRecord.Pub
/-! # The hard pair with two learners -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

/-- `1/√2`. -/
noncomputable def rt : ℝ := (√2)⁻¹

lemma rt_pos : 0 < rt := by unfold rt; positivity
lemma rt_sq : rt ^ 2 = 1 / 2 := by unfold rt; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma rt_mul : √2 * rt = 1 := mul_inv_cancel₀ (by positivity)
lemma rt_add : rt + rt = √2 := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : √2 * (rt + rt) = √2 * √2 := by rw [mul_add, rt_mul, h]; norm_num
  exact mul_left_cancel₀ (by positivity) h2
lemma rt_abs : |rt| ≤ 1 := by
  rw [abs_of_pos rt_pos]; nlinarith [rt_sq, rt_pos]
lemma rt_abs' : |-rt| ≤ 1 := by rw [abs_neg]; exact rt_abs

section
variable {κ : Const} {b : ℕ} (D : Duo κ b)

lemma dbl_isGrad (z : D.Z × D.Z) (e : WithLp 2 (D.E × D.E)) :
    HasGradientAt (fun e : WithLp 2 (D.E × D.E) => D.trainLoss z.1 e.fst + D.trainLoss z.2 e.snd)
      ((dbl D.S rt rt).grad z e) e := by
  have h1 : HasFDerivAt (D.trainLoss z.1) (InnerProductSpace.toDual ℝ D.E (D.S.grad z.1 e.fst)) (Two.fstL D.E D.E e) :=
    (D.isGrad z.1 e.fst).hasFDerivAt
  have h2 : HasFDerivAt (D.trainLoss z.2) (InnerProductSpace.toDual ℝ D.E (D.S.grad z.2 e.snd)) (Two.sndL D.E D.E e) :=
    (D.isGrad z.2 e.snd).hasFDerivAt
  have h3 := (h1.comp e (Two.fstL D.E D.E).hasFDerivAt).add (h2.comp e (Two.sndL D.E D.E).hasFDerivAt)
  have h4 : InnerProductSpace.toDual ℝ (WithLp 2 (D.E × D.E)) ((dbl D.S rt rt).grad z e)
      = (InnerProductSpace.toDual ℝ D.E (D.S.grad z.1 e.fst)).comp (Two.fstL D.E D.E)
        + (InnerProductSpace.toDual ℝ D.E (D.S.grad z.2 e.snd)).comp (Two.sndL D.E D.E) := by
    ext v
    show inner ℝ ((dbl D.S rt rt).grad z e) v = inner ℝ (D.S.grad z.1 e.fst) v.fst + inner ℝ (D.S.grad z.2 e.snd) v.snd
    rw [WithLp.prod_inner_apply]
    rfl
  rw [hasGradientAt_iff_hasFDerivAt, h4]
  exact h3

/-- The hard example with two exchanged blocks. -/
noncomputable def dblPair : Pair κ.dbl b where
  two_le_b := D.two_le_b
  Z := D.Z × D.Z
  Θ := WithLp 2 (D.Θ × D.Θ)
  E := WithLp 2 (D.E × D.E)
  S₁ := dbl D.S rt rt
  S₂ := dbl D.S (-rt) rt
  same := rfl
  PH := D.PH.prod D.PE
  PE := D.PE.prod D.PH
  hyp₁H := dbl_hyp D.hypH D.hypE rt_abs rt_abs
  hyp₂H := dbl_hyp D.hypH D.hypE rt_abs' rt_abs
  hyp₁E := dbl_hyp D.hypE D.hypH rt_abs rt_abs
  hyp₂E := dbl_hyp D.hypE D.hypH rt_abs' rt_abs
  trainLoss z e := D.trainLoss z.1 e.fst + D.trainLoss z.2 e.snd
  isGrad := dbl_isGrad D
  fullBatch := D.fullBatch
  sameInit k k' := by
    show WithLp.toLp 2 (D.S.init k, D.S.init k) = WithLp.toLp 2 (D.S.init k', D.S.init k')
    rw [D.sameInit k k']
  noMomentum := D.noMomentum
  noDecay := D.noDecay

end
end PubRecord
