import PubRecord.BiHyp
import PubRecord.BiStat
import PubRecord.DblNear
import PubRecord.Widen
/-! # The hard pair in which each run is correct on its own -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

section
variable {κ : Const} {b : ℕ} (D D' : Duo κ b)

lemma sameOpt (h : D'.S.lr = D.S.lr) : SameOpt D.S D'.S where
  keep := funext fun t => ((D'.noDecay t).1).trans (D.noDecay t).1.symm
  mom := funext fun t => (D'.noMomentum t).trans (D.noMomentum t).symm
  lr := h
  ext := funext fun t => ((D'.noDecay t).2).trans (D.noDecay t).2.symm
  wt := funext fun k => funext fun t => funext fun s => (D'.fullBatch k t s).trans (D.fullBatch k t s).symm

lemma bi_isGrad (x y : ℝ) (z : D.Z × D'.Z) (e : WithLp 2 (D.E × D'.E)) :
    HasGradientAt (fun e : WithLp 2 (D.E × D'.E) => D.trainLoss z.1 e.fst + D'.trainLoss z.2 e.snd)
      ((bi D.S D'.S x y).grad z e) e := by
  have h1 : HasFDerivAt (D.trainLoss z.1) (InnerProductSpace.toDual ℝ D.E (D.S.grad z.1 e.fst)) (Two.fstL D.E D'.E e) :=
    (D.isGrad z.1 e.fst).hasFDerivAt
  have h2 : HasFDerivAt (D'.trainLoss z.2) (InnerProductSpace.toDual ℝ D'.E (D'.S.grad z.2 e.snd)) (Two.sndL D.E D'.E e) :=
    (D'.isGrad z.2 e.snd).hasFDerivAt
  have h3 := (h1.comp e (Two.fstL D.E D'.E).hasFDerivAt).add (h2.comp e (Two.sndL D.E D'.E).hasFDerivAt)
  have h4 : InnerProductSpace.toDual ℝ (WithLp 2 (D.E × D'.E)) ((bi D.S D'.S x y).grad z e)
      = (InnerProductSpace.toDual ℝ D.E (D.S.grad z.1 e.fst)).comp (Two.fstL D.E D'.E)
        + (InnerProductSpace.toDual ℝ D'.E (D'.S.grad z.2 e.snd)).comp (Two.sndL D.E D'.E) := by
    ext u
    show inner ℝ ((bi D.S D'.S x y).grad z e) u = inner ℝ (D.S.grad z.1 e.fst) u.fst + inner ℝ (D'.S.grad z.2 e.snd) u.snd
    rw [WithLp.prod_inner_apply]
    rfl
  rw [hasGradientAt_iff_hasFDerivAt, h4]
  exact h3

/-- The strengthened hard example: the losses of the two learners are `±x·ℓ(z₁) + y·ℓ'(z₂)`; the
hard population is hard ⊗ mirror, the easy one is easy ⊗ flat. -/
noncomputable def biPair {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : Pair κ.dbl b where
  two_le_b := D.two_le_b
  Z := D.Z × D'.Z
  Θ := WithLp 2 (D.Θ × D'.Θ)
  E := WithLp 2 (D.E × D'.E)
  S₁ := bi D.S D'.S x y
  S₂ := bi D.S D'.S (-x) y
  same := rfl
  PH := D.PH.prod D'.PH
  PE := D.PE.prod D'.PE
  hyp₁H := bi_hyp D.hypH D'.hypH hx hy
  hyp₂H := bi_hyp D.hypH D'.hypH (by rw [abs_neg]; exact hx) hy
  hyp₁E := bi_hyp D.hypE D'.hypE hx hy
  hyp₂E := bi_hyp D.hypE D'.hypE (by rw [abs_neg]; exact hx) hy
  trainLoss z e := D.trainLoss z.1 e.fst + D'.trainLoss z.2 e.snd
  isGrad := bi_isGrad D D' x y
  fullBatch := D.fullBatch
  sameInit k k' := by
    show WithLp.toLp 2 (D.S.init k, D'.S.init k) = WithLp.toLp 2 (D.S.init k', D'.S.init k')
    rw [D.sameInit k k', D'.sameInit k k']
  noMomentum := D.noMomentum
  noDecay := D.noDecay

variable {D D'} (hO : SameOpt D.S D'.S) (x y : ℝ)
include hO

lemma cvA2_eq : (bi D.S D'.S x y).toCV κ.dbl.T = mix2 (D.S.toCV κ.T) (D'.S.toCV κ.T) x y := bi_toCV hO x y κ.T
lemma diff2_eq : ((bi D.S D'.S x y).toCV κ.dbl.T).sub ((bi D.S D'.S (-x) y).toCV κ.dbl.T)
    = mix2 (D.S.toCV κ.T) (D'.S.toCV κ.T) (2 * x) 0 := by
  rw [cvA2_eq hO, cvA2_eq hO, mix2_sub, sub_neg_eq_add, two_mul]

variable (P₁ : Measure D.Z) (P₂ : Measure D'.Z) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]

lemma s2_bi : ((bi D.S D'.S x y).toCV κ.dbl.T).s2 (P₁.prod P₂)
    = x ^ 2 * (D.S.toCV κ.T).s2 P₁ + y ^ 2 * (D'.S.toCV κ.T).s2 P₂ := by
  rw [cvA2_eq hO, mix2_s2 _ _ _ _ (base_bdd D) (base_bdd D') P₁ P₂ κ.two_le_K D.two_le_b]
lemma Dn_bi : ((bi D.S D'.S x y).toCV κ.dbl.T).Dn (P₁.prod P₂)
    = x ^ 2 * (D.S.toCV κ.T).Dn P₁ + y ^ 2 * (D'.S.toCV κ.T).Dn P₂ := by
  rw [cvA2_eq hO, mix2_Dn _ _ _ _ (base_bdd D) (base_bdd D') P₁ P₂]
lemma s2_bidiff : (((bi D.S D'.S x y).toCV κ.dbl.T).sub ((bi D.S D'.S (-x) y).toCV κ.dbl.T)).s2 (P₁.prod P₂)
    = 4 * x ^ 2 * (D.S.toCV κ.T).s2 P₁ := by
  rw [diff2_eq hO, mix2_s2 _ _ _ _ (base_bdd D) (base_bdd D') P₁ P₂ κ.two_le_K D.two_le_b]; ring
lemma Dn_bidiff : (((bi D.S D'.S x y).toCV κ.dbl.T).sub ((bi D.S D'.S (-x) y).toCV κ.dbl.T)).Dn (P₁.prod P₂)
    = 4 * x ^ 2 * (D.S.toCV κ.T).Dn P₁ := by
  rw [diff2_eq hO, mix2_Dn _ _ _ _ (base_bdd D) (base_bdd D') P₁ P₂]; ring

end
end PubRecord
