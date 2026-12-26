import OpenPrice.Defs
/-! # The gradient of the training loss and one step of gradient descent, coordinate by coordinate -/
open MeasureTheory ProbabilityTheory Finset

namespace OpenPrice
open PriceOfTable

variable {p h : ℕ}

/-- Gradient of the prediction `f_θ(x)` with respect to the parameters. -/
noncomputable def gvec (θ : Par p h) (x : Feat p) : Par p h :=
  WithLp.toLp 2 fun i => match i with
    | none => x.2.1
    | some (u, l) => (∏ j ∈ univ.erase l, θ (some (u, j))) * x.2.2 u

lemma gvec_none (θ : Par p h) (x : Feat p) : gvec θ x none = x.2.1 := rfl

lemma gvec_some (θ : Par p h) (x : Feat p) (u : Fin p) (l : Fin (h + 1)) :
    gvec θ x (some (u, l)) = (∏ j ∈ univ.erase l, θ (some (u, j))) * x.2.2 u := rfl

lemma hasFDerivAt_predict (θ : Par p h) (x : Feat p) :
    HasFDerivAt (fun θ : Par p h => predict θ x) (InnerProductSpace.toDual ℝ (Par p h) (gvec θ x)) θ := by
  have h0 : HasFDerivAt (fun θ : Par p h => θ none) (EuclideanSpace.proj none : Par p h →L[ℝ] ℝ) θ :=
    (EuclideanSpace.proj none : Par p h →L[ℝ] ℝ).hasFDerivAt
  have h1 : ∀ u : Fin p, HasFDerivAt (fun θ : Par p h => ∏ l, θ (some (u, l)))
      (∑ l, (∏ j ∈ univ.erase l, θ (some (u, j))) • (EuclideanSpace.proj (some (u, l)) : Par p h →L[ℝ] ℝ)) θ := fun u =>
    HasFDerivAt.finsetProd fun l _ => (EuclideanSpace.proj (some (u, l)) : Par p h →L[ℝ] ℝ).hasFDerivAt
  have h2 := ((h0.mul_const x.2.1).const_add x.1).add
    (HasFDerivAt.fun_sum (u := univ) fun u _ => (h1 u).mul_const (x.2.2 u))
  refine h2.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fintype.sum_option, Fintype.sum_prod_type,
    gvec_none, gvec_some]
  simp [Finset.mul_sum, mul_comm, mul_left_comm]

lemma hasFDerivAt_trainLoss (S : Multiset (Feat p × ℝ)) (θ : Par p h) :
    HasFDerivAt (trainLoss S) (InnerProductSpace.toDual ℝ (Par p h)
      ((-(2 / (Multiset.card S : ℝ))) • (S.map fun z => (z.2 - predict θ z.1) • gvec θ z.1).sum)) θ := by
  have key : HasFDerivAt (fun θ : Par p h => (S.map fun z => (z.2 - predict θ z.1) ^ 2).sum)
      (InnerProductSpace.toDual ℝ (Par p h) ((-2 : ℝ) • (S.map fun z => (z.2 - predict θ z.1) • gvec θ z.1).sum)) θ := by
    induction S using Multiset.induction_on with
    | empty => simpa using hasFDerivAt_const (0 : ℝ) θ
    | cons z S ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      refine ((((hasFDerivAt_predict θ z.1).const_sub z.2).pow 2).add ih).congr_fderiv ?_
      ext v
      simp
      ring
  have h1 := key.mul_const ((Multiset.card S : ℝ))⁻¹
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
  · ext v
    simp
    ring
  · simp only [trainLoss, div_eq_mul_inv]

/-- The gradient of the average squared loss. -/
theorem gradient_trainLoss (S : Multiset (Feat p × ℝ)) (θ : Par p h) :
    gradient (trainLoss S) θ
      = (-(2 / (Multiset.card S : ℝ))) • (S.map fun z => (z.2 - predict θ z.1) • gvec θ z.1).sum :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_trainLoss S θ)).gradient

lemma sum_apply (S : Multiset (Par p h)) (i : Option (Fin p × Fin (h + 1))) :
    S.sum i = (S.map fun v => v i).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons v S ih => simp [ih]

/-- One step of gradient descent, coordinate by coordinate. -/
theorem gdStep_apply (η : ℝ) (S : Multiset (Feat p × ℝ)) (θ : Par p h) (i : Option (Fin p × Fin (h + 1))) :
    gdStep η S θ i = θ i + 2 * η * ((S.map fun z => (z.2 - predict θ z.1) * gvec θ z.1 i).sum / Multiset.card S) := by
  unfold gdStep
  rw [gradient_trainLoss, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, sum_apply, Multiset.map_map]
  simp only [Function.comp_def, PiLp.smul_apply, smul_eq_mul]
  ring

end OpenPrice
