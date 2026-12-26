import OpenInterp.Sol
import OpenInterp.Ode
/-! # Gradient flow of the trainable parameters

For training points `x_j = ((y_j (1 - r_j), ν y_j, (y_j X_{u,j})_u), y_j)` with signs `y_j` and arbitrary real features
`X_{u,j}` the gradient flow from the public starting point stays on the surface `par ω ν X s`, where
`c = (ν/2) ∑ⱼ s_j`, `a_u = ω sinh(z_u/2)`, `w_u = ω cosh(z_u/2)`, `z_u = ∑ⱼ s_j X_{u,j}`, and the multipliers `s` solve
`s_j' = (4/L) (r_j - Φ_j(s))`. The flow converges to the parameters of the unique solution of `Φ(s) = r`, and the training
error there is zero. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OpenInterp
namespace Fit
open PriceOfTable TwoStepNetwork OpenPrice

/-! ## The gradient field is continuously differentiable -/

section Field
variable {N h : ℕ}

lemma contDiff_coord (i : Option (Fin N × Fin (h + 1))) : ContDiff ℝ 1 fun θ : Par N h => θ i :=
  (EuclideanSpace.proj i : Par N h →L[ℝ] ℝ).contDiff

lemma contDiff_predict (x : Feat N) : ContDiff ℝ 1 fun θ : Par N h => predict θ x := by
  unfold predict
  exact (contDiff_const.add ((contDiff_coord none).mul contDiff_const)).add
    (ContDiff.sum fun u _ => (contDiff_prod fun l _ => contDiff_coord (some (u, l))).mul contDiff_const)

lemma contDiff_gvec (x : Feat N) : ContDiff ℝ 1 fun θ : Par N h => gvec θ x := by
  refine contDiff_euclidean.2 fun i => ?_
  match i with
  | none => exact contDiff_const
  | some (u, l) => exact (contDiff_prod fun j _ => contDiff_coord (some (u, j))).mul contDiff_const

/-- The field `-∇ trainLoss` is continuously differentiable. -/
theorem contDiff_field (S : Multiset (Feat N × ℝ)) : ContDiff ℝ 1 fun θ : Par N h => -gradient (trainLoss S) θ := by
  have key : ContDiff ℝ 1 fun θ : Par N h => (S.map fun z => (z.2 - predict θ z.1) • gvec θ z.1).sum := by
    induction S using Multiset.induction_on with
    | empty => simpa using contDiff_const
    | cons z S ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact ((contDiff_const.sub (contDiff_predict z.1)).smul (contDiff_gvec z.1)).add ih
  simp only [OpenPrice.gradient_trainLoss]
  exact (key.const_smul _).neg

/-- Coordinates of `-∇ trainLoss`. -/
lemma field_apply (S : Multiset (Feat N × ℝ)) (θ : Par N h) (i : Option (Fin N × Fin (h + 1))) :
    (-gradient (trainLoss S) θ) i
      = 2 / (Multiset.card S : ℝ) * (S.map fun z => (z.2 - predict θ z.1) * gvec θ z.1 i).sum := by
  rw [OpenPrice.gradient_trainLoss, PiLp.neg_apply, PiLp.smul_apply, sum_apply, Multiset.map_map]
  simp only [Function.comp_def, PiLp.smul_apply, smul_eq_mul]
  ring

end Field

/-! ## The surface on which the flow lives -/

section Surface
variable {N : ℕ} {J : Type*} [Fintype J]

/-- The parameters which belong to the multipliers `s`. -/
noncomputable def par (ω ν : ℝ) (X : Fin N → J → ℝ) (s : J → ℝ) : Par N 1 :=
  WithLp.toLp 2 fun i => match i with
    | none => ν / 2 * ∑ j, s j
    | some (u, l) => (Fin.cons (ω * Real.sinh ((∑ j, s j * X u j) / 2))
        (fun _ => ω * Real.cosh ((∑ j, s j * X u j) / 2)) : Fin (1 + 1) → ℝ) l

variable (ω ν : ℝ) (X : Fin N → J → ℝ) (s : J → ℝ)

lemma par_none : par ω ν X s none = ν / 2 * ∑ j, s j := rfl
lemma par_zero (u : Fin N) : par ω ν X s (some (u, 0)) = ω * Real.sinh ((∑ j, s j * X u j) / 2) := rfl
lemma par_one (u : Fin N) : par ω ν X s (some (u, 1)) = ω * Real.cosh ((∑ j, s j * X u j) / 2) := rfl

lemma par_start : par ω ν X (fun _ => 0) = start N fun _ => ω := by
  ext i
  match i with
  | none => rw [par_none]; simp; rfl
  | some (u, 0) => rw [par_zero]; simp; rfl
  | some (u, 1) => rw [par_one]; simp; rfl

lemma prod_par (u : Fin N) : ∏ l, par ω ν X s (some (u, l)) = ω ^ 2 / 2 * Real.sinh (∑ j, s j * X u j) := by
  have h : Real.sinh (∑ j, s j * X u j)
      = 2 * Real.sinh ((∑ j, s j * X u j) / 2) * Real.cosh ((∑ j, s j * X u j) / 2) := by
    rw [← Real.sinh_two_mul]; congr 1; ring
  rw [Fin.prod_univ_two, par_zero, par_one, h]; ring

/-- Prediction at a point with the structure of the data. -/
theorem predict_par (y₀ r₀ : ℝ) (X₀ : Fin N → ℝ) : predict (par ω ν X s) (dat ν y₀ r₀ X₀).1
    = y₀ * (1 - (r₀ - ν ^ 2 / 2 * ∑ j, s j - ω ^ 2 / 2 * ∑ u, Real.sinh (∑ j, s j * X u j) * X₀ u)) := by
  unfold predict
  simp only [prod_par, par_none]
  show y₀ * (1 - r₀) + ν / 2 * (∑ j, s j) * (ν * y₀)
    + ∑ u, ω ^ 2 / 2 * Real.sinh (∑ j, s j * X u j) * (y₀ * X₀ u) = _
  have e : ∑ u, ω ^ 2 / 2 * Real.sinh (∑ j, s j * X u j) * (y₀ * X₀ u)
      = y₀ * (ω ^ 2 / 2 * ∑ u, Real.sinh (∑ j, s j * X u j) * X₀ u) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  rw [e]; ring

variable (y r : J → ℝ)

/-- The training sample. -/
noncomputable def setJ : Multiset (Feat N × ℝ) := (univ : Finset J).val.map fun j => dat ν (y j) (r j) fun u => X u j

lemma card_setJ : Multiset.card (setJ ν X y r) = Fintype.card J := by
  unfold setJ; rw [Multiset.card_map]; rfl

lemma sum_setJ (F : Feat N × ℝ → ℝ) :
    ((setJ ν X y r).map F).sum = ∑ j, F (dat ν (y j) (r j) fun u => X u j) := by
  unfold setJ; rw [Multiset.map_map]; rfl

/-- Residual of a training point. -/
lemma resid_par (j : J) : (dat ν (y j) (r j) fun u => X u j).2 - predict (par ω ν X s) (dat ν (y j) (r j) fun u => X u j).1
    = y j * (r j - phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X s j) := by
  rw [predict_par]
  show y j - y j * _ = _
  unfold phiJ; ring

lemma erase_zero_two : (univ.erase (0 : Fin (1 + 1))) = {1} := by decide
lemma erase_one_two : (univ.erase (1 : Fin (1 + 1))) = {0} := by decide

end Surface

/-! ## The flow -/

section Main
variable {N : ℕ} {J : Type*} [Fintype J]

lemma hasDeriv_euclid {ι : Type*} [Fintype ι] {f : ℝ → EuclideanSpace ℝ ι} {f' : EuclideanSpace ℝ ι} {T : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f f' T t ↔ ∀ i, HasDerivWithinAt (fun x => f x i) (f' i) T t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i => ?_
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine iff_of_eq (congrArg (fun L => HasFDerivWithinAt (fun x => f x i) L T t) ?_)
  ext; simp

/-- The equation for the multipliers gives the gradient flow of the parameters. -/
theorem par_deriv (ω ν : ℝ) (X : Fin N → J → ℝ) {y : J → ℝ} (hy : ∀ j, y j ^ 2 = 1) (r : J → ℝ) {v : ℝ → J → ℝ}
    {T : Set ℝ} {t : ℝ} (hv : ∀ j, HasDerivWithinAt (fun t => v t j)
      (4 / (Fintype.card J : ℝ) * (r j - phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (v t) j)) T t) :
    HasDerivWithinAt (fun t => par ω ν X (v t)) (-gradient (trainLoss (setJ ν X y r)) (par ω ν X (v t))) T t := by
  set L : ℝ := (Fintype.card J : ℝ) with hL
  refine hasDeriv_euclid.2 fun i => ?_
  have dz : ∀ u, HasDerivWithinAt (fun t => (∑ j, v t j * X u j) / 2)
      (∑ j, 4 / L * (r j - phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (v t) j) * X u j / 2) T t := fun u =>
    ((HasDerivWithinAt.fun_sum fun j _ => (hv j).mul_const (X u j)).div_const 2).congr_deriv (Finset.sum_div _ _ _)
  rw [field_apply, card_setJ, sum_setJ]
  simp only [resid_par]
  match i with
  | none =>
    refine ((HasDerivWithinAt.fun_sum fun j _ => hv j).const_mul (ν / 2)).congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gvec_none]
    show _ = 2 / L * (y j * _ * (ν * y j))
    linear_combination (-(2 / L * ν * (r j - phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (v t) j))) * hy j
  | some (u, 0) =>
    refine ((dz u).sinh.const_mul ω).congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gvec_some, erase_zero_two, Finset.prod_singleton, par_one]
    show _ = 2 / L * (y j * _ * (_ * (y j * X u j)))
    linear_combination (-(2 / L * ω * Real.cosh ((∑ j, v t j * X u j) / 2) * X u j
      * (r j - phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (v t) j))) * hy j
  | some (u, 1) =>
    refine ((dz u).cosh.const_mul ω).congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gvec_some, erase_one_two, Finset.prod_singleton, par_zero]
    show _ = 2 / L * (y j * _ * (_ * (y j * X u j)))
    linear_combination (-(2 / L * ω * Real.sinh ((∑ j, v t j * X u j) / 2) * X u j
      * (r j - phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (v t) j))) * hy j

lemma continuous_par (ω ν : ℝ) (X : Fin N → J → ℝ) : Continuous (par ω ν X) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  match i with
  | none => show Continuous fun s : J → ℝ => ν / 2 * ∑ j, s j; fun_prop
  | some (u, 0) => show Continuous fun s : J → ℝ => ω * Real.sinh ((∑ j, s j * X u j) / 2); fun_prop
  | some (u, 1) => show Continuous fun s : J → ℝ => ω * Real.cosh ((∑ j, s j * X u j) / 2); fun_prop

/-- **Training converges to a unique limit, and the training error there is zero.** -/
theorem flow_core [Nonempty J] {ω : ℝ} (hω : 0 < ω) (ν : ℝ) {X : Fin N → J → ℝ} {c : ℝ} (hc : 0 < c) (hX : Sep c X)
    {y : J → ℝ} (hy : ∀ j, y j ^ 2 = 1) {r s : J → ℝ} (hs : ∀ j, phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X s j = r j) :
    Trained ω (setJ ν X y r) (par ω ν X s) ∧ (∀ θ, Trained ω (setJ ν X y r) θ → θ = par ω ν X s) ∧
      trainLoss (setJ ν X y r) (par ω ν X s) = 0 := by
  have hL : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hA : 0 ≤ ν ^ 2 / 2 := by positivity
  have ha : 0 < ω ^ 2 / 2 := by positivity
  let F : EuclideanSpace ℝ J → EuclideanSpace ℝ J := fun v =>
    WithLp.toLp 2 fun j => 4 / (Fintype.card J : ℝ) * (phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (fun j => v j) j - r j)
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_euclidean.2 fun j => ?_
    show ContDiff ℝ 1 fun v : EuclideanSpace ℝ J =>
      4 / (Fintype.card J : ℝ) * (phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (fun j => v j) j - r j)
    unfold phiJ
    fun_prop
  have mono : ∀ v w, 4 / (Fintype.card J : ℝ) * (ω ^ 2 / 2 * c) * ‖v - w‖ ^ 2 ≤ ⟪F v - F w, v - w⟫ := fun v w => by
    have h1 := phiJ_mono hA ha.le hX (fun j => v j) (fun j => w j)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / (Fintype.card J : ℝ))
    have e1 : ‖v - w‖ ^ 2 = ∑ j, (v j - w j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have e2 : ⟪F v - F w, v - w⟫ = 4 / (Fintype.card J : ℝ) * ∑ j, (phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (fun j => v j) j
        - phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (fun j => w j) j) * (v j - w j) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e3 : (F v - F w) j = 4 / (Fintype.card J : ℝ) * (phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (fun j => v j) j
          - phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (fun j => w j) j) := by
        show 4 / (Fintype.card J : ℝ) * (phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (fun j => v j) j - r j)
          - 4 / (Fintype.card J : ℝ) * (phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X (fun j => w j) j - r j) = _
        ring
      rw [e3, PiLp.sub_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [e1, e2]; linarith
  have hz : F (WithLp.toLp 2 s) = 0 := by
    ext j
    show 4 / (Fintype.card J : ℝ) * (phiJ (ν ^ 2 / 2) (ω ^ 2 / 2) X s j - r j) = 0
    rw [hs j, sub_self, mul_zero]
  obtain ⟨v, v0, vs, vl⟩ := flow_converges hF (by positivity) mono hz 0
  have fl : IsFlow ω (setJ ν X y r) fun t => par ω ν X fun j => v t j := by
    refine ⟨?_, fun t ht => ?_⟩
    · show par ω ν X (fun j => v 0 j) = _
      rw [v0]; exact par_start ω ν X
    · refine par_deriv ω ν X hy r fun j => ?_
      refine (hasDeriv_euclid.1 (vs t ht) j).congr_deriv ?_
      show -(4 / (Fintype.card J : ℝ) * (_ - r j)) = _
      ring
  have lim : Tendsto (fun t => par ω ν X fun j => v t j) atTop (𝓝 (par ω ν X s)) :=
    ((continuous_par ω ν X).tendsto s).comp (((PiLp.continuous_ofLp 2 _).tendsto _).comp vl)
  refine ⟨⟨_, fl, lim⟩, fun θ hθ => ?_, ?_⟩
  · obtain ⟨γ, hγ, lγ⟩ := hθ
    have eq := solves_unique (contDiff_field (setJ ν X y r)) (γ := γ) (γ' := fun t => par ω ν X fun j => v t j)
      hγ.2 fl.2 (hγ.1.trans fl.1.symm)
    exact tendsto_nhds_unique (lγ.congr' ((eventually_ge_atTop 0).mono fun t ht => eq ht)) lim
  · unfold OpenPrice.trainLoss
    rw [sum_setJ]
    simp only [resid_par, hs, sub_self, mul_zero]
    simp

/-- The trained model is the unique limit of the flow. -/
theorem fitInf_eq {ω : ℝ} {S : Multiset (Feat N × ℝ)} {θ : Par N 1} (h : Trained ω S θ)
    (hu : ∀ θ', Trained ω S θ' → θ' = θ) : fitInf ω S = θ := by
  have ex : ∃ θ, Trained ω S θ := ⟨θ, h⟩
  unfold fitInf
  rw [dite_eq_left ex]
  exact hu _ ex.choose_spec

end Main
end Fit
end OpenInterp
