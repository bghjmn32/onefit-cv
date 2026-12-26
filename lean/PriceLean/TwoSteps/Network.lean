import PriceLean.AttainUp
/-! # Two steps of gradient descent on a deep linear network: definitions and closed form

One neuron per layer, no activation, no bias: `f(x) = a · w_h ⋯ w_1 · x`. The parameters are the
output weight `a` and the hidden weights `w_1, …, w_h`; gradient descent takes full-batch steps on
the average squared loss, with one step size for all parameters, along the gradient of that loss. -/
open MeasureTheory Finset
open scoped ENNReal

namespace TwoStepNetwork
open PriceOfTable

/-- Parameters of a network with `h` hidden layers: `θ 0` is the output weight `a`, and `θ 1, …,
θ h` are the hidden weights. -/
abbrev Params (h : ℕ) := EuclideanSpace ℝ (Fin (h + 1))

variable {h : ℕ}

/-- The deep linear network `f(x) = a · w_h ⋯ w_1 · x`. -/
noncomputable def net (θ : Params h) (x : ℝ) : ℝ := (∏ l, θ l) * x

/-- Average squared loss `|S|⁻¹ ∑ (y - f(x))²` on a training sample of pairs `(x, y)`. -/
noncomputable def trainLoss (S : Multiset (ℝ × ℝ)) (θ : Params h) : ℝ :=
  (S.map fun z => (z.2 - net θ z.1) ^ 2).sum / Multiset.card S

/-- One step of full-batch gradient descent on `trainLoss`, with the step size `η` for all
parameters. `gradient` is the gradient of Mathlib. -/
noncomputable def gdStep (η : ℝ) (S : Multiset (ℝ × ℝ)) (θ : Params h) : Params h :=
  θ - η • gradient (trainLoss S) θ

/-- The learning rule: two steps of gradient descent from `θ₀`, scored with the same squared
loss. -/
noncomputable def twoStepRule (η : ℝ) (θ₀ : Params h) : Rule (ℝ × ℝ) := fun S z =>
  (z.2 - net (gdStep η S (gdStep η S θ₀)) z.1) ^ 2

/-- Initial value: output weight zero, hidden weights `ω`. -/
noncomputable def start (ω : Fin h → ℝ) : Params h := WithLp.toLp 2 (Fin.cons 0 ω)

/-! ## The gradient -/

/-- Average of `x y` over the sample. -/
noncomputable def avgXY (S : Multiset (ℝ × ℝ)) : ℝ := (S.map fun z => z.1 * z.2).sum / Multiset.card S
/-- Average of `x²` over the sample. -/
noncomputable def avgXX (S : Multiset (ℝ × ℝ)) : ℝ := (S.map fun z => z.1 ^ 2).sum / Multiset.card S
/-- Average of `y²` over the sample. -/
noncomputable def avgYY (S : Multiset (ℝ × ℝ)) : ℝ := (S.map fun z => z.2 ^ 2).sum / Multiset.card S

lemma trainLoss_eq (S : Multiset (ℝ × ℝ)) (θ : Params h) :
    trainLoss S θ = avgYY S - 2 * avgXY S * (∏ l, θ l) + avgXX S * (∏ l, θ l) ^ 2 := by
  have key : (S.map fun z : ℝ × ℝ => (z.2 - net θ z.1) ^ 2).sum = (S.map fun z => z.2 ^ 2).sum
      - 2 * (S.map fun z => z.1 * z.2).sum * (∏ l, θ l) + (S.map fun z => z.1 ^ 2).sum * (∏ l, θ l) ^ 2 := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons z S ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [ih]; unfold net; ring
  unfold trainLoss avgYY avgXY avgXX
  rw [key]; ring

/-- Products of all parameters but one. -/
noncomputable def others (θ : Params h) : Params h := WithLp.toLp 2 fun l => ∏ j ∈ univ.erase l, θ j

lemma others_apply (θ : Params h) (l : Fin (h + 1)) : others θ l = ∏ j ∈ univ.erase l, θ j := rfl

lemma hasFDerivAt_prod (θ : Params h) : HasFDerivAt (fun θ : Params h => ∏ l, θ l)
    (InnerProductSpace.toDual ℝ (Params h) (others θ)) θ := by
  have h1 : HasFDerivAt (fun θ : Params h => ∏ l, θ l)
      (∑ l, (∏ j ∈ univ.erase l, θ j) • (EuclideanSpace.proj l : Params h →L[ℝ] ℝ)) θ :=
    HasFDerivAt.finsetProd fun l _ => (EuclideanSpace.proj l : Params h →L[ℝ] ℝ).hasFDerivAt
  refine h1.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, others_apply]
  simp [mul_comm]

/-- The gradient of the average squared loss: `2 (B β - M)` times the products of all other
parameters, with `β = a w_h ⋯ w_1`, `M` the average of `x y` and `B` the average of `x²`. -/
theorem gradient_trainLoss (S : Multiset (ℝ × ℝ)) (θ : Params h) :
    gradient (trainLoss S) θ = (2 * (avgXX S * (∏ l, θ l) - avgXY S)) • others θ := by
  have e : trainLoss S = fun θ : Params h =>
      avgYY S - 2 * avgXY S * (∏ l, θ l) + avgXX S * (∏ l, θ l) ^ 2 := funext fun θ => trainLoss_eq S θ
  have h1 := hasFDerivAt_prod θ
  have h2 : HasFDerivAt (trainLoss S)
      (InnerProductSpace.toDual ℝ (Params h) ((2 * (avgXX S * (∏ l, θ l) - avgXY S)) • others θ)) θ := by
    rw [e]
    refine (((hasFDerivAt_const (avgYY S) θ).sub (h1.const_mul (2 * avgXY S))).add
      ((h1.pow 2).const_mul (avgXX S))).congr_fderiv ?_
    ext v
    simp
    ring
  exact (hasGradientAt_iff_hasFDerivAt.2 h2).gradient

/-- One step of gradient descent, coordinate by coordinate. -/
theorem gdStep_apply (η : ℝ) (S : Multiset (ℝ × ℝ)) (θ : Params h) (l : Fin (h + 1)) :
    gdStep η S θ l = θ l + 2 * η * (avgXY S - avgXX S * ∏ j, θ j) * ∏ j ∈ univ.erase l, θ j := by
  unfold gdStep
  rw [gradient_trainLoss, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, others_apply]
  simp only [smul_eq_mul]; ring

/-! ## The first two steps from a zero output weight -/

lemma prod_erase_zero (θ : Params h) : ∏ j ∈ univ.erase (0 : Fin (h + 1)), θ j = ∏ l : Fin h, θ l.succ := by
  have : (univ.erase (0 : Fin (h + 1))) = univ.map (Fin.succEmb h) := by
    ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
  rw [this, Finset.prod_map]; rfl

/-- After the first step the hidden weights have not moved and the output weight is
`2 η M ω_1 ⋯ ω_h`. -/
theorem step_one (η : ℝ) (S : Multiset (ℝ × ℝ)) (ω : Fin h → ℝ) :
    gdStep η S (start ω) = WithLp.toLp 2 (Fin.cons (2 * η * avgXY S * ∏ l, ω l) ω) := by
  have h0 : ∏ j, start ω j = 0 := by rw [Fin.prod_univ_succ]; simp [start]
  ext l
  rw [gdStep_apply, h0]
  refine Fin.cases ?_ (fun i => ?_) l
  · rw [prod_erase_zero]; simp [start]
  · have : ∏ j ∈ univ.erase i.succ, start ω j = 0 :=
      Finset.prod_eq_zero (i := 0) (by simp [Fin.succ_ne_zero, eq_comm]) (by simp [start])
    rw [this]; simp [start]

/-- The model after two steps on a sample with `x² = 1`: with `κ = 2 η (ω_1 ⋯ ω_h)²` and `τ_l =
4 η² (κ - 1) (ω_1 ⋯ ω_h)² / ω_l²`, the slope is `κ (2 - κ) M ∏ (1 - τ_l M²)`. -/
theorem step_two {η : ℝ} {S : Multiset (ℝ × ℝ)} {ω : Fin h → ℝ} (hω : ∀ l, ω l ≠ 0) (hB : avgXX S = 1) {κ : ℝ}
    (hκ : κ = 2 * η * (∏ l, ω l) ^ 2) :
    ∏ l, gdStep η S (gdStep η S (start ω)) l = κ * (2 - κ) * avgXY S
      * ∏ l, (1 - (2 * η) ^ 2 * (κ - 1) * (∏ i, ω i) ^ 2 / ω l ^ 2 * avgXY S ^ 2) := by
  set M := avgXY S with hM
  set Q := ∏ l, ω l with hQ
  rw [step_one]
  set θ : Params h := WithLp.toLp 2 (Fin.cons (2 * η * M * Q) ω) with hθ
  have t0 : θ 0 = 2 * η * M * Q := by simp [hθ]
  have ts : ∀ l : Fin h, θ l.succ = ω l := fun l => by simp [hθ]
  have hp : ∏ j, θ j = κ * M := by
    rw [Fin.prod_univ_succ, t0]; simp only [ts]; rw [← hQ, hκ]; ring
  have e0 : gdStep η S θ 0 = 2 * η * Q * M * (2 - κ) := by
    rw [gdStep_apply, prod_erase_zero, hp, hB, t0]; simp only [ts]; rw [← hQ, ← hM]; ring
  have es : ∀ l : Fin h, gdStep η S θ l.succ
      = ω l * (1 - (2 * η) ^ 2 * (κ - 1) * Q ^ 2 / ω l ^ 2 * M ^ 2) := fun l => by
    have h1 : ∏ j ∈ univ.erase l.succ, θ j = κ * M / ω l := by
      rw [eq_div_iff (hω l), ← hp, ← Finset.mul_prod_erase univ (fun j => θ j) (Finset.mem_univ l.succ), ts, mul_comm]
    have hl := hω l
    rw [gdStep_apply, h1, hp, hB, ts, ← hM]
    field_simp
    rw [hκ]; ring
  rw [Fin.prod_univ_succ, e0]
  simp only [es]
  rw [Finset.prod_mul_distrib, ← hQ, hκ]; ring

end TwoStepNetwork
