import OpenPrice.Grad
/-! # Two steps of gradient descent in closed form -/
open MeasureTheory ProbabilityTheory Finset

namespace OpenPrice
open PriceOfTable

variable {p h : ℕ}

/-- The data point with label `y`, starting residual `r` and noise signs `ζ`. -/
def dat (ν : ℝ) (y r : ℝ) (ζ : Fin p → ℝ) : Feat p × ℝ := ((y * (1 - r), ν * y, fun u => y * ζ u), y)

/-- The constants of the closed form as functions of the step size, of the scale `ν'` and of the starting point. -/
noncomputable def cst (η ν : ℝ) (ω : Fin h → ℝ) : Cst h :=
  ⟨2 * η * ν ^ 2, 2 * η * ∏ l, ω l ^ 2, fun l => (2 * η * (∏ i, ω i) / ω l) ^ 2⟩

section Avg
variable {K b : ℕ}

lemma card_trainSet' {Z : Type*} (x : Pt K b → Z) (k : Fin K) : Multiset.card (trainSet x k) = (K - 1) * b := by
  unfold trainSet; rw [Multiset.card_map]; exact card_outFold k

lemma avg_trainSet {Z : Type*} (x : Pt K b → Z) (k : Fin K) (F : Z → ℝ) :
    ((trainSet x k).map F).sum / Multiset.card (trainSet x k) = avgOut k fun j => F (x j) := by
  rw [card_trainSet']
  unfold avgOut trainSet
  rw [Multiset.map_map]; rfl

lemma avgOut_smul (k : Fin K) (c : ℝ) (v : Pt K b → ℝ) : (avgOut k fun j => c * v j) = c * avgOut k v := by
  unfold avgOut; rw [← Finset.mul_sum, mul_div_assoc]

lemma avgOut_ext (k : Fin K) {v w : Pt K b → ℝ} (H : ∀ j, v j = w j) : avgOut k v = avgOut k w := by
  rw [funext H]

end Avg

lemma prod_erase_zero (f : Fin (h + 1) → ℝ) : ∏ j ∈ univ.erase (0 : Fin (h + 1)), f j = ∏ l : Fin h, f l.succ := by
  have : (univ.erase (0 : Fin (h + 1))) = univ.map (Fin.succEmb h) := by
    ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
  rw [this, Finset.prod_map]; rfl

lemma prod_erase_succ (f : Fin (h + 1) → ℝ) (l : Fin h) (hl : f l.succ ≠ 0) :
    ∏ j ∈ univ.erase l.succ, f j = f 0 * (∏ i : Fin h, f i.succ) / f l.succ := by
  rw [eq_div_iff hl, ← Fin.prod_univ_succ, ← Finset.mul_prod_erase univ f (Finset.mem_univ l.succ), mul_comm]

section Steps
variable {K b : ℕ} (η ν : ℝ) {ω : Fin h → ℝ} (y r : Pt K b → ℝ) (ζ : Fin p → Pt K b → ℝ) (k : Fin K)

/-- The sample. -/
def smp : Pt K b → Feat p × ℝ := fun j => dat ν (y j) (r j) fun u => ζ u j

lemma predict_start (x : Feat p) : predict (start p ω) x = x.1 := by
  have h0 : ∀ u : Fin p, ∏ l, start p ω (some (u, l)) = 0 := fun u =>
    Finset.prod_eq_zero (Finset.mem_univ 0) rfl
  have h1 : start p ω none = 0 := rfl
  unfold predict
  simp [h0, h1]

variable {y}

lemma step_one_none (hy : ∀ j, y j ^ 2 = 1) :
    gdStep η (trainSet (smp ν y r ζ) k) (start p ω) none = 2 * η * ν * avgOut k r := by
  rw [gdStep_apply, avg_trainSet]
  have e : ∀ j, ((smp ν y r ζ j).2 - predict (start p ω) (smp ν y r ζ j).1) * gvec (start p ω) (smp ν y r ζ j).1 none
      = ν * r j := fun j => by
    rw [predict_start, gvec_none]
    show (y j - y j * (1 - r j)) * (ν * y j) = ν * r j
    linear_combination ν * r j * hy j
  rw [avgOut_ext k e, avgOut_smul]
  show (0 : ℝ) + _ = _
  ring

lemma step_one_zero (hy : ∀ j, y j ^ 2 = 1) (u : Fin p) :
    gdStep η (trainSet (smp ν y r ζ) k) (start p ω) (some (u, 0)) = 2 * η * (∏ l, ω l) * mOne ζ r k u := by
  rw [gdStep_apply, avg_trainSet]
  have e : ∀ j, ((smp ν y r ζ j).2 - predict (start p ω) (smp ν y r ζ j).1)
      * gvec (start p ω) (smp ν y r ζ j).1 (some (u, 0)) = (∏ l, ω l) * (r j * ζ u j) := fun j => by
    rw [predict_start, gvec_some, prod_erase_zero]
    show (y j - y j * (1 - r j)) * ((∏ l, ω l) * (y j * ζ u j)) = (∏ l, ω l) * (r j * ζ u j)
    linear_combination (∏ l, ω l) * r j * ζ u j * hy j
  rw [avgOut_ext k e, avgOut_smul]
  show (0 : ℝ) + _ = _
  unfold mOne; ring

lemma step_one_succ (u : Fin p) (l : Fin h) :
    gdStep η (trainSet (smp ν y r ζ) k) (start p ω) (some (u, l.succ)) = ω l := by
  rw [gdStep_apply, avg_trainSet]
  have e : ∀ j, ((smp ν y r ζ j).2 - predict (start p ω) (smp ν y r ζ j).1)
      * gvec (start p ω) (smp ν y r ζ j).1 (some (u, l.succ)) = 0 * (0 : ℝ) := fun j => by
    have : ∏ i ∈ univ.erase l.succ, start p ω (some (u, i)) = 0 :=
      Finset.prod_eq_zero (i := 0) (by simp [Fin.succ_ne_zero, eq_comm]) rfl
    rw [gvec_some, this]; ring
  rw [avgOut_ext k e, avgOut_smul]
  show ω l + _ = ω l
  ring

/-- After the first step the residual of a training point is `resOne`. -/
lemma resid_step_one (hy : ∀ j, y j ^ 2 = 1) (j : Pt K b) :
    (smp ν y r ζ j).2 - predict (gdStep η (trainSet (smp ν y r ζ) k) (start p ω)) (smp ν y r ζ j).1
      = y j * resOne (cst η ν ω) ζ r k j := by
  unfold predict
  rw [step_one_none η ν r ζ k hy]
  have e : ∀ u : Fin p, ∏ l, gdStep η (trainSet (smp ν y r ζ) k) (start p ω) (some (u, l))
      = 2 * η * (∏ l, ω l) ^ 2 * mOne ζ r k u := fun u => by
    rw [Fin.prod_univ_succ, step_one_zero η ν r ζ k hy]
    simp only [step_one_succ]
    ring
  simp only [e]
  show y j - (y j * (1 - r j) + 2 * η * ν * avgOut k r * (ν * y j)
    + ∑ u, 2 * η * (∏ l, ω l) ^ 2 * mOne ζ r k u * (y j * ζ u j)) = _
  have e2 : ∑ u, 2 * η * (∏ l, ω l) ^ 2 * mOne ζ r k u * (y j * ζ u j)
      = y j * (2 * η * (∏ l, ω l) ^ 2 * ∑ u, mOne ζ r k u * ζ u j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [e2]
  unfold resOne cst
  simp only [Finset.prod_pow]
  ring

lemma step_two_none (hy : ∀ j, y j ^ 2 = 1) : fit η ω (trainSet (smp ν y r ζ) k) none
    = 2 * η * ν * (avgOut k r + avgOut k (resOne (cst η ν ω) ζ r k)) := by
  unfold fit
  rw [gdStep_apply, avg_trainSet, step_one_none η ν r ζ k hy]
  have e : ∀ j, ((smp ν y r ζ j).2 - predict (gdStep η (trainSet (smp ν y r ζ) k) (start p ω)) (smp ν y r ζ j).1)
      * gvec (gdStep η (trainSet (smp ν y r ζ) k) (start p ω)) (smp ν y r ζ j).1 none
      = ν * resOne (cst η ν ω) ζ r k j := fun j => by
    rw [resid_step_one η ν r ζ k hy, gvec_none]
    show y j * _ * (ν * y j) = _
    linear_combination ν * resOne (cst η ν ω) ζ r k j * hy j
  rw [avgOut_ext k e, avgOut_smul]
  ring

lemma step_two_zero (hy : ∀ j, y j ^ 2 = 1) (u : Fin p) : fit η ω (trainSet (smp ν y r ζ) k) (some (u, 0))
    = 2 * η * (∏ l, ω l) * (mOne ζ r k u + mTwo (cst η ν ω) ζ r k u) := by
  unfold fit
  rw [gdStep_apply, avg_trainSet, step_one_zero η ν r ζ k hy]
  have e : ∀ j, ((smp ν y r ζ j).2 - predict (gdStep η (trainSet (smp ν y r ζ) k) (start p ω)) (smp ν y r ζ j).1)
      * gvec (gdStep η (trainSet (smp ν y r ζ) k) (start p ω)) (smp ν y r ζ j).1 (some (u, 0))
      = (∏ l, ω l) * (resOne (cst η ν ω) ζ r k j * ζ u j) := fun j => by
    rw [resid_step_one η ν r ζ k hy, gvec_some, prod_erase_zero]
    simp only [step_one_succ]
    show y j * _ * ((∏ l, ω l) * (y j * ζ u j)) = _
    linear_combination (∏ l, ω l) * resOne (cst η ν ω) ζ r k j * ζ u j * hy j
  rw [avgOut_ext k e, avgOut_smul]
  unfold mTwo; ring

variable (hω : ∀ l, ω l ≠ 0)
include hω

lemma step_two_succ (hy : ∀ j, y j ^ 2 = 1) (u : Fin p) (l : Fin h) :
    fit η ω (trainSet (smp ν y r ζ) k) (some (u, l.succ))
      = ω l * (1 + (cst η ν ω).t l * (mOne ζ r k u * mTwo (cst η ν ω) ζ r k u)) := by
  unfold fit
  rw [gdStep_apply, avg_trainSet, step_one_succ]
  set c := 2 * η * (∏ l, ω l) * mOne ζ r k u * (∏ l, ω l) / ω l with hc
  have e : ∀ j, ((smp ν y r ζ j).2 - predict (gdStep η (trainSet (smp ν y r ζ) k) (start p ω)) (smp ν y r ζ j).1)
      * gvec (gdStep η (trainSet (smp ν y r ζ) k) (start p ω)) (smp ν y r ζ j).1 (some (u, l.succ))
      = c * (resOne (cst η ν ω) ζ r k j * ζ u j) := fun j => by
    rw [resid_step_one η ν r ζ k hy, gvec_some,
      prod_erase_succ (fun i => gdStep η (trainSet (smp ν y r ζ) k) (start p ω) (some (u, i))) l
        (by rw [step_one_succ]; exact hω l), step_one_zero η ν r ζ k hy]
    simp only [step_one_succ]
    rw [← hc]
    show y j * _ * (c * (y j * ζ u j)) = _
    linear_combination c * resOne (cst η ν ω) ζ r k j * ζ u j * hy j
  rw [avgOut_ext k e, avgOut_smul]
  have e2 : (avgOut k fun j => resOne (cst η ν ω) ζ r k j * ζ u j) = mTwo (cst η ν ω) ζ r k u := rfl
  rw [e2, hc]
  have := hω l
  unfold cst
  field_simp

/-- Prediction of the fold-`k` model at an arbitrary point with the structure of the data. -/
theorem predict_fit (hy : ∀ j, y j ^ 2 = 1) (y₀ r₀ : ℝ) (ζ₀ : Fin p → ℝ) :
    predict (fit η ω (trainSet (smp ν y r ζ) k)) (dat ν y₀ r₀ ζ₀).1
      = y₀ * (1 - (r₀ - shiftK (cst η ν ω) ζ r k - ∑ u, slope (cst η ν ω) ζ r k u * ζ₀ u)) := by
  unfold predict
  rw [step_two_none η ν r ζ k hy]
  have e : ∀ u : Fin p, ∏ l, fit η ω (trainSet (smp ν y r ζ) k) (some (u, l)) = slope (cst η ν ω) ζ r k u := fun u => by
    rw [Fin.prod_univ_succ, step_two_zero η ν r ζ k hy]
    simp only [step_two_succ η ν r ζ k hω hy]
    rw [Finset.prod_mul_distrib]
    unfold slope
    have : (cst η ν ω).a₀ = 2 * η * (∏ l, ω l) ^ 2 := by unfold cst; rw [Finset.prod_pow]
    rw [this]; ring
  simp only [e]
  show y₀ * (1 - r₀) + _ * (ν * y₀) + ∑ u, slope (cst η ν ω) ζ r k u * (y₀ * ζ₀ u) = _
  have e2 : ∑ u, slope (cst η ν ω) ζ r k u * (y₀ * ζ₀ u) = y₀ * ∑ u, slope (cst η ν ω) ζ r k u * ζ₀ u := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  have e3 : shiftK (cst η ν ω) ζ r k = 2 * η * ν ^ 2 * (avgOut k r + avgOut k (resOne (cst η ν ω) ζ r k)) := rfl
  rw [e2, e3]; ring

/-- **Closed form of the held-out predictions.** -/
theorem heldOut_smp (hy : ∀ j, y j ^ 2 = 1) (i : Pt K b) :
    heldOut η ω (smp ν y r ζ) i = y i * (1 - resOut (cst η ν ω) ζ r i) :=
  predict_fit η ν r ζ i.1 hω hy (y i) (r i) fun u => ζ u i

/-- The held-out loss is the square of the final residual. -/
theorem lossTable_smp (hy : ∀ j, y j ^ 2 = 1) (i : Pt K b) :
    lossTable (openRule p η ω) (smp ν y r ζ) i = resOut (cst η ν ω) ζ r i ^ 2 := by
  have e : lossTable (openRule p η ω) (smp ν y r ζ) i = (y i - heldOut η ω (smp ν y r ζ) i) ^ 2 := rfl
  rw [e, heldOut_smp η ν r ζ hω hy]
  linear_combination resOut (cst η ν ω) ζ r i ^ 2 * hy i

/-- The loss of the fold-`k` model at an arbitrary new point with the structure of the data. -/
theorem openRule_new (hy : ∀ j, y j ^ 2 = 1) {y₀ : ℝ} (hy₀ : y₀ ^ 2 = 1) (r₀ : ℝ) (ζ₀ : Fin p → ℝ) :
    openRule p η ω (trainSet (smp ν y r ζ) k) (dat ν y₀ r₀ ζ₀)
      = (r₀ - shiftK (cst η ν ω) ζ r k - ∑ u, slope (cst η ν ω) ζ r k u * ζ₀ u) ^ 2 := by
  have e : openRule p η ω (trainSet (smp ν y r ζ) k) (dat ν y₀ r₀ ζ₀)
      = (y₀ - predict (fit η ω (trainSet (smp ν y r ζ) k)) (dat ν y₀ r₀ ζ₀).1) ^ 2 := rfl
  rw [e, predict_fit η ν r ζ k hω hy]
  linear_combination (r₀ - shiftK (cst η ν ω) ζ r k - ∑ u, slope (cst η ν ω) ζ r k u * ζ₀ u) ^ 2 * hy₀

end Steps

/-! ## Measurability of the closed form -/

section Measurability
variable {K b : ℕ} {X : Type*} [MeasurableSpace X] (c : Cst h) {ζ : X → Fin p → Pt K b → ℝ} {r : X → Pt K b → ℝ} (k : Fin K)

lemma measurable_avgOut {v : X → Pt K b → ℝ} (hv : ∀ j, Measurable fun x => v x j) :
    Measurable fun x => avgOut k (v x) := by
  unfold avgOut; exact (Finset.measurable_sum _ fun j _ => hv j).div_const _

variable (hζ : ∀ u j, Measurable fun x => ζ x u j) (hr : ∀ j, Measurable fun x => r x j)
include hζ hr

lemma measurable_mOne (u : Fin p) : Measurable fun x => mOne (ζ x) (r x) k u :=
  measurable_avgOut k fun j => (hr j).mul (hζ u j)

lemma measurable_resOne (j : Pt K b) : Measurable fun x => resOne c (ζ x) (r x) k j :=
  ((hr j).sub ((measurable_avgOut k hr).const_mul _)).sub
    ((Finset.measurable_sum _ fun u _ => (measurable_mOne k hζ hr u).mul (hζ u j)).const_mul _)

lemma measurable_mTwo (u : Fin p) : Measurable fun x => mTwo c (ζ x) (r x) k u :=
  measurable_avgOut k fun j => (measurable_resOne c k hζ hr j).mul (hζ u j)

lemma measurable_slope (u : Fin p) : Measurable fun x => slope c (ζ x) (r x) k u :=
  (((measurable_mOne k hζ hr u).add (measurable_mTwo c k hζ hr u)).const_mul _).mul
    (Finset.measurable_prod _ fun _ _ => (((measurable_mOne k hζ hr u).mul (measurable_mTwo c k hζ hr u)).const_mul _).const_add _)

lemma measurable_shiftK : Measurable fun x => shiftK c (ζ x) (r x) k :=
  ((measurable_avgOut k hr).add (measurable_avgOut k fun j => measurable_resOne c k hζ hr j)).const_mul _

lemma measurable_resOut (i : Pt K b) : Measurable fun x => resOut c (ζ x) (r x) i :=
  ((hr i).sub (measurable_shiftK c i.1 hζ hr)).sub
    (Finset.measurable_sum _ fun u _ => (measurable_slope c i.1 hζ hr u).mul (hζ u i))

lemma measurable_riskBar {s : X → ℝ} (hs : Measurable s) (v : ℝ) : Measurable fun x => riskBar c (ζ x) (r x) (s x) v := by
  unfold riskBar riskK
  exact (Finset.measurable_sum _ fun k _ => (((hs.sub (measurable_shiftK c k hζ hr)).pow_const 2).add_const v).add
    (Finset.measurable_sum _ fun u _ => (measurable_slope c k hζ hr u).pow_const 2)).div_const _

end Measurability

end OpenPrice
