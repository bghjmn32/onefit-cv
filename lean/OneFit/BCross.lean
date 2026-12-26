import OneFit.Base
/-! # A model and the points it has not seen

The points of a random group `D` of fold `k` are chosen one by one; the probability of a point may depend on this point and on the
data outside fold `k`, but not on the other points of fold `k`. A loss function `F D` is computed from the sample without looking at
the points of `D`. For a fixed group the weighted losses at the points of `D`, minus the risk, are orthogonal. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex wt wtOff)

namespace OneFit.BlkB

universe u

/-! ### One point -/

section Fresh
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (P : Measure Z)

/-- Loss at the point `p` of the sample, minus the risk, for a loss function `F x` that is computed from the sample `x`. -/
noncomputable def excess (F : (CVNet.Pt K b → Z) → Z → ℝ) (p : CVNet.Pt K b) (x : CVNet.Pt K b → Z) : ℝ :=
  F x (x p) - ∫ ζ, F x ζ ∂P

variable {F : (CVNet.Pt K b → Z) → Z → ℝ} {p : CVNet.Pt K b}

theorem excess_update_self (hp : ∀ x z, F (Function.update x p z) = F x) (x : CVNet.Pt K b → Z) (z : Z) :
    excess P F p (Function.update x p z) = F x z - ∫ ζ, F x ζ ∂P := by
  unfold excess; rw [hp, Function.update_self]

theorem excess_update_ne (hp : ∀ x z, F (Function.update x p z) = F x) {j : CVNet.Pt K b} (hj : j ≠ p) (x : CVNet.Pt K b → Z)
    (z : Z) : excess P F j (Function.update x p z) = excess P F j x := by
  unfold excess; rw [hp, Function.update_of_ne hj]

theorem bm_section (hF : CVNet.BM fun y : (CVNet.Pt K b → Z) × Z => F y.1 y.2) (x : CVNet.Pt K b → Z) : CVNet.BM (F x) :=
  hF.comp (φ := fun ζ : Z => (x, ζ)) (measurable_const.prodMk measurable_id)

variable [IsProbabilityMeasure P]

theorem bm_excess (hF : CVNet.BM fun y : (CVNet.Pt K b → Z) × Z => F y.1 y.2) (p : CVNet.Pt K b) : CVNet.BM (excess P F p) :=
  (hF.comp (measurable_id.prodMk (measurable_pi_apply p))).sub (hF.integral_right P)

variable (hF : CVNet.BM fun y : (CVNet.Pt K b → Z) × Z => F y.1 y.2) (hp : ∀ x z, F (Function.update x p z) = F x)
variable {g : (CVNet.Pt K b → Z) → ℝ} (hg : CVNet.BM g) (hup : ∀ x z, g (Function.update x p z) = g x)
include hF hp hg hup

/-- A loss function that does not look at the point `p`: its loss at this point, minus the risk, is orthogonal to every function of
the other points. -/
theorem integral_excess_mul : ∫ x, excess P F p x * g x ∂CVNet.sampleLaw K b P = 0 := by
  unfold CVNet.sampleLaw
  rw [CVNet.integral_resample P p ((bm_excess P hF p).mul hg)]
  have h : ∀ x : CVNet.Pt K b → Z,
      ∫ z, excess P F p (Function.update x p z) * g (Function.update x p z) ∂P = 0 := by
    intro x
    simp only [excess_update_self P hp, hup]
    rw [integral_mul_const, integral_sub (bm_section hF x).integrable (CVNet.BM.const _).integrable]
    simp
  simp only [h, integral_zero]

/-- The mean square of this quantity, weighted by a nonnegative function of the other points. -/
theorem integral_excess_sq_mul_le {ρ : ℝ} (hρ : ∀ x, ∫ ζ, F x ζ ^ 2 ∂P ≤ ρ) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x, excess P F p x ^ 2 * g x ∂CVNet.sampleLaw K b P ≤ ρ * ∫ x, g x ∂CVNet.sampleLaw K b P := by
  have hb := ((bm_excess P hF p).pow 2).mul hg
  unfold CVNet.sampleLaw
  rw [CVNet.integral_resample P p hb, ← integral_const_mul]
  refine integral_mono (CVNet.BM.integral_right (F := fun y : (CVNet.Pt K b → Z) × Z =>
    excess P F p (Function.update y.1 p y.2) ^ 2 * g (Function.update y.1 p y.2)) (hb.comp measurable_update') P).integrable
    (hg.const_mul _).integrable fun x => ?_
  simp only [excess_update_self P hp, hup]
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (hg0 x)
  have h := CVNet.integral_sq_sub_mean_le P (bm_section hF x) 0
  simp only [sub_zero] at h
  exact h.trans (hρ x)

end Fresh

/-! ### Rules for the selection probabilities -/

/-- A rule for the selection probabilities of the points of fold `k`: the probability of a point is a measurable function of the
sample that does not depend on the other points of this fold, and it is at least `c > 0`. -/
structure Rule (Z : Type u) [MeasurableSpace Z] (K b : ℕ) (k : Fin K) (c : ℝ) where
  p : (CVNet.Pt K b → Z) → Fin b → ℝ
  meas : ∀ i, Measurable fun x => p x i
  pos : 0 < c
  ge : ∀ x i, c ≤ p x i
  le_one : ∀ x i, p x i ≤ 1
  upd : ∀ i j, j ≠ i → ∀ x z, p (Function.update x (k, i) z) j = p x j

namespace Rule
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {k : Fin K} {c : ℝ} (r : Rule Z K b k c)
include r

theorem p_pos (x : CVNet.Pt K b → Z) (i : Fin b) : 0 < r.p x i := r.pos.trans_le (r.ge x i)

theorem bm_p (i : Fin b) : CVNet.BM fun x => r.p x i :=
  ⟨r.meas i, 1, fun x => by rw [abs_of_pos (r.p_pos x i)]; exact r.le_one x i⟩

theorem bm_inv (i : Fin b) : CVNet.BM fun x => (r.p x i)⁻¹ :=
  ⟨(r.meas i).inv, c⁻¹, fun x => by rw [abs_of_pos (inv_pos.mpr (r.p_pos x i))]; exact inv_anti₀ r.pos (r.ge x i)⟩

theorem bm_prod (D s : Finset (Fin b)) : CVNet.BM fun x => ∏ j ∈ s, if j ∈ D then r.p x j else 1 - r.p x j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CVNet.BM.const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (CVNet.BM.ite _ (fun _ => (CVNet.BM.const 1).sub (r.bm_p a)) fun _ => r.bm_p a).mul ih

theorem bm_wt (D : Finset (Fin b)) : CVNet.BM fun x => wt (r.p x) D := r.bm_prod D univ

theorem bm_wtOff (i : Fin b) (D : Finset (Fin b)) : CVNet.BM fun x => wtOff (r.p x) i D := r.bm_prod D (univ.erase i)

/-- An average over the random group is bounded and measurable when its terms are. -/
theorem bm_Ex {G : (CVNet.Pt K b → Z) → Finset (Fin b) → ℝ} (hG : ∀ D, CVNet.BM fun x => G x D) :
    CVNet.BM fun x => Ex (r.p x) (G x) := CVNet.BM.sum _ fun D _ => (r.bm_wt D).mul (hG D)

theorem wtOff_nonneg (x : CVNet.Pt K b → Z) (i : Fin b) (D : Finset (Fin b)) : 0 ≤ wtOff (r.p x) i D :=
  Finset.prod_nonneg fun j _ => by by_cases h : j ∈ D <;> simp [h, (r.p_pos x j).le, r.le_one x j]

theorem wtOff_update (x : CVNet.Pt K b → Z) (i : Fin b) (D : Finset (Fin b)) (z : Z) :
    wtOff (r.p (Function.update x (k, i) z)) i D = wtOff (r.p x) i D := by
  unfold EchoFit.wtOff
  exact Finset.prod_congr rfl fun j hj => by rw [r.upd i j (Finset.ne_of_mem_erase hj) x z]

omit r in
theorem wt_of_mem (p : Fin b → ℝ) {i : Fin b} {D : Finset (Fin b)} (h : i ∈ D) : wt p D = p i * wtOff p i D := by
  have := EchoFit.wt_insert p i D
  rwa [Finset.insert_eq_of_mem h] at this

/-- Weights of the other points, summed over the groups that contain a given point. -/
theorem sum_wtOff (x : CVNet.Pt K b → Z) (i : Fin b) : ∑ D : Finset (Fin b), (if i ∈ D then wtOff (r.p x) i D else 0) = 1 := by
  have h := EchoFit.Ex_ite_mem (r.p x) i (r.p x i)⁻¹ 0 (fun _ => 1)
  rw [mul_zero, add_zero, mul_inv_cancel₀ (r.p_pos x i).ne', EchoFit.Ex_const, one_mul] at h
  rw [← h]
  unfold EchoFit.Ex
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hi : i ∈ D
  · simp only [hi, ite_true, mul_one]
    rw [wt_of_mem _ hi]; field_simp [(r.p_pos x i).ne']
  · simp [hi]

end Rule

/-! ### The random group -/

/-- A bounded loss function for every group `D` of points of fold `k`, computed without looking at the points of `D`. -/
structure Unseen {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (k : Fin K) (F : Finset (Fin b) → (CVNet.Pt K b → Z) → Z → ℝ) : Prop where
  bm : ∀ D, CVNet.BM fun y : (CVNet.Pt K b → Z) × Z => F D y.1 y.2
  upd : ∀ D, ∀ i ∈ D, ∀ x z, F D (Function.update x (k, i) z) = F D x

section Group
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {k : Fin K} {c : ℝ} (r : Rule Z K b k c)
variable (P : Measure Z) [IsProbabilityMeasure P] {F : Finset (Fin b) → (CVNet.Pt K b → Z) → Z → ℝ} (hF : Unseen k F)
include hF

/-- Weighted loss of the point `i`, minus the risk. -/
theorem bm_term (D : Finset (Fin b)) (i : Fin b) : CVNet.BM fun x => excess P (F D) (k, i) x * (r.p x i)⁻¹ :=
  (bm_excess P (hF.bm D) (k, i)).mul (r.bm_inv i)

/-- For a fixed group the terms of two different points are orthogonal. -/
theorem integral_pair {D : Finset (Fin b)} {i j : Fin b} (hi : i ∈ D) (hij : i ≠ j) :
    ∫ x, wt (r.p x) D * (excess P (F D) (k, i) x * (r.p x i)⁻¹ * (excess P (F D) (k, j) x * (r.p x j)⁻¹)) ∂CVNet.sampleLaw K b P
      = 0 := by
  have hji : ((k, j) : CVNet.Pt K b) ≠ (k, i) := fun e => hij (Prod.mk.inj e).2.symm
  have e : ∀ x, wt (r.p x) D * (excess P (F D) (k, i) x * (r.p x i)⁻¹ * (excess P (F D) (k, j) x * (r.p x j)⁻¹))
      = excess P (F D) (k, i) x * (wtOff (r.p x) i D * (excess P (F D) (k, j) x * (r.p x j)⁻¹)) := fun x => by
    have := (r.p_pos x i).ne'
    rw [Rule.wt_of_mem _ hi]; field_simp
  simp only [e]
  refine integral_excess_mul P (hF.bm D) (hF.upd D i hi) ((r.bm_wtOff i D).mul (bm_term r P hF D j)) fun x z => ?_
  rw [r.wtOff_update, excess_update_ne P (hF.upd D i hi) hji, r.upd i j hij.symm]

variable {ρ : ℝ} (hρ : ∀ D x, ∫ ζ, F D x ζ ^ 2 ∂P ≤ ρ)
include hρ

/-- For a fixed group, the term of one point. -/
theorem integral_diag {D : Finset (Fin b)} {i : Fin b} (hi : i ∈ D) :
    ∫ x, wt (r.p x) D * (excess P (F D) (k, i) x * (r.p x i)⁻¹ * (excess P (F D) (k, i) x * (r.p x i)⁻¹)) ∂CVNet.sampleLaw K b P
      ≤ ρ / c * ∫ x, wtOff (r.p x) i D ∂CVNet.sampleLaw K b P := by
  have hc := r.pos
  have b1 := bm_term r P hF D i
  have b2 := ((bm_excess P (hF.bm D) (k, i)).pow 2).mul (r.bm_wtOff i D)
  have h := integral_excess_sq_mul_le P (hF.bm D) (hF.upd D i hi) (r.bm_wtOff i D) (fun x z => r.wtOff_update x i D z) (hρ D)
    fun x => r.wtOff_nonneg x i D
  refine (integral_mono ((r.bm_wt D).mul (b1.mul b1)).integrable (b2.const_mul c⁻¹).integrable fun x => ?_).trans ?_
  · have h3 := (r.p_pos x i).ne'
    have e : wt (r.p x) D * (excess P (F D) (k, i) x * (r.p x i)⁻¹ * (excess P (F D) (k, i) x * (r.p x i)⁻¹))
        = (r.p x i)⁻¹ * (excess P (F D) (k, i) x ^ 2 * wtOff (r.p x) i D) := by
      rw [Rule.wt_of_mem _ hi]; field_simp
    show _ ≤ c⁻¹ * (excess P (F D) (k, i) x ^ 2 * wtOff (r.p x) i D)
    rw [e]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (r.ge x i)) (mul_nonneg (sq_nonneg _) (r.wtOff_nonneg x i D))
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)).trans (le_of_eq ?_)
    rw [← mul_assoc, div_eq_inv_mul]

/-- **The weighted losses at the points of the random group, minus the risk.** The loss function of the group `D` has not seen the
points of `D`. The mean square of the average is at most `ρ / (b c)`, where `ρ` bounds the mean square of the loss functions. -/
theorem integral_group_sq_le (hb : 0 < b) :
    ∫ x, Ex (r.p x) (fun D => ((∑ i ∈ D, excess P (F D) (k, i) x * (r.p x i)⁻¹) / b) ^ 2) ∂CVNet.sampleLaw K b P ≤ ρ / (b * c) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc := r.pos
  have e : ∀ x, Ex (r.p x) (fun D => ((∑ i ∈ D, excess P (F D) (k, i) x * (r.p x i)⁻¹) / b) ^ 2)
      = ((b : ℝ) ^ 2)⁻¹ * ∑ D : Finset (Fin b), ∑ i ∈ D, ∑ j ∈ D,
        wt (r.p x) D * (excess P (F D) (k, i) x * (r.p x i)⁻¹ * (excess P (F D) (k, j) x * (r.p x j)⁻¹)) := fun x => by
    unfold EchoFit.Ex
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, div_pow]
    ring
  simp only [e]
  have bm2 : ∀ D i j, CVNet.BM fun x => wt (r.p x) D *
      (excess P (F D) (k, i) x * (r.p x i)⁻¹ * (excess P (F D) (k, j) x * (r.p x j)⁻¹)) := fun D i j =>
    (r.bm_wt D).mul ((bm_term r P hF D i).mul (bm_term r P hF D j))
  have bm3 : ∀ (D : Finset (Fin b)) (i : Fin b), CVNet.BM fun x => if i ∈ D then wtOff (r.p x) i D else 0 := fun D i =>
    CVNet.BM.ite _ (fun _ => CVNet.BM.const 0) fun _ => r.bm_wtOff i D
  have h1 : ∀ D : Finset (Fin b), ∫ x, ∑ i ∈ D, ∑ j ∈ D,
      wt (r.p x) D * (excess P (F D) (k, i) x * (r.p x i)⁻¹ * (excess P (F D) (k, j) x * (r.p x j)⁻¹)) ∂CVNet.sampleLaw K b P
        ≤ ρ / c * ∫ x, ∑ i, (if i ∈ D then wtOff (r.p x) i D else 0) ∂CVNet.sampleLaw K b P := by
    intro D
    rw [integral_finsetSum _ fun i _ => (CVNet.BM.sum _ fun j _ => bm2 D i j).integrable,
      integral_finsetSum _ fun i _ => (bm3 D i).integrable, Finset.mul_sum]
    have h2 : ∀ i, ρ / c * ∫ x, (if i ∈ D then wtOff (r.p x) i D else 0) ∂CVNet.sampleLaw K b P
        = if i ∈ D then ρ / c * ∫ x, wtOff (r.p x) i D ∂CVNet.sampleLaw K b P else 0 := fun i => by
      by_cases hi : i ∈ D <;> simp [hi]
    simp only [h2, Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [integral_finsetSum _ fun j _ => (bm2 D i j).integrable,
      Finset.sum_eq_single_of_mem i hi fun j _ hj => integral_pair r P hF hi (Ne.symm hj)]
    exact integral_diag r P hF hρ hi
  rw [integral_const_mul, integral_finsetSum _ fun D _ =>
    (CVNet.BM.sum _ fun i _ => CVNet.BM.sum _ fun j _ => bm2 D i j).integrable]
  have h3 : ∑ D : Finset (Fin b), ρ / c * ∫ x, ∑ i, (if i ∈ D then wtOff (r.p x) i D else 0) ∂CVNet.sampleLaw K b P = ρ / c * b := by
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun D _ => (CVNet.BM.sum _ fun i _ => bm3 D i).integrable]
    congr 1
    have h4 : ∀ x, ∑ D : Finset (Fin b), ∑ i, (if i ∈ D then wtOff (r.p x) i D else 0) = (b : ℝ) := fun x => by
      rw [Finset.sum_comm]; simp only [r.sum_wtOff]; simp
    simp only [h4]; simp
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun D _ => h1 D).trans (le_of_eq h3)) (by positivity)).trans (le_of_eq ?_)
  field_simp

end Group

end OneFit.BlkB
