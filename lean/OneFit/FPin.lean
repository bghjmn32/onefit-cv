import OneFit.BControl
import OneFit.COrtho
/-! # Losses at deleted points, averaged over the random group

A rule selects the points of fold `k`. The model of a group `D` has not seen the points of `D`. For a point `i` the loss at `i` minus the
risk is averaged over the random group, given that `i` is in the group. These averages are centred, and they are almost orthogonal for
different points: when a second point `j` is put into the group as well, the average no longer depends on `j`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex wt wtOff)
open OneFit.BlkB (Rule Unseen excess bm_excess excess_update_ne integral_excess_mul bm_section excess_update_self)

namespace OneFit.BlkF

universe u

/-! ### Points that are selected for sure -/

section Pin
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The selection probabilities when the points of `S` are selected for sure. -/
def pin (p : ι → ℝ) (S : Finset ι) (l : ι) : ℝ := if l ∈ S then 1 else p l

omit [Fintype ι] in
theorem pin_empty (p : ι → ℝ) : pin p ∅ = p := by funext l; simp [pin]

omit [Fintype ι] in
theorem pin_mem (p : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) : pin p S i = 1 := by simp [pin, hi]

omit [Fintype ι] in
theorem pin_nonneg {p : ι → ℝ} (h0 : ∀ l, 0 ≤ p l) (S : Finset ι) (l : ι) : 0 ≤ pin p S l := by
  unfold pin; split_ifs; exacts [zero_le_one, h0 l]

omit [Fintype ι] in
theorem pin_le_one {p : ι → ℝ} (h1 : ∀ l, p l ≤ 1) (S : Finset ι) (l : ι) : pin p S l ≤ 1 := by
  unfold pin; split_ifs; exacts [le_rfl, h1 l]

/-- A group without the point `i` has weight zero when `i` is selected for sure. -/
theorem wt_pin (p : ι → ℝ) {S G : Finset ι} {i : ι} (hi : i ∈ S) (hG : i ∉ G) : wt (pin p S) G = 0 := by
  rw [EchoFit.wt_notMem _ hG, pin_mem p hi, sub_self, zero_mul]

/-- Selecting `i` for sure is the same as adding `i` to the random group. -/
theorem Ex_pin_insert (p : ι → ℝ) (S : Finset ι) (i : ι) (F : Finset ι → ℝ) :
    Ex (pin p (insert i S)) F = Ex (pin p S) fun G => F (insert i G) := by
  have e : ∀ G, wtOff (pin p (insert i S)) i G = wtOff (pin p S) i G := fun G => by
    unfold EchoFit.wtOff
    refine Finset.prod_congr rfl fun l hl => ?_
    have h : pin p (insert i S) l = pin p S l := by simp [pin, Finset.mem_insert, Finset.ne_of_mem_erase hl]
    rw [h]
  rw [EchoFit.Ex_eq_off _ i, EchoFit.Ex_eq_off (pin p S) i]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [e, pin_mem p (Finset.mem_insert_self i S), Finset.insert_idem]; ring

/-- The average over the groups that contain `i`, weighted by the inverse probability of `i`. -/
theorem Ex_ite_inv (p : ι → ℝ) {i : ι} (hi : p i ≠ 0) (F : Finset ι → ℝ) :
    Ex p (fun G => if i ∈ G then F G * (p i)⁻¹ else 0) = Ex (pin p {i}) F := by
  rw [← insert_empty_eq i, Ex_pin_insert, pin_empty, EchoFit.Ex_eq_off p i, EchoFit.Ex_eq_off p i]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hj : i ∉ G := fun hj => Finset.notMem_erase i univ (Finset.mem_powerset.mp hG hj)
  rw [Finset.insert_idem]
  simp only [hj, ite_false, Finset.mem_insert_self, ite_true]
  field_simp
  ring

end Pin

/-! ### One point -/

section Fresh
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (P : Measure Z) [IsProbabilityMeasure P]
  {F : (CVNet.Pt K b → Z) → Z → ℝ} {p : CVNet.Pt K b}

/-- The mean square of the loss at an unseen point minus the risk, weighted by a nonnegative function of the other points, is at most the
weighted mean square of the loss at a new point. -/
theorem integral_excess_sq_le (hF : CVNet.BM fun y : (CVNet.Pt K b → Z) × Z => F y.1 y.2) (hp : ∀ x z, F (Function.update x p z) = F x)
    {g : (CVNet.Pt K b → Z) → ℝ} (hg : CVNet.BM g) (hup : ∀ x z, g (Function.update x p z) = g x) (hg0 : ∀ x, 0 ≤ g x) :
    ∫ x, excess P F p x ^ 2 * g x ∂CVNet.sampleLaw K b P ≤ ∫ x, (∫ ζ, F x ζ ^ 2 ∂P) * g x ∂CVNet.sampleLaw K b P := by
  have hb := ((bm_excess P hF p).pow 2).mul hg
  have h2 : CVNet.BM fun x => ∫ ζ, F x ζ ^ 2 ∂P := (hF.pow 2).integral_right P
  unfold CVNet.sampleLaw at *
  rw [CVNet.integral_resample P p hb]
  refine integral_mono (CVNet.BM.integral_right (F := fun y : (CVNet.Pt K b → Z) × Z =>
    excess P F p (Function.update y.1 p y.2) ^ 2 * g (Function.update y.1 p y.2)) (hb.comp measurable_update') P).integrable
    (h2.mul hg).integrable fun x => ?_
  simp only [excess_update_self P hp, hup]
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (hg0 x)
  have h := CVNet.integral_sq_sub_mean_le P (bm_section hF x) 0
  simpa only [sub_zero] using h

end Fresh

/-! ### The averages -/

section Average
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {k : Fin K} {c : ℝ} (r : Rule Z K b k c)
variable (P : Measure Z) (F : Finset (Fin b) → (CVNet.Pt K b → Z) → Z → ℝ)

/-- Loss at the point `i` minus the risk, averaged over the random group; the points of `S` are in the group for sure. -/
noncomputable def pmean (S : Finset (Fin b)) (i : Fin b) (x : CVNet.Pt K b → Z) : ℝ :=
  Ex (pin (r.p x) S) fun D => excess P (F D) (k, i) x

theorem pin_rule_nonneg (S : Finset (Fin b)) (x : CVNet.Pt K b → Z) (l : Fin b) : 0 ≤ pin (r.p x) S l :=
  pin_nonneg (fun l => (r.p_pos x l).le) S l

theorem pin_rule_le_one (S : Finset (Fin b)) (x : CVNet.Pt K b → Z) (l : Fin b) : pin (r.p x) S l ≤ 1 :=
  pin_le_one (r.le_one x) S l

theorem measurable_pin (S : Finset (Fin b)) (l : Fin b) : Measurable fun x => pin (r.p x) S l := by
  unfold pin
  by_cases h : l ∈ S
  · simpa only [h, ite_true] using measurable_const
  · simpa only [h, ite_false] using r.meas l

/-- The probabilities do not depend on a point that is selected for sure. -/
theorem pin_update {S : Finset (Fin b)} {i : Fin b} (hi : i ∈ S) (x : CVNet.Pt K b → Z) (z : Z) :
    pin (r.p (Function.update x (k, i) z)) S = pin (r.p x) S := by
  funext l
  unfold pin
  by_cases h : l ∈ S
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    exact r.upd i l (fun e => h (e ▸ hi)) x z

theorem bm_wt_pin (S D : Finset (Fin b)) : CVNet.BM fun x => wt (pin (r.p x) S) D :=
  BlkC.bm_wt (measurable_pin r S) (fun x => pin_rule_nonneg r S x) (fun x => pin_rule_le_one r S x) D

variable [IsProbabilityMeasure P] {F} (hF : Unseen k F)
include hF

theorem bm_pmean (S : Finset (Fin b)) (i : Fin b) : CVNet.BM (pmean r P F S i) :=
  BlkC.bm_Ex (measurable_pin r S) (fun x => pin_rule_nonneg r S x) (fun x => pin_rule_le_one r S x)
    fun D => bm_excess P (hF.bm D) (k, i)

omit [IsProbabilityMeasure P] in
/-- The average does not depend on another point that is selected for sure. -/
theorem pmean_update {S : Finset (Fin b)} {i u : Fin b} (hu : u ∈ S) (hui : u ≠ i) (x : CVNet.Pt K b → Z) (z : Z) :
    pmean r P F S i (Function.update x (k, u) z) = pmean r P F S i x := by
  unfold pmean
  rw [pin_update r hu]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases h : u ∈ D
  · exact congrArg (fun v => wt (pin (r.p x) S) D * v)
      (excess_update_ne P (hF.upd D u h) (fun e => hui (Prod.mk.inj e).2.symm) x z)
  · rw [wt_pin _ hu h, zero_mul, zero_mul]

/-- The average is centred, also after multiplication with a function that does not depend on the point. -/
theorem integral_pmean_mul {S : Finset (Fin b)} {i : Fin b} (hi : i ∈ S) {g : (CVNet.Pt K b → Z) → ℝ} (hg : CVNet.BM g)
    (hgu : ∀ x z, g (Function.update x (k, i) z) = g x) : ∫ x, pmean r P F S i x * g x ∂CVNet.sampleLaw K b P = 0 := by
  have hw : ∀ D, CVNet.BM fun x => wt (pin (r.p x) S) D * g x := fun D => (bm_wt_pin r S D).mul hg
  have e : ∀ x, pmean r P F S i x * g x = ∑ D : Finset (Fin b), excess P (F D) (k, i) x * (wt (pin (r.p x) S) D * g x) := fun x => by
    unfold pmean EchoFit.Ex
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun D _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun D _ => ((bm_excess P (hF.bm D) (k, i)).mul (hw D)).integrable]
  refine Finset.sum_eq_zero fun D _ => ?_
  by_cases h : i ∈ D
  · exact integral_excess_mul P (hF.bm D) (hF.upd D i h) (hw D) fun x z => by rw [pin_update r hi, hgu]
  · simp only [wt_pin _ hi h, zero_mul, mul_zero, integral_zero]

omit hF in
theorem abs_pmean_le {M : ℝ} (hM : ∀ D x ζ, |F D x ζ| ≤ M) (S : Finset (Fin b)) (i : Fin b) (x : CVNet.Pt K b → Z) :
    |pmean r P F S i x| ≤ 2 * M := by
  have h1 : ∀ D, |excess P (F D) (k, i) x| ≤ 2 * M := fun D => by
    have h2 : |∫ ζ, F D x ζ ∂P| ≤ M := by
      have h3 := norm_integral_le_of_norm_le_const (μ := P) (f := F D x) (C := M) (Filter.Eventually.of_forall fun ζ => hM D x ζ)
      simpa using h3
    unfold excess
    exact (abs_sub _ _).trans (by linarith [hM D x (x (k, i))])
  exact ((EchoFit.abs_Ex_le (pin_rule_nonneg r S x) (pin_rule_le_one r S x) _).trans
    (EchoFit.Ex_mono (pin_rule_nonneg r S x) (pin_rule_le_one r S x) h1)).trans (le_of_eq (EchoFit.Ex_const _ _))

/-- What changes when a second point is selected for sure as well. -/
theorem pmean_sub (S : Finset (Fin b)) (i j : Fin b) (x : CVNet.Pt K b → Z) :
    pmean r P F S i x - pmean r P F (insert j S) i x
      = Ex (pin (r.p x) S) fun D => excess P (fun x ζ => F D x ζ - F (insert j D) x ζ) (k, i) x := by
  unfold pmean
  rw [Ex_pin_insert, ← EchoFit.Ex_sub]
  refine EchoFit.Ex_congr fun D => ?_
  unfold excess
  rw [integral_sub (bm_section (hF.bm D) x).integrable (bm_section (hF.bm (insert j D)) x).integrable]
  ring

theorem integral_pmean_sub_sq_le {S : Finset (Fin b)} {i : Fin b} (hi : i ∈ S) (j : Fin b) :
    ∫ x, (pmean r P F S i x - pmean r P F (insert j S) i x) ^ 2 ∂CVNet.sampleLaw K b P
      ≤ ∫ x, Ex (pin (r.p x) S) (fun D => ∫ ζ, (F D x ζ - F (insert j D) x ζ) ^ 2 ∂P) ∂CVNet.sampleLaw K b P := by
  have hd : ∀ D, CVNet.BM fun y : (CVNet.Pt K b → Z) × Z => F D y.1 y.2 - F (insert j D) y.1 y.2 := fun D =>
    (hF.bm D).sub (hF.bm (insert j D))
  have hs : ∀ D, CVNet.BM fun x => ∫ ζ, (F D x ζ - F (insert j D) x ζ) ^ 2 ∂P := fun D => ((hd D).pow 2).integral_right P
  have b1 : ∀ D, CVNet.BM fun x => wt (pin (r.p x) S) D * excess P (fun x ζ => F D x ζ - F (insert j D) x ζ) (k, i) x ^ 2 := fun D =>
    (bm_wt_pin r S D).mul ((bm_excess P (hd D) (k, i)).pow 2)
  have b2 : ∀ D, CVNet.BM fun x => wt (pin (r.p x) S) D * ∫ ζ, (F D x ζ - F (insert j D) x ζ) ^ 2 ∂P := fun D =>
    (bm_wt_pin r S D).mul (hs D)
  have h1 : ∀ x, (pmean r P F S i x - pmean r P F (insert j S) i x) ^ 2
      ≤ ∑ D : Finset (Fin b), wt (pin (r.p x) S) D * excess P (fun x ζ => F D x ζ - F (insert j D) x ζ) (k, i) x ^ 2 := fun x => by
    rw [pmean_sub r P hF]
    exact EchoFit.sq_Ex_le (pin_rule_nonneg r S x) (pin_rule_le_one r S x) _
  refine (integral_mono (((bm_pmean r P hF S i).sub (bm_pmean r P hF (insert j S) i)).pow 2).integrable
    (CVNet.BM.sum _ fun D _ => b1 D).integrable h1).trans ?_
  unfold EchoFit.Ex
  rw [integral_finsetSum _ fun D _ => (b1 D).integrable, integral_finsetSum _ fun D _ => (b2 D).integrable]
  refine Finset.sum_le_sum fun D _ => ?_
  by_cases h : i ∈ D
  · have h3 := integral_excess_sq_le P (F := fun x ζ => F D x ζ - F (insert j D) x ζ) (p := (k, i)) (hd D)
      (fun x z => by rw [hF.upd D i h, hF.upd (insert j D) i (Finset.mem_insert_of_mem h)]) (bm_wt_pin r S D)
      (fun x z => by rw [pin_update r hi]) fun x => EchoFit.wt_nonneg (pin_rule_nonneg r S x) (pin_rule_le_one r S x) D
    simpa only [mul_comm] using h3
  · simp only [wt_pin _ hi h, zero_mul, integral_zero, le_refl]

/-- **The averages for the points of fold `k` are almost orthogonal.** `R` bounds the mean square change of the loss at a new point when one
more point is removed. -/
theorem integral_sum_pmean_sq_le {M : ℝ} (hM : ∀ D x ζ, |F D x ζ| ≤ M) {R : ℝ}
    (hR : ∀ i j, ∫ x, Ex (pin (r.p x) {i}) (fun D => ∫ ζ, (F D x ζ - F (insert j D) x ζ) ^ 2 ∂P) ∂CVNet.sampleLaw K b P ≤ R)
    (hb : 0 < b) : ∫ x, ((∑ i, pmean r P F {i} i x) / b) ^ 2 ∂CVNet.sampleLaw K b P ≤ 4 * M ^ 2 / b + R := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have o1 : ∀ i j, i ≠ j → ∫ x, pmean r P F {i} i x * pmean r P F (insert i {j}) j x ∂CVNet.sampleLaw K b P = 0 := fun i j hij =>
    integral_pmean_mul r P hF (Finset.mem_singleton_self i) (bm_pmean r P hF _ j)
      fun x z => pmean_update r P hF (Finset.mem_insert_self i {j}) hij x z
  have o2 : ∀ i j, i ≠ j → ∫ x, pmean r P F (insert j {i}) i x * pmean r P F (insert i {j}) j x ∂CVNet.sampleLaw K b P = 0 :=
    fun i j hij => integral_pmean_mul r P hF (Finset.mem_insert_of_mem (Finset.mem_singleton_self i)) (bm_pmean r P hF _ j)
      fun x z => pmean_update r P hF (Finset.mem_insert_self i {j}) hij x z
  have hO := BlkC.integral_sq_sum_almost (μ := CVNet.sampleLaw K b P) (f := fun i => pmean r P F {i} i)
    (g := fun i j => pmean r P F (insert j {i}) i) (fun i => bm_pmean r P hF {i} i) (fun i j => bm_pmean r P hF (insert j {i}) i) o1 o2
  have hdiag : ∀ i ∈ (univ : Finset (Fin b)), ∫ x, pmean r P F {i} i x ^ 2 ∂CVNet.sampleLaw K b P ≤ 4 * M ^ 2 := fun i _ => by
    have h1 : ∫ x, pmean r P F {i} i x ^ 2 ∂CVNet.sampleLaw K b P ≤ ∫ _x, 4 * M ^ 2 ∂CVNet.sampleLaw K b P :=
      integral_mono ((bm_pmean r P hF {i} i).pow 2).integrable (CVNet.BM.const _).integrable fun x => by
        show pmean r P F {i} i x ^ 2 ≤ 4 * M ^ 2
        calc _ = |pmean r P F {i} i x| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_pmean_le r P hM {i} i x) 2
          _ = _ := by ring
    simpa using h1
  have h1 := Finset.sum_le_sum hdiag
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin b))) => Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin b))) =>
    (integral_pmean_sub_sq_le r P hF (Finset.mem_singleton_self i) j).trans (hR i j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2
  simp only [div_pow]
  rw [integral_div, div_le_iff₀ (by positivity)]
  have e : (4 * M ^ 2 / b + R) * (b : ℝ) ^ 2 = b * (4 * M ^ 2) + b * (b * R) := by field_simp
  rw [e]
  linarith

end Average

end OneFit.BlkF
