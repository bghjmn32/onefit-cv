import OneFit.Iface
/-! # First facts about the reading from one more fit -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb)

namespace OneFit

universe u

theorem base_pos {s : ℝ} {b h : ℕ} (hs0 : 0 < s) (hb : 0 < b) (hh : 0 < h) : 0 < base s b h := by
  unfold base; positivity

theorem slope_pos {s M : ℝ} {b h : ℕ} (hs0 : 0 < s) (hM : 0 < M) (hb : 0 < b) (hh : 0 < h) : 0 < slope s M b h := by
  have := base_pos hs0 hb hh
  unfold slope; positivity

/-- The deletion probabilities lie between `(1 - s) π` and `h / b`. -/
theorem incl_mem {s M e : ℝ} {b h : ℕ} (hs0 : 0 < s) (hM : 0 < M) (hb : 0 < b) (he : |e| ≤ M) :
    (1 - s) * base s b h ≤ incl s M b h e ∧ incl s M b h e ≤ (h : ℝ) / b := by
  have h0 : 0 ≤ base s b h := by unfold base; positivity
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : |e / M| ≤ 1 := by rwa [abs_div, abs_of_pos hM, div_le_one hM]
  have e1 : incl s M b h e = base s b h * (1 + s * (e / M)) := by unfold incl slope; field_simp
  have e2 : (h : ℝ) / b = base s b h * (1 + s) := by unfold base; field_simp
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  rw [e1, e2]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 hs0.le]
  · nlinarith [mul_le_mul_of_nonneg_left h3 hs0.le]

section Learner
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b)

theorem measurable_crossD (k q : Fin K) (D : Finset (Fin b)) (i : Fin b) :
    Measurable fun x : CVNet.Pt K b → Z => cross A x k q D i := A.measurable_loss _ _

theorem measurable_back (q k : Fin K) (D : Finset (Fin b)) (i : Fin b) :
    Measurable fun x : CVNet.Pt K b → Z => back A x q k D i :=
  (A.meas q _).comp (measurable_id.prodMk (measurable_pi_apply (k, i)))

theorem measurable_incls (s M : ℝ) (h : ℕ) (k : Fin K) (i : Fin b) :
    Measurable fun x : CVNet.Pt K b → Z => incls A s M h k x i := by
  unfold incls incl
  exact measurable_const.add (measurable_const.mul (A.measurable_loss _ _))

/-- The reading for a fixed group is a measurable function of the data. -/
theorem measurable_reading (s M : ℝ) (h : ℕ) (k q : Fin K) (D : Finset (Fin b)) :
    Measurable fun x : CVNet.Pt K b → Z =>
      reading s M K h (fun i => A.loss x (k, i) ∅) (cross A x q k D) (back A x q k D) D := by
  have a1 : Measurable fun x : CVNet.Pt K b → Z => (∑ j, cross A x q k D j) / b :=
    (Finset.measurable_sum _ fun j _ => measurable_crossD A q k D j).div_const _
  have a2 : Measurable fun x : CVNet.Pt K b → Z => (∑ i, A.loss x (k, i) ∅) / b :=
    (Finset.measurable_sum _ fun i _ => A.measurable_loss (k, i) ∅).div_const _
  have a3 : Measurable fun x : CVNet.Pt K b → Z =>
      (∑ i ∈ D, (back A x q k D i - A.loss x (k, i) ∅) / incls A s M h k x i) / b :=
    (Finset.measurable_sum _ fun i _ => ((measurable_back A q k D i).sub (A.measurable_loss (k, i) ∅)).div
      (measurable_incls A s M h k i)).div_const _
  exact ((a1.sub a2).sub a3).const_mul (-(((K : ℝ) - 1) / slope s M b h))

/-- The reading is a measurable function of the data and of the uniform numbers. -/
theorem measurable_Cone (s M : ℝ) (h : ℕ) (k q : Fin K) :
    Measurable fun y : (CVNet.Pt K b → Z) × (Fin b → ℝ) => Cone A s M h k q y.1 y.2 := by
  have H := EchoFit.measurable_pick (X := (CVNet.Pt K b → Z) × (Fin b → ℝ)) (p := fun y => incls A s M h k y.1)
    (u := fun y => y.2) (fun j => (measurable_incls A s M h k j).comp measurable_fst)
    (fun j => (measurable_pi_apply j).comp measurable_snd) (F := fun y D => reading s M K h (fun i => A.loss y.1 (k, i) ∅)
      (cross A y.1 q k D) (back A y.1 q k D) D) (fun D => (measurable_reading A s M h k q D).comp measurable_fst)
  exact H

/-- **The identity behind the reading**: the centred losses of fold `q` minus the error of the control group. -/
theorem reading_eq (P : Measure Z) (hb : 0 < b) (s M : ℝ) (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) (D : Finset (Fin b)) :
    reading s M K h (fun i => A.loss x (k, i) ∅) (cross A x q k D) (back A x q k D) D = -(((K : ℝ) - 1) / slope s M b h) *
      ((∑ j, crossJ A P x q k D j) / b - control A P s M h k q x D) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have e1 : ∑ j, crossJ A P x q k D j = (∑ j, cross A x q k D j) - b * A.risk P x q (D.map (emb k)) := by
    have : ∀ j, crossJ A P x q k D j = cross A x q k D j - A.risk P x q (D.map (emb k)) := fun _ => rfl
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e2 : (∑ j, crossJ A P x q k D j) / b = (∑ j, cross A x q k D j) / b - A.risk P x q (D.map (emb k)) := by
    rw [e1]; field_simp
  rw [e2]
  unfold reading control incls
  ring

theorem Cone_eq (P : Measure Z) (hb : 0 < b) (s M : ℝ) (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) (t : Fin b → ℝ) :
    Cone A s M h k q x t = -(((K : ℝ) - 1) / slope s M b h) *
      ((∑ j, crossJ A P x q k (pick (incls A s M h k x) t) j) / b - control A P s M h k q x (pick (incls A s M h k x) t)) :=
  reading_eq A P hb s M h k q x _

end Learner

end OneFit
