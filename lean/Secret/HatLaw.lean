import Secret.Rep
import Secret.Iface
import Secret.GramForm
import NetPrice.Law
/-! # The two laws of the covariance block as images of standard normals -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open PriceOfTable (TVLe)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

variable {K b d : ℕ}

/-- Coefficient of the unknown mean in the error. -/
noncomputable def etaF (x : Pt K b → Raw d) (l : Fin K) : ℝ := dot (fv x l) (uc x) - √((K : ℝ) * b) / K * (th K b d * d)

/-- Coefficient vector of the error. -/
noncomputable def cF (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) : Hid K d → ℝ := fun i => ∑ l, cV hard e0 κ x l (fv x l) (etaF x l) i

theorem wcirc_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (y : Hid K d → ℝ) (k : Fin K) (j : Fin d) :
    wcirc hard e0 κ x y k j = dot (cV hard e0 κ x k (Pi.single j 1) (uc x j)) y := wvec_eq hK hb hard e0 κ y (postv x 0) x k j

theorem linErr_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (x : Pt K b → Raw d) (W : Fin K → Fin d → ℝ) :
    linErr (uc x) x W = ∑ l, dot (fv x l) (W l) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  have h1 : √((K : ℝ) * b) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have h2 : √((K : ℝ) * b) / (K * b) = (√((K : ℝ) * b))⁻¹ := by
    rw [div_eq_iff hn.ne', ← div_eq_inv_mul, eq_div_iff h1, Real.mul_self_sqrt hn.le]
  unfold linErr
  rw [mul_sub, mul_div_assoc', mul_div_right_comm, h2, Fintype.sum_prod_type, mul_div_assoc', mul_div_right_comm, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h3 : fv x l = fun j => (√((K : ℝ) * b))⁻¹ * (∑ i : Fin b, (x (l, i)).1 j) + -(√((K : ℝ) * b) / K) * uc x j := by
    funext j; unfold fv; rw [uc_eq' hd]; ring
  rw [h3, NetPrice.dot_add_left, NetPrice.dot_smul_left, NetPrice.dot_smul_left, NetPrice.dot_sum_left univ (fun i j => (x (l, i)).1 j)]
  ring

theorem fcirc_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (hard : Bool) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (y : Hid K d → ℝ) :
    fcirc hard e0 κ x y = dot (cF hard e0 κ x) y := by
  unfold fcirc cF
  rw [show meanOf (postv x 0) = uc x from rfl, linErr_eq hK hb hd, NetPrice.dot_sum_left univ (fun l i => cV hard e0 κ x l (fv x l) (etaF x l) i) y,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : dot (fv x l) (wcirc hard e0 κ x y l) = dot (cV hard e0 κ x l (fv x l) (dot (fv x l) (uc x))) y := by
    have h2 : (cV hard e0 κ x l (fv x l) (dot (fv x l) (uc x))) = fun i => ∑ j, fv x l j * cV hard e0 κ x l (Pi.single j 1) (uc x j) i := by
      funext i; exact (cV_coord hard e0 κ x l (fv x l) (uc x) i).symm
    rw [h2, NetPrice.dot_sum_left univ (fun j i => fv x l j * cV hard e0 κ x l (Pi.single j 1) (uc x j) i) y]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [NetPrice.dot_smul_left, wcirc_eq hK hb]
  rw [h1, dot_cV_apply, dot_cV_apply]
  unfold etaF
  ring

/-- Index set of the joint vector: all output weights, and the error. -/
abbrev Ix (K d : ℕ) := (Fin K × Fin d) ⊕ Unit

/-- Coefficients of (output weights, error) on the hard family. -/
noncomputable def uH (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) : Ix K d → Hid K d → ℝ :=
  Sum.elim (fun q => cV true e0 κ x q.1 (Pi.single q.2 1) (uc x q.2)) fun _ => cF true e0 κ x

/-- Coefficients of the reference law: output weights of the easy family, and an independent
normal of variance `v`. -/
noncomputable def uE (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (v : ℝ) : Ix K d → Hid K d ⊕ Unit → ℝ :=
  Sum.elim (fun q => Sum.elim (cV false e0 κ x q.1 (Pi.single q.2 1) (uc x q.2)) fun _ => 0) fun _ => Sum.elim (fun _ => 0) fun _ => √v

/-- Reading the joint vector as a pair. -/
def rd (z : Ix K d → ℝ) : (Fin K → Fin d → ℝ) × ℝ := (fun k j => z (Sum.inl (k, j)), z (Sum.inr ()))

theorem measurable_rd : Measurable (rd (K := K) (d := d)) :=
  (Measurable.of_eval fun k => Measurable.of_eval fun j => measurable_pi_apply (Sum.inl (k, j))).prodMk (measurable_pi_apply (Sum.inr ()))

theorem hatLaw_true (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) :
    hatLaw true e0 κ x = ((gs (Hid K d)).map fun y t => dot (uH e0 κ x t) y).map rd := by
  rw [Measure.map_map measurable_rd (Measurable.of_eval fun t => NetPrice.measurable_dot _)]
  unfold hatLaw
  congr 1
  funext y
  refine Prod.ext ?_ ?_
  · funext k j; exact wcirc_eq hK hb true e0 κ x y k j
  · exact fcirc_eq hK hb hd true e0 κ x y

theorem hatLaw_ref (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 1 ≤ d) (e0 : ℝ) (κ : ℕ) (x : Pt K b → Raw d) (v : ℝ) :
    (hatLaw false e0 κ x).fst.prod (gaussianReal 0 v.toNNReal) = ((gs (Hid K d ⊕ Unit)).map fun y t => dot (uE e0 κ x v t) y).map rd := by
  have m1 : Measurable fun y : Hid K d → ℝ => wcirc false e0 κ x y :=
    Measurable.of_eval fun k => Measurable.of_eval fun j => by
      have h : (fun y : Hid K d → ℝ => wcirc false e0 κ x y k j) = fun y => dot (cV false e0 κ x k (Pi.single j 1) (uc x j)) y :=
        funext fun y => wcirc_eq hK hb false e0 κ x y k j
      rw [h]; exact NetPrice.measurable_dot _
  have m2 : Measurable fun y : Hid K d → ℝ => fcirc false e0 κ x y := by
    simp only [fcirc_eq hK hb hd]; exact NetPrice.measurable_dot _
  have h1 : (hatLaw false e0 κ x).fst = (gs (Hid K d)).map fun y => wcirc false e0 κ x y := by
    unfold hatLaw Measure.fst
    rw [Measure.map_map measurable_fst (m1.prodMk m2)]
    rfl
  have h2 : gaussianReal 0 v.toNNReal = (gs Unit).map fun z => dot (fun _ => √v) z := by
    rw [NetPrice.map_dot_one]
    congr 1
    simp only [dot, Finset.univ_unique, Finset.sum_singleton]
    rcases le_total 0 v with hv | hv
    · rw [Real.mul_self_sqrt hv]
    · rw [Real.sqrt_eq_zero_of_nonpos hv, mul_zero, Real.toNNReal_zero, Real.toNNReal_of_nonpos hv]
  rw [h1, h2, Measure.map_prod_map _ _ m1 (NetPrice.measurable_dot _), ← NetPrice.gs_join (ι := Hid K d) (ι' := Unit),
    Measure.map_map measurable_rd (Measurable.of_eval fun t => NetPrice.measurable_dot _), Measure.map_map]
  · congr 1
    funext q
    refine Prod.ext ?_ ?_
    · funext k j
      simp only [Prod.map, Function.comp, rd, uE, Sum.elim_inl, wcirc_eq hK hb]
      simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
    · simp only [Prod.map, Function.comp, rd, uE, Sum.elim_inr]
      simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
  · exact measurable_rd.comp (Measurable.of_eval fun t => NetPrice.measurable_dot _)
  · refine Measurable.of_eval fun i => ?_
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd

end Secret
