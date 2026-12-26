import PolyPrice.Fluc
import PolyPrice.Split
import PolyPrice.GramC
/-! # Comparison of covariances: coefficients -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

/-- Index set of the noise blocks `g` and `N`. -/
abbrev CvNz (K b m : ℕ) := (Fin m × Pt K b) ⊕ Pt K b

/-- Index set of all noises `(g, N, ξ, ζ)`. -/
abbrev CvNx (K b m : ℕ) := CvNz K b m ⊕ (Pt K b ⊕ Pt K b)

section
variable {K b m r d : ℕ}

/-- `(√((r+1) m))⁻¹`, the normalisation inside the score. -/
noncomputable def cvA (m r : ℕ) : ℝ := (√(((r : ℝ) + 1) * m))⁻¹

/-- Coefficients of the hard table on the blocks `g` and `N`. -/
noncomputable def cvH (x : UU K b m r d) (p : Pt K b) : CvNz K b m → ℝ :=
  Sum.elim (fun i => cvA m r * (ide i.2 p * gP (gr2 x i.1) i.2 + (b : ℝ)⁻¹ * (dif i.2 p * gQ (gr2 x i.1) i.2 p.1)))
    (fun a => rr r * (ide a p + (-(b : ℝ)⁻¹) * (1 - dif a p)))

/-- Coefficients of the reference (easy) table on the blocks `g` and `N`. -/
noncomputable def cvE (x : UU K b m r d) (p : Pt K b) : CvNz K b m → ℝ :=
  Sum.elim (fun i => cvA m r * (ide i.2 p * gP (gr2 x i.1) i.2)) (fun a => rr r * ide a p)

/-- Covariance error between table entries, `Δ_{pq} = b⁻¹ (tZ p q - z0 p q)`. -/
noncomputable def cvD (x : UU K b m r d) (p q : Pt K b) : ℝ := (b : ℝ)⁻¹ * (tZ x p q - z0 r p q)

/-- Diagonal error `tV p - 1/(r+1)`. -/
noncomputable def cvV (x : UU K b m r d) (p : Pt K b) : ℝ := tV x p - ((r : ℝ) + 1)⁻¹

/-- Covariance error between table and target (times `√n`). -/
noncomputable def cvW (x : UU K b m r d) (p : Pt K b) : ℝ := cvV x p + ∑ q, cvD x p q

lemma cvA_sq : cvA m r * cvA m r = ((r : ℝ) + 1)⁻¹ * (m : ℝ)⁻¹ := by
  unfold cvA
  rw [← mul_inv, Real.mul_self_sqrt (by positivity), mul_inv]

lemma cv_rr_sq (r : ℕ) : rr r * rr r = (r : ℝ) / ((r : ℝ) + 1) := by
  unfold rr
  rw [Real.mul_self_sqrt (by positivity)]

lemma cv_meas_gP (h : Fin m) (a : Pt K b) : Measurable fun x : UU K b m r d => gP (gr2 x h) a :=
  (measurable_Pp a.1).comp ((mp_gU a).measurable.comp (mp_gr2 (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Fin K) (Fin d)) h).measurable)

lemma cv_meas_gQ (h : Fin m) (a : Pt K b) (k : Fin K) : Measurable fun x : UU K b m r d => gQ (gr2 x h) a k :=
  (measurable_Qq k).comp ((mp_gU a).measurable.comp (mp_gr2 (gaussCoord (Pt K b) (Fin d)) (gaussCoord (Fin K) (Fin d)) h).measurable)

lemma measurable_cvH (p : Pt K b) : Measurable fun x : UU K b m r d => cvH x p := by
  refine Measurable.of_eval fun i => ?_
  rcases i with i | a
  · exact (((cv_meas_gP i.1 i.2).const_mul _).add
      (((cv_meas_gQ i.1 i.2 p.1).const_mul _).const_mul _)).const_mul _
  · exact measurable_const

lemma measurable_cvE (p : Pt K b) : Measurable fun x : UU K b m r d => cvE x p := by
  refine Measurable.of_eval fun i => ?_
  rcases i with i | a
  · exact ((cv_meas_gP i.1 i.2).const_mul _).const_mul _
  · exact measurable_const

lemma cv_meas_cU {X ι : Type*} [MeasurableSpace X] [Fintype ι] {cT : X → Pt K b → ι → ℝ}
    (h : ∀ p, Measurable fun x => cT x p) (s β g : ℝ) (p : Pt K b) :
    Measurable fun x => cU (fun _ => (1 : ℝ)) (cT x) s β g p := by
  refine Measurable.of_eval fun i => ?_
  rcases i with i | a
  · exact ((measurable_pi_apply i).comp (h p)).const_mul _
  · exact measurable_const

lemma cv_meas_cW {X ι : Type*} [MeasurableSpace X] [Fintype ι] {cT : X → Pt K b → ι → ℝ}
    (h : ∀ p, Measurable fun x => cT x p) (s β g : ℝ) :
    Measurable fun x => cW (1 : ℝ) (cT x) s β g := by
  refine Measurable.of_eval fun i => ?_
  unfold cW
  exact ((Finset.measurable_fun_sum _ fun q _ =>
    (measurable_pi_apply i).comp (cv_meas_cU h s β g q)).const_mul _).const_add _

end
end PolyPrice
