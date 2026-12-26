import PolyPrice.CvCoef
/-! # Comparison of covariances: expected error -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open PriceOfTable NetPrice CVNet

/-- The constant of `CovStmt`, `√(8 (7 K² c_Z + 6 c_1))`, a function of `K` and `r` only. -/
noncomputable def cvC (K r : ℕ) : ℝ := √(8 * (7 * ((K : ℝ) ^ 2 * cZ K r) + 6 * c1 K r))

section
variable {K b m r d : ℕ}

/-- Squared pointwise error, including the constant of `tvLe_gramC`. -/
noncomputable def cvF (x : UU K b m r d) : ℝ :=
  8 * (7 * ∑ p, ∑ q, cvD x p q ^ 2 + 6 * (((K : ℝ) * b)⁻¹ * ∑ p, cvV x p ^ 2))

lemma cvF_nonneg (x : UU K b m r d) : 0 ≤ cvF x := by
  unfold cvF
  have h1 : 0 ≤ ∑ p, ∑ q, cvD x p q ^ 2 := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg _
  have h2 : 0 ≤ ∑ p, cvV x p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  positivity

lemma mo_cvD (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p q : Pt K b) : Mo (uuM K b m r d) (fun x => cvD x p q) :=
  ((mo_tZ hK hb hd p q).sub (Mo.const _)).cmul _

lemma mo_cvV (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) (p : Pt K b) : Mo (uuM K b m r d) (fun x => cvV x p) :=
  (mo_tV hK hb hd p).sub (Mo.const _)

lemma mo_cvF (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) : Mo (uuM K b m r d) (fun x => cvF x) :=
  (((Mo.sum _ fun p => Mo.sum _ fun q => (mo_cvD hK hb hd p q).pow 2).cmul 7).add
    (((Mo.sum _ fun p => (mo_cvV hK hb hd p).pow 2).cmul _).cmul 6)).cmul 8

theorem cvF_int (hK : 2 ≤ K) (hr : 1 ≤ r) (hm : 1 ≤ m) (hb : 1 ≤ b) (hd : 0 < d) :
    ∫ x, cvF x ∂uuM K b m r d ≤ 8 * (7 * ((K : ℝ) ^ 2 * cZ K r) + 6 * c1 K r) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hn := nr_pos hK hb
  have hD := fun p q => (mo_cvD (m := m) (r := r) hK hb hd p q).pow 2
  have hV := fun p => (mo_cvV (m := m) (r := r) hK hb hd p).pow 2
  have d1 : ∀ p q : Pt K b, ∫ x, cvD x p q ^ 2 ∂uuM K b m r d ≤ (b : ℝ)⁻¹ ^ 2 * (cZ K r / m) := by
    intro p q
    unfold cvD
    simp only [mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (tZ_fluc hK hr hm hb hd p q).2 (by positivity)
  have v1 : ∀ p : Pt K b, ∫ x, cvV x p ^ 2 ∂uuM K b m r d ≤ c1 K r / m := fun p => (tV_fluc hK hm hb hd p).2
  have s1 : ∫ x, ∑ p, ∑ q, cvD x p q ^ 2 ∂uuM K b m r d = ∑ p : Pt K b, ∑ q : Pt K b, ∫ x, cvD x p q ^ 2 ∂uuM K b m r d := by
    rw [integral_finsetSum _ fun p _ => (Mo.sum _ fun q => hD p q).int]
    exact Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun q _ => (hD p q).int
  have s2 : ∫ x, ∑ p, cvV x p ^ 2 ∂uuM K b m r d = ∑ p : Pt K b, ∫ x, cvV x p ^ 2 ∂uuM K b m r d :=
    integral_finsetSum _ fun p _ => (hV p).int
  have hc : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt]
  have t1 : ∫ x, ∑ p, ∑ q, cvD x p q ^ 2 ∂uuM K b m r d ≤ (K : ℝ) ^ 2 * cZ K r / m := by
    rw [s1]
    calc _ ≤ ∑ _p : Pt K b, ∑ _q : Pt K b, (b : ℝ)⁻¹ ^ 2 * (cZ K r / m) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => d1 p q
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
          field_simp
  have t2 : ((K : ℝ) * b)⁻¹ * ∫ x, ∑ p, cvV x p ^ 2 ∂uuM K b m r d ≤ c1 K r / m := by
    rw [s2]
    calc _ ≤ ((K : ℝ) * b)⁻¹ * ∑ _p : Pt K b, c1 K r / m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => v1 p) (inv_nonneg.2 hn.le)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
          rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  have i1 : Mo (uuM K b m r d) (fun x => ∑ p, ∑ q, cvD x p q ^ 2) := Mo.sum _ fun p => Mo.sum _ fun q => hD p q
  have i2 : Mo (uuM K b m r d) (fun x => ∑ p, cvV x p ^ 2) := Mo.sum _ fun p => hV p
  unfold cvF
  rw [integral_const_mul, integral_add (i1.cmul 7).int ((i2.cmul _).cmul 6).int, integral_const_mul, integral_const_mul,
    integral_const_mul]
  calc _ ≤ 8 * (7 * ((K : ℝ) ^ 2 * cZ K r / m) + 6 * (c1 K r / m)) := by linarith
    _ = _ := by ring

end
end PolyPrice
