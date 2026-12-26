import Secret.Cross
import Secret.VarLim
/-! # The error variance on the hard family for one good set of raw data -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open PriceOfTable (TVLe)
open NetPrice (gs dot dot_comm dot_self_nonneg)
open scoped ENNReal NNReal

namespace Secret

variable {K b d κ : ℕ} {t e0 R h : ℝ} {x : Pt K b → Raw d}

/-- Variance of the error on the hard family: main part plus a small remainder. -/
theorem var_err (C : Cmp K b d κ t e0 R h x) :
    |dot (cF true e0 κ x) (cF true e0 κ x) - VG K e0 (Gm x) (b * th K b d)| ≤ 2 * K ^ 3 * (R / t ^ 2 + (K * R + 2 * K ^ 2) ^ 2 / t ^ 6) := by
  have S := C.S
  have h1 := S.K2; have h3 := S.t0; have h5 := S.dR
  have e1 : dot (cF true e0 κ x) (cF true e0 κ x) - VG K e0 (Gm x) (b * th K b d)
      = ∑ k, ∑ l, QG K (Gm x) k l * ((d : ℝ)⁻¹ * ((t ^ 6)⁻¹ * dot (mk x k (fv x k)) (mk x l (fv x l)) + t ^ 6 * (etaF x k * etaF x l))) := by
    unfold cF VG
    rw [dot_sum_cV, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dot_cV true C.he.le C.he1, dot_avec_avec S.hK, S.neg_pow, S.pos_pow, ite_eq_left rfl, dot_fv_fv S.hK S.hb S.d1, dot_avec_fv S.hK S.hb S.d1,
      dot_comm (fv x k) (avec x l), dot_avec_fv S.hK S.hb S.d1]
    have hs : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt h5.le
    set β := (b : ℝ) * th K b d
    have e2 : √(d : ℝ) * AG K (Gm x) β l k * (√(d : ℝ) * AG K (Gm x) β k l) = d * (AG K (Gm x) β l k * AG K (Gm x) β k l) := by
      calc _ = (√(d : ℝ) * √(d : ℝ)) * (AG K (Gm x) β l k * AG K (Gm x) β k l) := by ring
        _ = _ := by rw [hs]
    rw [e2]
    field_simp
    ring
  rw [e1]
  have hs : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt h5.le
  have a4 : ∀ k l, |dot (mk x k (fv x k)) (mk x l (fv x l))| ≤ R * t ^ 4 * d := fun k l => by
    have e2 : ∀ l, √(dot (mk x l (fv x l)) (mk x l (fv x l))) ≤ √(R * t ^ 4 * d) := fun l =>
      Real.sqrt_le_sqrt ((C.hx.held l).trans (le_of_eq (by rw [S.hκ])))
    refine (abs_dot_le' (e2 k) (e2 l)).trans (le_of_eq ?_)
    have := C.hR0
    exact Real.mul_self_sqrt (by positivity)
  have a6 : ∀ l, |etaF x l| ≤ √d * ((K * R + 2 * K ^ 2) / t ^ 6) := fun l => etaF_le S C.hx C.hR C.hR0 l
  have e4 : |(t ^ 6)⁻¹| ≤ (t ^ 6)⁻¹ := (abs_of_nonneg (by positivity)).le
  have e5 : |t ^ 6| ≤ t ^ 6 := (abs_of_nonneg (by positivity)).le
  have e6 : |(d : ℝ)⁻¹| ≤ (d : ℝ)⁻¹ := (abs_of_nonneg (by positivity)).le
  have b1 : ∀ k l, |QG K (Gm x) k l * ((d : ℝ)⁻¹ * ((t ^ 6)⁻¹ * dot (mk x k (fv x k)) (mk x l (fv x l)) + t ^ 6 * (etaF x k * etaF x l)))|
      ≤ 2 * K * (R / t ^ 2 + (K * R + 2 * K ^ 2) ^ 2 / t ^ 6) := fun k l => by
    refine (amul (QG_le S C.hx C.hR k l) (amul e6 (aadd (amul e4 (a4 k l)) (amul e5 (amul (a6 k) (a6 l)))))).trans (le_of_eq ?_)
    have c5 : t ^ 6 * (√d * ((K * R + 2 * K ^ 2) / t ^ 6) * (√d * ((K * R + 2 * K ^ 2) / t ^ 6))) = d * ((K * R + 2 * K ^ 2) ^ 2 / t ^ 6) := by
      calc _ = (√(d : ℝ) * √(d : ℝ)) * (K * R + 2 * K ^ 2) ^ 2 * (t ^ 6 * (1 / t ^ 6 * (1 / t ^ 6))) := by ring
        _ = _ := by rw [hs]; field_simp
    rw [c5]
    field_simp
  have b2 := abs_sum_le_const univ (fun k => ∑ l, QG K (Gm x) k l * ((d : ℝ)⁻¹ * ((t ^ 6)⁻¹ * dot (mk x k (fv x k)) (mk x l (fv x l)) + t ^ 6 * (etaF x k * etaF x l))))
    fun k _ => abs_sum_le_const univ _ fun l _ => b1 k l
  refine b2.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin]; ring

end Secret
