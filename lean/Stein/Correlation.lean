import Stein.Sign

/-! # Lower bound for the correlation between an average and a sign -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
namespace SignPair
open Chatterjee

lemma avg_std (hb : 0 < b) : MeasurePreserving (avg id) (Z b) G := by
  let u : Row b := WithLp.toLp 2 (fun _ => (Real.sqrt b)⁻¹)
  have hu : ‖u‖ = 1 := by
    have hh : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [u, dotProduct, ← sq, inv_pow, Real.sq_sqrt]
      field_simp
    nlinarith [norm_nonneg u]
  let L := InnerProductSpace.toDual ℝ (Row b) u
  have hm : (stdRow b).map L = G := by
    rw [stdRow, multivariateGaussian_zero_one, IsGaussian.map_eq_gaussianReal,
      variance_dual_stdGaussian]
    have hn : ‖L‖ = 1 := (InnerProductSpace.toDual ℝ (Row b)).norm_map u |>.trans hu
    have hz : (∫ x, L x ∂stdGaussian (Row b)) = 0 := by
      exact (L.integral_comp_comm (μ := stdGaussian (Row b)) IsGaussian.integrable_id).trans
        (by simp [integral_id_stdGaussian])
    rw [hz, hn]; simp [G]
  have hr : MeasurePreserving (fun m : Fin b → ℝ => (WithLp.toLp 2 m : Row b))
      (Z b) (stdRow b) :=
    ⟨by fun_prop, by rw [stdRow, multivariateGaussian_zero_one]; exact map_pi_eq_stdGaussian⟩
  have he : (avg id : (Fin b → ℝ) → ℝ) = L ∘ WithLp.toLp 2 := by
    funext z
    simp [avg,L,u,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,sum_mul,mul_comm]
  rw [he]; exact (MeasurePreserving.mk L.continuous.measurable hm).comp hr

def cross (z : Fin b → ℝ) := avg sgn z * sgn (avg id z)
lemma avg_sgn_sq (hb : 0 < b) : (∫ z, (avg sgn z)^2 ∂Z b) = 1 := by
  rw [avg_sq hb sgn_lp sgn_zero]; simp [sgn_sq]

lemma correlation (hb : 0 < b) : (1:ℝ) / 8 ≤ ∫ z, cross z ∂Z b := by
  have hA := avg_lp (b := b) sgn_lp
  have hX := avg_lp (b := b) id_lp
  have hS := sgn_lp.comp_measurePreserving (avg_std hb)
  have hc : Integrable cross (Z b) := hA.integrable_mul hS
  have h₁ : (∫ z, (avg sgn z - avg id z)^2 ∂Z b) ≤ 7/16 := by
    have he (z : Fin b → ℝ) : avg sgn z - avg id z = avg (sgn - (id : ℝ → ℝ)) z := by
      simp [avg, sum_sub_distrib,mul_sub]
    have h0 : (∫ x, (sgn - (id : ℝ → ℝ)) x ∂G) = 0 := by
      rw [integral_sub' (sgn_lp.integrable (by norm_num)) (id_lp.integrable (by norm_num)),
        sgn_zero]; simp [G, integral_id_gaussianReal]
    simp_rw [he]
    rw [avg_sq hb (sgn_lp.sub id_lp) h0]
    exact err_small
  have h₂ : (∫ z, (sgn (avg id z) - avg id z)^2 ∂Z b) ≤ 7/16 := by
    have hm : Measurable errSq := (sgn_meas.sub measurable_id).pow_const _
    erw [← integral_map (avg_std hb).measurable.aemeasurable hm.aestronglyMeasurable,
      (avg_std hb).map_eq]
    exact err_small
  have hi : Integrable (fun z => (avg sgn z - avg id z)^2) (Z b) := (hA.sub hX).integrable_sq
  have hj : Integrable (fun z => (sgn (avg id z) - avg id z)^2) (Z b) :=
    (hS.sub hX).integrable_sq
  have he (z : Fin b → ℝ) :
      (avg sgn z)^2 + 1 - 2 * cross z ≤
      2 * (avg sgn z - avg id z)^2 + 2 * (sgn (avg id z) - avg id z)^2 := by
    unfold cross
    linarith only [sq_nonneg (avg sgn z + sgn (avg id z) - 2 * avg id z),sgn_sq (avg id z)]
  have hs := integral_mono ((hA.integrable_sq.add (integrable_const (1:ℝ))).sub (hc.const_mul 2))
    ((hi.const_mul 2).add (hj.const_mul 2)) he
  rw [integral_sub' (hA.integrable_sq.add (integrable_const (1:ℝ))) (hc.const_mul 2),
    integral_add' hA.integrable_sq (integrable_const _),
    integral_add' (hi.const_mul 2) (hj.const_mul 2), avg_sgn_sq hb] at hs
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at hs
  linarith

end SignPair
end CVBasics.Statements.Section02
