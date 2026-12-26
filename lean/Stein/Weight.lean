import Stein.FoldTrace

/-! # Second moments under the grid weights and under the Gaussian limit -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open Histogram

def energy (x : Fin K → ℝ) := 1 + ∑ i, (x i)^2
def sqsum (x : Fin K → ℝ) := (∑ i, x i)^2
lemma energy_pos (x : Fin K → ℝ) : 0 < energy x := by unfold energy; positivity
lemma energy_cont : Continuous (energy (K:=K)) := by unfold energy; fun_prop
lemma sqsum_cont : Continuous (sqsum (K:=K)) := by unfold sqsum; fun_prop
lemma weight_bound (x : Fin K → ℝ) : ‖sqsum x / energy x‖ ≤ (K:ℝ) := by
  have hh : sqsum x ≤ (K:ℝ) * (∑ i, (x i)^2) := by
    simpa [sqsum] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) x
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (show 0 ≤ sqsum x from sq_nonneg _) (energy_pos x).le),
    div_le_iff₀ (energy_pos x)]
  exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

lemma pm_energy (r : MomentRule d Unit) (hb : 0 < b) :
    (∑ s : Grid K b, pm r (Measure.dirac ()) s * energy (point s)) = 1 + (K:ℝ)/4 := by
  simp_rw [energy,mul_add,mul_one,mul_sum]
  rw [sum_add_distrib,pm_sum, sum_comm]
  simp_rw [pm_second r hb, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma gauss_diag {H : ℝ} (hp : (GammaH K H).PosSemidef) (i : Fin K) :
    (∫ x : Row K, (x i)^2 ∂multivariateGaussian 0 (GammaH K H)) = 1/4 := by
  let e := EuclideanSpace.basisFun (Fin K) ℝ i
  have h := covarianceBilin_multivariateGaussian (μ:=0) hp e e
  rw [covarianceBilin_apply IsGaussian.memLp_two_id,integral_id_multivariateGaussian'] at h
  simpa [e,PiLp.inner_apply, GammaH,sq] using h

lemma gauss_energy {H : ℝ} (hp : (GammaH K H).PosSemidef) (hd : 0 < (GammaH K H).det) :
    (∫ x, gaussDens (GammaH K H) x * energy x) = 1 + (K:ℝ)/4 := by
  let μ := multivariateGaussian 0 (GammaH K H)
  have hi (i : Fin K) : Integrable (fun x : Row K => (x i)^2) μ := by
    by_contra he
    have hh := gauss_diag hp i
    rw [integral_undef he] at hh
    norm_num at hh
  have ht := gauss_test hp hd (fun y => energy y.ofLp)
    (energy_cont.measurable.comp (by fun_prop))
  change (∫ y : Row K, energy y.ofLp ∂μ) = (∫ x, gaussDens (GammaH K H) x * energy x) at ht
  rw [← ht]
  unfold energy
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hi i),
    integral_finsetSum _ fun i _ => hi i]
  simp_rw [μ,gauss_diag hp]
  simp; ring

lemma gauss_sum {H : ℝ} (hK : 2 ≤ K) (hp : (GammaH K H).PosSemidef) (hd : 0 < (GammaH K H).det) :
    (∫ x, gaussDens (GammaH K H) x * sqsum x) = K * (1/4 + H/(2 * Real.pi)) := by
  let e : Row K := WithLp.toLp 2 fun _ => 1
  have h := covarianceBilin_multivariateGaussian (μ:=0) hp e e
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, integral_id_multivariateGaussian'] at h
  have he (z : Row K) : inner ℝ e (z - 0) = ∑ i, z i := by
    simp [e,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp_rw [he, ← sq] at h
  have ht := gauss_test hp hd (fun y => sqsum y.ofLp)
    (sqsum_cont.measurable.comp (by fun_prop))
  change (∫ y : Row K, (∑ i, y i)^2 ∂multivariateGaussian 0 (GammaH K H)) =
    (∫ x, gaussDens (GammaH K H) x * sqsum x) at ht
  rw [← ht,h]
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hp' : (0:ℝ) < K - 1 := by linarith
  have hrow (i : Fin K) : ∑ j, GammaH K H i j = 1/4 + H/(2*Real.pi) := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have hf : ∀ j ∈ univ.erase i, GammaH K H i j = H / (2 * Real.pi * ((K:ℝ)-1)) :=
      fun j hj => by simp [GammaH,(ne_of_mem_erase hj).symm]
    rw [sum_congr rfl hf, sum_const, card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ K),Nat.cast_one]
    rw [GammaH,Matrix.of_apply,ite_eq_left rfl]
    field_simp
  simp [dotProduct,Matrix.mulVec,e,hrow,mul_add]
end CVBasics.Statements.Section02
