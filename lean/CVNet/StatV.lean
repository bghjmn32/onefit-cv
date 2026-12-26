import CVNet.StatBase
import CVNet.Variance.WithinFold
import CVNet.Variance.Centering
/-! # Consistency of the variance estimate -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

theorem vhat_L1 (K : ℕ) (hK : 2 ≤ K) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ℕ) (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVArray Z K b) (Λ : ℝ), 2 ≤ b → A.Stab P M Λ →
        Integrable A.Vhat (sampleLaw K b P) ∧
        ∫ x, |A.Vhat x - A.s2 P| ∂sampleLaw K b P ≤ C * Λ / √((K : ℝ) * b) := by
  obtain ⟨C₁, hC₁, H₁⟩ := condVar_L2.{u} K hK M
  obtain ⟨C₂, hC₂, H₂⟩ := Qdelta_L2.{u} K hK M
  refine ⟨K * (16 * M ^ 4 + 1 + 4 * M ^ 2) + (C₁ + 1) / 2 + (4 * K + 1) + (C₂ + 1) / 2, by positivity,
    fun b Z _ P _ A Λ hb hS => ?_⟩
  have hM := hS.bdd
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have bV : BM A.Vhat := (A.bm_Dhat hM).add (A.bm_Qcenter hM)
  refine ⟨bV.integrable, ?_⟩
  have hf1 := A.integral_Dfold_sub P hM hK hb
  have hf3 := A.integral_Qcenter_sub P hK hb hS
  have hc := H₁ b Z P A Λ hb hS
  have hq := H₂ b Z P A Λ hb hS
  have hdec := (s2_decomp hK (by omega) P A hM).1
  set n : ℝ := (K : ℝ) * b with hn
  have hn0 : 0 < n := by positivity
  set s : ℝ := √n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hn0
  have hΛ : 0 ≤ Λ := zero_le_one.trans hS.one_le
  have h1s : 1 / s ≤ Λ / s := div_le_div_of_nonneg_right hS.one_le hs0.le
  have bcV : ∀ k, BM fun x => A.condVar P x k ∅ := fun k => A.bm_condVar P hM k ∅
  have L : ∀ (f : (Pt K b → Z) → ℝ) (C : ℝ), BM f → ∫ x, f x ^ 2 ∂sampleLaw K b P ≤ C * Λ / n →
      ∫ x, |f x| ∂sampleLaw K b P ≤ (C + 1) / 2 * Λ / s := by
    intro f C hf h
    refine (integral_abs_le_of_sq hf hs0).trans ?_
    have e : s * (C * Λ / n) = C * (Λ / s) := by rw [← hs2]; field_simp
    have := mul_le_mul_of_nonneg_left h hs0.le
    have e' : (C + 1) / 2 * Λ / s = (C * (Λ / s) + Λ / s) / 2 := by ring
    rw [e']
    linarith
  have T1 : ∫ x, |A.Dhat x - (∑ k, A.condVar P x k ∅) / K| ∂sampleLaw K b P
      ≤ K * (16 * M ^ 4 + 1 + 4 * M ^ 2) * Λ / s := by
    have bt : ∀ k, BM fun x => A.Dfold x k - A.condVar P x k ∅ := fun k => (A.bm_Dfold hM k).sub (bcV k)
    have hx : ∀ x, A.Dhat x - (∑ k, A.condVar P x k ∅) / K = (∑ k, (A.Dfold x k - A.condVar P x k ∅)) / K := by
      intro x
      rw [A.Dhat_eq, ← sub_div, Finset.sum_sub_distrib]
    simp only [hx, abs_div, abs_of_pos hK0]
    rw [integral_div, div_le_iff₀ hK0]
    refine ((integral_abs_sum_le _ fun k _ => bt k).trans (Finset.sum_le_sum fun k _ => hf1 k)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hK0.le
    refine div_le_div_of_nonneg_right ?_ hs0.le
    exact le_mul_of_one_le_right (by positivity) hS.one_le
  have T2 : ∫ x, |(∑ k, A.condVar P x k ∅) / K - A.Dn P| ∂sampleLaw K b P ≤ (C₁ + 1) / 2 * Λ / s := by
    have bt : ∀ k, BM fun x => A.condVar P x k ∅ - ∫ y, A.condVar P y k ∅ ∂sampleLaw K b P := fun k =>
      (bcV k).sub (BM.const _)
    have hx : ∀ x, (∑ k, A.condVar P x k ∅) / K - A.Dn P
        = (∑ k, (A.condVar P x k ∅ - ∫ y, A.condVar P y k ∅ ∂sampleLaw K b P)) / K := by
      intro x
      unfold CVArray.Dn
      rw [← sub_div, Finset.sum_sub_distrib]
    simp only [hx, abs_div, abs_of_pos hK0]
    rw [integral_div, div_le_iff₀ hK0]
    refine ((integral_abs_sum_le _ fun k _ => bt k).trans
      (Finset.sum_le_sum fun k _ => L _ C₁ (bt k) (hc k))).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have T4 : ∫ x, |Qform (A.Delta P x) - A.Cn P| ∂sampleLaw K b P ≤ (C₂ + 1) / 2 * Λ / s :=
    L _ C₂ ((A.bm_QΔ P hM).sub (BM.const _)) hq
  have b1 := ((A.bm_Dhat hM).sub ((BM.sum univ fun k _ => bcV k).div_const (K : ℝ))).abs
  have b2 := (((BM.sum univ fun k _ => bcV k).div_const (K : ℝ)).sub (BM.const (A.Dn P))).abs
  have b3 := ((A.bm_Qcenter hM).sub (A.bm_QΔ P hM)).abs
  have b4 := ((A.bm_QΔ P hM).sub (BM.const (A.Cn P))).abs
  have hpt : ∀ x, |A.Vhat x - A.s2 P| ≤ |A.Dhat x - (∑ k, A.condVar P x k ∅) / K|
      + |(∑ k, A.condVar P x k ∅) / K - A.Dn P| + |Qform (center (A.delTable x)) - Qform (A.Delta P x)|
      + |Qform (A.Delta P x) - A.Cn P| := by
    intro x
    have hx : A.Vhat x - A.s2 P = (A.Dhat x - (∑ k, A.condVar P x k ∅) / K)
        + ((∑ k, A.condVar P x k ∅) / K - A.Dn P) + (Qform (center (A.delTable x)) - Qform (A.Delta P x))
        + (Qform (A.Delta P x) - A.Cn P) := by
      rw [hdec]; unfold CVArray.Vhat; ring
    rw [hx]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have h := integral_mono (μ := sampleLaw K b P) (bV.sub (BM.const _)).abs.integrable
    (((b1.add b2).add b3).add b4).integrable hpt
  rw [integral_add ((b1.add b2).add b3).integrable b4.integrable,
    integral_add (b1.add b2).integrable b3.integrable, integral_add b1.integrable b2.integrable] at h
  refine h.trans ?_
  have e : (K * (16 * M ^ 4 + 1 + 4 * M ^ 2) + (C₁ + 1) / 2 + (4 * K + 1) + (C₂ + 1) / 2) * Λ / s
      = K * (16 * M ^ 4 + 1 + 4 * M ^ 2) * Λ / s + (C₁ + 1) / 2 * Λ / s + (4 * K + 1) * Λ / s
        + (C₂ + 1) / 2 * Λ / s := by ring
  rw [e]
  linarith

end CVNet
