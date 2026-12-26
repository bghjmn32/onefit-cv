import Secret.CovMain
import Secret.VarErr
/-! # The covariance block

`covBlock`: for good raw data the pair (output weights, scaled error) of the hard family has nearly
the law of the output weights of the easy family with an independent error of the larger variance. -/

open MeasureTheory ProbabilityTheory Finset Filter
open CVNet (Pt sampleLaw GDSpec)
open PriceOfTable (TVLe)
open scoped ENNReal NNReal Topology

namespace Secret

theorem tendsto_const_div_pow (c : ℝ) {n : ℕ} (hn : n ≠ 0) : Tendsto (fun t : ℝ => c / t ^ n) atTop (𝓝 0) :=
  (tendsto_pow_atTop hn).const_div_atTop c

theorem tendsto_Bd (K : ℕ) (R e0 : ℝ) : Tendsto (fun t : ℝ => Bd K R e0 t) atTop (𝓝 0) := by
  have h1 : ∀ c : ℝ, Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) := fun c => tendsto_id.const_div_atTop c
  have h2 : Tendsto (fun t : ℝ => √(2 * K) * (2 * K / t + K * (√R / t + √R / √e0 / t ^ 2))) atTop (𝓝 (√(2 * K) * (0 + K * (0 + 0)))) :=
    ((h1 (2 * K)).add (((h1 √R).add (tendsto_const_div_pow (√R / √e0) two_ne_zero)).const_mul (K : ℝ))).const_mul _
  simp only [add_zero, mul_zero, div_div] at h2
  exact h2

/-- Every real condition used by the comparison holds for all large `t`. -/
theorem eventually_scale (K : ℕ) {R e0 h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ K * (R / t ^ 4) ≤ 1 / 2 ∧ Bd K R e0 t ≤ h ∧ √(2 * K) * √R / t ≤ h ∧ √(2 * K) * (K * R + 2 * K ^ 2) / t ^ 3 ≤ h
      ∧ R / t ^ 4 ≤ δ ∧ (t ^ 4)⁻¹ ≤ δ ∧ 2 * K ^ 3 * (R / t ^ 2 + (K * R + 2 * K ^ 2) ^ 2 / t ^ 6) ≤ h / 2 := by
  have t1 := (tendsto_const_div_pow R four_ne_zero).const_mul (K : ℝ)
  rw [mul_zero] at t1
  have t2 : Tendsto (fun t : ℝ => √(2 * K) * √R / t) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have t3 : Tendsto (fun t : ℝ => √(2 * K) * (K * R + 2 * K ^ 2) / t ^ 3) atTop (𝓝 0) := tendsto_const_div_pow _ three_ne_zero
  have t4 := tendsto_const_div_pow R four_ne_zero
  have t5 := tendsto_const_div_pow 1 four_ne_zero
  have t6 := ((tendsto_const_div_pow R two_ne_zero).add (tendsto_const_div_pow ((K * R + 2 * K ^ 2) ^ 2) (n := 6) (by norm_num))).const_mul (2 * (K : ℝ) ^ 3)
  rw [add_zero, mul_zero] at t6
  filter_upwards [eventually_ge_atTop 1, t1.eventually_lt_const one_half_pos, (tendsto_Bd K R e0).eventually_lt_const hh, t2.eventually_lt_const hh,
    t3.eventually_lt_const hh, t4.eventually_lt_const hδ, t5.eventually_lt_const hδ, t6.eventually_lt_const (half_pos hh)]
    with t a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨a1, a2.le, a3.le, a4.le, a5.le, a6.le, by rw [← one_div]; exact a7.le, a8.le⟩

theorem mu_nonneg {K : ℕ} (hK : 2 ≤ K) : 0 ≤ mu K := by
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  unfold mu
  exact mul_nonneg (by linarith) (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)

/-- **The covariance block.** -/
theorem covBlock : CovBlock := by
  intro K hK R hR ρ hρ
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hD : 0 < DK K := by unfold DK; positivity
  have hY : 0 < YK K := by unfold YK; positivity
  have hCK : 0 < CK K := by unfold CK; positivity
  refine ⟨1, one_pos, fun e0 he he1 => ?_⟩
  set h : ℝ := min 1 (ρ / CK K) with hhd
  have hh : 0 < h := lt_min one_pos (div_pos hρ hCK)
  have hh1 : h ≤ 1 := min_le_left _ _
  have hhρ : CK K * h ≤ ρ := by
    have : h ≤ ρ / CK K := min_le_right _ _
    rwa [le_div_iff₀ hCK, mul_comm] at this
  obtain ⟨δ, hδ, Hδ⟩ := VG_near hK e0 (half_pos hh)
  have ht : Tendsto (fun κ : ℕ => (κ : ℝ) ^ (1 / 4 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨κ₀, Hκ⟩ := eventually_atTop.1 (ht.eventually (eventually_scale K (R := R) (e0 := e0) hh hδ))
  refine ⟨κ₀, fun κ hκ => ⟨1, fun b hb x hx => ?_⟩⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := Hκ κ hκ
  set t : ℝ := (κ : ℝ) ^ (1 / 4 : ℝ) with htd
  have hκt : (κ : ℝ) = t ^ 4 := by
    rw [htd, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg κ)]
    norm_num
  have S : Scale K b (dim K b κ) κ t := by
    refine ⟨hK, hb, a1, hκt, ?_⟩
    unfold dim
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one, hκt]
  have C : Cmp K b (dim K b κ) κ t e0 R h x := ⟨S, he, he1, hR, hx, by rw [hκt]; exact a2, hh, hh1, a3, a4, a5⟩
  have hv : 1 ≤ 1 + (1 - e0) * mu K := by have := mul_nonneg (sub_nonneg.2 he1) (mu_nonneg hK); linarith
  have hV : |NetPrice.dot (cF true e0 κ x) (cF true e0 κ x) - (1 + (1 - e0) * mu K)| ≤ h := by
    have v1 := (var_err C).trans a8
    have v2 := Hδ (Gm x) (b * th K b (dim K b κ)) (fun m p => (hx.gram m p).trans (by rw [hκt]; exact a6))
      (by rw [abs_of_nonneg S.bth0]; exact S.bth.trans a7)
    have := (abs_sub_le (NetPrice.dot (cF true e0 κ x) (cF true e0 κ x)) (VG K e0 (Gm x) (b * th K b (dim K b κ))) (1 + (1 - e0) * mu K)).trans (add_le_add v1 v2)
    linarith
  exact (cov_close C hv hV).mono hhρ

end Secret
