import CVNet.Conds
import CVNet.StatC
/-! # Main theorem: error bars for trained networks, with deletion and retraining -/

open MeasureTheory Finset

namespace CVNet
universe u

/-- Main theorem for deletion and retraining. The number of folds `K ≥ 2`, the number of steps
`T` and all constants are fixed; the statement is uniform over all sample sizes, all dimensions
and all training procedures and laws that satisfy `GDHyp`. (1) `s² = D + C ≤ K D`. (2) `E|V̂ -
s²| ≤ C_ε n^{-1/2+ε}`. (3) When `s² ≥ σ²`, the coverage tends to `1 - α` uniformly over the
instances. -/
theorem multistep_network (κ : Const) :
    (∀ I : Inst.{u} κ, I.cv.s2 I.P = I.cv.Dn I.P + I.cv.Cn I.P ∧ I.cv.s2 I.P ≤ κ.K * I.cv.Dn I.P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ I : Inst.{u} κ,
      ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε)) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : Inst.{u} κ,
      N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → |I.cv.cover I.P z - (1 - α)| ≤ η) := by
  have hK := κ.two_le_K
  refine ⟨fun I => ?_, fun ε hε => ?_, fun σ hσ z α hz η hη => ?_⟩
  · exact s2_decomp hK (le_trans one_le_two I.two_le_b) I.P I.cv (cond_bdd κ I)
  · obtain ⟨C, hC1, hC⟩ := stab_of_training.{u} κ hε
    obtain ⟨C', hC'0, hC'⟩ := vhat_L1.{u} κ.K hK κ.M
    refine ⟨C' * C, fun I => ?_⟩
    have h := (hC' I.b I.Z I.P I.cv (C * I.n ^ ε) I.two_le_b (hC I)).2
    refine h.trans (le_of_eq ?_)
    have hn : 0 < I.n := by have := I.four_le_n; linarith
    change C' * (C * I.n ^ ε) / √(I.n) = C' * C * I.n ^ (-(1 / 2 : ℝ) + ε)
    rw [Real.sqrt_eq_rpow, Real.rpow_add hn, Real.rpow_neg hn.le]
    field_simp
  · obtain ⟨δ, hδ, H⟩ := cover_uniform.{u} κ.K hK κ.M σ hσ hz η hη
    obtain ⟨C, hC1, hC⟩ := stab_of_training.{u} κ (ε := 1 / 4) (by norm_num)
    obtain ⟨N, hN⟩ := exists_nat_ge ((C / δ) ^ 4)
    refine ⟨N, fun I hNb hσI => ?_⟩
    refine H I.b I.Z I.P I.cv (C * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hC I) hσI ?_
    change C * I.n ^ (1 / 4 : ℝ) / √(I.n) ≤ δ
    have hn : 0 < I.n := by have := I.four_le_n; linarith
    have hC0 : 0 ≤ C := by linarith
    have hbn : (C / δ) ^ 4 ≤ I.n := by
      have h1 : (N : ℝ) ≤ I.b := by exact_mod_cast hNb
      have h2 : (I.b : ℝ) ≤ I.n := by
        unfold Inst.n
        have h3 : (1 : ℝ) ≤ κ.K := by exact_mod_cast (le_trans one_le_two hK)
        nlinarith [Nat.cast_nonneg (α := ℝ) I.b]
      linarith
    have hpos : 0 < I.n ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn _
    have hsq : √(I.n) = I.n ^ (1 / 4 : ℝ) * I.n ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn]; norm_num
    have h0 : 0 ≤ C / δ := div_nonneg hC0 hδ.le
    have hq : C / δ ≤ I.n ^ (1 / 4 : ℝ) := by
      calc C / δ = ((C / δ) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hbn (by norm_num)
    have hq' : C ≤ δ * I.n ^ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ hδ] at hq; linarith
    rw [hsq, div_le_iff₀ (mul_pos hpos hpos)]
    nlinarith

end CVNet
