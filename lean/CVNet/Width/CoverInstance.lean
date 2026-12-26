import CVNet.StatD
/-! # From mean absolute error to coverage, for problem instances -/

open MeasureTheory Finset

namespace CVNet
universe u

theorem wid_cover_inst (κ : Const) (σ : ℝ) (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      ∀ V : I.Ω → ℝ, Integrable V I.law →
        |I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(V x)} - (1 - α)|
          ≤ η + (∫ x, |V x - I.cv.s2 I.P| ∂I.law) / δ := by
  have hK := κ.two_le_K
  obtain ⟨δ, hδ, H⟩ := cover_of_L1.{u} κ.K hK κ.M σ hσ hz η hη
  obtain ⟨C, hC1, hC⟩ := stab_of_training.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge ((C / δ) ^ 4)
  refine ⟨δ, hδ, N, fun I hNb hσI V hV => ?_⟩
  refine H I.b I.Z I.P I.cv (C * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hC I) hσI ?_ V hV
  change C * I.n ^ (1 / 4 : ℝ) / √(I.n) ≤ δ
  have hn : 0 < I.n := I.n_pos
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
