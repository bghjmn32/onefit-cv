import CVNet.Reading.Rates
/-! # Main theorem for the foldwise reading -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem fold_L1_all (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
    srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
    srcMean h (fun a => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
    srcMean h (fun a => pairSignMean fun e => ∫ x, |I.VtrFoldSign h a e x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
    srcMean h (fun a => pairSignMean fun e => ∫ x, |I.VtrFoldOnce h a e x - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := fold_L1.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := base_L1.{u} κ hε
  have hK2 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  refine ⟨C₁ + 2 * κ.K * C₂, by positivity, fun I h hh hb => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨N, hN⟩ : ∃ N, N = I.n ^ ε := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ Real.rpow_pos_of_pos hn _
  have h7 : I.n = (κ.K : ℝ) * I.b := rfl
  have p1 : 0 ≤ (h : ℝ) / I.n := by positivity
  have p2 : 0 ≤ 1 / √(h : ℝ) := by positivity
  have p3 : 0 ≤ 1 / √(I.n) := by positivity
  by_cases h2 : 2 * h ≤ I.b
  · obtain ⟨a1, a2, a3, a4⟩ := hC₁ I h hh h2
    simp only [← hN] at a1 a2 a3 a4 ⊢
    have e : C₁ * N * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
        ≤ (C₁ + 2 * κ.K * C₂) * N * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hN0.le) (by positivity)
      have : 0 ≤ 2 * κ.K * C₂ := by positivity
      linarith
    exact ⟨a1.trans e, a2.trans e, a3.trans e, a4.trans e⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hC₂ I h hh hb
    simp only [← hN] at a1 a2 a3 a4 ⊢
    have h3 : (I.b : ℝ) ≤ 2 * h := by exact_mod_cast (not_le.1 h2).le
    have e1 : √((h : ℝ) / I.b) ≤ 2 * κ.K * ((h : ℝ) / I.n) := by
      have b1 : √((h : ℝ) / I.b) ≤ 1 :=
        (Real.sqrt_le_sqrt ((div_le_one hb0).2 (by exact_mod_cast hb))).trans_eq Real.sqrt_one
      have b2 : 2 * κ.K * ((h : ℝ) / I.n) = 2 * h / I.b := by rw [h7]; field_simp
      rw [b2]
      exact b1.trans ((one_le_div hb0).2 h3)
    have e : C₂ * N * (√((h : ℝ) / I.b) + 1 / √(h : ℝ))
        ≤ (C₁ + 2 * κ.K * C₂) * N * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by
      have c0 : 0 ≤ C₂ * N := by positivity
      have c1 : C₂ * N * (√((h : ℝ) / I.b) + 1 / √(h : ℝ)) ≤ C₂ * N * (2 * κ.K * ((h : ℝ) / I.n) + 1 / √(h : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) c0
      have c2 : 0 ≤ C₁ * N * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) := by positivity
      have c3 : 0 ≤ C₂ * N * (1 / √(h : ℝ)) := by positivity
      have c4 : C₂ * N * (1 / √(h : ℝ)) ≤ κ.K * (C₂ * N * (1 / √(h : ℝ))) := by nlinarith
      have c5 : 0 ≤ 2 * κ.K * C₂ * N * (1 / √(I.n)) := by positivity
      nlinarith
    exact ⟨a1.trans e, a2.trans e, a3.trans e, a4.trans e⟩

end Reading

theorem trace_reading_fold (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law)
          ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => ∫ x, |I.VtrFold h a x - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => pairSignMean fun e => ∫ x, |I.VtrFoldSign h a e x - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => pairSignMean fun e => ∫ x, |I.VtrFoldOnce h a e x - I.cv.s2 I.P| ∂I.law)
          ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (I : Inst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
        σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFold h a x)}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => pairSignMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldSign h a e x)}) - (1 - α)| ≤ η ∧
          |srcMean h (fun a => pairSignMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.VtrFoldOnce h a e x)}) - (1 - α)| ≤ η) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => Reading.fold_cover κ hσ hz hτ hη⟩
  obtain ⟨C, _, hC⟩ := Reading.fold_L1_all.{u} κ hε
  exact ⟨C, hC⟩

end CVNet
