import CVNet.Nondeg.PredictionDrift
/-! # Training with small steps is non-degenerate -/

open MeasureTheory Finset

namespace CVNet

theorem nd_sq_gap_ge {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {p p₀ : Z → ℝ} (hp : BM p)
    (hp₀ : BM p₀) (h0 : ∀ z, 0 ≤ p₀ z) (h1 : ∀ z, p₀ z ≤ 1) :
    ∫ z, (1 - 2 * p₀ z) ^ 2 ∂P - 4 * ∫ z, |p z - p₀ z| ∂P ≤ ∫ z, (1 - 2 * p z) ^ 2 ∂P := by
  have b1 : BM fun z => (1 - 2 * p₀ z) ^ 2 := ((BM.const 1).sub (hp₀.const_mul 2)).pow 2
  have b2 : BM fun z => 4 * |p z - p₀ z| := (hp.sub hp₀).abs.const_mul 4
  have b3 : BM fun z => (1 - 2 * p z) ^ 2 := ((BM.const 1).sub (hp.const_mul 2)).pow 2
  rw [← integral_const_mul, ← integral_sub b1.integrable b2.integrable]
  refine integral_mono (b1.sub b2).integrable b3.integrable fun z => ?_
  show (1 - 2 * p₀ z) ^ 2 - 4 * |p z - p₀ z| ≤ (1 - 2 * p z) ^ 2
  have ha : |1 - 2 * p₀ z| ≤ 1 := abs_le.mpr ⟨by linarith [h1 z], by linarith [h0 z]⟩
  have h2 : (1 - 2 * p₀ z) * (p z - p₀ z) ≤ |p z - p₀ z| := by
    calc (1 - 2 * p₀ z) * (p z - p₀ z) ≤ |(1 - 2 * p₀ z) * (p z - p₀ z)| := le_abs_self _
      _ = |1 - 2 * p₀ z| * |p z - p₀ z| := abs_mul _ _
      _ ≤ 1 * |p z - p₀ z| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ = _ := one_mul _
  nlinarith [sq_nonneg (p z - p₀ z)]

theorem small_step_nondeg (T m H : ℕ) (A C₀ C₁ δ₀ : ℝ) (hA : 0 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hδ : 0 < δ₀) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ (K b d : ℕ), 2 ≤ K → 1 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ γ : ℝ, 0 ≤ γ → NoisyLabel γ P →
        ∀ q : HP d m H K b, q.SmallStep T A C₀ η₀ →
          (∀ k, δ₀ ≤ ∫ z : Smp d, (1 - 2 * initProb q k z.1) ^ 2 ∂P) →
            γ * δ₀ / 2 ≤ ((netSpec q).toCV T).s2 P := by
  obtain ⟨C, hC, hdev⟩ := nd_mean_dev T m H A C₀ C₁ hA hC₀ hC₁
  have h8 : 0 < 8 * C + 1 := by linarith
  refine ⟨min 1 (δ₀ / (8 * C + 1)), lt_min one_pos (div_pos hδ h8), min_le_left _ _, ?_⟩
  set η₀ := min 1 (δ₀ / (8 * C + 1)) with hη₀
  have hη0 : 0 ≤ η₀ := (lt_min one_pos (div_pos hδ h8)).le
  have hη1 : η₀ ≤ 1 := min_le_left _ _
  have hη2 : 4 * (C * η₀) ≤ δ₀ / 2 := by
    have h1 : η₀ * (8 * C + 1) ≤ δ₀ := (le_div_iff₀ h8).mp (min_le_right _ _)
    nlinarith
  intro K b d hK hb hd P _ hP γ hγ hn q hq hinit
  obtain ⟨π, hπ, hγπ⟩ := hn
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  refine le_trans ?_ (net_s2_ge_label q T P (by omega) (by omega) hπ)
  rw [le_div_iff₀ hKr]
  have hBπ : BM π := ⟨hπ.meas, 1, fun x => abs_le.mpr ⟨by linarith [hπ.nonneg x], hπ.le_one x⟩⟩
  have bn : BM fun z : Smp d => π z.1 * (1 - π z.1) :=
    (hBπ.comp measurable_fst).mul ((BM.const 1).sub (hBπ.comp measurable_fst))
  have hk : ∀ k ∈ (univ : Finset (Fin K)), γ * δ₀ / 2
      ≤ ∫ z : Smp d, π z.1 * (1 - π z.1) * (1 - 2 * meanProb q T P k z.1) ^ 2 ∂P := by
    intro k _
    have bm := nd_bm_meanProb q T P k
    have bs : BM fun z : Smp d => (1 - 2 * meanProb q T P k z.1) ^ 2 := ((BM.const 1).sub (bm.const_mul 2)).pow 2
    have h1 := nd_sq_gap_ge P bm (nd_bm_initProb q k) (fun z => (nd_prob1_pos _).le) (fun z => nd_prob1_le_one _)
    have h2 := hdev K b d hK hb hd P hP q η₀ hη0 hη1 hq k
    have h3 : δ₀ / 2 ≤ ∫ z : Smp d, (1 - 2 * meanProb q T P k z.1) ^ 2 ∂P := by
      have := hinit k
      linarith
    calc γ * δ₀ / 2 = γ * (δ₀ / 2) := by ring
      _ ≤ γ * ∫ z : Smp d, (1 - 2 * meanProb q T P k z.1) ^ 2 ∂P := mul_le_mul_of_nonneg_left h3 hγ
      _ = ∫ z : Smp d, γ * (1 - 2 * meanProb q T P k z.1) ^ 2 ∂P := (integral_const_mul _ _).symm
      _ ≤ _ := by
        refine integral_mono_ae (bs.const_mul γ).integrable (bn.mul bs).integrable ?_
        filter_upwards [hγπ] with z hz
        exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  calc γ * δ₀ / 2 * K = ∑ _k : Fin K, γ * δ₀ / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum hk

end CVNet
