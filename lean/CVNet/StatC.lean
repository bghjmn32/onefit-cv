import CVNet.StatBase
import CVNet.StatV
import CVNet.NormalApprox.Coupling
import CVNet.NormalApprox.Conditional
/-! # Normal approximation and coverage -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

lemma NormalApprox.gauss_Icc {z : ℝ} (hz : 0 < z) : (gaussianReal 0 1).real (Set.Icc (-z) z)
    = (gaussianReal 0 1).real (Set.Iic z) - (gaussianReal 0 1).real (Set.Iic (-z)) := by
  have h1 : Set.Iic z = Set.Iio (-z) ∪ Set.Icc (-z) z := by
    ext y; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    constructor
    · intro h
      by_cases h2 : y < -z
      · exact Or.inl h2
      · exact Or.inr ⟨not_lt.mp h2, h⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have h2 : Disjoint (Set.Iio (-z)) (Set.Icc (-z) z) := by
    rw [Set.disjoint_left]; intro y hy hy'; exact absurd hy'.1 (not_le.mpr hy)
  have h3 : (gaussianReal 0 1).real (Set.Iic (-z)) = (gaussianReal 0 1).real (Set.Iio (-z)) := by
    have h4 : Set.Iic (-z) = Set.Iio (-z) ∪ {-z} := by
      ext y; simp [le_iff_lt_or_eq]
    have h5 : Disjoint (Set.Iio (-z)) {-z} := by simp
    rw [h4, measureReal_union h5 (measurableSet_singleton _)]
    have h6 : (gaussianReal 0 1).real {-z} = 0 := by
      rw [measureReal_def, NormalApprox.gauss_singleton]; rfl
    rw [h6, add_zero]
  rw [h3, h1, measureReal_union h2 measurableSet_Icc]; ring

theorem clt_uniform (K : ℕ) (hK : 2 ≤ K) (M σ : ℝ) (hσ : 0 < σ) (η : ℝ) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (b : ℕ) (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVArray Z K b) (Λ : ℝ), 2 ≤ b → A.Stab P M Λ → σ ^ 2 ≤ A.s2 P → Λ / √((K : ℝ) * b) ≤ δ →
        ∀ u : ℝ, |(sampleLaw K b P).real {x | √((K : ℝ) * b) * (A.Rhat x - A.Rbar P x) ≤ u * √(A.s2 P)}
          - (gaussianReal 0 1).real (Set.Iic u)| ≤ η := by
  obtain ⟨C, hC0, hC⟩ := NormalApprox.Lam_L2.{u} K hK M
  set D : ℝ := 4 * |M| * (4 * M ^ 2 + K) with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨δ, hδ0, hδ⟩ := NormalApprox.cdf_close_of_charFun η hη
    (fun t => 2 * (t ^ 2 * ((C + 1) / 2 / σ ^ 2) + |t| ^ 3 * (D / σ ^ 3)))
  refine ⟨δ, hδ0, ?_⟩
  intro b Z _ P _ A Λ hb hS hs2 hΛδ u
  have hn := NormalApprox.npos hK hb
  have hΛ1 := hS.one_le
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hM0 : 0 ≤ M := NormalApprox.M_nonneg A P hK hS
  have hs2pos : 0 < A.s2 P := lt_of_lt_of_le (by positivity) hs2
  set μ := sampleLaw K b P with hμ
  set s := √(A.s2 P) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hs2pos
  have hss : s ^ 2 = A.s2 P := Real.sq_sqrt hs2pos.le
  have hσs : σ ≤ s := Real.le_sqrt_of_sq_le hs2
  set rn := √((K : ℝ) * b) with hrn
  have hrn0 : 0 < rn := Real.sqrt_pos.mpr hn
  have hrn2 : rn ^ 2 = (K : ℝ) * b := Real.sq_sqrt hn.le
  have bW := NormalApprox.BM_W A P hS.bdd hK hb
  have bL := NormalApprox.BM_Lam A P hS.bdd
  obtain ⟨hWm, B, hWB⟩ := bW
  obtain ⟨hLm, G, hLG⟩ := bL
  -- `E|Λ - s²| ≤ (C+1)/2 · Λ/√n`
  have he : ∫ x, |NormalApprox.Lam A P x - s ^ 2| ∂μ ≤ (C + 1) / 2 * (Λ / rn) := by
    have h1 := NormalApprox.int_abs_le μ ((NormalApprox.BM_Lam A P hS.bdd).sub (NormalApprox.BM.const (s ^ 2))) hrn0
    refine h1.trans ?_
    have h2 := hC b Z P A Λ hb hS
    rw [← hss] at h2
    have h3 : rn * ∫ x, (NormalApprox.Lam A P x - s ^ 2) ^ 2 ∂μ ≤ C * (Λ / rn) := by
      refine (mul_le_mul_of_nonneg_left h2 hrn0.le).trans (le_of_eq ?_)
      rw [← hrn2]; field_simp
    have h4 : 1 / rn ≤ Λ / rn := div_le_div_of_nonneg_right hΛ1 hrn0.le
    linarith
  have hr0 : 0 ≤ 4 * M * (4 * M ^ 2 + K * Λ) / rn := by positivity
  have hrle : 4 * M * (4 * M ^ 2 + K * Λ) / rn ≤ D * (Λ / rn) := by
    have h1 : 4 * M * (4 * M ^ 2 + K * Λ) ≤ D * Λ := by
      rw [hD, abs_of_nonneg hM0]
      have h2 : 4 * M ^ 2 ≤ 4 * M ^ 2 * Λ := le_mul_of_one_le_right (by positivity) hΛ1
      calc 4 * M * (4 * M ^ 2 + K * Λ) ≤ 4 * M * (4 * M ^ 2 * Λ + K * Λ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hrn0.le
  have hmeas : Measurable fun x => NormalApprox.W A P x / s := hWm.div_const s
  have hfin := hδ (μ.map fun x => NormalApprox.W A P x / s) ((Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance) ?_ u
  · rw [map_measureReal_apply hmeas measurableSet_Iic] at hfin
    have hset : (fun x => NormalApprox.W A P x / s) ⁻¹' Set.Iic u
        = {x | rn * (A.Rhat x - A.Rbar P x) ≤ u * s} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      rw [div_le_iff₀ hs0]; rfl
    rw [hset] at hfin
    exact hfin
  · intro t
    have h1 := NormalApprox.charFun_bound μ hWm hWB hLm hLG hs0 hr0 (NormalApprox.stein A P hK hb hS) he t
    refine h1.trans ?_
    have hρ0 : 0 ≤ Λ / rn := by positivity
    have h2 : (C + 1) / 2 * (Λ / rn) / s ^ 2 ≤ (C + 1) / 2 / σ ^ 2 * (Λ / rn) := by
      have h4 : (C + 1) / 2 * (Λ / rn) / s ^ 2 ≤ (C + 1) / 2 * (Λ / rn) / σ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hσ.le hσs 2)
      refine h4.trans (le_of_eq ?_); ring
    have h3 : 4 * M * (4 * M ^ 2 + K * Λ) / rn / s ^ 3 ≤ D / σ ^ 3 * (Λ / rn) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) hrle (by positivity) (pow_le_pow_left₀ hσ.le hσs 3)
    calc 2 * (t ^ 2 * ((C + 1) / 2 * (Λ / rn) / s ^ 2)
          + |t| ^ 3 * (4 * M * (4 * M ^ 2 + K * Λ) / rn / s ^ 3))
        ≤ 2 * (t ^ 2 * ((C + 1) / 2 / σ ^ 2 * (Λ / rn)) + |t| ^ 3 * (D / σ ^ 3 * (Λ / rn))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
          · exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          · exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (Λ / rn) * (2 * (t ^ 2 * ((C + 1) / 2 / σ ^ 2) + |t| ^ 3 * (D / σ ^ 3))) := by ring
      _ ≤ δ * (2 * (t ^ 2 * ((C + 1) / 2 / σ ^ 2) + |t| ^ 3 * (D / σ ^ 3))) :=
          mul_le_mul_of_nonneg_right hΛδ (by positivity)

theorem cover_uniform (K : ℕ) (hK : 2 ≤ K) (M σ : ℝ) (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α)
    (η : ℝ) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (b : ℕ) (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVArray Z K b) (Λ : ℝ), 2 ≤ b → A.Stab P M Λ → σ ^ 2 ≤ A.s2 P → Λ / √((K : ℝ) * b) ≤ δ →
        |A.cover P z - (1 - α)| ≤ η := by
  obtain ⟨hz0, hzα⟩ := hz
  obtain ⟨C, hC0, hC⟩ := vhat_L1.{u} K hK M
  set Φ : ℝ → ℝ := fun u => (gaussianReal 0 1).real (Set.Iic u) with hΦ
  have hcont : Continuous Φ := NormalApprox.gauss_cdf_continuous
  have hη8 : 0 < η / 8 := by positivity
  obtain ⟨ρ₁, hρ₁, hc1⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := z)) (η / 8) hη8
  obtain ⟨ρ₂, hρ₂, hc2⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := -z)) (η / 8) hη8
  set ρ := min ρ₁ ρ₂ with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ hρ₂
  have hcz : ∀ y, |y - z| < ρ → |Φ y - Φ z| ≤ η / 8 := fun y hy =>
    (hc1 (lt_of_lt_of_le hy (min_le_left _ _))).le
  have hcmz : ∀ y, |y - -z| < ρ → |Φ y - Φ (-z)| ≤ η / 8 := fun y hy =>
    (hc2 (lt_of_lt_of_le hy (min_le_right _ _))).le
  set θ := min (1 / 2) (ρ / (4 * z)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθz : z * θ ≤ ρ / 4 := by
    have h1 : θ ≤ ρ / (4 * z) := min_le_right _ _
    calc z * θ ≤ z * (ρ / (4 * z)) := mul_le_mul_of_nonneg_left h1 hz0.le
      _ = ρ / 4 := by field_simp
  obtain ⟨δ₁, hδ₁, hclt⟩ := clt_uniform.{u} K hK M σ hσ (η / 8) hη8
  refine ⟨min δ₁ (η * θ * σ ^ 2 / (8 * (C + 1))), lt_min hδ₁ (by positivity), ?_⟩
  intro b Z _ P _ A Λ hb hS hs2 hδ
  have hδa := hδ.trans (min_le_left _ _)
  have hδb := hδ.trans (min_le_right _ _)
  have hF := hclt b Z P A Λ hb hS hs2 hδa
  obtain ⟨hVint, hV⟩ := hC b Z P A Λ hb hS
  set μ := sampleLaw K b P with hμ
  set s := √(A.s2 P) with hs
  have hs2pos : 0 < A.s2 P := lt_of_lt_of_le (by positivity) hs2
  have hs0 : 0 < s := Real.sqrt_pos.mpr hs2pos
  have hss : s ^ 2 = A.s2 P := Real.sq_sqrt hs2pos.le
  set W : (Pt K b → Z) → ℝ := fun x => √((K : ℝ) * b) * (A.Rhat x - A.Rbar P x) with hW
  have hWm : Measurable W := by
    have h1 : Measurable A.Rhat :=
      (Finset.measurable_fun_sum _ fun p _ => A.measurable_loss p ∅).div_const _
    have h2 : Measurable (A.Rbar P) :=
      (Finset.measurable_fun_sum _ fun k _ => A.measurable_risk P k ∅).div_const _
    exact (h1.sub h2).const_mul _
  set Bad : Set (Pt K b → Z) := {x | θ * A.s2 P ≤ |A.Vhat x - A.s2 P|} with hBad
  have hBadP : μ.real Bad ≤ η / 8 := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun x => |A.Vhat x - A.s2 P|)
      (ae_of_all _ fun x => abs_nonneg _) ((hVint.sub (integrable_const _)).abs) (θ * A.s2 P)
    have h1 : C * Λ / √((K : ℝ) * b) ≤ η * θ * σ ^ 2 / 8 := by
      have h2 : C * Λ / √((K : ℝ) * b) = C * (Λ / √((K : ℝ) * b)) := by ring
      rw [h2]
      calc C * (Λ / √((K : ℝ) * b)) ≤ C * (η * θ * σ ^ 2 / (8 * (C + 1))) :=
            mul_le_mul_of_nonneg_left hδb hC0
        _ ≤ (C + 1) * (η * θ * σ ^ 2 / (8 * (C + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η * θ * σ ^ 2 / 8 := by field_simp
    have h3 : θ * σ ^ 2 * μ.real Bad ≤ η * θ * σ ^ 2 / 8 := by
      calc θ * σ ^ 2 * μ.real Bad ≤ θ * A.s2 P * μ.real Bad :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hθ0.le) measureReal_nonneg
        _ ≤ _ := hmk
        _ ≤ _ := hV
        _ ≤ _ := h1
    have h4 : 0 < θ * σ ^ 2 := by positivity
    have h5 : θ * σ ^ 2 * μ.real Bad ≤ θ * σ ^ 2 * (η / 8) := by
      refine h3.trans (le_of_eq ?_); ring
    exact le_of_mul_le_mul_left h5 h4
  set E : Set (Pt K b → Z) := {x | |W x| ≤ z * √(A.Vhat x)} with hE
  have hcov : A.cover P z = μ.real E := rfl
  let F : ℝ → Set (Pt K b → Z) := fun u => {x | W x ≤ u * s}
  have hFm : ∀ u, MeasurableSet (F u) := fun u => measurableSet_le hWm measurable_const
  have hF' : ∀ u, |μ.real (F u) - Φ u| ≤ η / 8 := hF
  have hgood : ∀ x, x ∉ Bad → (1 - θ) * s ≤ √(A.Vhat x) ∧ √(A.Vhat x) ≤ (1 + θ) * s := by
    intro x hx
    simp only [hBad, Set.mem_ofPred_eq, not_le] at hx
    rw [abs_lt, ← hss] at hx
    constructor
    · refine Real.le_sqrt_of_sq_le ?_
      nlinarith [hx.1, sq_nonneg s, mul_nonneg hθ0.le (sq_nonneg s)]
    · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [hx.2, sq_nonneg s, mul_nonneg hθ0.le (sq_nonneg s), mul_nonneg (sq_nonneg θ) (sq_nonneg s)]
  have hone : 1 - α = Φ z - Φ (-z) := by rw [← hzα]; exact NormalApprox.gauss_Icc hz0
  have hzθ0 : 0 ≤ z * θ := mul_nonneg hz0.le hθ0.le
  rw [hcov, hone, abs_le]
  constructor
  ·
    have hsub : F (z * (1 - θ)) ⊆ F (-(z * (1 - θ))) ∪ (E ∪ Bad) := by
      intro x hx
      by_cases h1 : x ∈ F (-(z * (1 - θ)))
      · exact Or.inl h1
      · refine Or.inr ?_
        by_cases h2 : x ∈ Bad
        · exact Or.inr h2
        · refine Or.inl ?_
          have h3 := (hgood x h2).1
          simp only [F, Set.mem_ofPred_eq, not_le] at h1 hx
          simp only [hE, Set.mem_ofPred_eq]
          have h4 : z * ((1 - θ) * s) ≤ z * √(A.Vhat x) := mul_le_mul_of_nonneg_left h3 hz0.le
          rw [abs_le]
          constructor <;> nlinarith
    have h1 : μ.real (F (z * (1 - θ))) ≤ μ.real (F (-(z * (1 - θ)))) + (μ.real E + μ.real Bad) :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_union_le _ _)))
    have h2 := abs_le.mp (hF' (z * (1 - θ)))
    have h3 := abs_le.mp (hF' (-(z * (1 - θ))))
    have h4 := abs_le.mp (hcz (z * (1 - θ)) (by
      have : z * (1 - θ) - z = -(z * θ) := by ring
      rw [this, abs_neg, abs_of_nonneg hzθ0]; linarith))
    have h5 := abs_le.mp (hcmz (-(z * (1 - θ))) (by
      have : -(z * (1 - θ)) - -z = z * θ := by ring
      rw [this, abs_of_nonneg hzθ0]; linarith))
    linarith [h2.1, h3.2, h4.1, h5.2]
  ·
    set w := -(z * (1 + θ)) - ρ / 4 with hw
    have hsub : (E \ Bad) ∪ F w ⊆ F (z * (1 + θ)) := by
      rintro x (⟨h1, h2⟩ | h1)
      · have h3 := (hgood x h2).2
        simp only [hE, Set.mem_ofPred_eq] at h1
        simp only [F, Set.mem_ofPred_eq]
        have h4 : z * √(A.Vhat x) ≤ z * ((1 + θ) * s) := mul_le_mul_of_nonneg_left h3 hz0.le
        have h5 := (abs_le.mp h1).2
        nlinarith
      · simp only [F, Set.mem_ofPred_eq] at h1 ⊢
        have h6 : w * s ≤ z * (1 + θ) * s := by
          refine mul_le_mul_of_nonneg_right ?_ hs0.le
          have : 0 ≤ z * (1 + θ) := by positivity
          rw [hw]; linarith
        linarith
    have hdisj : Disjoint (E \ Bad) (F w) := by
      rw [Set.disjoint_left]
      rintro x ⟨h1, h2⟩ h7
      have h3 := (hgood x h2).2
      simp only [hE, Set.mem_ofPred_eq] at h1
      simp only [F, Set.mem_ofPred_eq] at h7
      have h4 : z * √(A.Vhat x) ≤ z * ((1 + θ) * s) := mul_le_mul_of_nonneg_left h3 hz0.le
      have h5 := (abs_le.mp h1).1
      have h8 : w * s = -(z * ((1 + θ) * s)) - ρ / 4 * s := by rw [hw]; ring
      have h9 : 0 < ρ / 4 * s := by positivity
      linarith
    have h1 : μ.real (E \ Bad) + μ.real (F w) ≤ μ.real (F (z * (1 + θ))) := by
      rw [← measureReal_union hdisj (hFm w)]
      exact measureReal_mono hsub
    have h1' : μ.real E ≤ μ.real (E \ Bad) + μ.real Bad := by
      refine (measureReal_mono (?_ : E ⊆ (E \ Bad) ∪ Bad)).trans (measureReal_union_le _ _)
      intro x hx
      by_cases h2 : x ∈ Bad
      · exact Or.inr h2
      · exact Or.inl ⟨hx, h2⟩
    have h2 := abs_le.mp (hF' (z * (1 + θ)))
    have h3 := abs_le.mp (hF' w)
    have h4 := abs_le.mp (hcz (z * (1 + θ)) (by
      have : z * (1 + θ) - z = z * θ := by ring
      rw [this, abs_of_nonneg hzθ0]; linarith))
    have h5 := abs_le.mp (hcmz w (by
      have : w - -z = -(z * θ + ρ / 4) := by rw [hw]; ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]; linarith))
    linarith [h2.2, h3.1, h4.2, h5.1]

end CVNet
