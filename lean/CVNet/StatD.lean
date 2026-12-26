import CVNet.TraceDef
import CVNet.Width.DhatError
/-! # Three additions to the statistical part -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

theorem Qd_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ,
    Integrable (fun x : I.Ω => Qform (I.cv.delTable x)) I.law ∧
    ∫ x, |Qform (I.cv.delTable x) - I.cv.Cn I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε) := by
  have hK := κ.two_le_K
  obtain ⟨C₀, hC₀1, hS⟩ := stab_of_training.{u} κ hε
  obtain ⟨C₁, hC₁, hr⟩ := wid_risk_sq.{u} κ hε
  obtain ⟨C₂, hC₂, hQ⟩ := Qdelta_L2.{u} κ.K hK κ.M
  have hC₀ : 0 ≤ C₀ := by linarith
  refine ⟨2 * C₁ + C₀ + (C₂ + 1) / 2 * C₀, by positivity, fun I => ?_⟩
  have hM := (hS I).bdd
  have bQ := I.cv.wid_bm_Qd hM
  refine ⟨bQ.integrable, ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hs0 : 0 < √(I.n) := Real.sqrt_pos.mpr hn
  have hs2 : √(I.n) ^ 2 = I.n := Real.sq_sqrt hn.le
  have h1 : ∫ x, |Qform (I.cv.delTable x) - Qform (I.cv.Delta I.P x)| ∂I.law
      ≤ (2 * (C₁ * I.n ^ ε) + C₀ * I.n ^ ε) / √(I.n) :=
    I.cv.wid_Qd_sub I.P hK I.two_le_b (hS I) (Λ' := C₁ * I.n ^ ε) (hr I)
  have h2 : ∫ x, |Qform (I.cv.Delta I.P x) - I.cv.Cn I.P| ∂I.law ≤ (C₂ + 1) / 2 * (C₀ * I.n ^ ε) / √(I.n) := by
    have h3 : ∫ x, (Qform (I.cv.Delta I.P x) - I.cv.Cn I.P) ^ 2 ∂I.law ≤ C₂ * (C₀ * I.n ^ ε) / I.n :=
      hQ I.b I.Z I.P I.cv (C₀ * I.n ^ ε) I.two_le_b (hS I)
    refine (integral_abs_le_of_sq ((I.cv.bm_QΔ I.P hM).sub (BM.const _)) hs0).trans ?_
    have h4 := mul_le_mul_of_nonneg_left h3 hs0.le
    have e0 : ∀ s n a : ℝ, 0 < s → s ^ 2 = n → s * (C₂ * a / n) = C₂ * (a / s) := by
      intro s n a hs h; rw [← h]; field_simp
    have e := e0 _ _ (C₀ * I.n ^ ε) hs0 hs2
    have h5 : 1 / √(I.n) ≤ C₀ * I.n ^ ε / √(I.n) := div_le_div_of_nonneg_right (hS I).one_le hs0.le
    have e' : (C₂ + 1) / 2 * (C₀ * I.n ^ ε) / √(I.n)
        = (C₂ * (C₀ * I.n ^ ε / √(I.n)) + C₀ * I.n ^ ε / √(I.n)) / 2 := by ring
    rw [e']
    linarith
  have b1 := (bQ.sub (I.cv.bm_QΔ I.P hM)).abs
  have b2 := ((I.cv.bm_QΔ I.P hM).sub (BM.const (I.cv.Cn I.P))).abs
  have h3 := integral_mono (μ := I.law) (bQ.sub (BM.const (I.cv.Cn I.P))).abs.integrable (b1.add b2).integrable
    fun x => abs_sub_le (Qform (I.cv.delTable x)) (Qform (I.cv.Delta I.P x)) (I.cv.Cn I.P)
  rw [integral_add b1.integrable b2.integrable] at h3
  refine h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [← wid_rate I (2 * C₁ + C₀ + (C₂ + 1) / 2 * C₀) ε]
  change _ = _ / √(I.n)
  ring

theorem Dhat_L1 (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Inst.{u} κ,
    Integrable (fun x : I.Ω => I.cv.Dhat x) I.law ∧
    ∫ x, |I.cv.Dhat x - I.cv.Dn I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε) := by
  obtain ⟨C₀, hC₀1, hS⟩ := stab_of_training.{u} κ hε
  obtain ⟨C₁, hC₁, hD⟩ := wid_dhat_gen.{u} κ.K κ.two_le_K κ.M
  have hC₀ : 0 ≤ C₀ := by linarith
  refine ⟨C₁ * C₀, by positivity, fun I => ⟨(I.cv.bm_Dhat (hS I).bdd).integrable, ?_⟩⟩
  refine (hD I.b I.Z I.P I.cv (C₀ * I.n ^ ε) I.two_le_b (hS I)).trans (le_of_eq ?_)
  rw [← mul_assoc]
  exact wid_rate I (C₁ * C₀) ε

theorem cover_of_L1 (K : ℕ) (hK : 2 ≤ K) (M σ : ℝ) (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α)
    (η : ℝ) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (b : ℕ) (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVArray Z K b) (Λ : ℝ), 2 ≤ b → A.Stab P M Λ → σ ^ 2 ≤ A.s2 P → Λ / √((K : ℝ) * b) ≤ δ →
        ∀ V : (Pt K b → Z) → ℝ, Integrable V (sampleLaw K b P) →
          |(sampleLaw K b P).real {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(V x)} - (1 - α)|
            ≤ η + (∫ x, |V x - A.s2 P| ∂sampleLaw K b P) / δ := by
  obtain ⟨hz0, hzα⟩ := hz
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
  have hθσ : 0 < θ * σ ^ 2 := by positivity
  refine ⟨min δ₁ (θ * σ ^ 2), lt_min hδ₁ hθσ, ?_⟩
  intro b Z _ P _ A Λ hb hS hs2 hδ V hVint
  have hF := hclt b Z P A Λ hb hS hs2 (hδ.trans (min_le_left _ _))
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
  set β : ℝ := (∫ x, |V x - A.s2 P| ∂μ) / min δ₁ (θ * σ ^ 2) with hβ
  set Bad : Set (Pt K b → Z) := {x | θ * A.s2 P ≤ |V x - A.s2 P|} with hBad
  have hBadP : μ.real Bad ≤ β := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun x => |V x - A.s2 P|)
      (ae_of_all _ fun x => abs_nonneg _) ((hVint.sub (integrable_const _)).abs) (θ * A.s2 P)
    rw [hβ, le_div_iff₀ (lt_min hδ₁ hθσ)]
    calc μ.real Bad * min δ₁ (θ * σ ^ 2) ≤ μ.real Bad * (θ * A.s2 P) := by
          refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) measureReal_nonneg
          exact mul_le_mul_of_nonneg_left hs2 hθ0.le
      _ = θ * A.s2 P * μ.real Bad := mul_comm _ _
      _ ≤ _ := hmk
  set E : Set (Pt K b → Z) := {x | |W x| ≤ z * √(V x)} with hE
  let F : ℝ → Set (Pt K b → Z) := fun u => {x | W x ≤ u * s}
  have hFm : ∀ u, MeasurableSet (F u) := fun u => measurableSet_le hWm measurable_const
  have hF' : ∀ u, |μ.real (F u) - Φ u| ≤ η / 8 := hF
  have hgood : ∀ x, x ∉ Bad → (1 - θ) * s ≤ √(V x) ∧ √(V x) ≤ (1 + θ) * s := by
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
  change |μ.real E - (1 - α)| ≤ η + β
  rw [hone, abs_le]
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
          have h4 : z * ((1 - θ) * s) ≤ z * √(V x) := mul_le_mul_of_nonneg_left h3 hz0.le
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
        have h4 : z * √(V x) ≤ z * ((1 + θ) * s) := mul_le_mul_of_nonneg_left h3 hz0.le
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
      have h4 : z * √(V x) ≤ z * ((1 + θ) * s) := mul_le_mul_of_nonneg_left h3 hz0.le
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
