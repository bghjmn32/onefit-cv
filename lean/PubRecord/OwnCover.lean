import CVNet.TraceMain
import PolyPrice.ReadSide
import PolyPrice.Attain
/-! # The textbook interval covers where true variance and within-fold variance agree -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

theorem cover_robust {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {η : ℝ} (hη : 0 < η) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ (K : ℕ), 2 ≤ K → ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ (b : ℕ) (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVArray Z K b) (Λ : ℝ), 2 ≤ b → A.Stab P M Λ → σ ^ 2 ≤ A.s2 P → Λ / √((K : ℝ) * b) ≤ δ →
        ∀ V : (Pt K b → Z) → ℝ, Integrable V (sampleLaw K b P) →
          |(sampleLaw K b P).real {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(V x)} - (1 - α)|
            ≤ η + (∫ x, |V x - A.s2 P| ∂sampleLaw K b P) / t₀ := by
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
  have hθσ : 0 < θ * σ ^ 2 := by positivity
  refine ⟨θ * σ ^ 2, hθσ, fun K hK M => ?_⟩
  obtain ⟨δ₁, hδ₁, hclt⟩ := clt_uniform.{u} K hK M σ hσ (η / 8) hη8
  refine ⟨δ₁, hδ₁, ?_⟩
  intro b Z _ P _ A Λ hb hS hs2 hδ V hVint
  have hF := hclt b Z P A Λ hb hS hs2 hδ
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
  set β : ℝ := (∫ x, |V x - A.s2 P| ∂μ) / (θ * σ ^ 2) with hβ
  set Bad : Set (Pt K b → Z) := {x | θ * A.s2 P ≤ |V x - A.s2 P|} with hBad
  have hBadP : μ.real Bad ≤ β := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun x => |V x - A.s2 P|)
      (ae_of_all _ fun x => abs_nonneg _) ((hVint.sub (integrable_const _)).abs) (θ * A.s2 P)
    rw [hβ, le_div_iff₀ hθσ]
    calc μ.real Bad * (θ * σ ^ 2) ≤ μ.real Bad * (θ * A.s2 P) := by
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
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

/-- Probability that the textbook interval `R̂ ± z√(D̂/n)` covers `R̄`; `D̂` is the average
within-fold sample variance, computed from one loss column. -/
noncomputable def ownCover {κ : Const} (I : Inst.{u} κ) (z : ℝ) : ℝ :=
  I.law.real {x | I.cv.Rhat x - z * √(I.cv.Dhat x / I.n) ≤ I.cv.Rbar I.P x ∧ I.cv.Rbar I.P x ≤ I.cv.Rhat x + z * √(I.cv.Dhat x / I.n)}

/-- Probability that a standard normal falls into `[-w, w]`. -/
noncomputable def nrm (w : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Icc (-w) w)

lemma nrm_zq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : nrm (zq (α / 2)) = 1 - α := (isTwoSided_zq h0 h1).2

theorem own_cover_ratio {z : ℝ} (hz : 0 < z) {g : ℝ} (hg : 0 < g) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ κ : Const, ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      |I.cv.s2 I.P - g * I.cv.Dn I.P| ≤ t → |ownCover I z - nrm (z / √g)| ≤ η := by
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  have hz' : IsTwoSided (z / √g) (1 - nrm (z / √g)) := ⟨by positivity, by unfold nrm; ring⟩
  obtain ⟨t₀, ht₀, H⟩ := cover_robust.{u} hσ hz' (half_pos hη)
  have ht1 : 0 < t₀ * (η / 4) := by positivity
  refine ⟨t₀ * (η / 4), ht1, fun κ => ?_⟩
  obtain ⟨δ, hδ, H⟩ := H κ.K κ.two_le_K κ.M
  obtain ⟨C₁, hC₁1, hS⟩ := stab_of_training.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨C₂, hC₂0, hL⟩ := Dhat_L1.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := Pooled.exists_nat_rpow_le C₁ (y := 1 / 4) (by norm_num) hδ
  obtain ⟨N₂, hN₂⟩ := Pooled.exists_nat_rpow_le (g * C₂) (y := 1 / 4) (by norm_num) ht1
  refine ⟨max N₁ N₂, fun I hNb hs hD => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hb1 : (1 : ℝ) ≤ I.b := by exact_mod_cast le_trans one_le_two I.two_le_b
  have hb0 : (0 : ℝ) < I.b := by linarith
  have hbn : (I.b : ℝ) ≤ I.n := by
    have hK : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
    unfold Inst.n; nlinarith
  have hp : I.n ^ (-(1 / 4) : ℝ) ≤ (I.b : ℝ) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos hb0 hbn (by norm_num)
  have hΛ : C₁ * I.n ^ (1 / 4 : ℝ) / √((κ.K : ℝ) * I.b) ≤ δ := by
    refine le_trans ?_ (hN₁ I.b ((le_max_left _ _).trans hNb))
    change C₁ * I.n ^ (1 / 4 : ℝ) / √(I.n) ≤ _
    have e : I.n ^ (1 / 4 : ℝ) / √(I.n) = I.n ^ (-(1 / 4) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn]; norm_num
    rw [mul_div_assoc, e]
    exact mul_le_mul_of_nonneg_left hp (by linarith)
  obtain ⟨hi, hd⟩ := hL I
  have hd2 : g * ∫ x, |I.cv.Dhat x - I.cv.Dn I.P| ∂I.law ≤ t₀ * (η / 4) := by
    refine (mul_le_mul_of_nonneg_left hd hg.le).trans (le_trans ?_ (hN₂ I.b ((le_max_right _ _).trans hNb)))
    have e : (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) := by norm_num
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hi' : Integrable (fun x => g * I.cv.Dhat x) I.law := hi.const_mul g
  have i1 : Integrable (fun x => g * |I.cv.Dhat x - I.cv.Dn I.P|) I.law := ((hi.sub (integrable_const _)).abs).const_mul g
  have i2 : Integrable (fun x => |g * I.cv.Dhat x - I.cv.s2 I.P|) I.law := (hi'.sub (integrable_const _)).abs
  have hd3 : ∫ x, |g * I.cv.Dhat x - I.cv.s2 I.P| ∂I.law ≤ t₀ * (η / 2) := by
    have h2 : ∫ x, |g * I.cv.Dhat x - I.cv.s2 I.P| ∂I.law ≤ ∫ x, (g * |I.cv.Dhat x - I.cv.Dn I.P| + t₀ * (η / 4)) ∂I.law := by
      refine integral_mono i2 (i1.add (integrable_const _)) fun x => ?_
      have h3 := abs_sub_le (g * I.cv.Dhat x) (g * I.cv.Dn I.P) (I.cv.s2 I.P)
      rw [abs_sub_comm (g * I.cv.Dn I.P), ← mul_sub, abs_mul, abs_of_pos hg] at h3
      show |g * I.cv.Dhat x - I.cv.s2 I.P| ≤ g * |I.cv.Dhat x - I.cv.Dn I.P| + t₀ * (η / 4)
      linarith
    rw [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul, integral_const_mul] at h2
    linarith
  have h := H I.b I.Z I.P I.cv (C₁ * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hS I) hs hΛ (fun x => g * I.cv.Dhat x) hi'
  have e : ownCover I z = (sampleLaw κ.K I.b I.P).real
      {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z / √g * √(g * I.cv.Dhat x)} := by
    unfold ownCover
    refine congrArg I.law.real (Set.ext fun x => ?_)
    have h6 : z / √g * √(g * I.cv.Dhat x) = z * √(I.cv.Dhat x) := by
      rw [Real.sqrt_mul hg.le]; field_simp
    show _ ↔ |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z / √g * √(g * I.cv.Dhat x)
    rw [h6]
    exact cover_iff hn z (I.cv.Dhat x) (I.cv.Rhat x) (I.cv.Rbar I.P x)
  rw [sub_sub_cancel] at h
  rw [e]
  refine h.trans ?_
  have h4 : (∫ x, |g * I.cv.Dhat x - I.cv.s2 I.P| ∂I.law) / t₀ ≤ η / 2 := by
    rw [div_le_iff₀ ht₀]; linarith
  have h5 : (∫ x, |g * I.cv.Dhat x - I.cv.s2 I.P| ∂sampleLaw κ.K I.b I.P) / t₀ ≤ η / 2 := h4
  linarith

theorem own_cover {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ κ : Const, ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      |I.cv.s2 I.P - I.cv.Dn I.P| ≤ t → |ownCover I (zq (α / 2)) - (1 - α)| ≤ η := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, H⟩ := own_cover_ratio.{u} hz one_pos hσ hη
  refine ⟨t, ht, fun κ => ?_⟩
  obtain ⟨N, hN⟩ := H κ
  refine ⟨N, fun I hb hs hD => ?_⟩
  have h := hN I hb hs (by rw [one_mul]; exact hD)
  rwa [Real.sqrt_one, div_one, nrm_zq h0 h1] at h

lemma nrm_lt {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {g : ℝ} (hg : 1 < g) : nrm (zq (α / 2) / √g) < 1 - α := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hs : 1 < √g := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hw : zq (α / 2) / √g < zq (α / 2) := div_lt_self hz hs
  have hw0 : 0 < zq (α / 2) / √g := by positivity
  rw [← nrm_zq h0 h1]
  have e : ∀ w : ℝ, 0 < w → nrm w = Phi w - Phi (-w) := fun w hw => (NormalApprox.gauss_Icc hw)
  rw [e _ hw0, e _ hz, Phi_neg, Phi_neg]
  have := Phi_strictMono hw
  linarith

end PubRecord
