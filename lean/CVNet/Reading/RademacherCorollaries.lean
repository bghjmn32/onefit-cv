import CVNet.Reading.Rademacher
import CVNet.Reading.TanhGD
import CVNet.Reading.TanhHistory
import CVNet.Width.FromL1
/-! # One sign per source: random seeds and `tanh` networks -/

open MeasureTheory Finset

namespace CVNet
universe u v

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- `Ĉ_h^ξ = b²/(h² n) ∑_{k≠l} ∑_{i∈A_k} (∑_{j∈A_l} ξ_j Δ̇_ij)(∑_{j∈A_l} ξ_j Δ̇_ji)` with one
sign `ξ_j = sg (ξ (l, j))` per source, shared by all fold pairs. -/
noncomputable def GDSpec.ChatFoldRad (S : GDSpec Z Θ E K b) (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b))
    (ξ : Pt K b → Bool) : ℝ :=
  (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else
    ∑ i ∈ a k, (∑ j ∈ a l, sg (ξ (l, j)) * S.dcen T x a (k, i) (l, j))
      * (∑ j ∈ a l, sg (ξ (l, j)) * S.dcen T x a (l, j) (k, i))

end

/-- The same theorem for the class `Inst κ` of momentum gradient descent, with one sign per
source: the constants, the instances and the two conclusions of `trace_reading_fold`. -/
theorem trace_reading_fold_rad (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
      srcMean h (fun a => ∫ x, |I.S.ChatFold κ.T h x a - I.cv.Cn I.P| ∂I.law)
          + srcMean h (fun a => signMean fun ξ => ∫ x, |I.S.ChatFoldRad κ.T h x a ξ - I.cv.Cn I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ∧
      srcMean h (fun a => signMean fun ξ => ∫ x, |I.cv.Dhat x + I.S.ChatFoldRad κ.T h x a ξ - I.cv.s2 I.P| ∂I.law)
        ≤ C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ (I : Inst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
        σ ^ 2 ≤ I.cv.s2 I.P →
          |srcMean h (fun a => signMean fun ξ => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.S.ChatFoldRad κ.T h x a ξ)}) - (1 - α)|
            ≤ η) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, _, hC⟩ := Reading.readOne_inst.{u} κ hε
    exact ⟨C, fun I h hh hb => ⟨(hC I h hh hb).chat, (hC I h hh hb).var⟩⟩
  · obtain ⟨N, hN⟩ := Reading.covOne_inst.{u} κ hσ hz hτ hη
    exact ⟨N, fun I h hb h1 h2 hs => (hN I h hb h1 h2 hs).sign⟩

/-- The ratio of widths for the class `Inst κ`: for `b ≥ N`, `b^τ ≤ h ≤ b^{1-τ}` and `s² ≥ σ²`,
`E|√(max(D̂ + Ĉ_h^ξ, 0))/√s² - 1| ≤ η`, with one sign per source. -/
theorem trace_reading_fold_rad_width (κ : Const) {σ : ℝ} (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P →
        srcMean h (fun a => signMean fun ξ =>
          ∫ x, |√(max (I.cv.Dhat x + I.S.ChatFoldRad κ.T h x a ξ) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η := by
  obtain ⟨C, hC0, hC⟩ := Reading.readOne_inst.{u} κ (ε := τ / 4) (by positivity)
  obtain ⟨N, hN⟩ := Reading.rate_small.{u} κ (C := 2 * C) (δ := η * σ ^ 2) (by positivity) hτ (by positivity)
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  obtain ⟨hh, hhb, hr⟩ := hN I h hb h1 h2
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hn : 0 < I.n := I.n_pos
  have hvar := (hC I h hh hhb).var
  have hrate : C * I.n ^ (τ / 4) * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) ≤ η * σ ^ 2 := by
    refine le_trans ?_ hr
    calc _ ≤ C * I.n ^ (τ / 4) * (2 * (√((h : ℝ) / I.b) + 1 / √(h : ℝ))) :=
          mul_le_mul_of_nonneg_left (Reading.rate_le_base I hh hhb) (by positivity)
      _ = _ := by ring
  calc _ ≤ srcMean h (fun a => signMean fun ξ =>
        (∫ x, |I.cv.Dhat x + I.S.ChatFoldRad κ.T h x a ξ - I.cv.s2 I.P| ∂I.law) / σ ^ 2) := by
        refine dsg_srcMean_mono fun a ha => dsg_signMean_mono fun ξ => ?_
        have hV : Integrable (fun x => I.cv.Dhat x + I.S.ChatFoldRad κ.T h x a ξ) I.law :=
          Reading.integrable_VtrFoldSign I hh hhb ha fun _ => ξ
        exact (wid_width_of_L1_max hV (hσ2.trans_le hs)).trans
          (div_le_div_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _) hσ2 hs)
    _ = srcMean h (fun a => signMean fun ξ =>
        ∫ x, |I.cv.Dhat x + I.S.ChatFoldRad κ.T h x a ξ - I.cv.s2 I.P| ∂I.law) / σ ^ 2 := by
        simp only [dsg_signMean_div_const]
        rw [dsg_srcMean_div_const]
    _ ≤ η := by
        rw [div_le_iff₀ hσ2]
        exact hvar.trans hrate

/-- The ratio of widths for the linear-history training rule and the estimator `Ĉ_h^ξ` of the
paper, under the same conditions. -/
theorem trace_reading_history_rad_width (κ : Const) {σ : ℝ} (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : LInst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P →
        srcMean h (fun a => signMean fun ξ =>
          ∫ x, |√(max (I.cv.Dhat x + I.ChatRad h a ξ x) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ η := by
  obtain ⟨N, hN⟩ := trace_reading_fold_rad_width.{u} κ.hist.multi hσ hτ hη
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  have h3 := hN I.toMInst.toInst h hb h1 h2 (by rw [MInst.toInst_cv, LInst.toMInst_cv]; exact hs)
  have h4 : srcMean h (fun a => signMean fun ξ => ∫ x, |√(max (I.toMInst.toInst.cv.Dhat x
      + chatSignOf h a (fun _ => ξ) (I.toMInst.toInst.S.dfold κ.hist.multi.T x a)) 0)
        / √(I.toMInst.toInst.cv.s2 I.P) - 1| ∂I.law) ≤ η := h3
  rw [MInst.toInst_cv, MInst.toInst_dfold, LInst.toMInst_cv, LInst.toMInst_dfold] at h4
  exact h4

theorem Reading.seed_average {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {f g : 𝒰 → ℝ} {p η s : ℝ}
    (hη : 0 ≤ η) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hf0 : ∀ w, 0 ≤ f w) (hf1 : ∀ w, f w ≤ 1) (hm : AEStronglyMeasurable f ν)
    (H : ∀ w, s ≤ g w → |f w - p| ≤ η) : |∫ w, f w ∂ν - p| ≤ η + ν.real {w | g w < s} := by
  obtain ⟨B, hB⟩ : ∃ B : Set 𝒰, B = toMeasurable ν {w | g w < s} := ⟨_, rfl⟩
  have hBm : MeasurableSet B := by rw [hB]; exact measurableSet_toMeasurable _ _
  have hBν : ν.real B = ν.real {w | g w < s} := by rw [hB]; unfold Measure.real; rw [measure_toMeasurable]
  have hpt : ∀ w, |f w - p| ≤ η + B.indicator (fun _ => (1 : ℝ)) w := by
    intro w
    by_cases hw : w ∈ B
    · rw [Set.indicator_of_mem hw, abs_le]
      have h3 := hf0 w
      have h4 := hf1 w
      constructor <;> linarith
    · rw [Set.indicator_of_notMem hw, add_zero]
      exact H w (not_lt.1 fun h4 => hw (by rw [hB]; exact subset_toMeasurable _ _ h4))
  have hfi : Integrable f ν := by
    refine (integrable_const (1 : ℝ)).mono' hm (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (hf0 w)]
    exact hf1 w
  have e1 : ∫ w, f w ∂ν - p = ∫ w, (f w - p) ∂ν := by
    rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul]
  have hind : Integrable (B.indicator fun _ => (1 : ℝ)) ν := (integrable_const _).indicator hBm
  have e2 : ∫ w, (η + B.indicator (fun _ => (1 : ℝ)) w) ∂ν = η + ν.real B := by
    rw [integral_add (integrable_const _) hind, integral_const, probReal_univ, one_smul, integral_indicator hBm]
    simp
  rw [e1, ← hBν]
  exact abs_integral_le_integral_abs.trans ((integral_mono (hfi.sub (integrable_const _)).abs
    ((integrable_const _).add hind) hpt).trans_eq e2)

namespace LInst
variable {κ : Const} (I : LInst.{u} κ)

/-- Left-hand side of the main reading theorem given `U`, with one sign per source: `E|Ĉ_h -
C_n(U)| + E|Ĉ_h^ξ - C_n(U)|`. -/
noncomputable def readErrRad (h : ℕ) : ℝ :=
  srcMean h (fun a => ∫ x, |I.Chat h a x - I.cv.Cn I.P| ∂I.law)
    + srcMean h (fun a => signMean fun ξ => ∫ x, |I.ChatRad h a ξ x - I.cv.Cn I.P| ∂I.law)

/-- `P(R̄ ∈ R̂ ± z √(max(D̂ + Ĉ_h^ξ, 0)/n))` given `U`, with one sign per source, averaged over
the sample, the sources and the signs. -/
noncomputable def covRad (h : ℕ) (z : ℝ) : ℝ :=
  srcMean h (fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
    (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.ChatRad h a ξ x) 0 / I.n))
    (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.ChatRad h a ξ x) 0 / I.n))})

theorem covRad_nonneg (h : ℕ) (z : ℝ) : 0 ≤ I.covRad h z :=
  dsg_srcMean_nonneg fun _ _ => dsg_signMean_nonneg fun _ => measureReal_nonneg

theorem covRad_le_one (h : ℕ) (z : ℝ) : I.covRad h z ≤ 1 :=
  dsg_srcMean_le_const zero_le_one fun _ _ => dsg_signMean_le_const fun _ => measureReal_le_one

end LInst

theorem trace_reading_history_rad_seed (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (I : 𝒰 → LInst.{u} κ) (b h : ℕ), (∀ w, (I w).b = b) → 1 ≤ h → h ≤ b →
        ∫ w, (I w).readErrRad h ∂ν
          ≤ C * ((κ.K : ℝ) * b) ^ ε * ((h : ℝ) / ((κ.K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((κ.K : ℝ) * b))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (I : 𝒰 → LInst.{u} κ) (b h : ℕ),
        (∀ w, (I w).b = b) → N ≤ b → (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
          AEStronglyMeasurable (fun w => (I w).covRad h z) ν →
            |∫ w, (I w).covRad h z ∂ν - (1 - α)| ≤ η + ν.real {w | (I w).cv.s2 (I w).P < σ ^ 2}) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := Reading.readOne_linst.{u} κ hε
    refine ⟨C, fun ν _ I b h hI hh hb => ?_⟩
    have h1 : ∀ w, (I w).readErrRad h
        ≤ C * ((κ.K : ℝ) * b) ^ ε * ((h : ℝ) / ((κ.K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((κ.K : ℝ) * b)) := by
      intro w
      have h2 := (hC (I w) h hh (by rw [hI w]; exact hb)).chat
      have h3 : (I w).n = (κ.K : ℝ) * b := by unfold LInst.n; rw [hI w]
      rw [h3] at h2
      exact h2
    by_cases hint : Integrable (fun w => (I w).readErrRad h) ν
    · refine (integral_mono hint (integrable_const _) h1).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    · rw [integral_undef hint]
      positivity
  · obtain ⟨N, hN⟩ := trace_reading_history_rad_Icc.{u} κ hσ hz hτ hη
    refine ⟨N, fun {𝒰} _ ν _ I b h hI hNb h1 h2 hm => ?_⟩
    have hα0 : 0 ≤ 1 - α := by rw [← hz.2]; exact measureReal_nonneg
    have hα1 : 1 - α ≤ 1 := by rw [← hz.2]; exact measureReal_le_one
    exact Reading.seed_average ν hη.le hα0 hα1 (fun w => (I w).covRad_nonneg h z) (fun w => (I w).covRad_le_one h z) hm
      fun w hw => hN (I w) h (by rw [hI w]; exact hNb) (by rw [hI w]; exact h1) (by rw [hI w]; exact h2) hw

theorem tanh_network_history_rad (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ q : HistHP d m H K b, q.Bdd T A C₀ →
        ∀ h : ℕ, 1 ≤ h → h ≤ b →
          ReadOne ((netHist q).toCV T) P ((netHist q).dfold T) h
            (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
        ∀ q : HistHP d m H K b, q.Bdd T A C₀ → σ ^ 2 ≤ ((netHist q).toCV T).s2 P →
          ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
            CovOne ((netHist q).toCV T) P ((netHist q).dfold T) h z α η) := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := net_hist_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, _, hC⟩ := Reading.readOne_linst.{0} κ hε
    exact ⟨C, fun b d hb hd P _ hP q hq h hh1 hh2 => hC (netHistInst κ hb P q (hyp b d hb hd P hP q hq)) h hh1 hh2⟩
  · obtain ⟨N, hN⟩ := Reading.covOne_linst.{0} κ hσ hz hτ hη
    refine ⟨max N 2, fun b d hb hd P _ hP q hq hs h hh1 hh2 => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN (netHistInst κ hb2 P q (hyp b d hb2 hd P hP q hq)) h ((le_max_left _ _).trans hb) hh1 hh2 hs

theorem tanh_network_fold_gd_rad (T m H : ℕ) (A C₀ C₁ ρ ϱ : ℝ) (hA : 1 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (h0 : 0 < ρ)
    (h1 : ρ < 1) (hϱ : |ϱ| ≤ A) :
    ∃ η₀ r : ℝ, 0 < η₀ ∧ 0 < r ∧ ∀ K : ℕ, 2 ≤ K →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
        ∀ y₀ : EuclideanSpace ℝ (Fin d) → Bool, Measurable y₀ →
          ∀ θ₀ : Par d m H, ‖θ₀ - biasInit d m H (C₀ / 2)‖ ≤ r → ∀ h : ℕ, 1 ≤ h → h ≤ b →
            ReadOne ((netSpec (gdHP (K := K) (b := b) θ₀ ϱ η₀)).toCV T) (gaussTeacher d C₁ y₀ ρ)
              ((netSpec (gdHP (K := K) (b := b) θ₀ ϱ η₀)).dfold T) h
              (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b)))) ∧
      (∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ y₀ : EuclideanSpace ℝ (Fin d) → Bool, Measurable y₀ →
          ∀ θ₀ : Par d m H, ‖θ₀ - biasInit d m H (C₀ / 2)‖ ≤ r →
            ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
              CovOne ((netSpec (gdHP (K := K) (b := b) θ₀ ϱ η₀)).toCV T) (gaussTeacher d C₁ y₀ ρ)
                ((netSpec (gdHP (K := K) (b := b) θ₀ ϱ η₀)).dfold T) h z α η) := by
  obtain ⟨η₀, r, σ, hη₀, hr, hσ, hgd⟩ := tanh_network_nonvacuous_gd T m H A C₀ C₁ ρ ϱ hA hC₀ hC₁ h0 h1 hϱ
  refine ⟨η₀, r, hη₀, hr, fun K hK => ?_⟩
  obtain ⟨κ, hKκ, hTκ, -, hyp⟩ := net_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  refine ⟨fun ε hε => ?_, fun z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, _, hC⟩ := Reading.readOne_inst.{0} κ hε
    refine ⟨C, fun b d hb hd y₀ hy θ₀ hθ₀ h hh1 hh2 => ?_⟩
    obtain ⟨hP, hS, hB, -⟩ := hgd κ.K b d hK (one_le_two.trans hb) hd y₀ hy θ₀ hθ₀
    exact hC (netInst κ hb _ _ (hyp b d hb hd _ hS _ hB)) h hh1 hh2
  · obtain ⟨N, hN⟩ := Reading.covOne_inst.{0} κ hσ hz hτ hη
    refine ⟨max N 2, fun b d hb hd y₀ hy θ₀ hθ₀ h hh1 hh2 => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    obtain ⟨hP, hS, hB, hs⟩ := hgd κ.K b d hK (one_le_two.trans hb2) hd y₀ hy θ₀ hθ₀
    exact hN (netInst κ hb2 _ _ (hyp b d hb2 hd _ hS _ hB)) h ((le_max_left _ _).trans hb) hh1 hh2 hs

end CVNet
