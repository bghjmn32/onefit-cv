import CVNet.Reading.HistoryRefit
/-! # General linear history updates: random initial values, batches and schedules -/

open MeasureTheory Finset

namespace CVNet
universe u v

namespace LInst
variable {κ : Const} (I : LInst.{u} κ)

/-- Left-hand side of the main reading theorem given `U`: `E|Ĉ_h - C_n(U)| + E|Ĉ_h^ξ - C_n(U)|`. -/
noncomputable def readErr (h : ℕ) : ℝ :=
  srcMean h (fun a => ∫ x, |I.Chat h a x - I.cv.Cn I.P| ∂I.law)
    + srcMean h (fun a => pairSignMean fun e => ∫ x, |I.ChatXi h a e x - I.cv.Cn I.P| ∂I.law)

/-- `P(R̄ ∈ R̂ ± z √(max(D̂ + Ĉ_h^ξ, 0)/n))` given `U`, averaged over the sample, the sources and
the signs. -/
noncomputable def covXi (h : ℕ) (z : ℝ) : ℝ :=
  srcMean h (fun a => pairSignMean fun e => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
    (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.ChatXi h a e x) 0 / I.n))
    (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.ChatXi h a e x) 0 / I.n))})

theorem covXi_nonneg (h : ℕ) (z : ℝ) : 0 ≤ I.covXi h z :=
  dsg_srcMean_nonneg fun _ _ => Reading.pairSignMean_nonneg fun _ => measureReal_nonneg

theorem covXi_le_one {h : ℕ} (hb : h ≤ I.b) (z : ℝ) : I.covXi h z ≤ 1 := by
  refine (dsg_srcMean_mono (g := fun _ => 1) fun a _ => ?_).trans_eq (dsg_srcMean_const hb 1)
  exact (Reading.pairSignMean_mono (g := fun _ => 1) fun e => measureReal_le_one).trans_eq (Reading.pairSignMean_const 1)

end LInst

theorem trace_reading_history_seed (κ : Const) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (I : 𝒰 → LInst.{u} κ) (b h : ℕ), 1 ≤ b → (∀ w, (I w).b = b) → 1 ≤ h → h ≤ b →
        ∫ w, (I w).readErr h ∂ν
          ≤ C * ((κ.K : ℝ) * b) ^ ε * ((h : ℝ) / ((κ.K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((κ.K : ℝ) * b))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (I : 𝒰 → LInst.{u} κ) (b h : ℕ),
        (∀ w, (I w).b = b) → N ≤ b → (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) →
          AEStronglyMeasurable (fun w => (I w).covXi h z) ν →
            |∫ w, (I w).covXi h z ∂ν - (1 - α)| ≤ η + ν.real {w | (I w).cv.s2 (I w).P < σ ^ 2}) := by
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := Reading.readErr_linst.{u} κ hε
    refine ⟨C, fun ν _ I b h _ hI hh hb => ?_⟩
    have h1 : ∀ w, (I w).readErr h
        ≤ C * ((κ.K : ℝ) * b) ^ ε * ((h : ℝ) / ((κ.K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((κ.K : ℝ) * b)) := by
      intro w
      have h2 := (hC (I w) h hh (by rw [hI w]; exact hb)).chat
      have h3 : (I w).n = (κ.K : ℝ) * b := by unfold LInst.n; rw [hI w]
      rw [h3] at h2
      exact h2
    have h0 : 0 ≤ C * ((κ.K : ℝ) * b) ^ ε * ((h : ℝ) / ((κ.K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((κ.K : ℝ) * b)) := by
      positivity
    by_cases hint : Integrable (fun w => (I w).readErr h) ν
    · refine (integral_mono hint (integrable_const _) h1).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    · rw [integral_undef hint]
      exact h0
  · obtain ⟨N, hN⟩ := trace_reading_history_Icc.{u} κ hσ hz hτ hη
    refine ⟨max N 1, fun {𝒰} _ ν _ I b h hI hNb h1 h2 hm => ?_⟩
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (le_max_right N 1).trans hNb
    have hhb : h ≤ b := by
      have h3 : (h : ℝ) ≤ b := h2.trans ((Real.rpow_le_rpow_of_exponent_le hb1 (by linarith : 1 - τ ≤ 1)).trans_eq (Real.rpow_one _))
      exact_mod_cast h3
    have hα0 : 0 ≤ 1 - α := by rw [← hz.2]; exact measureReal_nonneg
    have hα1 : 1 - α ≤ 1 := by rw [← hz.2]; exact measureReal_le_one
    obtain ⟨B, hB⟩ : ∃ B : Set 𝒰, B = toMeasurable ν {w | (I w).cv.s2 (I w).P < σ ^ 2} := ⟨_, rfl⟩
    have hBm : MeasurableSet B := by rw [hB]; exact measurableSet_toMeasurable _ _
    have hBν : ν.real B = ν.real {w | (I w).cv.s2 (I w).P < σ ^ 2} := by
      rw [hB]; unfold Measure.real; rw [measure_toMeasurable]
    have hpt : ∀ w, |(I w).covXi h z - (1 - α)| ≤ η + B.indicator (fun _ => (1 : ℝ)) w := by
      intro w
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem hw]
        have h3 := (I w).covXi_nonneg h z
        have h4 := (I w).covXi_le_one (h := h) (by rw [hI w]; exact hhb) z
        rw [abs_le]
        constructor <;> linarith
      · rw [Set.indicator_of_notMem hw, add_zero]
        have h3 : ¬ (I w).cv.s2 (I w).P < σ ^ 2 := fun h4 => hw (by rw [hB]; exact subset_toMeasurable _ _ h4)
        exact (hN (I w) h (by rw [hI w]; exact (le_max_left _ _).trans hNb) (by rw [hI w]; exact h1)
          (by rw [hI w]; exact h2) (not_lt.1 h3)).2.1
    have hfi : Integrable (fun w => (I w).covXi h z) ν := by
      refine (integrable_const (1 : ℝ)).mono' hm (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg ((I w).covXi_nonneg h z)]
      exact (I w).covXi_le_one (by rw [hI w]; exact hhb) z
    have e1 : ∫ w, (I w).covXi h z ∂ν - (1 - α) = ∫ w, ((I w).covXi h z - (1 - α)) ∂ν := by
      rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul]
    have hind : Integrable (B.indicator fun _ => (1 : ℝ)) ν := (integrable_const _).indicator hBm
    have e2 : ∫ w, (η + B.indicator (fun _ => (1 : ℝ)) w) ∂ν = η + ν.real B := by
      rw [integral_add (integrable_const _) hind, integral_const, probReal_univ, one_smul, integral_indicator hBm]
      simp
    rw [e1, ← hBν]
    exact (abs_integral_le_integral_abs).trans ((integral_mono (hfi.sub (integrable_const _)).abs
      ((integrable_const _).add hind) hpt).trans_eq e2)

end CVNet
