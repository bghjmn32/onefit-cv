import CVNet.Unbounded.Response
import CVNet.Reading.HistoryRefit
import CVNet.Reading.RademacherCorollaries
/-! # Random initial values, batches and schedules -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v

namespace LInstR
variable {κ : ConstP} (I : LInstR.{u} κ)

/-- `E|Ĉ_h - C_n(U)| + E|Ĉ_h^ξ - C_n(U)|` given `U`. -/
noncomputable def readErrRad (h : ℕ) : ℝ :=
  srcMean h (fun a => ∫ x, |chatOf h a (I.S.dfold κ.T x a) - I.cv.Cn I.P| ∂I.law)
    + srcMean h (fun a => signMean fun ξ => ∫ x, |chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a) - I.cv.Cn I.P| ∂I.law)

/-- Coverage `P(R̄ ∈ R̂ ± z √(max(D̂ + Ĉ_h^ξ, 0)/n))` of the interval read from a single training
pass, given `U`, averaged over the sample, the sources and the signs. -/
noncomputable def covRad (h : ℕ) (z : ℝ) : ℝ :=
  srcMean h (fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
    (I.cv.Rhat x - z * √(max (I.cv.Dhat x + chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a)) 0 / I.n))
    (I.cv.Rhat x + z * √(max (I.cv.Dhat x + chatSignOf h a (fun _ => ξ) (I.S.dfold κ.T x a)) 0 / I.n))})

/-- Coverage `P(R̄ ∈ R̂ ± z √(max(V̂, 0)/n))` of the interval with deletion and retraining, given
`U`. -/
noncomputable def covV (z : ℝ) : ℝ := I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
    (I.cv.Rhat x - z * √(max (I.cv.Vhat x) 0 / I.n)) (I.cv.Rhat x + z * √(max (I.cv.Vhat x) 0 / I.n))}

theorem covRad_nonneg (h : ℕ) (z : ℝ) : 0 ≤ I.covRad h z :=
  dsg_srcMean_nonneg fun _ _ => dsg_signMean_nonneg fun _ => measureReal_nonneg

theorem covRad_le_one (h : ℕ) (z : ℝ) : I.covRad h z ≤ 1 :=
  dsg_srcMean_le_const zero_le_one fun _ _ => dsg_signMean_le_const fun _ => measureReal_le_one

end LInstR

theorem trace_reading_history_rad_response_seed (κ : ConstP) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
      (I : 𝒰 → LInstR.{u} κ) (b : ℕ), (∀ w, (I w).b = b) →
        (∫ w, ∫ x, |(I w).cv.Vhat x - (I w).cv.s2 (I w).P| ∂(I w).law ∂ν ≤ C * ((κ.K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
        ∀ h : ℕ, 1 ≤ h → h ≤ b → ∫ w, (I w).readErrRad h ∂ν
          ≤ C * ((κ.K : ℝ) * b) ^ ε * ((h : ℝ) / ((κ.K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((κ.K : ℝ) * b))) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ τ : ℝ, 0 < τ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (I : 𝒰 → LInstR.{u} κ) (b : ℕ),
        (∀ w, (I w).b = b) → N ≤ b →
          (AEStronglyMeasurable (fun w => (I w).covV z) ν →
            |∫ w, (I w).covV z ∂ν - (1 - α)| ≤ η + ν.real {w | (I w).cv.s2 (I w).P < σ ^ 2}) ∧
          ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) → AEStronglyMeasurable (fun w => (I w).covRad h z) ν →
            |∫ w, (I w).covRad h z ∂ν - (1 - α)| ≤ η + ν.real {w | (I w).cv.s2 (I w).P < σ ^ 2}) := by
  obtain ⟨H1, H2⟩ := trace_reading_history_rad_response.{u} κ
  have avg : ∀ {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {f : 𝒰 → ℝ} {c : ℝ}, 0 ≤ c → (∀ w, f w ≤ c) →
      ∫ w, f w ∂ν ≤ c := fun {𝒰} _ ν _ {f} {c} hc hf => by
    by_cases hint : Integrable f ν
    · refine (integral_mono hint (integrable_const _) hf).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    · rw [integral_undef hint]; exact hc
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz τ hτ η hη => ?_⟩
  · obtain ⟨C, hC0, hC⟩ := H1 ε hε
    refine ⟨C, hC0, fun ν _ I b hI => ?_⟩
    have hn : ∀ w, (I w).n = (κ.K : ℝ) * b := fun w => by unfold LInstR.n; rw [hI w]
    refine ⟨avg ν (by positivity) fun w => ?_, fun h hh hb => avg ν (by positivity) fun w => ?_⟩
    · have h1 := (hC (I w)).1.2
      rwa [hn] at h1
    · have h1 := ((hC (I w)).2 h hh (by rw [hI w]; exact hb)).chat
      rwa [hn] at h1
  · obtain ⟨N, hN⟩ := H2 σ hσ z α hz τ hτ η hη
    refine ⟨N, fun {𝒰} _ ν _ I b hI hNb => ?_⟩
    have hα0 : 0 ≤ 1 - α := by rw [← hz.2]; exact measureReal_nonneg
    have hα1 : 1 - α ≤ 1 := by rw [← hz.2]; exact measureReal_le_one
    refine ⟨fun hm => ?_, fun h h1 h2 hm => ?_⟩
    · exact Reading.seed_average ν hη.le hα0 hα1 (fun w => measureReal_nonneg) (fun w => measureReal_le_one) hm
        fun w hw => (hN (I w) (by rw [hI w]; exact hNb) hw).cover
    · refine Reading.seed_average ν hη.le hα0 hα1 (fun w => (I w).covRad_nonneg h z) (fun w => (I w).covRad_le_one h z) hm fun w hw => ?_
      have h3 := ((hN (I w) (by rw [hI w]; exact hNb) hw).read h (by rw [hI w]; exact h1) (by rw [hI w]; exact h2)).1.sign
      have hn : 0 < (κ.K : ℝ) * (I w).b := (I w).n_pos
      simp only [abs_le_iff_mem_Icc hn] at h3
      exact h3

end CVNet
