import CVNet.Reading.TanhHistory
import CVNet.Reading.HistoryGD
/-! # General linear history updates: the estimate with deletion and retraining -/

open MeasureTheory Finset

namespace CVNet
universe u

theorem multistep_history (κ : Const) :
    (∀ I : LInst.{u} κ, I.cv.s2 I.P = I.cv.Dn I.P + I.cv.Cn I.P ∧ I.cv.s2 I.P ≤ κ.K * I.cv.Dn I.P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ I : LInst.{u} κ,
      ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε)) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : LInst.{u} κ,
      N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
        |I.law.real {x | I.cv.Rbar I.P x ∈ I.cv.ci z x} - (1 - α)| ≤ η) := by
  obtain ⟨h1, h2, h3⟩ := linear_multistep_network.{u} κ.hist
  refine ⟨fun I => ?_, fun ε hε => ?_, fun σ hσ z α hz η hη => ?_⟩
  · have h := h1 I.toMInst
    rw [I.toMInst_cv] at h
    exact h
  · obtain ⟨C, hC⟩ := h2 ε hε
    refine ⟨C, fun I => ?_⟩
    have h := hC I.toMInst
    rw [I.toMInst_cv] at h
    exact h
  · obtain ⟨N, hN⟩ := h3 σ hσ z α hz η hη
    refine ⟨N, fun I hb hs => ?_⟩
    have h := hN I.toMInst hb (by rw [I.toMInst_cv]; exact hs)
    rw [I.toMInst_cv] at h
    exact h

theorem tanh_network_history_refit (K T m H : ℕ) (hK : 2 ≤ K) (A C₀ C₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ q : HistHP d m H K b, q.Bdd T A C₀ →
        ∫ x, |((netHist q).toCV T).Vhat x - ((netHist q).toCV T).s2 P| ∂sampleLaw K b P
          ≤ C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
    (∀ σ : ℝ, 0 < σ → ∀ z α : ℝ, IsTwoSided z α → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (b d : ℕ), N ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
        ∀ q : HistHP d m H K b, q.Bdd T A C₀ → σ ^ 2 ≤ ((netHist q).toCV T).s2 P →
          |(sampleLaw K b P).real {x | ((netHist q).toCV T).Rbar P x ∈ ((netHist q).toCV T).ci z x} - (1 - α)| ≤ η) := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := net_hist_inst K T m H hK A C₀ C₁ hC₀ hC₁
  subst hKκ
  subst hTκ
  obtain ⟨-, h2, h3⟩ := multistep_history.{0} κ
  refine ⟨fun ε hε => ?_, fun σ hσ z α hz η hη => ?_⟩
  · obtain ⟨C, hC⟩ := h2 ε hε
    exact ⟨C, fun b d hb hd P _ hP q hq => hC (netHistInst κ hb P q (hyp b d hb hd P hP q hq))⟩
  · obtain ⟨N, hN⟩ := h3 σ hσ z α hz η hη
    refine ⟨max N 2, fun b d hb hd P _ hP q hq hs => ?_⟩
    have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
    exact hN (netHistInst κ hb2 P q (hyp b d hb2 hd P hP q hq)) ((le_max_left _ _).trans hb) hs

theorem abs_le_iff_mem_Icc {n r s V z : ℝ} (hn : 0 < n) :
    |√n * (r - s)| ≤ z * √V ↔ s ∈ Set.Icc (r - z * √(max V 0 / n)) (r + z * √(max V 0 / n)) := by
  have hs : 0 < √n := Real.sqrt_pos.mpr hn
  have hmax : √(max V 0) = √V := by
    rcases le_total V 0 with h | h
    · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
    · rw [max_eq_left h]
  have hr : √(max V 0 / n) = √V / √n := by rw [Real.sqrt_div (le_max_right _ _), hmax]
  have h1 : |√n * (r - s)| ≤ z * √V ↔ |r - s| ≤ z * (√V / √n) := by
    rw [abs_mul, abs_of_pos hs, ← mul_div_assoc, le_div_iff₀ hs, mul_comm]
  rw [h1, hr, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h2, h3⟩; constructor <;> linarith
  · rintro ⟨h2, h3⟩; constructor <;> linarith

theorem trace_reading_history_Icc (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ)
    {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (I : LInst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h →
      (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
        |srcMean h (fun a => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
            (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.Chat h a x) 0 / I.n))
            (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.Chat h a x) 0 / I.n))}) - (1 - α)| ≤ η ∧
        |srcMean h (fun a => pairSignMean fun e => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
            (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.ChatXi h a e x) 0 / I.n))
            (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.ChatXi h a e x) 0 / I.n))}) - (1 - α)| ≤ η ∧
        |srcMean h (fun a => pairSignMean fun e => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
            (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.ChatXiOnce h a e x) 0 / I.n))
            (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.ChatXiOnce h a e x) 0 / I.n))}) - (1 - α)| ≤ η := by
  obtain ⟨N, hN⟩ := (trace_reading_history.{u} κ).2 σ hσ z α hz τ hτ η hη
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  have hn : 0 < I.n := by
    have h3 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
    have h4 : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
    show (0 : ℝ) < (κ.K : ℝ) * I.b
    nlinarith
  have h5 := hN I h hb h1 h2 hs
  simp only [abs_le_iff_mem_Icc hn] at h5
  exact h5

end CVNet
