import CVNet.Reading.MultistepTangent
/-! # Reading theorems in terms of procedure, sample law and table -/

open MeasureTheory Finset

namespace CVNet
universe u

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- A table of readings: an `n × n` table `(Δ̃_ij)` for every sample and every source design. -/
abbrev ReadTab (Z : Type*) (K b : ℕ) := (Pt K b → Z) → (Fin K → Finset (Fin b)) → Pt K b → Pt K b → ℝ

/-- For a procedure `A`, a sample law `P`, a table of readings `D` and `h` sources per fold: five
mean absolute errors are at most `r`. -/
structure ReadErr (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (r : ℝ) : Prop where
  chat : srcMean h (fun a => ∫ x, |chatOf h a (D x a) - A.Cn P| ∂sampleLaw K b P)
      + srcMean h (fun a => pairSignMean fun e => ∫ x, |chatSignOf h a e (D x a) - A.Cn P| ∂sampleLaw K b P) ≤ r
  chatOnce : srcMean h (fun a => ∫ x, |chatOf h a (D x a) - A.Cn P| ∂sampleLaw K b P)
      + srcMean h (fun a => pairSignMean fun e => ∫ x, |chatOnceOf h a e (D x a) - A.Cn P| ∂sampleLaw K b P) ≤ r
  var : srcMean h (fun a => ∫ x, |A.Dhat x + chatOf h a (D x a) - A.s2 P| ∂sampleLaw K b P) ≤ r
  varSign : srcMean h (fun a => pairSignMean fun e => ∫ x, |A.Dhat x + chatSignOf h a e (D x a) - A.s2 P| ∂sampleLaw K b P) ≤ r
  varOnce : srcMean h (fun a => pairSignMean fun e => ∫ x, |A.Dhat x + chatOnceOf h a e (D x a) - A.s2 P| ∂sampleLaw K b P) ≤ r

/-- The coverage of the interval `|√n (R̂ - R̄)| ≤ z √(V̂ᵗʳ)`, in its three forms, differs from
`1 - α` by at most `η`. -/
structure ReadCov (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (h : ℕ) (z α η : ℝ) : Prop where
  det : |srcMean h (fun a => (sampleLaw K b P).real
      {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatOf h a (D x a))}) - (1 - α)| ≤ η
  sign : |srcMean h (fun a => pairSignMean fun e => (sampleLaw K b P).real
      {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatSignOf h a e (D x a))}) - (1 - α)| ≤ η
  once : |srcMean h (fun a => pairSignMean fun e => (sampleLaw K b P).real
      {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatOnceOf h a e (D x a))}) - (1 - α)| ≤ η

end

namespace Reading

theorem readErr_inst (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Inst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
    ReadErr I.cv I.P (I.S.dfold κ.T) h (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := fold_L1_all.{u} κ hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := trace_reading_fold_readout.{u} κ hε
  refine ⟨C₁ + C₂, by positivity, fun I h hh hb => ?_⟩
  have hn : 0 < I.n := I.n_pos
  have hN : 0 ≤ I.n ^ ε := Real.rpow_nonneg hn.le _
  have hr : 0 ≤ (h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n) := by positivity
  have k1 : C₁ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
      ≤ (C₁ + C₂) * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN) hr
  have k2 : C₂ * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))
      ≤ (C₁ + C₂) * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN) hr
  obtain ⟨-, a2, a3, a4⟩ := hC₁ I h hh hb
  obtain ⟨b1, b2⟩ := hC₂ I h hh hb
  exact ⟨b1.trans k2, b2.trans k2, a2.trans k1, a3.trans k1, a4.trans k1⟩

theorem readCov_inst (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ}
    (hη : 0 < η) : ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P → ReadCov I.cv I.P (I.S.dfold κ.T) h z α η := by
  obtain ⟨N, hN⟩ := (trace_reading_fold.{u} κ).2 σ hσ z α hz τ hτ η hη
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hN I h hb h1 h2 hs
  exact ⟨c1, c2, c3⟩

end Reading

namespace MInst
variable {κ : Const} (I : MInst.{u} κ)

theorem toInst_dfold : I.toInst.S.dfold κ.multi.T = I.S.dfold κ.T := by
  funext x a
  exact I.S.toGD_dfold (swt_meas κ.T) (swt_switch κ.T)
    (fun z => ((MSpec.toGD_hyp κ I.hyp).grad_smooth z).differentiable (by norm_num))
    (fun t z => (I.hyp.grad_smooth t z).differentiable (by norm_num))
    (fun z => (I.hyp.score_smooth z).differentiable (by norm_num)) x a

end MInst

namespace Reading

theorem readErr_minst (κ : Const) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : MInst.{u} κ) (h : ℕ), 1 ≤ h → h ≤ I.b →
    ReadErr I.cv I.P (I.S.dfold κ.T) h (C * I.n ^ ε * ((h : ℝ) / I.n + 1 / √(h : ℝ) + 1 / √(I.n))) := by
  obtain ⟨C, hC0, hC⟩ := readErr_inst.{u} κ.multi hε
  refine ⟨C, hC0, fun I h hh hb => ?_⟩
  have h1 := hC I.toInst h hh hb
  rw [I.toInst_cv, I.toInst_dfold] at h1
  exact h1

theorem readCov_minst (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ}
    (hη : 0 < η) : ∃ N : ℕ, ∀ (I : MInst.{u} κ) (h : ℕ), N ≤ I.b → (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) →
      σ ^ 2 ≤ I.cv.s2 I.P → ReadCov I.cv I.P (I.S.dfold κ.T) h z α η := by
  obtain ⟨N, hN⟩ := readCov_inst.{u} κ.multi hσ hz hτ hη
  refine ⟨N, fun I h hb h1 h2 hs => ?_⟩
  have h3 := hN I.toInst h hb h1 h2 (by rw [I.toInst_cv]; exact hs)
  rw [I.toInst_cv, I.toInst_dfold] at h3
  exact h3

end Reading
end CVNet
