import CVNet.Main
/-! # The coverage event as a studentized interval -/

open MeasureTheory Finset

namespace CVNet
universe u

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- The studentized interval, `R̂ ± z √(max V̂ 0 / n)` with `n = K b`. Uses the data only, not
`P`. -/
noncomputable def ci (z : ℝ) (x : Pt K b → Z) : Set ℝ :=
  Set.Icc (A.Rhat x - z * √(max (A.Vhat x) 0 / ((K : ℝ) * b)))
    (A.Rhat x + z * √(max (A.Vhat x) 0 / ((K : ℝ) * b)))

theorem abs_le_iff_mem_ci (hn : 0 < (K : ℝ) * b) (z : ℝ) (x : Pt K b → Z) :
    |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Vhat x) ↔ A.Rbar P x ∈ A.ci z x := by
  have hs : 0 < √((K : ℝ) * b) := Real.sqrt_pos.mpr hn
  have hmax : √(max (A.Vhat x) 0) = √(A.Vhat x) := by
    rcases le_total (A.Vhat x) 0 with h | h
    · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
    · rw [max_eq_left h]
  have hr : √(max (A.Vhat x) 0 / ((K : ℝ) * b)) = √(A.Vhat x) / √((K : ℝ) * b) := by
    rw [Real.sqrt_div (le_max_right _ _), hmax]
  have h1 : |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Vhat x) ↔
      |A.Rhat x - A.Rbar P x| ≤ z * (√(A.Vhat x) / √((K : ℝ) * b)) := by
    rw [abs_mul, abs_of_pos hs, ← mul_div_assoc, le_div_iff₀ hs, mul_comm]
  rw [h1, ci, hr, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h2, h3⟩; constructor <;> linarith
  · rintro ⟨h2, h3⟩; constructor <;> linarith

theorem cover_eq_ci (hn : 0 < (K : ℝ) * b) (z : ℝ) :
    A.cover P z = (sampleLaw K b P).real {x | A.Rbar P x ∈ A.ci z x} := by
  unfold cover
  congr 1
  ext x
  exact A.abs_le_iff_mem_ci P hn z x

end CVArray

theorem cover_eq_clipped_Icc {κ : Const} (I : Inst.{u} κ) (z : ℝ) :
    I.cv.cover I.P z =
      I.law.real {x : I.Ω | I.cv.Rbar I.P x ∈
        Set.Icc (I.cv.Rhat x - z * √(max (I.cv.Vhat x) 0 / I.n))
          (I.cv.Rhat x + z * √(max (I.cv.Vhat x) 0 / I.n))} :=
  I.cv.cover_eq_ci I.P (by have h := I.four_le_n; unfold Inst.n at h; linarith) z

theorem multistep_network_Icc (κ : Const) (σ : ℝ) (hσ : 0 < σ) (z α : ℝ) (hz : IsTwoSided z α)
    (η : ℝ) (hη : 0 < η) : ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      |I.law.real {x : I.Ω | I.cv.Rbar I.P x ∈
        Set.Icc (I.cv.Rhat x - z * √(max (I.cv.Vhat x) 0 / I.n))
          (I.cv.Rhat x + z * √(max (I.cv.Vhat x) 0 / I.n))} - (1 - α)| ≤ η := by
  obtain ⟨N, hN⟩ := (multistep_network.{u} κ).2.2 σ hσ z α hz η hη
  refine ⟨N, fun I hb hs => ?_⟩
  rw [← cover_eq_clipped_Icc I z]
  exact hN I hb hs

end CVNet
