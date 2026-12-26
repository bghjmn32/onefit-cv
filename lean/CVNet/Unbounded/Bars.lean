import CVNet.Unbounded.Rademacher
import CVNet.Reading.HistoryGD
/-! # Four conclusions on error bars in one statement -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- Four conclusions about error bars with tolerance `η`. `read`: for `b^τ ≤ h ≤ b^{1-τ}`, both
intervals read from a single training pass (with `Ĉ_h` and with `Ĉ_h^ξ`) have coverage within `η`
of `1 - α`, and their width divided by the ideal width differs from 1 by at most `η` in mean
absolute value. `cover`, `width`: the same two statements for the interval `R̂ ± z √(V̂₊/n)` with
deletion and retraining. -/
structure BarsOK (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) (τ z α η : ℝ) : Prop where
  read : ∀ h : ℕ, (b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (b : ℝ) ^ (1 - τ) → CovRad A P D h z α η ∧ WidRad A P D h η
  cover : |(sampleLaw K b P).real {x | A.Rbar P x ∈ A.ci z x} - (1 - α)| ≤ η
  width : ∫ x, |√(max (A.Vhat x) 0) / √(A.s2 P) - 1| ∂sampleLaw K b P ≤ η

end

namespace MInstP

theorem width_vhat (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ I : MInstP.{u} κ,
    N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → ∫ x, |√(max (I.cv.Vhat x) 0) / √(I.cv.s2 I.P) - 1| ∂I.law ≤ η := by
  obtain ⟨C, hC0, hC⟩ := vhat_L1.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := Pooled.exists_nat_rpow_le C (y := 1 / 4) (t := η * σ ^ 2) (by norm_num) (by positivity)
  refine ⟨N, fun I hb hs => ?_⟩
  obtain ⟨i1, e1⟩ := hC I
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hb0 : (0 : ℝ) < I.b := by exact_mod_cast (lt_of_lt_of_le two_pos I.two_le_b)
  have hbn : (I.b : ℝ) ≤ I.n := by
    have h1 : (1 : ℝ) ≤ κ.K := by exact_mod_cast (le_trans (by norm_num) κ.two_le_K : 1 ≤ κ.K)
    unfold n; nlinarith
  refine (wid_width_of_L1_max i1 (hσ2.trans_le hs)).trans ?_
  rw [div_le_iff₀ (hσ2.trans_le hs)]
  refine e1.trans (le_trans ?_ ((hN I.b hb).trans (mul_le_mul_of_nonneg_left hs hη.le)))
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have h3 : (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) := by norm_num
  rw [h3]
  exact Real.rpow_le_rpow_of_nonpos hb0 hbn (by norm_num)

theorem bars_ok (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : MInstP.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → BarsOK I.cv I.P (I.S.dfold κ.T) τ z α η := by
  obtain ⟨N₁, h₁⟩ := covRad.{u} κ hσ hz hτ hη
  obtain ⟨N₂, h₂⟩ := widRad.{u} κ hσ hτ hη
  obtain ⟨N₃, h₃⟩ := cover_vhat.{u} κ hσ hz hη
  obtain ⟨N₄, h₄⟩ := width_vhat.{u} κ hσ hη
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun I hb hs => ?_⟩
  have b12 := (le_max_left _ _).trans hb
  have b34 := (le_max_right _ _).trans hb
  exact
    { read := fun h h1 h2 => ⟨h₁ I h ((le_max_left _ _).trans b12) h1 h2 hs, h₂ I h ((le_max_right _ _).trans b12) h1 h2 hs⟩
      cover := by
        have h5 := h₃ I ((le_max_left _ _).trans b34) hs
        rw [show I.cv.cover I.P z = (sampleLaw κ.K I.b I.P).real {x | I.cv.Rbar I.P x ∈ I.cv.ci z x} from I.cv.cover_eq_ci I.P I.n_pos z] at h5
        exact h5
      width := h₄ I ((le_max_right _ _).trans b34) hs }

end MInstP

theorem LInstP.bars_ok (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : LInstP.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → BarsOK I.cv I.P (I.S.dfold κ.T) τ z α η := by
  obtain ⟨N, hN⟩ := MInstP.bars_ok.{u} κ.hist hσ hz hτ hη
  refine ⟨N, fun I hb hs => ?_⟩
  have h := hN I.toMInstP hb (by rw [I.toMInstP_cv]; exact hs)
  rw [I.toMInstP_cv, I.toMInstP_dfold] at h
  exact h

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem LSpec.theta_gd (S : LSpec Z Θ E K b) (lr : ℝ) (hα : ∀ t τ, S.α t τ = if τ = t then 1 else 0)
    (hβ : ∀ t τ, S.β t τ = if τ = t then lr else 0) (hγ : ∀ t τ, S.γ t τ = if τ = t then 1 else 0) (hw : ∀ k t s, S.wt k t s = 1)
    (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    S.theta x k D (t + 1) = S.theta x k D t
      - lr • ((((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k D, S.pgrad t (x s) (S.theta x k D t)) := by
  have hq : S.query x k D t = S.theta x k D t := by
    unfold LSpec.query
    simp only [hγ]
    rw [sum_ite_last, one_smul]
  rw [LSpec.theta_succ]
  congr 1
  · simp only [hα]
    rw [sum_ite_last, one_smul]
  · have h1 : ∀ τ ∈ range (t + 1), (S.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D, S.wt k τ s • S.pgrad τ (x s) (S.query x k D τ)
        = (if τ = t then lr / (((K : ℝ) - 1) * b) else 0) • ∑ s ∈ GDSpec.trainPts k D, S.pgrad τ (x s) (S.query x k D τ) := fun τ _ => by
      simp only [hw, one_smul, hβ]
      congr 1
      split_ifs
      · rfl
      · exact zero_div _
    rw [sum_congr rfl h1, sum_ite_last (lr / (((K : ℝ) - 1) * b)) (fun τ => ∑ s ∈ GDSpec.trainPts k D, S.pgrad τ (x s) (S.query x k D τ)) t,
      hq, div_eq_mul_inv, mul_smul]

end

theorem gradient_avg {Θ ι : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (A : Finset ι) (c : ℝ)
    {f : ι → Θ → ℝ} {g : ι → Θ} {θ : Θ} (h : ∀ s ∈ A, HasGradientAt (f s) (g s) θ) :
    gradient (fun θ => c * ∑ s ∈ A, f s θ) θ = c • ∑ s ∈ A, g s := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h2 := (HasFDerivAt.fun_sum (u := A) fun s hs => (h s hs).hasFDerivAt).const_mul c
  convert h2 using 1
  simp only [map_smul, map_sum]

end CVNet
