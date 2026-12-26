import CVNet.Unbounded.NormalRate
import CVNet.Unbounded.CoverRate
import CVNet.Unbounded.Seed
/-! # Rates of convergence for the coverage, for unbounded scores -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v

namespace MInstP

theorem clt_rate (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : MInstP.{u} κ, σ ^ 2 ≤ I.cv.s2 I.P →
    ∀ u : ℝ, |I.law.real {x | NormalApprox.W I.cv I.P x ≤ u * √(I.cv.s2 I.P)} - (gaussianReal 0 1).real (Set.Iic u)| ≤ C * I.n ^ (-(1 / 4 : ℝ) + ε) := by
  obtain ⟨C₁, hC₁, H⟩ := clt_cut_rate.{u} κ.K κ.two_le_K σ hσ
  obtain ⟨C₂, hC₂, hS⟩ := stab_of_training.{u} κ.cut.multi (ε := ε / 2) (half_pos hε)
  set q : ℕ := ⌈8 / ε⌉₊ with hq
  have hq1 : 4 ≤ ε / 2 * q := by
    have h1 : 8 / ε ≤ q := Nat.le_ceil _
    calc (4 : ℝ) = ε / 2 * (8 / ε) := by field_simp; norm_num
      _ ≤ ε / 2 * q := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨R, hR0, hR⟩ := env.{u} κ (q + 1) (q + 2) (by omega) one_pos
  refine ⟨C₁ * √(C₂ + 18 * R), by positivity, fun I hs2 u => ?_⟩
  have hK := κ.two_le_K
  have hb := I.two_le_b
  have hn1 := I.one_le_n
  have hn0 := I.n_pos
  have hC₂0 : 0 < C₂ := by linarith
  set m : ℝ := I.n ^ (ε / 2) with hm
  have hm1 : 1 ≤ m := level_one hn1 (by positivity)
  have hm0 : 0 < m := by linarith
  have hmq : I.n ^ 4 ≤ m ^ q := level_pow hn1 hq1
  have E := hR I
  have hc := I.isCutc m hm1
  obtain ⟨i1, e1⟩ := E.W_L1 hc hK hb (q := q) le_rfl (by omega)
  have e2 := E.s2_err hc hK hb (q := q) le_rfl le_rfl
  have hSt : (I.cvc m hm1).Stab I.P 2 (C₂ * I.n ^ (ε / 2)) := by
    have h := hS (I.cut m hm1).toInst
    rw [(I.cut m hm1).toInst_cv] at h
    exact h
  set w : ℝ := I.n ^ (-(1 / 2 : ℝ) + 2 * ε) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hn0 _
  have hnw : I.n⁻¹ ≤ w := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsmall : 18 * R / I.n ≤ (C₂ + 18 * R) * w := by
    rw [div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hnw (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) hw0.le)
  have h := H I.b I.Z I.P I.cv (I.cvc m hm1) (C₂ * I.n ^ (ε / 2)) m ((C₂ + 18 * R) * w) hb hm1 hSt hs2 (Env.measurable_W I.cv I.P) i1
    (by positivity) ?_ ?_ ?_ u
  · refine h.trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity) w, mul_assoc]
    congr 2
    rw [hw, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
    congr 1; ring
  · show m ^ 3 * (C₂ * I.n ^ (ε / 2) / √I.n) ≤ _
    have h1 : m ^ 3 = I.n ^ (3 * ε / 2) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
    have h2 : m ^ 3 * (C₂ * I.n ^ (ε / 2) / √I.n) = C₂ * w := by
      have h3 : I.n ^ (ε / 2) / √I.n = I.n ^ (ε / 2 - 1 / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn0]
      have h4 : C₂ * I.n ^ (ε / 2) / √I.n = C₂ * (I.n ^ (ε / 2) / √I.n) := mul_div_assoc _ _ _
      rw [h1, h4, h3, mul_left_comm, ← Real.rpow_add hn0, hw]
      congr 2; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith) hw0.le
  · refine (e1.trans ?_).trans hsmall
    have h1 := err_shape (n := I.n) (m := m) (c := 3) (R := R) (k := 1) hn1 (by norm_num) hR0 (by norm_num) hm0 hmq
    rw [pow_one] at h1
    exact h1.trans (div_le_div_of_nonneg_right (by nlinarith) hn0.le)
  · exact (e2.trans (err_shape (k := 2) hn1 (by norm_num) hR0 le_rfl hm0 hmq)).trans hsmall

theorem cover_vhat_rate (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ I : MInstP.{u} κ, σ ^ 2 ≤ I.cv.s2 I.P → |I.cv.cover I.P z - (1 - α)| ≤ C * I.n ^ (-(1 / 4 : ℝ) + ε) := by
  obtain ⟨C₀, hC₀, H⟩ := clt_rate.{u} κ hσ hε
  obtain ⟨C₁, hC₁, hV⟩ := vhat_L1.{u} κ (ε := 2 * ε) (by linarith)
  have hz0 := hz.1
  refine ⟨2 + 2 * C₀ + (2 * z + 1) + C₁ / σ ^ 2, by positivity, fun I hs2 => ?_⟩
  have hn0 := I.n_pos
  set t : ℝ := I.n ^ (-(1 / 4 : ℝ) + ε) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hn0 _
  have hp1 : 0 ≤ C₁ / σ ^ 2 := by positivity
  obtain ⟨i1, e1⟩ := hV I
  have hα0 : 0 ≤ 1 - α := by rw [← hz.2]; exact measureReal_nonneg
  have hα1 : 1 - α ≤ 1 := by rw [← hz.2]; exact measureReal_le_one
  have hc0 : 0 ≤ I.cv.cover I.P z := measureReal_nonneg
  have hc1 : I.cv.cover I.P z ≤ 1 := measureReal_le_one
  rcases le_or_gt t (1 / 2) with h12 | h12
  · have h := cover_abs_rate hz hσ I.law (W := NormalApprox.W I.cv I.P) (Env.measurable_W I.cv I.P) hs2 (H I hs2) ht0 h12 i1
    refine le_trans h ?_
    have h2 : (∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law) / (t * σ ^ 2) ≤ C₁ / σ ^ 2 * t := by
      have hsq : I.n ^ (-(1 / 2 : ℝ) + 2 * ε) = t * t := by
        rw [ht, ← Real.rpow_add hn0]; congr 1; ring
      rw [hsq] at e1
      rw [div_le_iff₀ (by positivity)]
      refine e1.trans (le_of_eq ?_)
      field_simp
    have h3 : 0 ≤ 2 * t := by linarith
    calc _ ≤ 2 * (C₀ * t) + (2 * z + 1) * t + C₁ / σ ^ 2 * t := add_le_add le_rfl h2
      _ ≤ _ := by rw [add_mul, add_mul, add_mul]; linarith
  · have h1 : |I.cv.cover I.P z - (1 - α)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine h1.trans ?_
    have h2 : 0 ≤ (2 * C₀ + (2 * z + 1) + C₁ / σ ^ 2) * t := by positivity
    calc (1 : ℝ) ≤ 2 * t := by linarith
      _ ≤ 2 * t + (2 * C₀ + (2 * z + 1) + C₁ / σ ^ 2) * t := by linarith
      _ = _ := by ring

end MInstP

theorem multistep_response_rate (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : LInstR.{u} κ, σ ^ 2 ≤ I.cv.s2 I.P → |I.covV z - (1 - α)| ≤ C * I.n ^ (-(1 / 4 : ℝ) + ε) := by
  obtain ⟨C, hC0, H⟩ := MInstP.cover_vhat_rate.{u} κ.hist.resp hσ hz hε
  refine ⟨C, hC0, fun I hs => ?_⟩
  have h := H I.toMInstP (by rw [I.toMInstP_cv]; exact hs)
  rw [I.toMInstP_cv] at h
  have h2 : I.cv.cover I.P z = I.covV z := I.cv.cover_eq_ci I.P I.n_pos z
  rw [← h2]
  exact h

theorem multistep_history_unbounded_rate (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I : LInstP.{u} κ, σ ^ 2 ≤ I.cv.s2 I.P →
      |I.law.real {x | I.cv.Rbar I.P x ∈ I.cv.ci z x} - (1 - α)| ≤ C * I.n ^ (-(1 / 4 : ℝ) + ε) := by
  obtain ⟨C, hC0, H⟩ := MInstP.cover_vhat_rate.{u} κ.hist hσ hz hε
  refine ⟨C, hC0, fun I hs => ?_⟩
  have h := H I.toMInstP (by rw [I.toMInstP_cv]; exact hs)
  rw [I.toMInstP_cv] at h
  have h2 : I.cv.cover I.P z = I.law.real {x | I.cv.Rbar I.P x ∈ I.cv.ci z x} := I.cv.cover_eq_ci I.P I.n_pos z
  rw [← h2]
  exact h

theorem multistep_response_rate_seed (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (I : 𝒰 → LInstR.{u} κ) (b : ℕ),
      (∀ w, (I w).b = b) → AEStronglyMeasurable (fun w => (I w).covV z) ν →
        |∫ w, (I w).covV z ∂ν - (1 - α)| ≤ ν.real {w | (I w).cv.s2 (I w).P < σ ^ 2} + C * ((κ.K : ℝ) * b) ^ (-(1 / 4 : ℝ) + ε) := by
  obtain ⟨C, hC0, H⟩ := multistep_response_rate.{u} κ hσ hz hε
  refine ⟨C, hC0, fun {𝒰} _ ν _ I b hI hm => ?_⟩
  have hα0 : 0 ≤ 1 - α := by rw [← hz.2]; exact measureReal_nonneg
  have hα1 : 1 - α ≤ 1 := by rw [← hz.2]; exact measureReal_le_one
  have hn : ∀ w, (I w).n = (κ.K : ℝ) * b := fun w => by unfold LInstR.n; rw [hI w]
  rw [add_comm]
  refine Reading.seed_average ν (by positivity) hα0 hα1 (fun w => measureReal_nonneg) (fun w => measureReal_le_one) hm fun w hw => ?_
  have h := H (I w) hw
  rwa [hn] at h

end CVNet
