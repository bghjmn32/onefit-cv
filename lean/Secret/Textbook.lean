import CVNet.Unbounded.Bars
import CVNet.Unbounded.Decomposition
import PolyPrice.Usual
/-! # Coverage of the textbook interval when the evaluation loss is unbounded

`dhat_L1`: the average within-fold sample variance `D̂` is close to `D` in mean absolute value.
`textbook_cover`: the textbook interval `R̂ ± z √(D̂/n)` covers `R̄` with probability close to
`P(|N(0,1)| ≤ z √(D/s²))`. -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (ConstP MInstP LInstP IsTwoSided)
open PolyPrice (gIn)

namespace Secret
universe u

/-- The average within-fold sample variance is close to its target in mean absolute value, with
constants that are shared by all instances of a class. -/
theorem dhat_L1 (κ : ConstP) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ I : MInstP.{u} κ,
    Integrable (fun x => I.cv.Dhat x) I.law ∧ ∫ x, |I.cv.Dhat x - I.cv.Dn I.P| ∂I.law ≤ C * I.n ^ (-(1 / 2 : ℝ) + ε) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := CVNet.Dhat_L1.{u} κ.cut.multi (half_pos hε)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈16 / ε⌉₊ := ⟨_, rfl⟩
  have hq1 : 4 ≤ ε / 4 * q := by
    have h1 : 16 / ε ≤ q := by rw [hq]; exact Nat.le_ceil _
    calc (4 : ℝ) = ε / 4 * (16 / ε) := by field_simp; norm_num
      _ ≤ ε / 4 * q := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨R, hR0, hR⟩ := MInstP.env.{u} κ (q + 2) (q + 2) (by omega) one_pos
  refine ⟨16 * R + C₁ + 28 * R, by positivity, fun I => ?_⟩
  have hn1 := I.one_le_n
  have hn0 := I.n_pos
  obtain ⟨m, hm⟩ : ∃ m, m = I.n ^ (ε / 4) := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; exact CVNet.level_one hn1 (by positivity)
  have hm0 : 0 < m := by linarith
  have hmq : I.n ^ 4 ≤ m ^ q := by rw [hm]; exact CVNet.level_pow hn1 hq1
  have hc := I.isCutc m hm1
  obtain ⟨i1, i2, e1⟩ := (hR I).Dhat_L1 hc κ.two_le_K I.two_le_b (q := q) le_rfl
  have e2 := (hR I).Dn_err hc κ.two_le_K (q := q) le_rfl (by omega)
  have e3 : ∫ x, |(I.cvc m hm1).Dhat x - (I.cvc m hm1).Dn I.P| ∂I.law ≤ C₁ * I.n ^ (-(1 / 2 : ℝ) + ε / 2) := by
    have h := (hC₁ (I.cut m hm1).toInst).2
    rw [(I.cut m hm1).toInst_cv] at h
    exact h
  refine ⟨i1, (CVNet.L1_transfer m (I.cv.Dn I.P) ((I.cvc m hm1).Dn I.P) i1 i2).trans ?_⟩
  have hr : I.n⁻¹ ≤ I.n ^ (-(1 / 2 : ℝ) + ε) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have sh : ∀ c : ℝ, 0 ≤ c → c / m ^ q * (R * I.n ^ (1 : ℝ)) ≤ c * R * I.n ^ (-(1 / 2 : ℝ) + ε) := fun c h0 => by
    have h := CVNet.err_shape (k := 0) hn1 h0 hR0 (by norm_num) hm0 hmq
    rw [pow_zero, mul_one, div_eq_mul_inv (c * R)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have f3 : m ^ 2 * ∫ x, |(I.cvc m hm1).Dhat x - (I.cvc m hm1).Dn I.P| ∂I.law ≤ C₁ * I.n ^ (-(1 / 2 : ℝ) + ε) := by
    have h2 : m ^ 2 = I.n ^ (ε / 2) := by
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
    calc _ ≤ m ^ 2 * (C₁ * I.n ^ (-(1 / 2 : ℝ) + ε / 2)) := mul_le_mul_of_nonneg_left e3 (sq_nonneg _)
      _ = C₁ * (I.n ^ (ε / 2) * I.n ^ (-(1 / 2 : ℝ) + ε / 2)) := by rw [h2]; ring
      _ = _ := by rw [← Real.rpow_add hn0]; congr 2; ring
  have f1 := e1.trans (sh 16 (by norm_num))
  have f2 := e2.trans (sh 28 (by norm_num))
  calc _ ≤ 16 * R * I.n ^ (-(1 / 2 : ℝ) + ε) + C₁ * I.n ^ (-(1 / 2 : ℝ) + ε) + 28 * R * I.n ^ (-(1 / 2 : ℝ) + ε) :=
        add_le_add (add_le_add f1 f3) f2
    _ = _ := by ring

/-- Coverage of the textbook interval, one factor `ρ` at a time: if `s² ≤ ρ D` it is at least
`P(|N(0,1)| ≤ z/√ρ) - η`, and if `ρ D ≤ s²` it is at most `P(|N(0,1)| ≤ z/√ρ) + η`. -/
theorem textbook_cover_aux (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z ρ : ℝ} (hz : 0 < z) (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : MInstP.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      (I.cv.s2 I.P ≤ ρ * I.cv.Dn I.P → gIn (z / √ρ) - η ≤
        I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x)}) ∧
      (ρ * I.cv.Dn I.P ≤ I.cv.s2 I.P →
        I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x)} ≤ gIn (z / √ρ) + η) := by
  have hr : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hz2 : 0 < z / √ρ := div_pos hz hr
  have h2 : IsTwoSided (z / √ρ) (1 - gIn (z / √ρ)) := ⟨hz2, by unfold gIn; ring⟩
  obtain ⟨δ, hδ, N, H⟩ := MInstP.cover_family.{u} κ hσ h2 hη
  obtain ⟨C, hC0, hC⟩ := dhat_L1.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := CVNet.Pooled.exists_nat_rpow_le (ρ * C) (y := 1 / 4) (by norm_num) hδ
  refine ⟨max N N₁, fun I hNb hs2 => ?_⟩
  have hb0 : (0 : ℝ) < I.b := by exact_mod_cast (lt_of_lt_of_le two_pos I.two_le_b)
  have hbn : (I.b : ℝ) ≤ I.n := by
    have h1 : (1 : ℝ) ≤ κ.K := by exact_mod_cast (le_trans (by norm_num) κ.two_le_K : 1 ≤ κ.K)
    unfold MInstP.n; nlinarith
  obtain ⟨i1, e1⟩ := hC I
  obtain ⟨D, hD⟩ : ∃ D, D = I.cv.Dn I.P := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = I.cv.s2 I.P := ⟨_, rfl⟩
  have av : ∀ f : Unit → ℝ, CVNet.Pooled.avg {()} f = f () := fun f => by unfold CVNet.Pooled.avg; simp
  have iV : Integrable (fun x => s + ρ * (I.cv.Dhat x - D)) I.law := (integrable_const _).add ((i1.sub (integrable_const _)).const_mul ρ)
  have h := H I ((le_max_left _ _).trans hNb) hs2 (J := Unit) {()} (fun _ x => s + ρ * (I.cv.Dhat x - D)) (Finset.singleton_nonempty _)
    (fun _ _ => iV) (by
      rw [av, ← hs]
      have h1 : ∀ x, |s + ρ * (I.cv.Dhat x - D) - s| = ρ * |I.cv.Dhat x - D| := fun x => by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ]
      simp only [h1]
      rw [integral_const_mul]
      rw [← hD] at e1
      refine (mul_le_mul_of_nonneg_left e1 hρ.le).trans (le_trans ?_ (hN₁ I.b ((le_max_right _ _).trans hNb)))
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos hb0 hbn (by norm_num))
  rw [av] at h
  obtain ⟨h7, h8⟩ := abs_le.1 h
  have e : ∀ x, z * √(I.cv.Dhat x) = z / √ρ * √(ρ * I.cv.Dhat x) := fun x => by
    rw [Real.sqrt_mul hρ.le, ← mul_assoc, div_mul_cancel₀ _ hr.ne']
  rw [← hD, ← hs]
  simp only [e]
  constructor
  · intro hle
    have hsub := measureReal_mono (μ := I.law) (s₁ := {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)|
        ≤ z / √ρ * √(s + ρ * (I.cv.Dhat x - D))})
      (s₂ := {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z / √ρ * √(ρ * I.cv.Dhat x)})
      (fun x hx => le_trans hx (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hz2.le)) (measure_ne_top _ _)
    linarith
  · intro hle
    have hsub := measureReal_mono (μ := I.law) (s₂ := {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)|
        ≤ z / √ρ * √(s + ρ * (I.cv.Dhat x - D))})
      (s₁ := {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z / √ρ * √(ρ * I.cv.Dhat x)})
      (fun x hx => le_trans hx (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hz2.le)) (measure_ne_top _ _)
    linarith

/-- The same for the training rules of the class. -/
theorem textbook_cover (κ : ConstP) {σ : ℝ} (hσ : 0 < σ) {z ρ : ℝ} (hz : 0 < z) (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : LInstP.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      (I.cv.s2 I.P ≤ ρ * I.cv.Dn I.P → gIn (z / √ρ) - η ≤
        (CVNet.sampleLaw κ.K I.b I.P).real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x)}) ∧
      (ρ * I.cv.Dn I.P ≤ I.cv.s2 I.P →
        (CVNet.sampleLaw κ.K I.b I.P).real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x)}
          ≤ gIn (z / √ρ) + η) := by
  obtain ⟨N, hN⟩ := textbook_cover_aux.{u} κ.hist hσ hz hρ hη
  refine ⟨N, fun I hb hs => ?_⟩
  have h := hN I.toMInstP hb (by rw [I.toMInstP_cv]; exact hs)
  rw [I.toMInstP_cv] at h
  exact h

end Secret
