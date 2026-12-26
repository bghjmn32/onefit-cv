import PolyPrice.DeployedRead
/-! # The width of the reading interval against the true deviation for the deployed target

`s2All` is `n E (R̂ - R(f_n))²`, the true mean square deviation of `R̂` from the deployed risk, on the scale of `s²`.
* `s2All_near`: in the balanced class with bounded readout moments, `√(s2All)` and `√(s²)` agree up to a factor `1 ± η` from some sample size on;
* `deployed_true_width`: so the average width of the reading interval is, up to a factor `1 ± η`, that of the exact interval for `R(f_n)`,
  `2 z √(E (R̂ - R(f_n))²)`. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open CVNet
open PriceOfTable (zq zq_pos_iff)
universe u

/-- The true mean square deviation of `R̂` from the deployed risk, times `n`. -/
noncomputable def s2All {κ : Const} (I : Inst.{u} κ) : ℝ := I.n * ∫ x, (I.cv.Rhat x - I.riskAll x) ^ 2 ∂I.law

lemma s2All_nonneg {κ : Const} (I : Inst.{u} κ) : 0 ≤ s2All I := mul_nonneg I.n_pos.le (integral_nonneg fun _x => sq_nonneg _)

lemma Rhat_abs_le {κ : Const} (I : Inst.{u} κ) (x : I.Ω) : |I.cv.Rhat x| ≤ κ.M := by
  have hn := I.n_pos
  have h1 : |∑ p, I.cv.loss x p ∅| ≤ κ.M * I.n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => (I.hyp.score_bdd _ _ : |I.cv.loss x p ∅| ≤ κ.M)).trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_comm]
    rfl
  show |(∑ p, I.cv.loss x p ∅) / I.n| ≤ κ.M
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  exact h1

/-- A bounded measurable function is square integrable. -/
lemma sq_int_of_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} {B : ℝ} (mf : Measurable f)
    (h : ∀ x, |f x| ≤ B) : Integrable (fun x => f x ^ 2) μ := by
  refine (integrable_const (B ^ 2)).mono' (mf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2

/-- `E a² ≤ (1+y) E b² + (1+1/y) E (a-b)²`. -/
lemma sq_mean_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ} {y : ℝ} (hy : 0 < y)
    (ia : Integrable (fun x => a x ^ 2) μ) (ib : Integrable (fun x => b x ^ 2) μ) (ic : Integrable (fun x => (a x - b x) ^ 2) μ) :
    ∫ x, a x ^ 2 ∂μ ≤ (1 + y) * ∫ x, b x ^ 2 ∂μ + (1 + 1 / y) * ∫ x, (a x - b x) ^ 2 ∂μ := by
  have i2 : Integrable (fun x => (1 + y) * b x ^ 2 + (1 + 1 / y) * (a x - b x) ^ 2) μ := (ib.const_mul _).add (ic.const_mul _)
  refine (integral_mono ia i2 fun x => ?_).trans (le_of_eq ?_)
  · have h : (1 + y) * b x ^ 2 + (1 + 1 / y) * (a x - b x) ^ 2 - a x ^ 2 = (y * b x - (a x - b x)) ^ 2 / y := by field_simp; ring
    have h2 : 0 ≤ (y * b x - (a x - b x)) ^ 2 / y := by positivity
    show a x ^ 2 ≤ (1 + y) * b x ^ 2 + (1 + 1 / y) * (a x - b x) ^ 2
    linarith
  · rw [integral_add (ib.const_mul _) (ic.const_mul _), integral_const_mul, integral_const_mul]

/-- **The deviation of `R̂` from the deployed risk has the same size as its deviation from `R̄`**, uniformly over the class. -/
theorem s2All_near (κ : Const) (Rp : ℕ → ℝ) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → I.Balanced → RowHyp I.S I.P Rp → σ ^ 2 ≤ I.cv.s2 I.P →
      (1 - η) * √(I.cv.s2 I.P) ≤ √(s2All I) ∧ √(s2All I) ≤ (1 + η) * √(I.cv.s2 I.P) := by
  obtain ⟨C, hC, HG⟩ := deployed_gap.{u} κ Rp
  obtain ⟨y, hy⟩ : ∃ y, y = min η 1 / 2 := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; have := lt_min hη one_pos; positivity
  have hy1 : y ≤ 1 / 2 := by rw [hy]; linarith [min_le_right η 1]
  have hy2 : 2 * y ≤ η := by rw [hy]; linarith [min_le_left η 1]
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 + 1 / y) * C / (y * σ ^ 2))
  refine ⟨N, fun I hNb hB hR hs => ?_⟩
  have hn := I.n_pos
  have hb : (0 : ℝ) < I.b := by have := I.two_le_b; exact_mod_cast (by omega : 0 < I.b)
  have mR := measurable_RhatI I
  have mA := I.measurable_riskAll
  have mB := I.measurable_Rbar
  obtain ⟨S, hS⟩ : ∃ S, S = I.cv.s2 I.P := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = I.n * ∫ x, (I.riskAll x - I.cv.Rbar I.P x) ^ 2 ∂I.law := ⟨_, rfl⟩
  have eS : I.n * ∫ x, (I.cv.Rhat x - I.cv.Rbar I.P x) ^ 2 ∂I.law = S := hS.symm
  have hs0 : 0 < S := lt_of_lt_of_le (by positivity) (hs.trans_eq hS.symm)
  have g1 : (1 + 1 / y) * G ≤ y * S := by
    have h1 : G ≤ C / I.b := by rw [hG]; exact HG I hB hR
    have h2 : (1 + 1 / y) * C / (y * σ ^ 2) ≤ I.b := hN.trans (by exact_mod_cast hNb)
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : (1 + 1 / y) * G ≤ (1 + 1 / y) * (C / I.b) := mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h3.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hs.trans_eq hS.symm) hy0.le))
    rw [← mul_div_assoc, div_le_iff₀ hb]; linarith
  have b1 : ∀ x, |I.cv.Rhat x - I.riskAll x| ≤ κ.M + κ.M := fun x => (abs_sub _ _).trans (add_le_add (Rhat_abs_le I x) (I.riskAll_bdd x))
  have b2 : ∀ x, |I.cv.Rhat x - I.cv.Rbar I.P x| ≤ κ.M + κ.M := fun x => (abs_sub _ _).trans (add_le_add (Rhat_abs_le I x) (I.Rbar_bdd x))
  have i1 : Integrable (fun x => (I.cv.Rhat x - I.riskAll x) ^ 2) I.law := sq_int_of_bdd (mR.sub mA) b1
  have i2 : Integrable (fun x => (I.cv.Rhat x - I.cv.Rbar I.P x) ^ 2) I.law := sq_int_of_bdd (mR.sub mB) b2
  have e1 : ∀ x, (I.cv.Rhat x - I.riskAll x - (I.cv.Rhat x - I.cv.Rbar I.P x)) ^ 2 = (I.riskAll x - I.cv.Rbar I.P x) ^ 2 := fun x => by ring
  have e2 : ∀ x, (I.cv.Rhat x - I.cv.Rbar I.P x - (I.cv.Rhat x - I.riskAll x)) ^ 2 = (I.riskAll x - I.cv.Rbar I.P x) ^ 2 := fun x => by ring
  have i3 := I.gap_sq_integrable
  have u1 := sq_mean_le (μ := I.law) (a := fun x => I.cv.Rhat x - I.riskAll x) (b := fun x => I.cv.Rhat x - I.cv.Rbar I.P x) hy0 i1 i2
    (by simp only [e1]; exact i3)
  have u2 := sq_mean_le (μ := I.law) (a := fun x => I.cv.Rhat x - I.cv.Rbar I.P x) (b := fun x => I.cv.Rhat x - I.riskAll x) hy0 i2 i1
    (by simp only [e2]; exact i3)
  simp only [e1] at u1
  simp only [e2] at u2
  obtain ⟨A, hA⟩ : ∃ A, A = s2All I := ⟨_, rfl⟩
  have eA : I.n * ∫ x, (I.cv.Rhat x - I.riskAll x) ^ 2 ∂I.law = A := hA.symm
  have hA0 : 0 ≤ A := hA ▸ s2All_nonneg I
  have v1 : A ≤ (1 + y) * S + (1 + 1 / y) * G := by
    have h := mul_le_mul_of_nonneg_left u1 hn.le
    rw [eA] at h
    refine h.trans (le_of_eq ?_)
    rw [← eS, hG]; ring
  have v2 : S ≤ (1 + y) * A + (1 + 1 / y) * G := by
    have h := mul_le_mul_of_nonneg_left u2 hn.le
    rw [eS] at h
    refine h.trans (le_of_eq ?_)
    rw [← eA, hG]; ring
  rw [← hS, ← hA]
  constructor
  · rcases le_or_gt 1 η with h | h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    · refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hs0.le]
      have w1 : (1 - y) * S ≤ (1 + y) * A := by linarith
      have w2 : (1 - η) ^ 2 * (1 + y) ≤ 1 - y := by
        have h1 : (1 - η) ^ 2 ≤ (1 - 2 * y) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h2 : (1 - 2 * y) ^ 2 * (1 + y) ≤ 1 - y := by nlinarith [mul_pos hy0 hy0, mul_nonneg hy0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - y)]
        exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans h2
      have w3 : (1 - η) ^ 2 * S * (1 + y) ≤ A * (1 + y) := by nlinarith
      exact le_of_mul_le_mul_right w3 (by linarith)
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hs0.le]
    have w1 : A ≤ (1 + 2 * y) * S := by linarith
    refine w1.trans (mul_le_mul_of_nonneg_right ?_ hs0.le)
    nlinarith

/-- **The reading interval has the width of the exact interval for the deployed target.** Uniformly over the balanced rules of the class of `κ`
whose single samples have the moments `Rp`: the average width is within a factor `1 ± η` of `2 z √(E (R̂ - R(f_n))²)`. -/
theorem deployed_true_width (κ : Const) (Rp : ℕ → ℝ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b → I.Balanced → RowHyp I.S I.P Rp → ReadOK ρ I.b h w →
      σ ^ 2 ≤ I.cv.s2 I.P →
      ENNReal.ofReal ((1 - η) * (2 * zq (α / 2) * √(∫ x, (I.cv.Rhat x - I.riskAll x) ^ 2 ∂I.law))) ≤ readWidth I h w all (zq (α / 2)) ∧
      readWidth I h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(∫ x, (I.cv.Rhat x - I.riskAll x) ^ 2 ∂I.law))) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨y, hy⟩ : ∃ y, y = min η 1 / 4 := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; have := lt_min hη one_pos; positivity
  have hy1 : y ≤ 1 / 4 := by rw [hy]; linarith [min_le_right η 1]
  have hy2 : 4 * y ≤ η := by rw [hy]; linarith [min_le_left η 1]
  obtain ⟨N₁, H₁⟩ := deployed_read.{u} κ Rp h0 h1 hσ hρ hy0
  obtain ⟨N₂, H₂⟩ := s2All_near.{u} κ Rp hσ hy0
  refine ⟨max N₁ N₂, fun I h w all hN hB hR hr hs => ?_⟩
  obtain ⟨-, -, w1, w2⟩ := H₁ I h w all ((le_max_left _ _).trans hN) hB hR hr hs
  obtain ⟨d1, d2⟩ := H₂ I ((le_max_right _ _).trans hN) hB hR hs
  have hn := I.n_pos
  have hrn : 0 < √(I.n) := Real.sqrt_pos.2 hn
  obtain ⟨D, hD⟩ : ∃ D, D = √(∫ x, (I.cv.Rhat x - I.riskAll x) ^ 2 ∂I.law) := ⟨_, rfl⟩
  have eD : √(s2All I) = √(I.n) * D := by rw [hD]; exact Real.sqrt_mul hn.le _
  obtain ⟨V, hV⟩ : ∃ V, V = √(I.cv.s2 I.P / I.n) := ⟨_, rfl⟩
  have eV : √(I.cv.s2 I.P) = √(I.n) * V := by
    rw [hV, ← Real.sqrt_mul hn.le, mul_div_cancel₀ _ hn.ne']
  have hV0 : 0 ≤ V := hV ▸ Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  rw [eD, eV] at d1 d2
  have k1 : (1 - y) * V ≤ D := le_of_mul_le_mul_left (by linarith : √(I.n) * ((1 - y) * V) ≤ √(I.n) * D) hrn
  have k2 : D ≤ (1 + y) * V := le_of_mul_le_mul_left (by linarith : √(I.n) * D ≤ √(I.n) * ((1 + y) * V)) hrn
  rw [← hV] at w1 w2
  rw [← hD]
  have hz2 : 0 ≤ 2 * zq (α / 2) := by positivity
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) w1
    rcases le_or_gt 1 η with h' | h'
    · have a1 : (1 - η) * (2 * zq (α / 2) * D) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have a2 : 0 ≤ (1 - y) * (2 * zq (α / 2) * V) := mul_nonneg (by linarith) (by positivity)
      linarith
    · have a1 : (1 - η) * D ≤ (1 - y) * V := by
        refine (mul_le_mul_of_nonneg_left k2 (by linarith)).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hV0
        nlinarith
      calc (1 - η) * (2 * zq (α / 2) * D) = 2 * zq (α / 2) * ((1 - η) * D) := by ring
        _ ≤ 2 * zq (α / 2) * ((1 - y) * V) := mul_le_mul_of_nonneg_left a1 hz2
        _ = _ := by ring
  · refine w2.trans (ENNReal.ofReal_le_ofReal ?_)
    have a1 : (1 + y) * V ≤ (1 + η) * D := by
      have a2 : (1 + y) * V ≤ (1 + η) * ((1 - y) * V) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hV0
        nlinarith
      exact a2.trans (mul_le_mul_of_nonneg_left k1 (by linarith))
    calc (1 + y) * (2 * zq (α / 2) * V) = 2 * zq (α / 2) * ((1 + y) * V) := by ring
      _ ≤ 2 * zq (α / 2) * ((1 + η) * D) := mul_le_mul_of_nonneg_left a1 hz2
      _ = _ := by ring

end PolyPrice
