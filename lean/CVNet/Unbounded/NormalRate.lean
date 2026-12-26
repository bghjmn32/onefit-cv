import CVNet.Unbounded.SmoothedIndicator
/-! # Normal approximation with a rate for unbounded procedures -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

theorem std_diff {K b : ℕ} {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {A A' : CVArray Z K b} (hK : 2 ≤ K) (hb : 2 ≤ b)
    {M : ℝ} (hM : ∀ x k B ζ, |A'.φ x k B ζ| ≤ M) {σ m ρ : ℝ} (hσ : 0 < σ) (hm : 0 < m) (hs2 : σ ^ 2 ≤ A.s2 P) (hs2' : 0 < A'.s2 P)
    (hWi : Integrable (fun x => NormalApprox.W A P x - m * NormalApprox.W A' P x) (sampleLaw K b P)) (hρ : 0 < ρ)
    (hWρ : ∫ x, |NormalApprox.W A P x - m * NormalApprox.W A' P x| ∂sampleLaw K b P ≤ ρ) (hsρ : |A.s2 P - m ^ 2 * A'.s2 P| ≤ ρ) :
    Integrable (fun x => NormalApprox.W A P x / √(A.s2 P) - NormalApprox.W A' P x / √(A'.s2 P)) (sampleLaw K b P) ∧
      ∫ x, |NormalApprox.W A P x / √(A.s2 P) - NormalApprox.W A' P x / √(A'.s2 P)| ∂sampleLaw K b P ≤ ρ * (1 / σ + 1 / σ ^ 2) := by
  have hs2pos : 0 < A.s2 P := lt_of_lt_of_le (by positivity) hs2
  obtain ⟨hWm, B, hWB⟩ := NormalApprox.BM_W A' P hM hK hb
  set μ := sampleLaw K b P with hμ
  set s := √(A.s2 P) with hs
  set s' := √(A'.s2 P) with hs'
  have hs0 : 0 < s := Real.sqrt_pos.mpr hs2pos
  have hs'0 : 0 < s' := Real.sqrt_pos.mpr hs2'
  have hss : s ^ 2 = A.s2 P := Real.sq_sqrt hs2pos.le
  have hss' : s' ^ 2 = A'.s2 P := Real.sq_sqrt hs2'.le
  have hσs : σ ≤ s := Real.le_sqrt_of_sq_le hs2
  have hW'i : Integrable (fun x => NormalApprox.W A' P x) μ := Integrable.of_bound hWm.aestronglyMeasurable B (ae_of_all _ fun x => hWB x)
  have hrw : ∀ x, NormalApprox.W A P x / s - NormalApprox.W A' P x / s' = (NormalApprox.W A P x - m * NormalApprox.W A' P x) / s + NormalApprox.W A' P x * (m / s - 1 / s') := by
    intro x; ring
  have hdi : Integrable (fun x => NormalApprox.W A P x / s - NormalApprox.W A' P x / s') μ := by
    simp only [hrw]
    exact (hWi.div_const s).add (hW'i.mul_const _)
  refine ⟨hdi, ?_⟩
  have h1 : ∫ x, |NormalApprox.W A P x / s - NormalApprox.W A' P x / s'| ∂μ
      ≤ ∫ x, (|NormalApprox.W A P x - m * NormalApprox.W A' P x| / s + |NormalApprox.W A' P x| * |m / s - 1 / s'|) ∂μ := by
    refine integral_mono hdi.abs ((hWi.abs.div_const s).add (hW'i.abs.mul_const _)) fun x => ?_
    show |NormalApprox.W A P x / s - NormalApprox.W A' P x / s'| ≤ _
    rw [hrw x]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_of_pos hs0, abs_mul]
  refine h1.trans ?_
  rw [integral_add (hWi.abs.div_const s) (hW'i.abs.mul_const _), integral_div, integral_mul_const]
  have h2 : (∫ x, |NormalApprox.W A P x - m * NormalApprox.W A' P x| ∂μ) / s ≤ ρ / σ := div_le_div₀ hρ.le hWρ hσ hσs
  have h3 : (∫ x, |NormalApprox.W A' P x| ∂μ) * |m / s - 1 / s'| ≤ ρ / σ ^ 2 := by
    have h4 : (∫ x, |NormalApprox.W A' P x| ∂μ) * |m / s - 1 / s'| ≤ s' * |m / s - 1 / s'| :=
      mul_le_mul_of_nonneg_right (int_abs_W_le P A' hM hK hb) (abs_nonneg _)
    refine h4.trans ?_
    have h5 : s' * |m / s - 1 / s'| = |m * s' - s| / s := by
      rw [← abs_of_pos hs'0, ← abs_mul, abs_of_pos hs'0]
      have h6 : s' * (m / s - 1 / s') = (m * s' - s) / s := by field_simp
      rw [h6, abs_div, abs_of_pos hs0]
    rw [h5]
    have h7 : |m * s' - s| * s ≤ ρ := by
      have h8 : |m * s' - s| * (m * s' + s) = |A.s2 P - m ^ 2 * A'.s2 P| := by
        have hp : 0 ≤ m * s' + s := by positivity
        calc |m * s' - s| * (m * s' + s) = |m * s' - s| * |m * s' + s| := by rw [abs_of_nonneg hp]
          _ = |(m * s' - s) * (m * s' + s)| := (abs_mul _ _).symm
          _ = |s ^ 2 - m ^ 2 * s' ^ 2| := by rw [abs_sub_comm (s ^ 2)]; congr 1; ring
          _ = _ := by rw [hss, hss']
      calc |m * s' - s| * s ≤ |m * s' - s| * (m * s' + s) := mul_le_mul_of_nonneg_left (by nlinarith [mul_pos hm hs'0]) (abs_nonneg _)
        _ ≤ ρ := by rw [h8]; exact hsρ
    calc |m * s' - s| / s = |m * s' - s| * s / s ^ 2 := by field_simp
      _ ≤ ρ / σ ^ 2 := div_le_div₀ hρ.le h7 (by positivity) (pow_le_pow_left₀ hσ.le hσs 2)
  calc _ ≤ ρ / σ + ρ / σ ^ 2 := add_le_add h2 h3
    _ = ρ * (1 / σ + 1 / σ ^ 2) := by ring

theorem kolm_transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {X X' : Ω → ℝ} (hX : Measurable X) (hX' : Measurable X')
    (hi : Integrable (fun x => X x - X' x) μ) {d g e : ℝ} (he : 0 < e) (hd : ∫ x, |X x - X' x| ∂μ ≤ d)
    (H : ∀ z, |∫ x, Stein.ramp z e (X' x) ∂μ - ∫ t, Stein.ramp z e t ∂gaussianReal 0 1| ≤ g) (u : ℝ) :
    |μ.real {x | X x ≤ u} - (gaussianReal 0 1).real (Set.Iic u)| ≤ 1 / e * d + g + e := by
  refine Stein.kolm_of_ramp μ hX he (fun z => ?_) u
  have a2 : |∫ x, Stein.ramp z e (X x) ∂μ - ∫ x, Stein.ramp z e (X' x) ∂μ| ≤ 1 / e * d := by
    rw [← integral_sub (Stein.integrable_ramp μ hX z e) (Stein.integrable_ramp μ hX' z e), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.abs.const_mul (1 / e)) (ae_of_all _ fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact Stein.ramp_lip he z _ _
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hd (by positivity)
  rw [← sub_add_sub_cancel (∫ x, Stein.ramp z e (X x) ∂μ) (∫ x, Stein.ramp z e (X' x) ∂μ)]
  exact (abs_add_le _ _).trans (add_le_add a2 (H z))

theorem rate_count {ρ a b c x y : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : x ≤ b * ρ) (hy : y ≤ c * ρ) :
    1 / √ρ * (ρ * a) + ((2 * (1 / √ρ) + 3) * x + 3 * y) + √ρ ≤ (a + 5 * b + 3 * c + 1) * √ρ := by
  have he0 : 0 < √ρ := Real.sqrt_pos.mpr hρ
  have he1 : √ρ ≤ 1 := Real.sqrt_le_one.mpr hρ1
  have hee : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ.le
  set e := √ρ with he
  have h1 : 1 / e * (ρ * a) = a * e := by rw [← hee]; field_simp
  have h2 : (2 * (1 / e) + 3) * x ≤ 5 * b * e := by
    calc _ ≤ (2 * (1 / e) + 3) * (b * ρ) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = b * (2 * e + 3 * (e * e)) := by rw [← hee]; field_simp
      _ ≤ b * (5 * e) := mul_le_mul_of_nonneg_left (by nlinarith) hb
      _ = _ := by ring
  have h3 : 3 * y ≤ 3 * c * e := by
    have h4 : c * ρ ≤ c * e := mul_le_mul_of_nonneg_left (by nlinarith) hc
    linarith
  rw [h1]; linarith

theorem clt_cut_rate (K : ℕ) (hK : 2 ≤ K) (σ : ℝ) (hσ : 0 < σ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ℕ) (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (A A' : CVArray Z K b) (Λ m ρ : ℝ),
      2 ≤ b → 1 ≤ m → A'.Stab P 2 Λ → σ ^ 2 ≤ A.s2 P → Measurable (NormalApprox.W A P) →
      Integrable (fun x => NormalApprox.W A P x - m * NormalApprox.W A' P x) (sampleLaw K b P) → 0 < ρ →
      m ^ 3 * (Λ / √((K : ℝ) * b)) ≤ ρ → ∫ x, |NormalApprox.W A P x - m * NormalApprox.W A' P x| ∂sampleLaw K b P ≤ ρ →
      |A.s2 P - m ^ 2 * A'.s2 P| ≤ ρ →
        ∀ u : ℝ, |(sampleLaw K b P).real {x | NormalApprox.W A P x ≤ u * √(A.s2 P)} - (gaussianReal 0 1).real (Set.Iic u)| ≤ C * √ρ := by
  obtain ⟨C, hC0, hC⟩ := NormalApprox.Lam_L2.{u} K hK 2
  set D : ℝ := 8 * (16 + K) with hD
  have hD0 : 0 ≤ D := by positivity
  set ρ₀ : ℝ := min 1 (3 / 4 * σ ^ 2) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min one_pos (by positivity)
  set C₁ : ℝ := (1 / σ + 1 / σ ^ 2) + 5 * (D * (8 / σ ^ 3)) + 3 * ((C + 1) / 2 * (4 / σ ^ 2)) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨1 / √ρ₀ + (C₁ + 1), by positivity, ?_⟩
  intro b Z _ P _ A A' Λ m ρ hb hm hS hs2 hWAm hWi hρ hΛρ hWρ hsρ u
  have hsq0 : 0 ≤ √ρ := Real.sqrt_nonneg _
  rcases lt_or_ge ρ₀ ρ with hbig | hρρ₀
  ·
    have h1 : |(sampleLaw K b P).real {x | NormalApprox.W A P x ≤ u * √(A.s2 P)} - (gaussianReal 0 1).real (Set.Iic u)| ≤ 1 := by
      have a1 : 0 ≤ (sampleLaw K b P).real {x | NormalApprox.W A P x ≤ u * √(A.s2 P)} := measureReal_nonneg
      have a2 : (sampleLaw K b P).real {x | NormalApprox.W A P x ≤ u * √(A.s2 P)} ≤ 1 := measureReal_le_one
      have a3 : 0 ≤ (gaussianReal 0 1).real (Set.Iic u) := measureReal_nonneg
      have a4 : (gaussianReal 0 1).real (Set.Iic u) ≤ 1 := measureReal_le_one
      rw [abs_le]; constructor <;> linarith
    have h2 : 1 ≤ 1 / √ρ₀ * √ρ := by
      rw [one_div_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hρ₀0), one_mul]
      exact Real.sqrt_le_sqrt hbig.le
    calc _ ≤ 1 := h1
      _ ≤ 1 / √ρ₀ * √ρ := h2
      _ ≤ (1 / √ρ₀ + (C₁ + 1)) * √ρ := mul_le_mul_of_nonneg_right (by linarith) hsq0
  have hρ1 : ρ ≤ 1 := hρρ₀.trans (min_le_left _ _)
  have hρσ : ρ ≤ 3 / 4 * σ ^ 2 := hρρ₀.trans (min_le_right _ _)
  have hn := NormalApprox.npos hK hb
  have hm0 : 0 < m := by linarith
  have hΛ1 := hS.one_le
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hs2pos : 0 < A.s2 P := lt_of_lt_of_le (by positivity) hs2
  have hs2' : σ ^ 2 / 4 ≤ m ^ 2 * A'.s2 P := by
    have h1 := (abs_le.mp (hsρ.trans hρσ)).2
    linarith
  have hs2'pos : 0 < A'.s2 P := by
    by_contra hcon
    have h1 : m ^ 2 * A'.s2 P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hcon)
    have h2 : 0 < σ ^ 2 / 4 := by positivity
    linarith
  set μ := sampleLaw K b P with hμ
  set s := √(A.s2 P) with hs
  set s' := √(A'.s2 P) with hs'
  have hs0 : 0 < s := Real.sqrt_pos.mpr hs2pos
  have hs'0 : 0 < s' := Real.sqrt_pos.mpr hs2'pos
  have hss : s ^ 2 = A.s2 P := Real.sq_sqrt hs2pos.le
  have hss' : s' ^ 2 = A'.s2 P := Real.sq_sqrt hs2'pos.le
  have hσs : σ ≤ s := Real.le_sqrt_of_sq_le hs2
  have hσs' : σ / (2 * m) ≤ s' := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  set rn := √((K : ℝ) * b) with hrn
  have hrn0 : 0 < rn := Real.sqrt_pos.mpr hn
  have hrn2 : rn ^ 2 = (K : ℝ) * b := Real.sq_sqrt hn.le
  obtain ⟨hWm, B, hWB⟩ := NormalApprox.BM_W A' P hS.bdd hK hb
  obtain ⟨hLm, G, hLG⟩ := NormalApprox.BM_Lam A' P hS.bdd
  have he : ∫ x, |NormalApprox.Lam A' P x - s' ^ 2| ∂μ ≤ (C + 1) / 2 * (Λ / rn) := by
    have h1 := NormalApprox.int_abs_le μ ((NormalApprox.BM_Lam A' P hS.bdd).sub (NormalApprox.BM.const (s' ^ 2))) hrn0
    refine h1.trans ?_
    have h2 := hC b Z P A' Λ hb hS
    rw [← hss'] at h2
    have h3 : rn * ∫ x, (NormalApprox.Lam A' P x - s' ^ 2) ^ 2 ∂μ ≤ C * (Λ / rn) := by
      refine (mul_le_mul_of_nonneg_left h2 hrn0.le).trans (le_of_eq ?_)
      rw [← hrn2]; field_simp
    have h4 : 1 / rn ≤ Λ / rn := div_le_div_of_nonneg_right hΛ1 hrn0.le
    linarith
  have hrle : 4 * (2 : ℝ) * (4 * 2 ^ 2 + K * Λ) / rn ≤ D * (Λ / rn) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hrn0.le
    rw [hD]; nlinarith
  have hmeas : Measurable fun x => NormalApprox.W A P x / s := hWAm.div_const s
  have hmeas' : Measurable fun x => NormalApprox.W A' P x / s' := hWm.div_const s'
  obtain ⟨hdi, hdiff⟩ := std_diff P hK hb hS.bdd hσ hm0 hs2 hs2'pos hWi hρ hWρ hsρ
  have hρ0' : 0 ≤ Λ / rn := by positivity
  have hinv : 1 / s' ≤ 2 * m / σ := by
    rw [div_le_div_iff₀ hs'0 hσ]
    rw [div_le_iff₀ (by positivity)] at hσs'
    linarith
  have hinv0 : 0 ≤ 1 / s' := by positivity
  have h2 : (C + 1) / 2 * (Λ / rn) / s' ^ 2 ≤ (C + 1) / 2 * (4 / σ ^ 2) * ρ := by
    have h4 : (1 / s') ^ 2 ≤ (2 * m / σ) ^ 2 := pow_le_pow_left₀ hinv0 hinv 2
    have h5 : m ^ 2 ≤ m ^ 3 := pow_le_pow_right₀ hm (by norm_num)
    calc (C + 1) / 2 * (Λ / rn) / s' ^ 2 = (C + 1) / 2 * (Λ / rn) * (1 / s') ^ 2 := by rw [one_div, inv_pow]; rfl
      _ ≤ (C + 1) / 2 * (Λ / rn) * (2 * m / σ) ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (C + 1) / 2 * (4 / σ ^ 2) * (m ^ 2 * (Λ / rn)) := by rw [div_pow]; ring
      _ ≤ (C + 1) / 2 * (4 / σ ^ 2) * ρ :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h5 hρ0').trans hΛρ) (by positivity)
  have h3 : 4 * (2 : ℝ) * (4 * 2 ^ 2 + K * Λ) / rn / s' ^ 3 ≤ D * (8 / σ ^ 3) * ρ := by
    have h4 : (1 / s') ^ 3 ≤ (2 * m / σ) ^ 3 := pow_le_pow_left₀ hinv0 hinv 3
    calc 4 * (2 : ℝ) * (4 * 2 ^ 2 + K * Λ) / rn / s' ^ 3 = 4 * (2 : ℝ) * (4 * 2 ^ 2 + K * Λ) / rn * (1 / s') ^ 3 := by
          rw [one_div, inv_pow]; rfl
      _ ≤ D * (Λ / rn) * (2 * m / σ) ^ 3 := mul_le_mul hrle h4 (by positivity) (by positivity)
      _ = D * (8 / σ ^ 3) * (m ^ 3 * (Λ / rn)) := by rw [div_pow]; ring
      _ ≤ D * (8 / σ ^ 3) * ρ := mul_le_mul_of_nonneg_left hΛρ (by positivity)
  have he0 : 0 < √ρ := Real.sqrt_pos.mpr hρ
  have hfin := kolm_transfer μ hmeas hmeas' hdi he0 hdiff (fun z => Stein.stein_smooth μ hWm hWB hLm hLG hs'0 (NormalApprox.stein A' P hK hb hS) he
    (h := Stein.ramp z (√ρ)) (l := 1 / √ρ) (by positivity) (Stein.ramp_nonneg z _) (Stein.ramp_le_one z _) (Stein.ramp_lip he0 z)) u
  have hcount := hfin.trans (rate_count (a := 1 / σ + 1 / σ ^ 2) hρ hρ1 (by positivity) (by positivity) h3 h2)
  have hset : {x | NormalApprox.W A P x / s ≤ u} = {x | NormalApprox.W A P x ≤ u * s} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [div_le_iff₀ hs0]
  rw [hset] at hcount
  refine hcount.trans (mul_le_mul_of_nonneg_right ?_ hsq0)
  have h5 : 0 ≤ 1 / √ρ₀ := by positivity
  rw [hC₁]; linarith

end CVNet
