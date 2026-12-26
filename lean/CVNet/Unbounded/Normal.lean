import CVNet.Unbounded.Cover
/-! # Normal approximation for unbounded procedures -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

theorem charFun_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {U V : Ω → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hi : Integrable (fun x => U x - V x) μ) (t : ℝ) :
    ‖charFun (μ.map U) t - charFun (μ.map V) t‖ ≤ |t| * ∫ x, |U x - V x| ∂μ := by
  have hint : ∀ {f : Ω → ℝ}, Measurable f → Integrable (fun x => Complex.exp (↑t * ↑(f x) * Complex.I)) μ := by
    intro f hf
    refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, charFun_apply_real, integral_map hU.aemeasurable (by fun_prop), integral_map hV.aemeasurable (by fun_prop),
    ← integral_sub (hint hU) (hint hV), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.abs.const_mul _) (ae_of_all _ fun x => ?_)
  have h1 : Complex.exp (↑t * ↑(U x) * Complex.I) - Complex.exp (↑t * ↑(V x) * Complex.I)
      = Complex.exp (↑(t * V x) * Complex.I) * (Complex.exp (Complex.I * ↑(t * (U x - V x))) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    · push_cast; ring
    · push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul]

theorem int_abs_W_le {K b : ℕ} {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (A : CVArray Z K b)
    {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hK : 2 ≤ K) (hb : 2 ≤ b) :
    ∫ x, |NormalApprox.W A P x| ∂sampleLaw K b P ≤ √(A.s2 P) := by
  have hW : BM (fun x => NormalApprox.W A P x) := NormalApprox.BM_W A P hM hK hb
  have hn := NormalApprox.npos hK hb
  have h1 : A.s2 P = ∫ x, |NormalApprox.W A P x| ^ 2 ∂sampleLaw K b P := by
    unfold CVArray.s2
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = |NormalApprox.W A P x| ^ 2
    rw [sq_abs, NormalApprox.W, mul_pow, Real.sq_sqrt hn.le]
  refine Real.le_sqrt_of_sq_le ?_
  rw [h1]
  have h2 := integral_sq_sub_mean_le (sampleLaw K b P) hW.abs 0
  have h3 : 0 ≤ ∫ x, (|NormalApprox.W A P x| - ∫ u, |NormalApprox.W A P u| ∂sampleLaw K b P) ^ 2 ∂sampleLaw K b P := integral_nonneg fun _ => sq_nonneg _
  set c := ∫ u, |NormalApprox.W A P u| ∂sampleLaw K b P with hc
  have h4 : ∫ x, (|NormalApprox.W A P x| - c) ^ 2 ∂sampleLaw K b P = ∫ x, |NormalApprox.W A P x| ^ 2 ∂sampleLaw K b P - c ^ 2 := by
    have h5 : ∀ x, (|NormalApprox.W A P x| - c) ^ 2 = |NormalApprox.W A P x| ^ 2 - (2 * c * |NormalApprox.W A P x| - c ^ 2) := fun x => by ring
    simp only [h5]
    rw [integral_sub (hW.abs.pow 2).integrable ((hW.abs.const_mul _).sub (BM.const _)).integrable,
      integral_sub (hW.abs.const_mul _).integrable (BM.const _).integrable, integral_const_mul, ← hc]
    simp; ring
  linarith

theorem clt_cut (K : ℕ) (hK : 2 ≤ K) (σ : ℝ) (hσ : 0 < σ) (η : ℝ) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (b : ℕ) (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (A A' : CVArray Z K b) (Λ m : ℝ),
      2 ≤ b → 1 ≤ m → A'.Stab P 2 Λ → σ ^ 2 ≤ A.s2 P → Measurable (NormalApprox.W A P) →
      Integrable (fun x => NormalApprox.W A P x - m * NormalApprox.W A' P x) (sampleLaw K b P) →
      m ^ 3 * (Λ / √((K : ℝ) * b)) ≤ δ → ∫ x, |NormalApprox.W A P x - m * NormalApprox.W A' P x| ∂sampleLaw K b P ≤ δ →
      |A.s2 P - m ^ 2 * A'.s2 P| ≤ δ →
        ∀ u : ℝ, |(sampleLaw K b P).real {x | NormalApprox.W A P x ≤ u * √(A.s2 P)} - (gaussianReal 0 1).real (Set.Iic u)| ≤ η := by
  obtain ⟨C, hC0, hC⟩ := NormalApprox.Lam_L2.{u} K hK 2
  set D : ℝ := 8 * (16 + K) with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨δ, hδ0, hδ⟩ := NormalApprox.cdf_close_of_charFun η hη
    (fun t => 2 * (t ^ 2 * ((C + 1) / 2 * (4 / σ ^ 2)) + |t| ^ 3 * (D * (8 / σ ^ 3))) + |t| * (1 / σ + 1 / σ ^ 2))
  refine ⟨min δ (3 / 4 * σ ^ 2), lt_min hδ0 (by positivity), ?_⟩
  intro b Z _ P _ A A' Λ m hb hm hS hs2 hWAm hWi hΛδ hWδ hsδ u
  have hn := NormalApprox.npos hK hb
  have hm0 : 0 < m := by linarith
  have hΛ1 := hS.one_le
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hs2pos : 0 < A.s2 P := lt_of_lt_of_le (by positivity) hs2
  have hs2' : σ ^ 2 / 4 ≤ m ^ 2 * A'.s2 P := by
    have h1 := (abs_le.mp (hsδ.trans (min_le_right _ _))).2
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
  have hr0 : 0 ≤ 4 * (2 : ℝ) * (4 * 2 ^ 2 + K * Λ) / rn := by positivity
  have hrle : 4 * (2 : ℝ) * (4 * 2 ^ 2 + K * Λ) / rn ≤ D * (Λ / rn) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hrn0.le
    rw [hD]; nlinarith
  have hmeas : Measurable fun x => NormalApprox.W A P x / s := hWAm.div_const s
  have hmeas' : Measurable fun x => NormalApprox.W A' P x / s' := hWm.div_const s'
  have hW'i : Integrable (fun x => NormalApprox.W A' P x) μ := Integrable.of_bound hWm.aestronglyMeasurable B (ae_of_all _ fun x => hWB x)
  have hrw : ∀ x, NormalApprox.W A P x / s - NormalApprox.W A' P x / s' = (NormalApprox.W A P x - m * NormalApprox.W A' P x) / s + NormalApprox.W A' P x * (m / s - 1 / s') := by
    intro x; ring
  have hdi : Integrable (fun x => NormalApprox.W A P x / s - NormalApprox.W A' P x / s') μ := by
    simp only [hrw]
    exact (hWi.div_const s).add (hW'i.mul_const _)
  have hdiff : ∫ x, |NormalApprox.W A P x / s - NormalApprox.W A' P x / s'| ∂μ ≤ δ * (1 / σ + 1 / σ ^ 2) := by
    have h1 : ∫ x, |NormalApprox.W A P x / s - NormalApprox.W A' P x / s'| ∂μ
        ≤ ∫ x, (|NormalApprox.W A P x - m * NormalApprox.W A' P x| / s + |NormalApprox.W A' P x| * |m / s - 1 / s'|) ∂μ := by
      refine integral_mono hdi.abs ((hWi.abs.div_const s).add (hW'i.abs.mul_const _)) fun x => ?_
      show |NormalApprox.W A P x / s - NormalApprox.W A' P x / s'| ≤ _
      rw [hrw x]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_div, abs_of_pos hs0, abs_mul]
    refine h1.trans ?_
    rw [integral_add (hWi.abs.div_const s) (hW'i.abs.mul_const _), integral_div, integral_mul_const]
    have h2 : (∫ x, |NormalApprox.W A P x - m * NormalApprox.W A' P x| ∂μ) / s ≤ δ / σ :=
      div_le_div₀ hδ0.le (hWδ.trans (min_le_left _ _)) hσ hσs
    have h3 : (∫ x, |NormalApprox.W A' P x| ∂μ) * |m / s - 1 / s'| ≤ δ / σ ^ 2 := by
      have h4 : (∫ x, |NormalApprox.W A' P x| ∂μ) * |m / s - 1 / s'| ≤ s' * |m / s - 1 / s'| :=
        mul_le_mul_of_nonneg_right (int_abs_W_le P A' hS.bdd hK hb) (abs_nonneg _)
      refine h4.trans ?_
      have h5 : s' * |m / s - 1 / s'| = |m * s' - s| / s := by
        rw [← abs_of_pos hs'0, ← abs_mul, abs_of_pos hs'0]
        have h6 : s' * (m / s - 1 / s') = (m * s' - s) / s := by field_simp
        rw [h6, abs_div, abs_of_pos hs0]
      rw [h5]
      have h7 : |m * s' - s| * s ≤ δ := by
        have h8 : |m * s' - s| * (m * s' + s) = |A.s2 P - m ^ 2 * A'.s2 P| := by
          have hp : 0 ≤ m * s' + s := by positivity
          calc |m * s' - s| * (m * s' + s) = |m * s' - s| * |m * s' + s| := by rw [abs_of_nonneg hp]
            _ = |(m * s' - s) * (m * s' + s)| := (abs_mul _ _).symm
            _ = |s ^ 2 - m ^ 2 * s' ^ 2| := by rw [abs_sub_comm (s ^ 2)]; congr 1; ring
            _ = _ := by rw [hss, hss']
        calc |m * s' - s| * s ≤ |m * s' - s| * (m * s' + s) := mul_le_mul_of_nonneg_left (by nlinarith [mul_pos hm0 hs'0]) (abs_nonneg _)
          _ ≤ δ := by rw [h8]; exact hsδ.trans (min_le_left _ _)
      calc |m * s' - s| / s = |m * s' - s| * s / s ^ 2 := by field_simp
        _ ≤ δ / σ ^ 2 := div_le_div₀ hδ0.le h7 (by positivity) (pow_le_pow_left₀ hσ.le hσs 2)
    calc _ ≤ δ / σ + δ / σ ^ 2 := add_le_add h2 h3
      _ = δ * (1 / σ + 1 / σ ^ 2) := by ring
  have hfin := hδ (μ.map fun x => NormalApprox.W A P x / s) ((Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance) ?_ u
  · rw [map_measureReal_apply hmeas measurableSet_Iic] at hfin
    have hset : (fun x => NormalApprox.W A P x / s) ⁻¹' Set.Iic u = {x | NormalApprox.W A P x ≤ u * s} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      rw [div_le_iff₀ hs0]
    rw [hset] at hfin
    exact hfin
  · intro t
    have h1 := NormalApprox.charFun_bound μ hWm hWB hLm hLG hs'0 hr0 (NormalApprox.stein A' P hK hb hS) he t
    have h0 := charFun_sub_le μ hmeas hmeas' hdi t
    have hρ0 : 0 ≤ Λ / rn := by positivity
    have hρ : m ^ 3 * (Λ / rn) ≤ δ := hΛδ.trans (min_le_left _ _)
    have hinv : 1 / s' ≤ 2 * m / σ := by
      rw [div_le_div_iff₀ hs'0 hσ]
      rw [div_le_iff₀ (by positivity)] at hσs'
      linarith
    have hinv0 : 0 ≤ 1 / s' := by positivity
    have h2 : (C + 1) / 2 * (Λ / rn) / s' ^ 2 ≤ (C + 1) / 2 * (4 / σ ^ 2) * δ := by
      have h4 : (1 / s') ^ 2 ≤ (2 * m / σ) ^ 2 := pow_le_pow_left₀ hinv0 hinv 2
      have h5 : m ^ 2 ≤ m ^ 3 := pow_le_pow_right₀ hm (by norm_num)
      calc (C + 1) / 2 * (Λ / rn) / s' ^ 2 = (C + 1) / 2 * (Λ / rn) * (1 / s') ^ 2 := by rw [one_div, inv_pow]; rfl
        _ ≤ (C + 1) / 2 * (Λ / rn) * (2 * m / σ) ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (C + 1) / 2 * (4 / σ ^ 2) * (m ^ 2 * (Λ / rn)) := by rw [div_pow]; ring
        _ ≤ (C + 1) / 2 * (4 / σ ^ 2) * δ :=
            mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h5 hρ0).trans hρ) (by positivity)
    have h3 : 4 * (2 : ℝ) * (4 * 2 ^ 2 + K * Λ) / rn / s' ^ 3 ≤ D * (8 / σ ^ 3) * δ := by
      have h4 : (1 / s') ^ 3 ≤ (2 * m / σ) ^ 3 := pow_le_pow_left₀ hinv0 hinv 3
      calc 4 * (2 : ℝ) * (4 * 2 ^ 2 + K * Λ) / rn / s' ^ 3 = 4 * (2 : ℝ) * (4 * 2 ^ 2 + K * Λ) / rn * (1 / s') ^ 3 := by
            rw [one_div, inv_pow]; rfl
        _ ≤ D * (Λ / rn) * (2 * m / σ) ^ 3 := mul_le_mul hrle h4 (by positivity) (by positivity)
        _ = D * (8 / σ ^ 3) * (m ^ 3 * (Λ / rn)) := by rw [div_pow]; ring
        _ ≤ D * (8 / σ ^ 3) * δ := mul_le_mul_of_nonneg_left hρ (by positivity)
    calc ‖charFun (μ.map fun x => NormalApprox.W A P x / s) t - charFun (gaussianReal 0 1) t‖
        ≤ ‖charFun (μ.map fun x => NormalApprox.W A P x / s) t - charFun (μ.map fun x => NormalApprox.W A' P x / s') t‖
          + ‖charFun (μ.map fun x => NormalApprox.W A' P x / s') t - charFun (gaussianReal 0 1) t‖ := by
            rw [← sub_add_sub_cancel (charFun (μ.map fun x => NormalApprox.W A P x / s) t) (charFun (μ.map fun x => NormalApprox.W A' P x / s') t)]
            exact norm_add_le _ _
      _ ≤ |t| * (δ * (1 / σ + 1 / σ ^ 2))
          + 2 * (t ^ 2 * ((C + 1) / 2 * (4 / σ ^ 2) * δ) + |t| ^ 3 * (D * (8 / σ ^ 3) * δ)) := by
            refine add_le_add (h0.trans (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))) (h1.trans ?_)
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
            · exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
            · exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = δ * (2 * (t ^ 2 * ((C + 1) / 2 * (4 / σ ^ 2)) + |t| ^ 3 * (D * (8 / σ ^ 3))) + |t| * (1 / σ + 1 / σ ^ 2)) := by ring

end CVNet
