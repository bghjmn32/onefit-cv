import NetPrice.OneMain
import NetPrice.Lower
/-! # Upper bound: a widened interval covers uniformly on the class -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace NetPrice
open PriceOfTable CVNet
universe u v
variable {κ : Const}

section rule
variable {K b : ℕ} {𝒰 : Type v}

/-- Mean of the table (this is `R̂`). -/
noncomputable def tMean (t : Pt K b → ℝ) : ℝ := (∑ p, t p) / ((K : ℝ) * b)

/-- Average within-fold sample variance of the table (this is `D̂`). -/
noncomputable def tVar (t : Pt K b → ℝ) : ℝ :=
  (∑ k : Fin K, (∑ i : Fin b, (t (k, i) - (∑ u : Fin b, t (k, u)) / b) ^ 2) / ((b : ℝ) - 1)) / K

/-- Left endpoint `R̂ - z √(m D̂ / n)`, computed from the table alone (no seed). -/
noncomputable def loT (z m : ℝ) (q : (Pt K b → ℝ) × 𝒰) : ℝ := tMean q.1 - z * √(m * tVar q.1 / ((K : ℝ) * b))
/-- Right endpoint `R̂ + z √(m D̂ / n)`. -/
noncomputable def hiT (z m : ℝ) (q : (Pt K b → ℝ) × 𝒰) : ℝ := tMean q.1 + z * √(m * tVar q.1 / ((K : ℝ) * b))

theorem measurable_tMean : Measurable (tMean : (Pt K b → ℝ) → ℝ) := by unfold tMean; fun_prop
theorem measurable_tVar : Measurable (tVar : (Pt K b → ℝ) → ℝ) := by unfold tVar; fun_prop

theorem measurable_half (z m : ℝ) : Measurable fun t : Pt K b → ℝ => z * √(m * tVar t / ((K : ℝ) * b)) :=
  (((measurable_tVar.const_mul m).div_const _).sqrt).const_mul z

variable [MeasurableSpace 𝒰]

theorem measurable_loT (z m : ℝ) : Measurable (loT z m : (Pt K b → ℝ) × 𝒰 → ℝ) :=
  (measurable_tMean.comp measurable_fst).sub ((measurable_half z m).comp measurable_fst)

theorem measurable_hiT (z m : ℝ) : Measurable (hiT z m : (Pt K b → ℝ) × 𝒰 → ℝ) :=
  (measurable_tMean.comp measurable_fst).add ((measurable_half z m).comp measurable_fst)

end rule

section inst
variable (I : Inst.{u} κ) {𝒰 : Type v} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]

omit [MeasurableSpace 𝒰] in
theorem loT_eq (z m : ℝ) (x : I.Ω) (s : 𝒰) :
    loT z m (tbl I x, s) = I.cv.Rhat x - z * √(m * I.cv.Dhat x / I.n) := rfl
omit [MeasurableSpace 𝒰] in
theorem hiT_eq (z m : ℝ) (x : I.Ω) (s : 𝒰) :
    hiT z m (tbl I x, s) = I.cv.Rhat x + z * √(m * I.cv.Dhat x / I.n) := rfl

theorem cover_rule {z m : ℝ} : tableCover I ν (loT z m) (hiT z m)
    = I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(m * I.cv.Dhat x)} := by
  have hn := I.n_pos
  have hs : 0 < √(I.n) := Real.sqrt_pos.2 hn
  have e : {q : I.Ω × 𝒰 | loT z m (tbl I q.1, q.2) ≤ I.cv.Rbar I.P q.1 ∧ I.cv.Rbar I.P q.1 ≤ hiT z m (tbl I q.1, q.2)}
      = {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(m * I.cv.Dhat x)} ×ˢ Set.univ := by
    ext ⟨x, s⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, loT_eq, hiT_eq]
    have e1 : √(m * I.cv.Dhat x / I.n) = √(m * I.cv.Dhat x) / √(I.n) := Real.sqrt_div' _ hn.le
    have e2 : z * (√(m * I.cv.Dhat x) / √(I.n)) = (z * √(m * I.cv.Dhat x)) / √(I.n) := by ring
    rw [e1, e2, abs_mul, abs_of_pos hs]
    set w := z * √(m * I.cv.Dhat x)
    have e3 : √(I.n) * |I.cv.Rhat x - I.cv.Rbar I.P x| ≤ w ↔ |I.cv.Rhat x - I.cv.Rbar I.P x| ≤ w / √(I.n) := by
      rw [le_div_iff₀ hs, mul_comm]
    rw [e3, abs_le]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩
  unfold tableCover
  rw [e, measureReal_prod_prod, probReal_univ, mul_one]

theorem width_rule {z m : ℝ} : tableWidth I ν (loT z m) (hiT z m)
    = ∫⁻ x, ENNReal.ofReal (2 * z * √(m * I.cv.Dhat x / I.n)) ∂I.law := by
  have mD : Measurable fun x : I.Ω => I.cv.Dhat x := (I.cv.bm_Dhat (cond_bdd κ I)).1
  have mf : Measurable fun x : I.Ω => ENNReal.ofReal (2 * z * √(m * I.cv.Dhat x / I.n)) :=
    ((((mD.const_mul m).div_const _).sqrt).const_mul _).ennreal_ofReal
  have h := (measurePreserving_fst (μ := I.law) (ν := ν)).lintegral_comp mf
  rw [← h]
  unfold tableWidth
  refine lintegral_congr fun q => ?_
  rw [loT_eq, hiT_eq]
  congr 1; ring

end inst

theorem small_n (κ : Const) {c y t : ℝ} (hc : 0 ≤ c) (hy : 0 < y) (ht : 0 < t) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → c * I.n ^ (-y) ≤ t := by
  obtain ⟨N, hN⟩ := Pooled.exists_nat_rpow_le c hy ht
  refine ⟨N, fun I hb => le_trans (mul_le_mul_of_nonneg_left ?_ hc) (hN I.b hb)⟩
  have hb0 : (0 : ℝ) < I.b := by have := I.two_le_b; exact_mod_cast (by omega : 0 < I.b)
  exact Real.rpow_le_rpow_of_nonpos hb0 (b_le_n I) (by linarith)

theorem cover_factor (κ : Const) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {mb : ℝ} (hmb : 0 ≤ mb)
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      ∀ m, 0 ≤ m → m ≤ mb → I.cv.s2 I.P ≤ m * I.cv.Dn I.P + r →
        1 - α - η ≤ I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(m * I.cv.Dhat x)} := by
  obtain ⟨δ, hδ, H⟩ := cover_of_L1.{u} κ.K κ.two_le_K κ.M σ hσ hz (η / 2) (half_pos hη)
  obtain ⟨C₁, hC₁1, hS⟩ := stab_of_training.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨C₂, hC₂0, hL⟩ := Dhat_L1.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := small_n.{u} κ (c := C₁) (y := 1 / 4) (by linarith) (by norm_num) hδ
  obtain ⟨N₂, hN₂⟩ := small_n.{u} κ (c := mb * C₂) (y := 1 / 4) (by positivity) (by norm_num)
    (show 0 < δ * (η / 4) by positivity)
  refine ⟨δ * (η / 4), by positivity, max N₁ N₂, fun I hNb hs2 m hm hmm hle => ?_⟩
  have hn := I.n_pos
  have hΛ : C₁ * I.n ^ (1 / 4 : ℝ) / √((κ.K : ℝ) * I.b) ≤ δ := by
    refine le_trans (le_of_eq ?_) (hN₁ I ((le_max_left _ _).trans hNb))
    change C₁ * I.n ^ (1 / 4 : ℝ) / √(I.n) = _
    rw [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hn]; norm_num
  obtain ⟨iD, hD⟩ := hL I
  set D := I.cv.Dn I.P with hDdef
  set s := I.cv.s2 I.P with hsdef
  set V : I.Ω → ℝ := fun x => s + m * (I.cv.Dhat x - D) - max 0 (s - m * D) with hV
  have iV : Integrable V I.law :=
    ((integrable_const _).add ((iD.sub (integrable_const _)).const_mul m)).sub (integrable_const _)
  have iA : Integrable (fun x => |I.cv.Dhat x - D|) I.law := (iD.sub (integrable_const _)).abs
  have hr0 : 0 ≤ max 0 (s - m * D) := le_max_left _ _
  have hr1 : max 0 (s - m * D) ≤ δ * (η / 4) := max_le (by positivity) (by linarith)
  have hE : ∫ x, |V x - s| ∂I.law ≤ δ * (η / 2) := by
    have h1 : ∫ x, |V x - s| ∂I.law ≤ ∫ x, (m * |I.cv.Dhat x - D| + δ * (η / 4)) ∂I.law := by
      refine integral_mono (iV.sub (integrable_const _)).abs ((iA.const_mul m).add (integrable_const _)) fun x => ?_
      have e : V x - s = m * (I.cv.Dhat x - D) - max 0 (s - m * D) := by simp only [hV]; ring
      simp only
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hm, abs_of_nonneg hr0]
      linarith
    have h2 : ∫ x, (m * |I.cv.Dhat x - D| + δ * (η / 4)) ∂I.law
        = m * ∫ x, |I.cv.Dhat x - D| ∂I.law + δ * (η / 4) := by
      rw [integral_add (iA.const_mul m) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    have h3 : m * ∫ x, |I.cv.Dhat x - D| ∂I.law ≤ δ * (η / 4) := by
      have h4 := hN₂ I ((le_max_right _ _).trans hNb)
      have h5 : (0 : ℝ) ≤ C₂ * I.n ^ (-(1 / 2 : ℝ) + 1 / 4) := mul_nonneg hC₂0 (Real.rpow_nonneg hn.le _)
      calc m * ∫ x, |I.cv.Dhat x - D| ∂I.law ≤ m * (C₂ * I.n ^ (-(1 / 2 : ℝ) + 1 / 4)) :=
            mul_le_mul_of_nonneg_left hD hm
        _ ≤ mb * (C₂ * I.n ^ (-(1 / 2 : ℝ) + 1 / 4)) := mul_le_mul_of_nonneg_right hmm h5
        _ = mb * C₂ * I.n ^ (-(1 / 4) : ℝ) := by
            rw [show (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) by norm_num]; ring
        _ ≤ _ := h4
    linarith
  have h := H I.b I.Z I.P I.cv (C₁ * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hS I) hs2 hΛ V iV
  have h6 : (∫ x, |V x - s| ∂I.law) / δ ≤ η / 2 := by rw [div_le_iff₀ hδ]; linarith
  have h7 := (abs_le.1 h).1
  have h8 : I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(V x)}
      ≤ I.law.real {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(m * I.cv.Dhat x)} := by
    refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hx ⊢
    refine le_trans hx (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hz.1.le)
    simp only [hV]
    have := le_max_right 0 (s - m * D)
    nlinarith
  have h9 : -(η / 2 + (∫ x, |V x - s| ∂I.law) / δ)
      ≤ I.law.real {x | |√((κ.K : ℝ) * I.b) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(V x)} - (1 - α) := h7
  linarith

theorem width_factor (κ : Const) {σ : ℝ} (hσ : 0 < σ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ I : Inst.{u} κ,
    N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → ∀ m, 0 ≤ m → ∀ z, 0 ≤ z →
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        tableWidth I ν (loT z m) (hiT z m)
          ≤ ENNReal.ofReal ((1 + η) * √m * (2 * z * √(I.cv.Dn I.P / I.n))) := by
  obtain ⟨C, hC0, hL⟩ := Dhat_L1.{u} κ (ε := 1 / 4) (by norm_num)
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  obtain ⟨N, hN⟩ := small_n.{u} κ (c := C) (y := 1 / 4) hC0 (by norm_num) (show 0 < η * (σ ^ 2 / κ.K) by positivity)
  refine ⟨N, fun I hNb hs2 m hm z hz 𝒰 _ ν _ => ?_⟩
  have hn := I.n_pos
  obtain ⟨iD, hD⟩ := hL I
  have hsd := (s2_decomp κ.two_le_K (Nat.le_of_succ_le I.two_le_b) I.P I.cv (cond_bdd κ I)).2
  set D := I.cv.Dn I.P with hDdef
  have hDσ : σ ^ 2 / κ.K ≤ D := by rw [div_le_iff₀ hK0]; linarith
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hDσ
  have hsD : 0 < √D := Real.sqrt_pos.2 hDpos
  have hsD2 : √D * √D = D := Real.mul_self_sqrt hDpos.le
  have iA : Integrable (fun x => |I.cv.Dhat x - D|) I.law := (iD.sub (integrable_const _)).abs
  have hE : ∫ x, |I.cv.Dhat x - D| ∂I.law ≤ η * D := by
    refine hD.trans ?_
    rw [show (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) by norm_num]
    exact (hN I hNb).trans (mul_le_mul_of_nonneg_left hDσ hη.le)
  set c : ℝ := 2 * z * (√m / √(I.n)) with hc
  have hc0 : 0 ≤ c := by positivity
  have pt : ∀ x, 2 * z * √(m * I.cv.Dhat x / I.n) ≤ c * (√D + |I.cv.Dhat x - D| / √D) := by
    intro x
    have e1 : √(m * I.cv.Dhat x / I.n) = √m / √(I.n) * √(I.cv.Dhat x) := by
      rw [Real.sqrt_div' _ hn.le, Real.sqrt_mul hm]; ring
    have h1 : √(I.cv.Dhat x) ≤ √D + |I.cv.Dhat x - D| / √D := by
      have h0 : 0 ≤ |I.cv.Dhat x - D| / √D := by positivity
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h2 : √D * (|I.cv.Dhat x - D| / √D) = |I.cv.Dhat x - D| := by field_simp
      have h3 := le_abs_self (I.cv.Dhat x - D)
      nlinarith [abs_nonneg (I.cv.Dhat x - D)]
    rw [e1, hc]
    calc 2 * z * (√m / √(I.n) * √(I.cv.Dhat x)) = 2 * z * (√m / √(I.n)) * √(I.cv.Dhat x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hc0
  have iG : Integrable (fun x => c * (√D + |I.cv.Dhat x - D| / √D)) I.law :=
    ((integrable_const _).add (iA.div_const _)).const_mul c
  rw [width_rule I ν]
  calc ∫⁻ x, ENNReal.ofReal (2 * z * √(m * I.cv.Dhat x / I.n)) ∂I.law
      ≤ ∫⁻ x, ENNReal.ofReal (c * (√D + |I.cv.Dhat x - D| / √D)) ∂I.law :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (pt x)
    _ = ENNReal.ofReal (∫ x, c * (√D + |I.cv.Dhat x - D| / √D) ∂I.law) :=
        (ofReal_integral_eq_lintegral_ofReal iG (Filter.Eventually.of_forall fun x => by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_add (integrable_const _) (iA.div_const _), integral_const, probReal_univ,
          one_smul, integral_div]
        have h1 : (∫ x, |I.cv.Dhat x - D| ∂I.law) / √D ≤ η * √D := by
          rw [div_le_iff₀ hsD, mul_assoc, hsD2]; exact hE
        have e2 : √(D / I.n) = √D / √(I.n) := Real.sqrt_div' _ hn.le
        calc c * (√D + (∫ x, |I.cv.Dhat x - D| ∂I.law) / √D) ≤ c * (√D + η * √D) :=
              mul_le_mul_of_nonneg_left (by linarith) hc0
          _ = _ := by rw [e2, hc]; ring

theorem twoSided_zq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : IsTwoSided (zq (α / 2)) α := by
  refine ⟨zq_pos_iff.2 ⟨by linarith, by linarith⟩, ?_⟩
  have h := gauss_central_mass (v := 1) one_ne_zero (q := α / 2) (by linarith) (by linarith)
  rw [NNReal.coe_one, Real.sqrt_one, one_mul] at h
  rw [measureReal_def, h, ENNReal.toReal_ofReal (by linarith)]
  ring

theorem exists_level {α η : ℝ} (h0 : 0 < α) (h1 : α < 1) (hη : 0 < η) :
    ∃ α', 0 < α' ∧ α' < α ∧ zq (α' / 2) ≤ (1 + η) * zq (α / 2) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hc := zq_continuousAt (q := α / 2) (by linarith) (by linarith)
  obtain ⟨d, hd, H⟩ := Metric.continuousAt_iff.1 hc (η * zq (α / 2)) (by positivity)
  refine ⟨α - min d (α / 2), ?_, ?_, ?_⟩
  · have := min_le_right d (α / 2); linarith
  · have : 0 < min d (α / 2) := lt_min hd (by linarith); linarith
  · have hm : 0 < min d (α / 2) := lt_min hd (by linarith)
    have hm2 := min_le_left d (α / 2)
    have h := H (x := (α - min d (α / 2)) / 2) (by
      rw [Real.dist_eq, show (α - min d (α / 2)) / 2 - α / 2 = -(min d (α / 2) / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith)
    rw [Real.dist_eq] at h
    have := (abs_lt.1 h).2
    linarith

theorem table_interval (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {mb : ℝ} (hmb : 0 ≤ mb)
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
      ∀ m, 0 ≤ m → m ≤ mb → I.cv.s2 I.P ≤ m * I.cv.Dn I.P + r →
        ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
          1 - α ≤ tableCover I ν (loT ((1 + η) * zq (α / 2)) m) (hiT ((1 + η) * zq (α / 2)) m) ∧
          tableWidth I ν (loT ((1 + η) * zq (α / 2)) m) (hiT ((1 + η) * zq (α / 2)) m)
            ≤ ENNReal.ofReal ((1 + η) ^ 2 * √m * (2 * zq (α / 2) * √(I.cv.Dn I.P / I.n))) := by
  obtain ⟨α', ha0, ha1, hz⟩ := exists_level h0 h1 hη
  have hz0 : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, N₁, H₁⟩ := cover_factor.{u} κ hσ (twoSided_zq ha0 (by linarith)) hmb (η := α - α') (by linarith)
  obtain ⟨N₂, H₂⟩ := width_factor.{u, v} κ hσ hη
  refine ⟨r, hr, max N₁ N₂, fun I hNb hs2 m hm hmm hle 𝒰 _ ν _ => ⟨?_, ?_⟩⟩
  · rw [cover_rule I ν]
    have h := H₁ I ((le_max_left _ _).trans hNb) hs2 m hm hmm hle
    refine (by linarith : 1 - α ≤ 1 - α' - (α - α')).trans (h.trans ?_)
    refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.trans (mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _))
  · refine (H₂ I ((le_max_right _ _).trans hNb) hs2 m hm ((1 + η) * zq (α / 2)) (by positivity) 𝒰 ν).trans
      (le_of_eq ?_)
    congr 1; ring

theorem s2_one (hT : κ.T = 1) {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b →
    I.cv.s2 I.P ≤ 2 * I.cv.Dn I.P + r := by
  obtain ⟨C, hC, h⟩ := one_step_cn.{u} (κ := κ) hT (ε := 1 / 4) (by norm_num)
  obtain ⟨N, hN⟩ := small_n.{u} κ (c := C) (y := 1 / 4) hC (by norm_num) hr
  refine ⟨N, fun I hb => ?_⟩
  have h1 := (s2_decomp κ.two_le_K (Nat.le_of_succ_le I.two_le_b) I.P I.cv (cond_bdd κ I)).1
  have h2 := h I
  have h3 := hN I hb
  rw [show (-(1 / 2 : ℝ) + 1 / 4) = -(1 / 4) by norm_num] at h2
  linarith

theorem s2_two (hK : κ.K = 2) (I : Inst.{u} κ) : I.cv.s2 I.P ≤ 2 * I.cv.Dn I.P := by
  have h := (s2_decomp κ.two_le_K (Nat.le_of_succ_le I.two_le_b) I.P I.cv (cond_bdd κ I)).2
  have h2 : (κ.K : ℝ) = 2 := by exact_mod_cast hK
  exact h.trans (le_of_eq (congrArg (· * I.cv.Dn I.P) h2))

end NetPrice
