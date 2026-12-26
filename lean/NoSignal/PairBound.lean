import NoSignal.Pair

/-! # A pair of points: the bound after the sign has been smoothed -/

namespace NoSignal
open Finset MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma ae_prod_ne_zero : ∀ᵐ u : ℝ × ℝ ∂(volume.prod volume), u.1 ≠ 0 ∧ u.2 ≠ 0 := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).ae ae_ne_zero
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).ae ae_ne_zero
  filter_upwards [h1, h2] with u a b using ⟨a, b⟩

lemma integrable_pairJ_damp (a c : ι → ℝ) (i j : ι) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun u => pairJ a c i j u * damp δ u) (volume.prod volume) := by
  refine ((integrable_damp hδ).const_mul (|a j| * |c i|)).mono'
    ((measurable_pairJ a c i j).mul (measurable_damp δ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (damp_pos δ u)]
  apply mul_le_mul_of_nonneg_right _ (damp_pos δ u).le
  unfold pairJ
  rw [abs_mul, abs_mul]
  have h1 := abs_sin_div_le u.1 (a j)
  have h2 := abs_sin_div_le u.2 (c i)
  have hPm1 : |∏ l ∈ (univ.erase i).erase j, Real.cos (u.1 * a l - u.2 * c l)| ≤ 1 := by
    rw [abs_prod]; exact prod_le_one₀ (fun l _ => abs_nonneg _) fun l _ => Real.abs_cos_le_one _
  have hPp1 : |∏ l ∈ (univ.erase i).erase j, Real.cos (u.1 * a l + u.2 * c l)| ≤ 1 := by
    rw [abs_prod]; exact prod_le_one₀ (fun l _ => abs_nonneg _) fun l _ => Real.abs_cos_le_one _
  have h3 : |((∏ l ∈ (univ.erase i).erase j, Real.cos (u.1 * a l - u.2 * c l)) +
      ∏ l ∈ (univ.erase i).erase j, Real.cos (u.1 * a l + u.2 * c l)) / 2| ≤ 1 := by
    rw [abs_le] at hPm1 hPp1 ⊢
    constructor <;> linarith [hPm1.1, hPm1.2, hPp1.1, hPp1.2]
  calc _ ≤ |a j| * |c i| * 1 := by gcongr
    _ = _ := mul_one _

/-- **pair estimate**: two labels times two smoothed predictions, against the bivariate normal
value `2π/√(1-ρ²)` -/
lemma pair_bound {a c : ι → ℝ} {i j : ι} (hij : i ≠ j) (hai : a i = 0) (hcj : c j = 0)
    {η : ℝ} (ha : ∀ l, |a l| ≤ η) (hc : ∀ l, |c l| ≤ η)
    (ha1 : ∑ l, a l ^ 2 = 1) (hc1 : ∑ l, c l ^ 2 = 1) (hρ : |∑ l, a l * c l| < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    |avg (fun s => sg (s i) * sg (s j) *
        ((2 * Real.arctan (lin a s / δ)) * (2 * Real.arctan (lin c s / δ)))) -
      a j * c i * (2 * Real.pi / √(1 - (∑ l, a l * c l) ^ 2))| ≤
      |a j * c i| * (η ^ 2 * (32 / (3 * δ ^ 4) + 192 / δ ^ 6) +
        δ * (4 * √(2 * Real.pi) / (1 - (∑ l, a l * c l) ^ 2))) := by
  rw [pair_integral hij hai hcj hδ]
  set ρ := ∑ l, a l * c l with hρdef
  have hρ' : |-ρ| < 1 := by rwa [abs_neg]
  have g1 := integrable_gq_damp hρ hδ
  have g2 := integrable_gq_damp hρ' hδ
  have gJ := integrable_pairJ_damp a c i j hδ
  have gsum : Integrable (fun u => a j * c i *
      ((gq (-ρ) u * damp δ u + gq ρ u * damp δ u) / 2)) (volume.prod volume) :=
    ((g2.add g1).div_const 2).const_mul _
  have e1 : |∫ u, pairJ a c i j u * damp δ u ∂(volume.prod volume) -
      ∫ u, a j * c i * ((gq (-ρ) u * damp δ u + gq ρ u * damp δ u) / 2) ∂(volume.prod volume)| ≤
      |a j * c i| * (η ^ 2 * (32 / (3 * δ ^ 4) + 192 / δ ^ 6)) := by
    rw [← integral_sub gJ gsum, ← Real.norm_eq_abs]
    obtain ⟨hpi, hpv⟩ := integral_poly_damp hδ
    calc _ ≤ ∫ u : ℝ × ℝ, |a j * c i| * η ^ 2 * ((2 / 3 * (|u.1| ^ 2 + |u.2| ^ 2) +
          (|u.1| ^ 4 + |u.2| ^ 4)) * damp δ u) ∂(volume.prod volume) := by
          refine norm_integral_le_of_norm_le (hpi.const_mul _) ?_
          filter_upwards [ae_prod_ne_zero] with u hu
          have h := abs_pairJ_sub hij hai hcj ha hc ha1 hc1 hρ u hu.1 hu.2
          have e : pairJ a c i j u * damp δ u -
              a j * c i * ((gq (-ρ) u * damp δ u + gq ρ u * damp δ u) / 2) =
              (pairJ a c i j u - a j * c i * ((gq (-ρ) u + gq ρ u) / 2)) * damp δ u := by ring
          rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (damp_pos δ u), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right h (damp_pos δ u).le
      _ = _ := by rw [integral_const_mul, hpv]; ring
  have e2 : ∫ u, a j * c i * ((gq (-ρ) u * damp δ u + gq ρ u * damp δ u) / 2)
      ∂(volume.prod volume) = a j * c i * ((∫ u, gq (-ρ) u * damp δ u ∂(volume.prod volume) +
        ∫ u, gq ρ u * damp δ u ∂(volume.prod volume)) / 2) := by
    rw [integral_const_mul, integral_div, integral_add g2 g1]
  have b1 := abs_integral_gq_damp_sub hρ hδ
  have b2 := abs_integral_gq_damp_sub hρ' hδ
  rw [neg_sq] at b2
  have e3 : |∫ u, a j * c i * ((gq (-ρ) u * damp δ u + gq ρ u * damp δ u) / 2)
      ∂(volume.prod volume) - a j * c i * (2 * Real.pi / √(1 - ρ ^ 2))| ≤
      |a j * c i| * (δ * (4 * √(2 * Real.pi) / (1 - ρ ^ 2))) := by
    rw [e2, ← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ _ := add_le_add e1 e3
    _ = _ := by ring

/-- the smoothed sign -/
noncomputable def psi (δ z : ℝ) : ℝ := 2 / Real.pi * Real.arctan (z / δ)

lemma abs_psi_le_one (δ z : ℝ) : |psi δ z| ≤ 1 := by
  unfold psi
  have hpi := Real.pi_pos
  rw [abs_mul, abs_of_pos (by positivity)]
  have h : |Real.arctan (z / δ)| ≤ Real.pi / 2 :=
    abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  calc _ ≤ 2 / Real.pi * (Real.pi / 2) := by gcongr
    _ = 1 := by field_simp

/-- the smoothing error is dominated by the Lorentzian -/
lemma sgn_sub_psi_sq_le {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    (sgn z - psi δ z) ^ 2 ≤ δ ^ 2 / (δ ^ 2 + z ^ 2) := by
  have hpi := Real.pi_pos
  -- positive arguments
  have pos : ∀ z : ℝ, 0 < z → (1 - psi δ z) ^ 2 ≤ δ ^ 2 / (δ ^ 2 + z ^ 2) := by
    intro z hz
    have hq : 0 < z / δ := by positivity
    have h1 : Real.arctan (z / δ) = Real.pi / 2 - Real.arctan (δ / z) := by
      have := Real.arctan_inv_of_pos hq
      rw [inv_div] at this
      linarith
    have h2 : 1 - psi δ z = 2 / Real.pi * Real.arctan (δ / z) := by
      unfold psi; rw [h1]; field_simp; ring
    have h3 : 0 < δ / z := by positivity
    have h4 : 0 ≤ Real.arctan (δ / z) := (Real.arctan_nonneg).2 h3.le
    have h5 := Real.mul_le_sin h4 (Real.arctan_lt_pi_div_two _).le
    have h6 := Real.sin_sq_arctan (δ / z)
    rw [h2]
    calc _ ≤ Real.sin (Real.arctan (δ / z)) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity) h5
      _ = _ := by rw [h6]; field_simp; ring
  rcases lt_trichotomy z 0 with h | h | h
  · have h1 := pos (-z) (by linarith)
    have h2 : sgn z = -1 := by simp [sgn, sign_neg h]
    have h3 : psi δ (-z) = - psi δ z := by
      unfold psi; rw [neg_div, Real.arctan_neg]; ring
    rw [h3, neg_sq] at h1
    rw [h2]
    calc _ = (1 - -psi δ z) ^ 2 := by ring
      _ ≤ _ := h1
  · subst h
    have e : (sgn 0 - psi δ 0) ^ 2 = 0 := by simp [sgn, psi]
    rw [e]
    positivity
  · have h2 : sgn z = 1 := by simp [sgn, sign_pos h]
    rw [h2]
    exact pos z h

lemma one_sub_sgn_sq_le {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    1 - sgn z ^ 2 ≤ δ ^ 2 / (δ ^ 2 + z ^ 2) := by
  rcases lt_trichotomy z 0 with h | h | h
  · have h2 : sgn z = -1 := by simp [sgn, sign_neg h]
    rw [h2]; norm_num; positivity
  · subst h
    have : δ ^ 2 ≠ 0 := by positivity
    simp [sgn, this]
  · have h2 : sgn z = 1 := by simp [sgn, sign_pos h]
    rw [h2]; norm_num; positivity

lemma sgn_sq_le_one (z : ℝ) : sgn z ^ 2 ≤ 1 := by
  rcases lt_trichotomy z 0 with h | h | h
  · simp [sgn, sign_neg h]
  · simp [sgn, h]
  · simp [sgn, sign_pos h]

/-- pair estimate for the smoothed signs, constants spelled out -/
lemma pair_psi {a c : ι → ℝ} {i j : ι} (hij : i ≠ j) (hai : a i = 0) (hcj : c j = 0)
    {η : ℝ} (ha : ∀ l, |a l| ≤ η) (hc : ∀ l, |c l| ≤ η)
    (ha1 : ∑ l, a l ^ 2 = 1) (hc1 : ∑ l, c l ^ 2 = 1) (hρ : |∑ l, a l * c l| < 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    |avg (fun s => sg (s i) * sg (s j) * (psi δ (lin a s) * psi δ (lin c s))) -
      2 / Real.pi * (a j * c i / √(1 - (∑ l, a l * c l) ^ 2))| ≤
      |a j * c i| * (21 * η ^ 2 / δ ^ 6 + 2 * δ / (1 - (∑ l, a l * c l) ^ 2)) := by
  have h := pair_bound hij hai hcj ha hc ha1 hc1 hρ hδ
  have hp := one_sub_sq_pos hρ
  set ρ := ∑ l, a l * c l with hρdef
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hpisq : 9.8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
  have e1 : avg (fun s => sg (s i) * sg (s j) * (psi δ (lin a s) * psi δ (lin c s))) =
      1 / Real.pi ^ 2 * avg (fun s => sg (s i) * sg (s j) *
        ((2 * Real.arctan (lin a s / δ)) * (2 * Real.arctan (lin c s / δ)))) := by
    rw [← avg_const_mul]
    congr 1; funext s
    unfold psi
    field_simp
  have e2 : 2 / Real.pi * (a j * c i / √(1 - ρ ^ 2)) =
      1 / Real.pi ^ 2 * (a j * c i * (2 * Real.pi / √(1 - ρ ^ 2))) := by
    field_simp
  rw [e1, e2, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have hδ4 : 1 / δ ^ 4 ≤ 1 / δ ^ 6 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
  have hs : √(2 * Real.pi) ≤ 4 := by
    rw [show (4:ℝ) = √(4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have b1 : 1 / Real.pi ^ 2 * (η ^ 2 * (32 / (3 * δ ^ 4) + 192 / δ ^ 6)) ≤ 21 * η ^ 2 / δ ^ 6 := by
    have : 32 / (3 * δ ^ 4) + 192 / δ ^ 6 ≤ 205.8 * (1 / δ ^ 6) := by
      have : 32 / (3 * δ ^ 4) = 32 / 3 * (1 / δ ^ 4) := by field_simp
      rw [this, show 192 / δ ^ 6 = 192 * (1 / δ ^ 6) by ring]
      have : 0 < 1 / δ ^ 6 := by positivity
      nlinarith
    calc _ ≤ 1 / Real.pi ^ 2 * (η ^ 2 * (205.8 * (1 / δ ^ 6))) := by gcongr
      _ = 205.8 / Real.pi ^ 2 * (η ^ 2 / δ ^ 6) := by ring
      _ ≤ 21 * (η ^ 2 / δ ^ 6) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          linarith
      _ = _ := by ring
  have b2 : 1 / Real.pi ^ 2 * (δ * (4 * √(2 * Real.pi) / (1 - ρ ^ 2))) ≤ 2 * δ / (1 - ρ ^ 2) := by
    calc _ ≤ 1 / Real.pi ^ 2 * (δ * (4 * 4 / (1 - ρ ^ 2))) := by gcongr
      _ = 16 / Real.pi ^ 2 * (δ / (1 - ρ ^ 2)) := by ring
      _ ≤ 2 * (δ / (1 - ρ ^ 2)) := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          linarith
      _ = _ := by ring
  calc _ ≤ 1 / Real.pi ^ 2 * (|a j * c i| * (η ^ 2 * (32 / (3 * δ ^ 4) + 192 / δ ^ 6) +
        δ * (4 * √(2 * Real.pi) / (1 - ρ ^ 2)))) := by gcongr
    _ = |a j * c i| * (1 / Real.pi ^ 2 * (η ^ 2 * (32 / (3 * δ ^ 4) + 192 / δ ^ 6)) +
        1 / Real.pi ^ 2 * (δ * (4 * √(2 * Real.pi) / (1 - ρ ^ 2)))) := by ring
    _ ≤ _ := by gcongr

/-- when one of the two cross weights is zero the pair averages to zero -/
lemma pair_psi_zero {a c : ι → ℝ} {i j : ι} (hij : i ≠ j) (hai : a i = 0) (hcj : c j = 0)
    (h0 : a j * c i = 0) {δ : ℝ} (hδ : 0 < δ) :
    avg (fun s => sg (s i) * sg (s j) * (psi δ (lin a s) * psi δ (lin c s))) = 0 := by
  have e1 : avg (fun s => sg (s i) * sg (s j) * (psi δ (lin a s) * psi δ (lin c s))) =
      1 / Real.pi ^ 2 * avg (fun s => sg (s i) * sg (s j) *
        ((2 * Real.arctan (lin a s / δ)) * (2 * Real.arctan (lin c s / δ)))) := by
    rw [← avg_const_mul]
    congr 1; funext s
    unfold psi
    field_simp
  rw [e1, pair_integral hij hai hcj hδ]
  have : ∀ u : ℝ × ℝ, pairJ a c i j u * damp δ u = 0 := by
    intro u
    unfold pairJ
    rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
  simp [this]

end NoSignal
