import ZO.Main01
import ZO.Unif
import PriceLean.MuLimit
/-! # Choice of the parameters -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- The scale `r = b^{1/8}`. -/
noncomputable def rr (b : ℕ) : ℝ := (b : ℝ) ^ ((1 : ℝ) / 8)

lemma rr_pow (b : ℕ) : rr b ^ 8 = b := by
  unfold rr
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]; norm_num

lemma rr_nonneg (b : ℕ) : 0 ≤ rr b := Real.rpow_nonneg (Nat.cast_nonneg b) _
lemma one_le_rr {b : ℕ} (hb : 0 < b) : 1 ≤ rr b := Real.one_le_rpow (by exact_mod_cast hb) (by norm_num)
lemma rr_zero : rr 0 = 0 := by unfold rr; simp
lemma rr_tendsto : Tendsto rr atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- The main term of the target error rate. -/
noncomputable def lam (b : ℕ) : ℝ := (rr b ^ 4)⁻¹
/-- The strength of the smoothing. -/
noncomputable def del (b : ℕ) : ℝ := (rr b ^ 5)⁻¹
/-- The probability that a switch is on. -/
noncomputable def qq (K b : ℕ) : ℝ := lam b / mm K b
/-- The base error rate. -/
noncomputable def pr (K b : ℕ) : ℝ := pp K b (qq K b)
/-- The standardisation factor. -/
noncomputable def th (K b : ℕ) : ℝ := (√(K : ℝ) * rr b ^ 2)⁻¹

lemma lam_nonneg (b : ℕ) : 0 ≤ lam b := inv_nonneg.2 (pow_nonneg (rr_nonneg b) _)
lemma lam_zero : lam 0 = 0 := by unfold lam; rw [rr_zero]; norm_num
lemma lam_pos {b : ℕ} (hb : 0 < b) : 0 < lam b := inv_pos.2 (pow_pos (by linarith [one_le_rr hb]) _)
lemma lam_le_one (b : ℕ) : lam b ≤ 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [lam_zero]; norm_num
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_rr hb))
lemma del_pos {b : ℕ} (hb : 0 < b) : 0 < del b := inv_pos.2 (pow_pos (by linarith [one_le_rr hb]) _)
lemma del_le_one {b : ℕ} (hb : 0 < b) : del b ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_rr hb))

lemma qq_nonneg (K b : ℕ) : 0 ≤ qq K b := div_nonneg (lam_nonneg b) (Nat.cast_nonneg _)
lemma qq_le_lam (K b : ℕ) : qq K b ≤ lam b := by
  unfold qq
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [lam_zero]; simp
  · exact div_le_self (lam_nonneg b) (by exact_mod_cast mm_pos hb)
lemma qq_le_one (K b : ℕ) : qq K b ≤ 1 := (qq_le_lam K b).trans (lam_le_one b)
lemma mm_qq {K b : ℕ} (hb : 0 < b) : (mm K b : ℝ) * qq K b = lam b := by
  unfold qq
  have : (mm K b : ℝ) ≠ 0 := by exact_mod_cast (mm_pos (K := K) hb).ne'
  field_simp

lemma pr_nonneg (K b : ℕ) : 0 ≤ pr K b := pp_nonneg (qq_nonneg K b) (qq_le_one K b)
lemma pr_le_one (K b : ℕ) : pr K b ≤ 1 := by
  unfold pr pp
  have : 0 ≤ (1 - qq K b) ^ mm K b := pow_nonneg (by linarith [qq_le_one K b]) _
  linarith
lemma pr_le_lam (K b : ℕ) : pr K b ≤ lam b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [lam_zero]
    have h := pp_le (K := K) (b := 0) (qq_nonneg K 0) (qq_le_one K 0)
    have : qq K 0 = 0 := by unfold qq; rw [lam_zero]; simp
    unfold pr; rw [this] at h ⊢; simpa using h
  · have h := pp_le (K := K) (b := b) (qq_nonneg K b) (qq_le_one K b)
    rwa [mm_qq hb] at h
lemma pr_ge {K b : ℕ} (hb : 0 < b) : lam b - lam b ^ 2 ≤ pr K b := by
  have h := pp_ge (K := K) (b := b) (qq_nonneg K b) (qq_le_one K b) (by rw [mm_qq hb]; exact lam_le_one b)
  rwa [mm_qq hb] at h

lemma th_nonneg (K b : ℕ) : 0 ≤ th K b := inv_nonneg.2 (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (rr_nonneg b) _))
lemma th_pos {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) : 0 < th K b := by
  have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  exact inv_pos.2 (mul_pos (Real.sqrt_pos.2 this) (pow_pos (by linarith [one_le_rr hb]) _))

lemma rinv_tendsto {k : ℕ} (hk : k ≠ 0) : Tendsto (fun b => (rr b ^ k)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk).comp rr_tendsto)

lemma lam_tendsto : Tendsto lam atTop (𝓝 0) := rinv_tendsto (by norm_num)
lemma del_tendsto : Tendsto del atTop (𝓝 0) := rinv_tendsto (by norm_num)
lemma qq_tendsto (K : ℕ) : Tendsto (qq K) atTop (𝓝 0) :=
  squeeze_zero (qq_nonneg K) (qq_le_lam K) lam_tendsto
lemma pr_tendsto (K : ℕ) : Tendsto (pr K) atTop (𝓝 0) :=
  squeeze_zero (pr_nonneg K) (pr_le_lam K) lam_tendsto
lemma th_tendsto {K : ℕ} (hK : 2 ≤ K) : Tendsto (th K) atTop (𝓝 0) := by
  have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h : Tendsto (fun b => √(K : ℝ) * rr b ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num)).comp rr_tendsto).const_mul_atTop (Real.sqrt_pos.2 this)
  exact tendsto_inv_atTop_zero.comp h

lemma th_sq (K b : ℕ) : th K b ^ 2 = ((K : ℝ) * rr b ^ 4)⁻¹ := by
  unfold th
  rw [inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]; ring

/-- The limiting variance on the hard side. -/
noncomputable def vH (K : ℕ) : ℝ≥0 := (1 + muLim K).toNNReal

lemma vH_coe {K : ℕ} (hK : 2 ≤ K) : (vH K : ℝ) = 1 + muLim K :=
  Real.coe_toNNReal _ (by linarith [muLim_pos hK])
lemma vH_ne {K : ℕ} (hK : 2 ≤ K) : vH K ≠ 0 := by
  have := muLim_pos hK
  have h := vH_coe hK
  intro h0; rw [h0] at h; simp at h; linarith

lemma hard_var {K : ℕ} (hK : 2 ≤ K) :
    Tendsto (fun b : ℕ => th K b ^ 2 * (qq K b * (1 - qq K b)) * ∑ E : Tup K b, mult E ^ 2) atTop (𝓝 (vH K : ℝ)) := by
  rw [vH_coe hK]
  have h : Tendsto (fun b : ℕ => (1 - qq K b) * (1 + mu K b)) atTop (𝓝 ((1 - 0) * (1 + muLim K))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (qq_tendsto K)).mul (tendsto_const_nhds.add (mu_tendsto hK))
  rw [sub_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have r0 : rr b ≠ 0 := by have := one_le_rr hb; linarith
  have m0 : (mm K b : ℝ) ≠ 0 := by exact_mod_cast (mm_pos (K := K) hb).ne'
  rw [sum_mult_sq hK, th_sq, mu_eq_count hK hb]
  have e1 : qq K b * (mm K b * rr b ^ 4) = 1 := by
    have := mm_qq (K := K) hb
    have h2 : lam b * rr b ^ 4 = 1 := by unfold lam; exact inv_mul_cancel₀ (pow_ne_zero _ r0)
    calc _ = (mm K b * qq K b) * rr b ^ 4 := by ring
      _ = 1 := by rw [this, h2]
  have e2 : qq K b = (mm K b * rr b ^ 4)⁻¹ := eq_inv_of_mul_eq_one_left e1
  have hbr : (b : ℝ) = rr b ^ 8 := (rr_pow b).symm
  have hm : (((K - 1) * b).choose (K - 1) : ℝ) = mm K b := rfl
  rw [hm]
  set u := 1 - qq K b with hu
  rw [e2]
  have hb' : (((K - 1) * b : ℕ) : ℝ) = ((K - 1 : ℕ) : ℝ) * rr b ^ 8 := by push_cast; rw [hbr]
  rw [hb']
  rw [show ((K : ℝ) * (b : ℝ)) = K * rr b ^ 8 by rw [← hbr]]
  field_simp

lemma easy_var {K : ℕ} (hK : 2 ≤ K) :
    Tendsto (fun b : ℕ => th K b ^ 2 * (pr K b * (1 - pr K b)) * ∑ _i : Pt K b, (1 : ℝ) ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
  have lo : Tendsto (fun b => (1 - lam b) * (1 - pr K b)) atTop (𝓝 ((1 - 0) * (1 - 0))) :=
    (tendsto_const_nhds.sub lam_tendsto).mul (tendsto_const_nhds.sub (pr_tendsto K))
  have hi : Tendsto (fun b => 1 * (1 - pr K b)) atTop (𝓝 (1 * (1 - 0))) :=
    (tendsto_const_nhds.sub (pr_tendsto K)).const_mul 1
  have key : ∀ᶠ b : ℕ in atTop, th K b ^ 2 * (pr K b * (1 - pr K b)) * ∑ _i : Pt K b, (1 : ℝ) ^ 2
      = (pr K b * rr b ^ 4) * (1 - pr K b) := by
    filter_upwards [eventually_gt_atTop 0] with b hb
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    have r0 : rr b ≠ 0 := by have := one_le_rr hb; linarith
    have hbr : (b : ℝ) = rr b ^ 8 := (rr_pow b).symm
    rw [th_sq]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rw [hbr]
    field_simp
  have b1 : ∀ᶠ b : ℕ in atTop, (1 - lam b) * (1 - pr K b) ≤ (pr K b * rr b ^ 4) * (1 - pr K b) := by
    filter_upwards [eventually_gt_atTop 0] with b hb
    have r0 : rr b ≠ 0 := by have := one_le_rr hb; linarith
    have h2 : lam b * rr b ^ 4 = 1 := by unfold lam; exact inv_mul_cancel₀ (pow_ne_zero _ r0)
    have h3 := mul_le_mul_of_nonneg_right (pr_ge (K := K) hb) (pow_nonneg (rr_nonneg b) 4)
    refine mul_le_mul_of_nonneg_right ?_ (by linarith [pr_le_one K b])
    calc 1 - lam b = (lam b - lam b ^ 2) * rr b ^ 4 := by
          rw [sub_mul, h2, sq, mul_assoc, h2, mul_one]
      _ ≤ _ := h3
  have b2 : ∀ᶠ b : ℕ in atTop, (pr K b * rr b ^ 4) * (1 - pr K b) ≤ 1 * (1 - pr K b) := by
    filter_upwards [eventually_gt_atTop 0] with b hb
    have r0 : rr b ≠ 0 := by have := one_le_rr hb; linarith
    have h2 : lam b * rr b ^ 4 = 1 := by unfold lam; exact inv_mul_cancel₀ (pow_ne_zero _ r0)
    have h3 := mul_le_mul_of_nonneg_right (pr_le_lam K b) (pow_nonneg (rr_nonneg b) 4)
    rw [h2] at h3
    exact mul_le_mul_of_nonneg_right h3 (by linarith [pr_le_one K b])
  have e : ((1 : ℝ≥0) : ℝ) = 1 := rfl
  rw [e]
  have lo' : Tendsto (fun b => (1 - lam b) * (1 - pr K b)) atTop (𝓝 1) := by simpa using lo
  have hi' : Tendsto (fun b => 1 * (1 - pr K b)) atTop (𝓝 1) := by simpa using hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo' hi' ?_ ?_
  · filter_upwards [key, b1] with b h1 h2; rw [h1]; exact h2
  · filter_upwards [key, b2] with b h1 h2; rw [h1]; exact h2

lemma wsum_bdd {ι : Type*} [Fintype ι] (q p θ : ℝ) (s : ι → ℝ) : ∃ M, ∀ ξ : ι → ℝ, |wsum (sw q) p θ s ξ| ≤ M := by
  refine ⟨|θ| * ∑ i, |s i| * (1 + |p|), fun ξ => ?_⟩
  unfold wsum
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (abs_nonneg _)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) (abs_nonneg _)
  rcases sw_01 q (ξ i) with h | h <;> rw [h] <;> norm_num

theorem base_hard {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop,
    Base K b (pp K b (qq K b)) (th K b) (th K b ^ 2 * K ^ 2 * b * (mm K b * qq K b) ^ 2) ε (vH K) (swLaw (Tup K b))
      (zHard K b (qq K b)) (wsum (sw (qq K b)) (qq K b) (th K b) mult) := by
  have mW : ∀ b, Measurable (wsum (sw (qq K b)) (qq K b) (th K b) (mult (K := K) (b := b))) := fun b =>
    measurable_wsum (measurable_sw _) _ _
  have pI : ∀ b, IsProbabilityMeasure ((swLaw (Tup K b)).map (wsum (sw (qq K b)) (qq K b) (th K b) mult)) := fun b =>
    (Measure.isProbabilityMeasure_map_iff (mW b).aemeasurable).2 inferInstance
  have c := clt_wsum unif (ι := fun b => Tup K b) (ξ := fun b => sw (qq K b)) (q := qq K) (θ := th K)
    (s := fun b => mult (K := K) (b := b)) (M := K) (v := vH K) (fun b => measurable_sw _) (fun b => sw_01 _)
    (fun b => integral_sw (qq_nonneg K b) (qq_le_one K b)) (th_nonneg K) (fun b E => mult_le hK E) (th_tendsto hK) (hard_var hK)
  have u := unif_Icc (vH_ne hK) (fun b => (swLaw (Tup K b)).map (wsum (sw (qq K b)) (qq K b) (th K b) mult)) c hε
  filter_upwards [u, eventually_gt_atTop 0] with b hu hb
  have e : ∀ l r : ℝ, ((swLaw (Tup K b)).map (wsum (sw (qq K b)) (qq K b) (th K b) mult)).real (Icc l r)
      = (swLaw (Tup K b)).real {ξ | wsum (sw (qq K b)) (qq K b) (th K b) mult ξ ∈ Icc l r} := fun l r =>
    map_measureReal_apply (mW b) measurableSet_Icc
  exact { meas := measurable_zHard
          two := fun ξ i => any_01 (sw_01 _) _ ξ
          mean := zHard_mean (qq_nonneg K b) (qq_le_one K b)
          fold := zHard_fold hK (qq_nonneg K b) (qq_le_one K b)
          measL := mW b
          bddL := wsum_bdd _ _ _ _
          near := zHard_near hK (qq_nonneg K b) (qq_le_one K b) _
          clt := fun l r h => by rw [← e]; exact (hu l r h).1
          clt' := fun l r h => by rw [← e]; exact (hu l r h).2 }

lemma zEasy_fold {K b : ℕ} {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (t : Fin K) :
    ∫ y, (∑ i, zEasy K b p y (t, i) - b * p) ^ 2 ∂swLaw (Pt K b) ≤ b * p := by
  classical
  have h := var_tot (P := unif) (ι := Pt K b) (measurable_sw p) (sw_01 p) (integral_sw p0 p1)
    (Finset.univ.map ⟨fun i : Fin b => (t, i), fun i j h => (Prod.ext_iff.1 h).2⟩)
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h
  have e : ∀ y : Pt K b → ℝ, tot (sw p) (Finset.univ.map ⟨fun i : Fin b => (t, i), fun i j h => (Prod.ext_iff.1 h).2⟩) y
      = ∑ i, zEasy K b p y (t, i) := fun y => by unfold tot; rw [Finset.sum_map]; rfl
  simp_rw [e] at h
  unfold swLaw
  rw [h]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (mul_nonneg p0 p0)]

theorem base_easy {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop,
    Base K b (pp K b (qq K b)) (th K b) 0 ε 1 (swLaw (Pt K b))
      (zEasy K b (pp K b (qq K b))) (wsum (sw (pp K b (qq K b))) (pp K b (qq K b)) (th K b) fun _ => 1) := by
  have mW : ∀ b, Measurable (wsum (ι := Pt K b) (sw (pr K b)) (pr K b) (th K b) fun _ => 1) := fun b =>
    measurable_wsum (measurable_sw _) _ _
  have pI : ∀ b, IsProbabilityMeasure ((swLaw (Pt K b)).map (wsum (sw (pr K b)) (pr K b) (th K b) fun _ => 1)) := fun b =>
    (Measure.isProbabilityMeasure_map_iff (mW b).aemeasurable).2 inferInstance
  have c := clt_wsum unif (ι := fun b => Pt K b) (ξ := fun b => sw (pr K b)) (q := pr K) (θ := th K)
    (s := fun b _ => 1) (M := 1) (v := 1) (fun b => measurable_sw _) (fun b => sw_01 _)
    (fun b => integral_sw (pr_nonneg K b) (pr_le_one K b)) (th_nonneg K) (fun b E => by norm_num) (th_tendsto hK) (easy_var hK)
  have u := unif_Icc (one_ne_zero) (fun b => (swLaw (Pt K b)).map (wsum (sw (pr K b)) (pr K b) (th K b) fun _ => 1)) c hε
  filter_upwards [u, eventually_gt_atTop 0] with b hu hb
  have e : ∀ l r : ℝ, ((swLaw (Pt K b)).map (wsum (sw (pr K b)) (pr K b) (th K b) fun _ => 1)).real (Icc l r)
      = (swLaw (Pt K b)).real {ξ | wsum (sw (pr K b)) (pr K b) (th K b) (fun _ => 1) ξ ∈ Icc l r} := fun l r =>
    map_measureReal_apply (mW b) measurableSet_Icc
  exact { meas := measurable_zEasy
          two := fun ξ i => sw_01 _ _
          mean := fun i => integral_coord (P := unif) (measurable_sw _) (sw_01 _) (integral_sw (pr_nonneg K b) (pr_le_one K b)) i
          fold := zEasy_fold (pr_nonneg K b) (pr_le_one K b)
          measL := mW b
          bddL := wsum_bdd _ _ _ _
          near := by
            refine le_of_eq ?_
            rw [integral_eq_zero_of_ae]
            refine Eventually.of_forall fun y => ?_
            unfold wsum zEasy
            simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
            push_cast; ring
          clt := fun l r h => by have := (hu l r h).1; rw [e] at this; exact this
          clt' := fun l r h => by have := (hu l r h).2; rw [e] at this; exact this }

lemma b_pr_le {K b : ℕ} (hb : 0 < b) : (b : ℝ) * pp K b (qq K b) ≤ rr b ^ 4 := by
  have r0 : rr b ≠ 0 := by have := one_le_rr hb; linarith
  have h := mul_le_mul_of_nonneg_left (pr_le_lam K b) (Nat.cast_nonneg (α := ℝ) b)
  refine h.trans (le_of_eq ?_)
  unfold lam
  rw [← rr_pow b]
  field_simp

theorem par_ev {K : ℕ} (hK : 2 ≤ K) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop,
    Par K b (qq K b) (del b) (th K b) η (rr b ^ 2) ε ⌊(b : ℝ) * pp K b (qq K b)⌋₊ (vH K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have sm : ∀ᶠ b : ℕ in atTop, √(K : ℝ) * (rr b ^ 3)⁻¹ ≤ η / 3 := by
    have h := (rinv_tendsto (k := 3) (by norm_num)).const_mul √(K : ℝ)
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by positivity))
  filter_upwards [base_hard hK hε, base_easy hK hε, sm, eventually_gt_atTop 0] with b h1 h2 h3 hb
  have r1 := one_le_rr hb
  have r0 : 0 < rr b := by linarith
  have bp := b_pr_le (K := K) hb
  have bp0 : 0 ≤ (b : ℝ) * pp K b (qq K b) := mul_nonneg (Nat.cast_nonneg b) (pr_nonneg K b)
  exact { hK := hK, hb := hb, q0 := qq_nonneg K b, q1 := qq_le_one K b, d0 := del_pos hb, d1 := del_le_one hb
          θ0 := th_pos hK hb, η0 := hη, s0 := by positivity, ε0 := hε.le
          hsm := by
            refine le_trans ?_ h3
            have h4 : th K b * (b * pp K b (qq K b) * del b * K) ≤ th K b * (rr b ^ 4 * del b * K) := by
              have := th_nonneg K b; have := (del_pos hb).le
              gcongr
            refine h4.trans (le_of_eq ?_)
            unfold th del
            have hs : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.2 hK0).ne'
            have hs2 : √(K : ℝ) * √(K : ℝ) = K := Real.mul_self_sqrt hK0.le
            field_simp
            nlinarith [hs2]
          hps := bp.trans (le_of_eq (by ring))
          hc := by
            have a := Nat.floor_le bp0
            have b' := Nat.lt_floor_add_one ((b : ℝ) * pp K b (qq K b))
            rw [abs_le]; constructor <;> linarith
          hv := vH_ne hK
          hard := h1
          easy := h2 }

lemma errT_le {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) {η ε : ℝ} (hη : 0 < η) :
    errT K b (qq K b) (del b) (th K b) η (rr b ^ 2) ε ≤ (6 * K + 18 * K / η ^ 2) * (rr b)⁻¹ + ε := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have r1 := one_le_rr hb
  have r0 : 0 < rr b := by linarith
  have bp := b_pr_le (K := K) hb
  have a1 : K * b * del b * pp K b (qq K b) ≤ K * (rr b)⁻¹ := by
    calc K * b * del b * pp K b (qq K b) = K * del b * (b * pp K b (qq K b)) := by ring
      _ ≤ K * del b * rr b ^ 4 := by have := (del_pos hb).le; gcongr
      _ = K * (rr b)⁻¹ := by unfold del; field_simp
  have a2 : 9 * th K b ^ 2 * K ^ 2 * b * del b / η ^ 2 = 9 * K / η ^ 2 * (rr b)⁻¹ := by
    rw [th_sq, ← rr_pow b]; unfold del
    rw [show rr (b) = rr b from rfl]
    field_simp
  have a3 : 9 * (th K b ^ 2 * K ^ 2 * b * (mm K b * qq K b) ^ 2) / η ^ 2 ≤ 9 * K / η ^ 2 * (rr b)⁻¹ := by
    have e : 9 * (th K b ^ 2 * K ^ 2 * b * (mm K b * qq K b) ^ 2) / η ^ 2 = 9 * K / η ^ 2 * (rr b ^ 4)⁻¹ := by
      rw [mm_qq hb, th_sq, ← rr_pow b]; unfold lam
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact inv_anti₀ r0 (le_self_pow₀ r1 (by norm_num))
  have a4 : K * (rr b ^ 2 + 1) / (del b * (b + 1)) ≤ 2 * K * (rr b)⁻¹ := by
    have : K * (rr b ^ 2 + 1) / (del b * (b + 1)) = K * ((rr b ^ 2 + 1) * rr b ^ 5) / (rr b ^ 8 + 1) := by
      rw [rr_pow b]; unfold del
      have : (0 : ℝ) < b + 1 := by positivity
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have h2 : rr b ^ 2 + 1 ≤ 2 * rr b ^ 2 := by nlinarith
    calc K * ((rr b ^ 2 + 1) * rr b ^ 5) ≤ K * ((2 * rr b ^ 2) * rr b ^ 5) := by gcongr
      _ = 2 * K * (rr b)⁻¹ * rr b ^ 8 := by field_simp
      _ ≤ _ := by gcongr; linarith
  unfold errT
  have : (6 * K + 18 * K / η ^ 2) * (rr b)⁻¹ + ε = ((K * (rr b)⁻¹ + 9 * K / η ^ 2 * (rr b)⁻¹ + 9 * K / η ^ 2 * (rr b)⁻¹)
      + 2 * K * (rr b)⁻¹ + ε) + (K * (rr b)⁻¹ + 2 * K * (rr b)⁻¹) := by ring
  rw [this, a2]
  gcongr

end PriceOfTable.ZO
