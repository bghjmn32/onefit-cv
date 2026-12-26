import CVNet.AnyLearner.Studentized.SumNormal
/-! # The rate for the sum itself -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet.AnyLearner

/-- Constant in the normal approximation of the sum. -/
noncomputable def sumConst (A c₀ : ℝ) : ℝ :=
  (2 * (3 * rootBd c₀ ^ 2 + 3 + 4 * |A| * rootBd c₀) + rootBd c₀)
    + 2 * (|A| + 1) * rootBd c₀ ^ 3 * (7 + 3 * rootBd c₀ * (1 + A ^ 2))

theorem rootBd_nonneg (c : ℝ) : 0 ≤ rootBd c := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem sumConst_nonneg (A c₀ : ℝ) : 0 ≤ sumConst A c₀ := by
  have := rootBd_nonneg c₀; unfold sumConst; positivity

/-- Solving the inequality `d ≤ a + M b + (M / e) (e + 2 y + 2 d) + e` with `e = 4 M`. -/
theorem solve_rate {d a b M y e : ℝ} (hM : 0 < M) (he : e = 4 * M)
    (h : d ≤ a + M * b + M / e * (e + 2 * y + 2 * d) + e) : d ≤ 2 * a + 2 * M * (b + 5) + y := by
  have h1 : M / e = 1 / 4 := by rw [he]; field_simp
  rw [h1, he] at h
  linarith

section
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
  {J : ι → (ι → Z) → ℝ} {F : (ι → Z) → ℝ} {F' : ι → (ι → Z) → ℝ} {G : Set (ι → Z)} {A c₀ r : ℝ}

theorem LeaveOneOut.bm_kernel (h : LeaveOneOut P J F F' G A c₀ r) :
    BM fun x => steinKernel J F F' x - secondMoment P F :=
  ((BM.sum _ fun i _ => (h.bm_J i).mul (h.bm_F.sub (h.bm_F' i))).div_const _).sub (BM.const _)

theorem LeaveOneOut.stein_bound (h : LeaveOneOut P J F F' G A c₀ r) {t e : ℝ} (he : 0 < e) {g g' : ℝ → ℝ}
    (H : SteinSol t e g g') {d : ℝ}
    (hd : ∀ u : ℝ, |(Measure.pi fun _ : ι => P).real {x | F x * invRoot c₀ (secondMoment P F) ≤ u}
      - (gaussianReal 0 1).real (Set.Iic u)| ≤ d) :
    |∫ x, (g' (F x * invRoot c₀ (secondMoment P F))
        - F x * invRoot c₀ (secondMoment P F) * g (F x * invRoot c₀ (secondMoment P F))) ∂(Measure.pi fun _ : ι => P)|
      ≤ (3 * rootBd c₀ ^ 2 + 3 + 4 * A * rootBd c₀) * r
        + √(Fintype.card ι : ℝ) * A * rootBd c₀ ^ 3 * r ^ 2 * (2 + 3 * rootBd c₀ * (1 + A ^ 2))
        + √(Fintype.card ι : ℝ) * A * rootBd c₀ ^ 3 * r ^ 2 / e * (e + 2 * (rootBd c₀ * r) + 2 * d) := by
  have hc := h.c₀_pos
  have hr := h.r_pos
  have hA := h.A_nonneg
  have hsn1 := h.one_le_sqrt
  have hcard := h.card_eq
  have hγ := invRoot_pos hc (secondMoment P F)
  have hγG := invRoot_le hc (secondMoment P F)
  have hSγ := invRoot_sq_of_ge hc h.s2_ge
  have hB := rootBd_pos hc
  set μ := Measure.pi fun _ : ι => P with hμ
  set S := secondMoment P F with hS
  set σ := invRoot c₀ S with hσ
  set B := rootBd c₀ with hBd
  set sn := √(Fintype.card ι : ℝ) with hsn
  have hsn0 : 0 < sn := by linarith
  have hgm : Measurable g := H.continuous.measurable
  have hg'm : Measurable g' := H.cont.measurable
  have hFm := h.bm_F.1
  have hWm : Measurable fun x => F x * σ := hFm.mul_const σ
  have bmφ : ∀ {f : (ι → Z) → ℝ}, Measurable f → BM fun x => σ * g (f x * σ) := fun hf =>
    ⟨(hgm.comp (hf.mul_const σ)).const_mul σ, B * 2, fun x => by
      rw [abs_mul, abs_of_pos hγ]; exact mul_le_mul hγG (H.le _) (abs_nonneg _) hB.le⟩
  have bmg' : BM fun x => g' (F x * σ) := ⟨hg'm.comp hWm, 3, fun x => H.le' _⟩
  set T : (ι → Z) → ℝ := fun x => g' (F x * σ)
    - (∑ i, J i x * (σ * g (F x * σ) - σ * g (F' i x * σ))) / sn with hT
  have bmT : BM T := bmg'.sub ((BM.sum _ fun i _ => (h.bm_J i).mul ((bmφ hFm).sub (bmφ (h.bm_F' i).1))).div_const _)
  have bm0 : BM fun x => (∑ i, J i x * (σ * g (F' i x * σ))) / sn :=
    (BM.sum _ fun i _ => (h.bm_J i).mul (bmφ (h.bm_F' i).1)).div_const _
  -- centring
  have hzero : ∫ x, (∑ i, J i x * (σ * g (F' i x * σ))) / sn ∂μ = 0 := by
    rw [integral_div, integral_finsetSum _ fun i _ => ((h.bm_J i).mul (bmφ (h.bm_F' i).1)).integrable]
    rw [Finset.sum_eq_zero fun i _ => h.integral_J_mul i (bmφ (h.bm_F' i).1) fun x z => by rw [h.F'_free i x z], zero_div]
  have hTeq : ∫ x, (g' (F x * σ) - F x * σ * g (F x * σ)) ∂μ = ∫ x, T x ∂μ := by
    have e1 : ∀ x, g' (F x * σ) - F x * σ * g (F x * σ) = T x - (∑ i, J i x * (σ * g (F' i x * σ))) / sn := by
      intro x
      have e2 : ∑ i, J i x * (σ * g (F x * σ) - σ * g (F' i x * σ))
          = (∑ i, J i x) * (σ * g (F x * σ)) - ∑ i, J i x * (σ * g (F' i x * σ)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [hT]
      rw [e2, sub_div]
      have e3 : (∑ i, J i x) * (σ * g (F x * σ)) / sn = F x * σ * g (F x * σ) := by rw [h.F_eq x]; ring
      rw [e3]; ring
    simp only [e1]
    rw [integral_sub bmT.integrable bm0.integrable, hzero, sub_zero]
  rw [hTeq]
  -- pointwise bound
  obtain ⟨bmI, hI⟩ := integral_ind_le μ hWm hd t (y := B * r) he (by positivity)
  have bmK := h.bm_kernel
  have bmC : BM (Set.indicator Gᶜ (1 : (ι → Z) → ℝ)) :=
    ⟨measurable_one.indicator h.meas_G.compl, 1, fun x => by
      by_cases hx : x ∈ Gᶜ
      · rw [Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem hx]; simp⟩
  have hpt : ∀ x, |T x| ≤ sn * A * (B ^ 3 * r ^ 2) * 2 + 3 * B ^ 2 * |steinKernel J F F' x - S|
      + sn * A * (B ^ 3 * r ^ 2) * (3 * B) * |F x| + sn * A * (B ^ 3 * r ^ 2) * (1 / e) * ind (gap t e (F x * σ)) (B * r)
      + (3 + 4 * A * B * sn) * Set.indicator Gᶜ (1 : (ι → Z) → ℝ) x := by
    intro x
    have hi := ind_nonneg (gap t e (F x * σ)) (B * r)
    by_cases hx : x ∈ G
    · have hx' : x ∉ Gᶜ := fun hn => hn hx
      rw [Set.indicator_of_notMem hx', mul_zero, add_zero]
      have h1 := main_part H he (fun i => h.abs_J_le i x) (h.close x hx) hγ hγG hsn0 hcard S
      have h2 : 1 - S * σ ^ 2 = 0 := by linarith
      rw [h2, zero_mul, sub_zero] at h1
      refine h1.trans (le_of_eq ?_)
      unfold steinKernel
      ring
    · have hx' : x ∈ Gᶜ := hx
      rw [Set.indicator_of_mem hx', Pi.one_apply, mul_one]
      have bφ : ∀ y, |σ * g y| ≤ B * 2 := fun y => by
        rw [abs_mul, abs_of_pos hγ]; exact mul_le_mul hγG (H.le _) (abs_nonneg _) hB.le
      have h1 := crude_bound H he (y := F x * σ) (fun i => h.abs_J_le i x) (fun _ : ι => bφ (F x * σ)) (fun i => bφ (F' i x * σ)) hsn0 hcard
      refine h1.trans (le_add_of_nonneg_left ?_)
      positivity
  have b1 : |∫ x, T x ∂μ| ≤ ∫ x, (sn * A * (B ^ 3 * r ^ 2) * 2 + 3 * B ^ 2 * |steinKernel J F F' x - S|
      + sn * A * (B ^ 3 * r ^ 2) * (3 * B) * |F x| + sn * A * (B ^ 3 * r ^ 2) * (1 / e) * ind (gap t e (F x * σ)) (B * r)
      + (3 + 4 * A * B * sn) * Set.indicator Gᶜ (1 : (ι → Z) → ℝ) x) ∂μ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hpt x)
    exact (((((BM.const _).add (bmK.abs.const_mul _)).add (h.bm_F.abs.const_mul _)).add (bmI.const_mul _)).add (bmC.const_mul _)).integrable
  refine b1.trans ?_
  rw [integral_add (((((BM.const _).add (bmK.abs.const_mul _)).add (h.bm_F.abs.const_mul _)).add (bmI.const_mul _))).integrable (bmC.const_mul _).integrable,
    integral_add ((((BM.const _).add (bmK.abs.const_mul _)).add (h.bm_F.abs.const_mul _))).integrable (bmI.const_mul _).integrable,
    integral_add (((BM.const _).add (bmK.abs.const_mul _))).integrable (h.bm_F.abs.const_mul _).integrable,
    integral_add (BM.const _).integrable (bmK.abs.const_mul _).integrable, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator_one h.meas_G.compl]
  have c1 : 3 * B ^ 2 * ∫ x, |steinKernel J F F' x - S| ∂μ ≤ 3 * B ^ 2 * r := mul_le_mul_of_nonneg_left h.kernel (by positivity)
  have c2 : sn * A * (B ^ 3 * r ^ 2) * (3 * B) * ∫ x, |F x| ∂μ ≤ sn * A * (B ^ 3 * r ^ 2) * (3 * B) * (1 + A ^ 2) :=
    mul_le_mul_of_nonneg_left h.integral_abs_F_le (by positivity)
  have c3 := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ sn * A * (B ^ 3 * r ^ 2) * (1 / e))
  have c4 : (3 + 4 * A * B * sn) * μ.real Gᶜ ≤ (3 + 4 * A * B) * r := by
    have h1 : 0 ≤ μ.real Gᶜ := measureReal_nonneg
    have h2 := h.bad
    calc (3 + 4 * A * B * sn) * μ.real Gᶜ ≤ (3 + 4 * A * B) * (sn * μ.real Gᶜ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hsn1) h1]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have e5 : sn * A * (B ^ 3 * r ^ 2) * (1 / e) * (e + 2 * (B * r) + 2 * d) = sn * A * B ^ 3 * r ^ 2 / e * (e + 2 * (B * r) + 2 * d) := by ring
  rw [e5] at c3
  linarith

/-- **Normal approximation of the sum, with rate.** -/
theorem LeaveOneOut.sum_rate (h : LeaveOneOut P J F F' G A c₀ r) (t : ℝ) :
    |(Measure.pi fun _ : ι => P).real {x | F x / √(secondMoment P F) ≤ t} - (gaussianReal 0 1).real (Set.Iic t)|
      ≤ sumConst A c₀ * (√(Fintype.card ι) * r ^ 2 + r) := by
  have hc := h.c₀_pos
  have hr := h.r_pos
  have hA := h.A_nonneg
  have hsn1 := h.one_le_sqrt
  have hB := rootBd_pos hc
  have hset : ∀ u : ℝ, {x | F x / √(secondMoment P F) ≤ u} = {x | F x * invRoot c₀ (secondMoment P F) ≤ u} := fun u => by
    rw [invRoot_of_ge hc h.s2_ge]; rfl
  rw [hset]
  have hWm : Measurable fun x => F x * invRoot c₀ (secondMoment P F) := h.bm_F.1.mul_const _
  obtain ⟨d, hd0, hd1, hd, hsup⟩ := exists_kolm (Measure.pi fun _ : ι => P) fun x => F x * invRoot c₀ (secondMoment P F)
  refine (hd t).trans ?_
  set B := rootBd c₀ with hBd
  set sn := √(Fintype.card ι : ℝ) with hsn
  set M := sn * (A + 1) * B ^ 3 * r ^ 2 with hM
  have hsn0 : 0 < sn := by linarith
  have hM0 : 0 < M := by positivity
  have he : 0 < 4 * M := by positivity
  have hMle : sn * A * B ^ 3 * r ^ 2 ≤ M := by
    rw [hM]; have : sn * A ≤ sn * (A + 1) := by nlinarith
    gcongr
  have key : d ≤ (3 * B ^ 2 + 3 + 4 * A * B) * r + M * (2 + 3 * B * (1 + A ^ 2))
      + M / (4 * M) * (4 * M + 2 * (B * r) + 2 * d) + 4 * M := by
    refine hsup _ fun u => ?_
    refine Stein.kolm_of_ramp _ hWm he (fun z => ?_) u
    obtain ⟨g, g', H⟩ := exists_steinSol z he
    have h1 := h.stein_bound he H hd
    simp only [H.eqn] at h1
    rw [integral_sub (Stein.integrable_ramp _ hWm z _) (integrable_const _), integral_const, probReal_univ, one_smul] at h1
    refine h1.trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · exact mul_le_mul_of_nonneg_right hMle (by positivity)
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMle he.le) (by positivity)
  have h2 := solve_rate hM0 rfl key
  refine h2.trans (le_of_eq_of_le ?_ (?_ : (2 * (3 * B ^ 2 + 3 + 4 * |A| * B) + B) * r
    + 2 * (|A| + 1) * B ^ 3 * (7 + 3 * B * (1 + A ^ 2)) * (sn * r ^ 2) ≤ _))
  · rw [hM, abs_of_nonneg hA]; ring
  · unfold sumConst
    rw [← hBd]
    have h3 : 0 ≤ (2 * (3 * B ^ 2 + 3 + 4 * |A| * B) + B) * (sn * r ^ 2) := by positivity
    have h4 : 0 ≤ 2 * (|A| + 1) * B ^ 3 * (7 + 3 * B * (1 + A ^ 2)) * r := by positivity
    linarith

end

end CVNet.AnyLearner
