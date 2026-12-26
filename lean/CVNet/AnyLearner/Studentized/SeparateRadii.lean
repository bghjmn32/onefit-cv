import CVNet.AnyLearner.Studentized.Main
/-! # The normal approximation of the sum with two separate radii

In `LeaveOneOut` one number `r` bounds three quantities. Here `r₀` bounds the error of the Stein kernel and
the probability of the bad event, and `r₁` bounds the leave-one-out differences. Only `r₁` is multiplied by
`√n` in the conclusion, and it enters through its square. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.AnyLearner

section
variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z]

/-- A sum `F = n^{-1/2} ∑ i, J_i` with leave-one-out versions `F' i` and a good event `G`; separate radii
`r₀` (kernel and bad event) and `r₁` (leave-one-out differences). -/
structure LeaveOneOutRadii (P : Measure Z) (J : ι → (ι → Z) → ℝ) (F : (ι → Z) → ℝ)
    (F' : ι → (ι → Z) → ℝ) (G : Set (ι → Z)) (A c₀ r₀ r₁ : ℝ) : Prop where
  c₀_pos : 0 < c₀
  r₁_pos : 0 < r₁
  meas_J : ∀ i, Measurable (J i)
  /-- the summands are bounded by `A` -/
  abs_J_le : ∀ i x, |J i x| ≤ A
  /-- the `i`-th summand has mean zero given all other observations -/
  centered : ∀ i x, ∫ z, J i (Function.update x i z) ∂P = 0
  F_eq : ∀ x, F x = (∑ i, J i x) / √(Fintype.card ι)
  /-- `F' i` is bounded and measurable (its bound does not enter the conclusions) -/
  bm_F' : ∀ i, BM (F' i)
  /-- `F' i` does not use observation `i` -/
  F'_free : ∀ i x z, F' i (Function.update x i z) = F' i x
  s2_ge : c₀ ≤ secondMoment P F
  s2_le : secondMoment P F ≤ A ^ 2
  /-- the Stein kernel is within `r₀` of `s²` in the mean -/
  kernel : ∫ x, |steinKernel J F F' x - secondMoment P F| ∂(Measure.pi fun _ : ι => P) ≤ r₀
  meas_G : MeasurableSet G
  /-- the good event fails with probability at most `r₀ / √n` -/
  bad : √(Fintype.card ι) * (Measure.pi fun _ : ι => P).real Gᶜ ≤ r₀
  /-- on the good event one observation moves `F` by at most `r₁` -/
  close : ∀ x ∈ G, ∀ i, |F x - F' i x| ≤ r₁

variable {P : Measure Z} {J : ι → (ι → Z) → ℝ} {F : (ι → Z) → ℝ} {F' : ι → (ι → Z) → ℝ} {G : Set (ι → Z)}
  {A c₀ r r₀ r₁ : ℝ}

/-- One radius is the special case `r₀ = r₁ = r`. -/
theorem LeaveOneOut.radii (h : LeaveOneOut P J F F' G A c₀ r) : LeaveOneOutRadii P J F F' G A c₀ r r :=
  { c₀_pos := h.c₀_pos, r₁_pos := h.r_pos, meas_J := h.meas_J, abs_J_le := h.abs_J_le, centered := h.centered
    F_eq := h.F_eq, bm_F' := h.bm_F', F'_free := h.F'_free, s2_ge := h.s2_ge, s2_le := h.s2_le
    kernel := h.kernel, meas_G := h.meas_G, bad := h.bad, close := h.close }

/-- The larger of the two radii is a common radius. -/
theorem LeaveOneOutRadii.single (h : LeaveOneOutRadii P J F F' G A c₀ r₀ r₁) :
    LeaveOneOut P J F F' G A c₀ (max r₀ r₁) :=
  { c₀_pos := h.c₀_pos, r_pos := lt_max_of_lt_right h.r₁_pos, meas_J := h.meas_J, abs_J_le := h.abs_J_le
    centered := h.centered, F_eq := h.F_eq, bm_F' := h.bm_F', F'_free := h.F'_free, s2_ge := h.s2_ge
    s2_le := h.s2_le, kernel := h.kernel.trans (le_max_left _ _), meas_G := h.meas_G
    bad := h.bad.trans (le_max_left _ _), close := fun x hx i => (h.close x hx i).trans (le_max_right _ _) }

theorem LeaveOneOutRadii.r₀_nonneg (h : LeaveOneOutRadii P J F F' G A c₀ r₀ r₁) : 0 ≤ r₀ :=
  (integral_nonneg fun _ => abs_nonneg _).trans h.kernel

variable [IsProbabilityMeasure P]

/-- The leave-one-out differences cannot be smaller than a multiple of `1 / √n`, up to `r₀`. -/
theorem LeaveOneOutRadii.lower_le (h : LeaveOneOutRadii P J F F' G A c₀ r₀ r₁) :
    c₀ ≤ √(Fintype.card ι : ℝ) * A * r₁ + (1 + A ^ 2) * r₀ := by
  have hA := h.single.A_nonneg
  have hr := h.r₁_pos
  have hsn1 := h.single.one_le_sqrt
  have hcard := h.single.card_eq
  have bmK := h.single.bm_kernel
  set μ := Measure.pi fun _ : ι => P with hμ
  set S := secondMoment P F with hS
  set sn := √(Fintype.card ι : ℝ) with hsn
  have hsn0 : 0 < sn := by linarith
  have bmC : BM (Set.indicator Gᶜ (1 : (ι → Z) → ℝ)) :=
    ⟨measurable_one.indicator h.meas_G.compl, 1, fun x => by
      by_cases hx : x ∈ Gᶜ
      · rw [Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem hx]; simp⟩
  have hpt : ∀ x, S ≤ |steinKernel J F F' x - S| + sn * A * r₁ + A ^ 2 * Set.indicator Gᶜ (1 : (ι → Z) → ℝ) x := by
    intro x
    by_cases hx : x ∈ G
    · have hx' : x ∉ Gᶜ := fun hn => hn hx
      rw [Set.indicator_of_notMem hx', mul_zero, add_zero]
      have h1 : |steinKernel J F F' x| ≤ sn * A * r₁ := by
        unfold steinKernel
        rw [abs_div, ← hsn, abs_of_pos hsn0, div_le_iff₀ hsn0]
        calc |∑ i, J i x * (F x - F' i x)| ≤ ∑ i, |J i x * (F x - F' i x)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : ι, A * r₁ := Finset.sum_le_sum fun i _ => by
              rw [abs_mul]; exact mul_le_mul (h.abs_J_le i x) (h.close x hx i) (abs_nonneg _) hA
          _ = sn * A * r₁ * sn := by rw [Finset.sum_const, card_univ, nsmul_eq_mul, hcard]; ring
      have h2 := (abs_le.mp h1).2
      have h3 := neg_abs_le (steinKernel J F F' x - S)
      linarith
    · have hx' : x ∈ Gᶜ := hx
      rw [Set.indicator_of_mem hx', Pi.one_apply, mul_one]
      have h1 : S ≤ A ^ 2 := h.s2_le
      have h2 := abs_nonneg (steinKernel J F F' x - S)
      have h3 : 0 ≤ sn * A * r₁ := by positivity
      linarith
  have h1 := integral_mono (μ := μ) (integrable_const S)
    ((bmK.abs.add (BM.const (sn * A * r₁))).add (bmC.const_mul (A ^ 2))).integrable hpt
  rw [integral_add (bmK.abs.add (BM.const _)).integrable (bmC.const_mul _).integrable,
    integral_add bmK.abs.integrable (BM.const _).integrable, integral_const, integral_const, probReal_univ, one_smul, one_smul,
    integral_const_mul, integral_indicator_one h.meas_G.compl] at h1
  have h2 : μ.real Gᶜ ≤ r₀ := (le_mul_of_one_le_left measureReal_nonneg hsn1).trans h.bad
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg A)
  have h4 := h.kernel
  have h5 := h.s2_ge
  linarith

/-- A radius `r₁ ≤ 1` is absorbed by `√n r₁²` and `r₀`. -/
theorem LeaveOneOutRadii.radius_le (h : LeaveOneOutRadii P J F F' G A c₀ r₀ r₁) (hr1 : r₁ ≤ 1) :
    r₁ ≤ (|A| + 1 + A ^ 2) / |c₀| * (√(Fintype.card ι : ℝ) * r₁ ^ 2 + r₀) := by
  have hc := h.c₀_pos
  have hr := h.r₁_pos
  have hA := h.single.A_nonneg
  have h0 := h.r₀_nonneg
  have hsn : 0 ≤ √(Fintype.card ι : ℝ) := Real.sqrt_nonneg _
  have h1 := mul_le_mul_of_nonneg_right h.lower_le hr.le
  rw [abs_of_nonneg hA, abs_of_pos hc, div_mul_eq_mul_div, le_div_iff₀ hc]
  have h2 : (1 + A ^ 2) * r₀ * r₁ ≤ (1 + A ^ 2) * r₀ := mul_le_of_le_one_right (by positivity) hr1
  have h3 : 0 ≤ (1 + A ^ 2) * (√(Fintype.card ι : ℝ) * r₁ ^ 2) := by positivity
  have h4 : 0 ≤ A * r₀ := by positivity
  linarith

theorem LeaveOneOutRadii.stein_bound (h : LeaveOneOutRadii P J F F' G A c₀ r₀ r₁) {t e : ℝ} (he : 0 < e) {g g' : ℝ → ℝ}
    (H : SteinSol t e g g') {d : ℝ}
    (hd : ∀ u : ℝ, |(Measure.pi fun _ : ι => P).real {x | F x * invRoot c₀ (secondMoment P F) ≤ u}
      - (gaussianReal 0 1).real (Set.Iic u)| ≤ d) :
    |∫ x, (g' (F x * invRoot c₀ (secondMoment P F))
        - F x * invRoot c₀ (secondMoment P F) * g (F x * invRoot c₀ (secondMoment P F))) ∂(Measure.pi fun _ : ι => P)|
      ≤ (3 * rootBd c₀ ^ 2 + 3 + 4 * A * rootBd c₀) * r₀
        + √(Fintype.card ι : ℝ) * A * rootBd c₀ ^ 3 * r₁ ^ 2 * (2 + 3 * rootBd c₀ * (1 + A ^ 2))
        + √(Fintype.card ι : ℝ) * A * rootBd c₀ ^ 3 * r₁ ^ 2 / e * (e + 2 * (rootBd c₀ * r₁) + 2 * d) := by
  have hc := h.c₀_pos
  have hr := h.r₁_pos
  have hA := h.single.A_nonneg
  have hsn1 := h.single.one_le_sqrt
  have hcard := h.single.card_eq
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
  have hFm := h.single.bm_F.1
  have hWm : Measurable fun x => F x * σ := hFm.mul_const σ
  have bmφ : ∀ {f : (ι → Z) → ℝ}, Measurable f → BM fun x => σ * g (f x * σ) := fun hf =>
    ⟨(hgm.comp (hf.mul_const σ)).const_mul σ, B * 2, fun x => by
      rw [abs_mul, abs_of_pos hγ]; exact mul_le_mul hγG (H.le _) (abs_nonneg _) hB.le⟩
  have bmg' : BM fun x => g' (F x * σ) := ⟨hg'm.comp hWm, 3, fun x => H.le' _⟩
  set T : (ι → Z) → ℝ := fun x => g' (F x * σ)
    - (∑ i, J i x * (σ * g (F x * σ) - σ * g (F' i x * σ))) / sn with hT
  have bmT : BM T := bmg'.sub ((BM.sum _ fun i _ => (h.single.bm_J i).mul ((bmφ hFm).sub (bmφ (h.bm_F' i).1))).div_const _)
  have bm0 : BM fun x => (∑ i, J i x * (σ * g (F' i x * σ))) / sn :=
    (BM.sum _ fun i _ => (h.single.bm_J i).mul (bmφ (h.bm_F' i).1)).div_const _
  -- centring
  have hzero : ∫ x, (∑ i, J i x * (σ * g (F' i x * σ))) / sn ∂μ = 0 := by
    rw [integral_div, integral_finsetSum _ fun i _ => ((h.single.bm_J i).mul (bmφ (h.bm_F' i).1)).integrable]
    rw [Finset.sum_eq_zero fun i _ => h.single.integral_J_mul i (bmφ (h.bm_F' i).1) fun x z => by rw [h.F'_free i x z], zero_div]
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
  obtain ⟨bmI, hI⟩ := integral_ind_le μ hWm hd t (y := B * r₁) he (by positivity)
  have bmK := h.single.bm_kernel
  have bmC : BM (Set.indicator Gᶜ (1 : (ι → Z) → ℝ)) :=
    ⟨measurable_one.indicator h.meas_G.compl, 1, fun x => by
      by_cases hx : x ∈ Gᶜ
      · rw [Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem hx]; simp⟩
  have hpt : ∀ x, |T x| ≤ sn * A * (B ^ 3 * r₁ ^ 2) * 2 + 3 * B ^ 2 * |steinKernel J F F' x - S|
      + sn * A * (B ^ 3 * r₁ ^ 2) * (3 * B) * |F x| + sn * A * (B ^ 3 * r₁ ^ 2) * (1 / e) * ind (gap t e (F x * σ)) (B * r₁)
      + (3 + 4 * A * B * sn) * Set.indicator Gᶜ (1 : (ι → Z) → ℝ) x := by
    intro x
    have hi := ind_nonneg (gap t e (F x * σ)) (B * r₁)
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
  have b1 : |∫ x, T x ∂μ| ≤ ∫ x, (sn * A * (B ^ 3 * r₁ ^ 2) * 2 + 3 * B ^ 2 * |steinKernel J F F' x - S|
      + sn * A * (B ^ 3 * r₁ ^ 2) * (3 * B) * |F x| + sn * A * (B ^ 3 * r₁ ^ 2) * (1 / e) * ind (gap t e (F x * σ)) (B * r₁)
      + (3 + 4 * A * B * sn) * Set.indicator Gᶜ (1 : (ι → Z) → ℝ) x) ∂μ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hpt x)
    exact (((((BM.const _).add (bmK.abs.const_mul _)).add (h.single.bm_F.abs.const_mul _)).add (bmI.const_mul _)).add (bmC.const_mul _)).integrable
  refine b1.trans ?_
  rw [integral_add (((((BM.const _).add (bmK.abs.const_mul _)).add (h.single.bm_F.abs.const_mul _)).add (bmI.const_mul _))).integrable (bmC.const_mul _).integrable,
    integral_add ((((BM.const _).add (bmK.abs.const_mul _)).add (h.single.bm_F.abs.const_mul _))).integrable (bmI.const_mul _).integrable,
    integral_add (((BM.const _).add (bmK.abs.const_mul _))).integrable (h.single.bm_F.abs.const_mul _).integrable,
    integral_add (BM.const _).integrable (bmK.abs.const_mul _).integrable, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_indicator_one h.meas_G.compl]
  have c1 : 3 * B ^ 2 * ∫ x, |steinKernel J F F' x - S| ∂μ ≤ 3 * B ^ 2 * r₀ := mul_le_mul_of_nonneg_left h.kernel (by positivity)
  have c2 : sn * A * (B ^ 3 * r₁ ^ 2) * (3 * B) * ∫ x, |F x| ∂μ ≤ sn * A * (B ^ 3 * r₁ ^ 2) * (3 * B) * (1 + A ^ 2) :=
    mul_le_mul_of_nonneg_left h.single.integral_abs_F_le (by positivity)
  have c3 := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ sn * A * (B ^ 3 * r₁ ^ 2) * (1 / e))
  have c4 : (3 + 4 * A * B * sn) * μ.real Gᶜ ≤ (3 + 4 * A * B) * r₀ := by
    have h1 : 0 ≤ μ.real Gᶜ := measureReal_nonneg
    have h2 := h.bad
    calc (3 + 4 * A * B * sn) * μ.real Gᶜ ≤ (3 + 4 * A * B) * (sn * μ.real Gᶜ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hsn1) h1]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have e5 : sn * A * (B ^ 3 * r₁ ^ 2) * (1 / e) * (e + 2 * (B * r₁) + 2 * d) = sn * A * B ^ 3 * r₁ ^ 2 / e * (e + 2 * (B * r₁) + 2 * d) := by ring
  rw [e5] at c3
  linarith

/-- Constant in the normal approximation of the sum, separate radii. -/
noncomputable def sumConstRadii (A c₀ : ℝ) : ℝ :=
  2 * (3 * rootBd c₀ ^ 2 + 3 + 4 * |A| * rootBd c₀) + 2 * (|A| + 1) * rootBd c₀ ^ 3 * (7 + 3 * rootBd c₀ * (1 + A ^ 2))
    + rootBd c₀ * ((|A| + 1 + A ^ 2) / |c₀|) + 1

omit [Fintype ι] [DecidableEq ι] in
theorem one_le_sumConstRadii (A c₀ : ℝ) : 1 ≤ sumConstRadii A c₀ := by
  have := rootBd_nonneg c₀
  unfold sumConstRadii
  exact le_add_of_nonneg_left (by positivity)

/-- **Normal approximation of the sum, with rate, separate radii** (explicit constant). -/
theorem LeaveOneOutRadii.sum_rate (h : LeaveOneOutRadii P J F F' G A c₀ r₀ r₁) (t : ℝ) :
    |(Measure.pi fun _ : ι => P).real {x | F x / √(secondMoment P F) ≤ t} - (gaussianReal 0 1).real (Set.Iic t)|
      ≤ sumConstRadii A c₀ * (√(Fintype.card ι) * r₁ ^ 2 + r₀) := by
  have hc := h.c₀_pos
  have hr := h.r₁_pos
  have h0 := h.r₀_nonneg
  have hA := h.single.A_nonneg
  have hsn1 := h.single.one_le_sqrt
  have hB := rootBd_pos hc
  have hC := one_le_sumConstRadii A c₀
  have hset : ∀ u : ℝ, {x | F x / √(secondMoment P F) ≤ u} = {x | F x * invRoot c₀ (secondMoment P F) ≤ u} := fun u => by
    rw [invRoot_of_ge hc h.s2_ge]; rfl
  rw [hset]
  have hWm : Measurable fun x => F x * invRoot c₀ (secondMoment P F) := h.single.bm_F.1.mul_const _
  obtain ⟨d, hd0, hd1, hd, hsup⟩ := exists_kolm (Measure.pi fun _ : ι => P) fun x => F x * invRoot c₀ (secondMoment P F)
  refine (hd t).trans ?_
  have hsn0 : 0 < √(Fintype.card ι : ℝ) := by linarith
  have hδ0 : 0 ≤ √(Fintype.card ι : ℝ) * r₁ ^ 2 + r₀ := by positivity
  rcases le_total 1 r₁ with hr1 | hr1
  · have h1 : 1 ≤ √(Fintype.card ι : ℝ) * r₁ ^ 2 := one_le_mul_of_one_le_of_one_le hsn1 (one_le_pow₀ hr1)
    exact hd1.trans ((by linarith : (1 : ℝ) ≤ √(Fintype.card ι : ℝ) * r₁ ^ 2 + r₀).trans (le_mul_of_one_le_left hδ0 hC))
  have hrad := h.radius_le hr1
  set B := rootBd c₀ with hBd
  set sn := √(Fintype.card ι : ℝ) with hsn
  set M := sn * (A + 1) * B ^ 3 * r₁ ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have he : 0 < 4 * M := by positivity
  have hMle : sn * A * B ^ 3 * r₁ ^ 2 ≤ M := by
    rw [hM]; have : sn * A ≤ sn * (A + 1) := by nlinarith
    gcongr
  have key : d ≤ (3 * B ^ 2 + 3 + 4 * A * B) * r₀ + M * (2 + 3 * B * (1 + A ^ 2))
      + M / (4 * M) * (4 * M + 2 * (B * r₁) + 2 * d) + 4 * M := by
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
  have h3 := mul_le_mul_of_nonneg_left hrad hB.le
  unfold sumConstRadii
  rw [← hBd]
  rw [abs_of_nonneg hA] at h3 ⊢
  set q := sn * r₁ ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have e1 : 2 * M * (2 + 3 * B * (1 + A ^ 2) + 5) = 2 * (A + 1) * B ^ 3 * (7 + 3 * B * (1 + A ^ 2)) * q := by rw [hM, hq]; ring
  rw [e1] at h2
  set E := 2 * (A + 1) * B ^ 3 * (7 + 3 * B * (1 + A ^ 2)) with hE
  set a := 3 * B ^ 2 + 3 + 4 * A * B with ha
  have g1 : 0 ≤ E * r₀ := by positivity
  have g2 : 0 ≤ a * q := by positivity
  have e2 : (2 * a + E + B * ((A + 1 + A ^ 2) / |c₀|) + 1) * (q + r₀)
      = 2 * (a * r₀) + 2 * (a * q) + E * q + E * r₀ + B * ((A + 1 + A ^ 2) / |c₀| * (q + r₀)) + q + r₀ := by ring
  rw [e2]
  linarith

end

end CVNet.AnyLearner
