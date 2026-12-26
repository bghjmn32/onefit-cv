import CVNet.AnyLearner.Studentized.ConditionalMean
/-! # The mean of the Stein functional of the studentized sum -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet.AnyLearner

section
variable {ι Z Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {J : ι → (ι → Z) → ℝ} {F : (ι → Z) → ℝ} {F' : ι → (ι → Z) → ℝ} {G : Set (ι → Z)}
  {v : (ι → Z) → Ω → ℝ} {v' : ι → (ι → Z) → Ω → ℝ} {m : (ι → Z) → ℝ} {m' : ι → (ι → Z) → ℝ} {A c₀ r ς ℓ : ℝ}

theorem VarianceEstimate.bm_m (hv : VarianceEstimate P Q F G v v' m m' r ς ℓ) : BM m := by
  have h1 : m = fun x => ∫ ω, v x ω ∂Q := funext fun x => (hv.mean x).symm
  rw [h1]
  exact BM.integral_right (F := fun q : (ι → Z) × Ω => v q.1 q.2) hv.bm_v Q

/-- Centring: the leave-one-out terms have mean zero. -/
theorem centred_terms (h : LeaveOneOut P J F F' G A c₀ r) (hv : VarianceEstimate P Q F G v v' m m' r ς ℓ)
    {t e : ℝ} {g g' : ℝ → ℝ} (H : SteinSol t e g g') :
    ∫ q, (∑ i, J i q.1 * (invRoot c₀ (v' i q.1 q.2) * g (F' i q.1 * invRoot c₀ (v' i q.1 q.2)))) / √(Fintype.card ι : ℝ)
      ∂((Measure.pi fun _ : ι => P).prod Q) = 0 := by
  have bi : ∀ i, BM fun q : (ι → Z) × Ω => J i q.1 * (invRoot c₀ (v' i q.1 q.2) * g (F' i q.1 * invRoot c₀ (v' i q.1 q.2))) := fun i =>
    ((h.bm_J i).comp measurable_fst).mul (bm_factor H h.c₀_pos ((h.bm_F' i).1.comp measurable_fst) (hv.bm_v' i).1)
  rw [integral_div, integral_finsetSum _ fun i _ => (bi i).integrable, Finset.sum_eq_zero fun i _ => ?_, zero_div]
  rw [integral_prod_symm _ (bi i).integrable]
  have h1 : ∀ ω, ∫ x, J i x * (invRoot c₀ (v' i x ω) * g (F' i x * invRoot c₀ (v' i x ω))) ∂(Measure.pi fun _ : ι => P) = 0 := fun ω =>
    h.integral_J_mul i (bm_factor H h.c₀_pos (h.bm_F' i).1 ((hv.bm_v' i).1.comp (measurable_id.prodMk measurable_const)))
      fun x z => by rw [h.F'_free i x z, hv.v'_free i x z ω]
  simp only [h1, integral_zero]

/-- The bound on the mean of the Stein functional; `d` and `dW` bound the Kolmogorov distances of the
studentized sum and of the sum. -/
theorem studentized_stein_bound (h : LeaveOneOut P J F F' G A c₀ r) (hv : VarianceEstimate P Q F G v v' m m' r ς ℓ)
    (hr1 : r ≤ 1) {t e : ℝ} (he : 0 < e) {g g' : ℝ → ℝ} (H : SteinSol t e g g') {d dW : ℝ}
    (hd : ∀ u : ℝ, |((Measure.pi fun _ : ι => P).prod Q).real {q | F q.1 * invRoot c₀ (v q.1 q.2) ≤ u}
      - (gaussianReal 0 1).real (Set.Iic u)| ≤ d)
    (hdW : ∀ u : ℝ, |(Measure.pi fun _ : ι => P).real {x | F x * invRoot c₀ (secondMoment P F) ≤ u}
      - (gaussianReal 0 1).real (Set.Iic u)| ≤ dW) (k : ℕ) :
    |∫ q, (g' (F q.1 * invRoot c₀ (v q.1 q.2)) - F q.1 * invRoot c₀ (v q.1 q.2) * g (F q.1 * invRoot c₀ (v q.1 q.2)))
        ∂((Measure.pi fun _ : ι => P).prod Q)|
      ≤ ((3 * rootBd c₀ ^ 2 + 3 / c₀ + 3 + 4 * A * rootBd c₀ + A * (rootBd c₀ ^ 3 / 2 * (2 + 3 * rootBd c₀ * (2 + A ^ 2)))) * r
          + smoothConst A c₀ * (ℓ ^ 3 * (4 * ς ^ 2 + r ^ 2))
          + jumpConst A c₀ * (ℓ * (4 * (3 * ς) * (e + 2 * dW) + 4 * k * (jumpScale c₀ * ℓ) * (3 * ς) ^ 2 + 2 * (1 / 2) ^ k * (3 * ς) + 3 * r)))
        + √(Fintype.card ι : ℝ) * A * rootBd c₀ ^ 3 * r ^ 2 * (2 + 3 * rootBd c₀ * (1 + A ^ 2))
        + √(Fintype.card ι : ℝ) * A * rootBd c₀ ^ 3 * r ^ 2 / e * (e + 2 * (rootBd c₀ * r) + 2 * d) := by
  have hc := h.c₀_pos
  have hr := h.r_pos
  have hA := h.A_nonneg
  have hsn1 := h.one_le_sqrt
  have hcard := h.card_eq
  have hB := rootBd_pos hc
  have hς : 0 < ς := hr.trans_le hv.r_le
  have hℓ := hv.one_le
  have hK1 := smoothConst_nonneg hc A
  have hK2 := jumpConst_nonneg hc A
  have hκ := jumpScale_nonneg c₀
  have hFm := h.bm_F.1
  have bmm := hv.bm_m
  have bmK := h.bm_kernel
  set μ := Measure.pi fun _ : ι => P with hμ
  set S := secondMoment P F with hS
  set B := rootBd c₀ with hBd
  set sn := √(Fintype.card ι : ℝ) with hsn
  have hsn0 : 0 < sn := by linarith
  have hXm : Measurable fun q : (ι → Z) × Ω => F q.1 * invRoot c₀ (v q.1 q.2) :=
    (hFm.comp measurable_fst).mul ((measurable_invRoot c₀).comp hv.bm_v.1)
  have hWm : Measurable fun x => F x * invRoot c₀ S := hFm.mul_const _
  -- the Stein functional as a function on the product space
  have bT : BM fun q : (ι → Z) × Ω => steinFun g g' c₀ sn (fun i => J i q.1) (fun i => F' i q.1) (F q.1) (v q.1 q.2) fun i => v' i q.1 q.2 :=
    bm_steinFun H hc (fun i => (h.bm_J i).comp measurable_fst) (fun i => (h.bm_F' i).1.comp measurable_fst) (fun i => (hv.bm_v' i).1)
      (hFm.comp measurable_fst) hv.bm_v.1 sn
  have b0 : BM fun q : (ι → Z) × Ω => (∑ i, J i q.1 * (invRoot c₀ (v' i q.1 q.2) * g (F' i q.1 * invRoot c₀ (v' i q.1 q.2)))) / sn :=
    (BM.sum _ fun i _ => ((h.bm_J i).comp measurable_fst).mul
      (bm_factor H h.c₀_pos ((h.bm_F' i).1.comp measurable_fst) (hv.bm_v' i).1)).div_const _
  have hTeq : ∫ q, (g' (F q.1 * invRoot c₀ (v q.1 q.2)) - F q.1 * invRoot c₀ (v q.1 q.2) * g (F q.1 * invRoot c₀ (v q.1 q.2))) ∂(μ.prod Q)
      = ∫ x, ∫ ω, steinFun g g' c₀ sn (fun i => J i x) (fun i => F' i x) (F x) (v x ω) (fun i => v' i x ω) ∂Q ∂μ := by
    rw [← integral_prod _ bT.integrable]
    have e1 : ∀ q : (ι → Z) × Ω, g' (F q.1 * invRoot c₀ (v q.1 q.2)) - F q.1 * invRoot c₀ (v q.1 q.2) * g (F q.1 * invRoot c₀ (v q.1 q.2))
        = steinFun g g' c₀ sn (fun i => J i q.1) (fun i => F' i q.1) (F q.1) (v q.1 q.2) (fun i => v' i q.1 q.2)
          - (∑ i, J i q.1 * (invRoot c₀ (v' i q.1 q.2) * g (F' i q.1 * invRoot c₀ (v' i q.1 q.2)))) / sn := by
      intro q
      have e2 : ∑ i, J i q.1 * (invRoot c₀ (v q.1 q.2) * g (F q.1 * invRoot c₀ (v q.1 q.2)) - invRoot c₀ (v' i q.1 q.2) * g (F' i q.1 * invRoot c₀ (v' i q.1 q.2)))
          = (∑ i, J i q.1) * (invRoot c₀ (v q.1 q.2) * g (F q.1 * invRoot c₀ (v q.1 q.2)))
            - ∑ i, J i q.1 * (invRoot c₀ (v' i q.1 q.2) * g (F' i q.1 * invRoot c₀ (v' i q.1 q.2))) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      unfold steinFun
      rw [e2, sub_div]
      have e3 : (∑ i, J i q.1) * (invRoot c₀ (v q.1 q.2) * g (F q.1 * invRoot c₀ (v q.1 q.2))) / sn
          = F q.1 * invRoot c₀ (v q.1 q.2) * g (F q.1 * invRoot c₀ (v q.1 q.2)) := by rw [h.F_eq q.1]; ring
      rw [e3]; ring
    simp only [e1]
    rw [integral_sub bT.integrable b0.integrable, centred_terms h hv H, sub_zero]
  rw [hTeq]
  -- integrated ingredients
  obtain ⟨bmI, hI⟩ := integral_ind_le (μ.prod Q) hXm hd t (y := B * r) he (by positivity)
  have bmp : BM fun x => ∫ ω, ind (gap t e (F x * invRoot c₀ (v x ω))) (B * r) ∂Q :=
    BM.integral_right (F := fun q : (ι → Z) × Ω => ind (gap t e (F q.1 * invRoot c₀ (v q.1 q.2))) (B * r)) bmI Q
  have hp : ∫ x, ∫ ω, ind (gap t e (F x * invRoot c₀ (v x ω))) (B * r) ∂Q ∂μ ≤ e + 2 * (B * r) + 2 * d := by
    rw [← integral_prod _ bmI.integrable]; exact hI
  obtain ⟨-, hD⟩ := integral_layers_le μ hWm hdW t (τ := 3 * ς) (a := jumpScale c₀ * ℓ) he (by positivity) (by positivity) k
  have hbias := integral_abs_le_of_sq μ (bmm.sub (BM.const S)) hr hv.mse
  have bmC : BM (Set.indicator Gᶜ (1 : (ι → Z) → ℝ)) :=
    ⟨measurable_one.indicator h.meas_G.compl, 1, fun x => by
      by_cases hx : x ∈ Gᶜ
      · rw [Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem hx]; simp⟩
  -- the bound for each sample
  have hpt : ∀ x, |∫ ω, steinFun g g' c₀ sn (fun i => J i x) (fun i => F' i x) (F x) (v x ω) (fun i => v' i x ω) ∂Q|
      ≤ (sn * A * (B ^ 3 * r ^ 2) * 2 + smoothConst A c₀ * ℓ ^ 3 * (4 * ς ^ 2) + jumpConst A c₀ * ℓ * (2 * (1 / 2) ^ k * (3 * ς))
          + A * (B ^ 3 / 2 * (2 + 3 * B * r)) * r)
        + 3 * B ^ 2 * |steinKernel J F F' x - S|
        + (sn * A * (B ^ 3 * r ^ 2) * (3 * B) + A * (B ^ 3 / 2 * (3 * B)) * r) * |F x|
        + sn * A * (B ^ 3 * r ^ 2) * (1 / e) * ∫ ω, ind (gap t e (F x * invRoot c₀ (v x ω))) (B * r) ∂Q
        + smoothConst A c₀ * ℓ ^ 3 * (m x - S) ^ 2
        + jumpConst A c₀ * ℓ * ∑ j ∈ Finset.range k, 2 * (1 / 2) ^ j * (3 * ς)
            * (if gap t e (F x * invRoot c₀ S) ≤ 2 ^ j * (jumpScale c₀ * ℓ * (3 * ς)) then (1 : ℝ) else 0)
        + (jumpConst A c₀ * ℓ * 3 + 3 / c₀) * |m x - S|
        + (3 + 4 * A * B * sn) * Set.indicator Gᶜ (1 : (ι → Z) → ℝ) x := by
    intro x
    have hsum : 0 ≤ ∑ j ∈ Finset.range k, 2 * (1 / 2) ^ j * (3 * ς)
        * (if gap t e (F x * invRoot c₀ S) ≤ 2 ^ j * (jumpScale c₀ * ℓ * (3 * ς)) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    have hpn : 0 ≤ ∫ ω, ind (gap t e (F x * invRoot c₀ (v x ω))) (B * r) ∂Q := integral_nonneg fun ω => ind_nonneg _ _
    by_cases hx : x ∈ G
    · have hx' : x ∉ Gᶜ := fun hn => hn hx
      rw [Set.indicator_of_notMem hx', mul_zero, add_zero]
      have h1 := conditional_bound Q H he (hv.bm_v.comp measurable_prodMk_left) (fun i => (hv.bm_v' i).comp measurable_prodMk_left)
        (hv.mean x) (fun i => hv.mean' i x) (fun i => h.abs_J_le i x) hA (h.close x hx) hsn0 hcard hc h.s2_ge h.s2_le hℓ (hv.F_le x hx)
        hr hr1 hv.r_le (hv.stable x hx) (hv.noise x hx) (hv.noise_stable x hx) k
      refine h1.trans (le_of_eq ?_)
      unfold steinKernel
      ring
    · have hx' : x ∈ Gᶜ := hx
      rw [Set.indicator_of_mem hx', Pi.one_apply, mul_one]
      have bφ : ∀ y w : ℝ, |invRoot c₀ w * g y| ≤ B * 2 := fun y w => by
        rw [abs_mul, abs_of_pos (invRoot_pos hc w)]
        exact mul_le_mul (invRoot_le hc w) (H.le _) (abs_nonneg _) hB.le
      have h1 : |∫ ω, steinFun g g' c₀ sn (fun i => J i x) (fun i => F' i x) (F x) (v x ω) (fun i => v' i x ω) ∂Q| ≤ 3 + 4 * A * B * sn := by
        have h2 := norm_integral_le_of_norm_le_const (μ := Q)
          (f := fun ω => steinFun g g' c₀ sn (fun i => J i x) (fun i => F' i x) (F x) (v x ω) (fun i => v' i x ω)) (C := 3 + 4 * A * B * sn)
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs]
            exact crude_bound H he (y := F x * invRoot c₀ (v x ω)) (fun i => h.abs_J_le i x)
              (fun _ : ι => bφ (F x * invRoot c₀ (v x ω)) (v x ω)) (fun i => bφ (F' i x * invRoot c₀ (v' i x ω)) (v' i x ω)) hsn0 hcard)
        simpa using h2
      refine h1.trans (le_add_of_nonneg_left ?_)
      positivity
  have bD : BM fun x => ∑ j ∈ Finset.range k, 2 * (1 / 2) ^ j * (3 * ς)
      * (if gap t e (F x * invRoot c₀ S) ≤ 2 ^ j * (jumpScale c₀ * ℓ * (3 * ς)) then (1 : ℝ) else 0) :=
    BM.sum _ fun j _ => (bm_ind ((measurable_gap t e).comp hWm) measurable_const).const_mul _
  have j1 := (BM.const (X := ι → Z) (sn * A * (B ^ 3 * r ^ 2) * 2 + smoothConst A c₀ * ℓ ^ 3 * (4 * ς ^ 2)
      + jumpConst A c₀ * ℓ * (2 * (1 / 2) ^ k * (3 * ς)) + A * (B ^ 3 / 2 * (2 + 3 * B * r)) * r)).add (bmK.abs.const_mul (3 * B ^ 2))
  have j2 := j1.add (h.bm_F.abs.const_mul (sn * A * (B ^ 3 * r ^ 2) * (3 * B) + A * (B ^ 3 / 2 * (3 * B)) * r))
  have j3 := j2.add (bmp.const_mul (sn * A * (B ^ 3 * r ^ 2) * (1 / e)))
  have j4 := j3.add (((bmm.sub (BM.const S)).pow 2).const_mul (smoothConst A c₀ * ℓ ^ 3))
  have j5 := j4.add (bD.const_mul (jumpConst A c₀ * ℓ))
  have j6 := j5.add ((bmm.sub (BM.const S)).abs.const_mul (jumpConst A c₀ * ℓ * 3 + 3 / c₀))
  have j7 := j6.add (bmC.const_mul (3 + 4 * A * B * sn))
  have b1 := norm_integral_le_of_norm_le (μ := μ)
    (f := fun x => ∫ ω, steinFun g g' c₀ sn (fun i => J i x) (fun i => F' i x) (F x) (v x ω) (fun i => v' i x ω) ∂Q) j7.integrable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hpt x)
  rw [Real.norm_eq_abs] at b1
  refine b1.trans ?_
  rw [integral_add j6.integrable (bmC.const_mul _).integrable, integral_add j5.integrable ((bmm.sub (BM.const S)).abs.const_mul _).integrable,
    integral_add j4.integrable (bD.const_mul _).integrable, integral_add j3.integrable (((bmm.sub (BM.const S)).pow 2).const_mul _).integrable,
    integral_add j2.integrable (bmp.const_mul _).integrable, integral_add j1.integrable (h.bm_F.abs.const_mul _).integrable,
    integral_add (BM.const _).integrable (bmK.abs.const_mul _).integrable, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_indicator_one h.meas_G.compl]
  have c1 : 3 * B ^ 2 * ∫ x, |steinKernel J F F' x - S| ∂μ ≤ 3 * B ^ 2 * r := mul_le_mul_of_nonneg_left h.kernel (by positivity)
  have c2 := mul_le_mul_of_nonneg_left h.integral_abs_F_le (by positivity : 0 ≤ sn * A * (B ^ 3 * r ^ 2) * (3 * B) + A * (B ^ 3 / 2 * (3 * B)) * r)
  have c3 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ sn * A * (B ^ 3 * r ^ 2) * (1 / e))
  have c4 : (3 + 4 * A * B * sn) * μ.real Gᶜ ≤ (3 + 4 * A * B) * r := by
    have h1 : 0 ≤ μ.real Gᶜ := measureReal_nonneg
    have h2 := h.bad
    calc (3 + 4 * A * B * sn) * μ.real Gᶜ ≤ (3 + 4 * A * B) * (sn * μ.real Gᶜ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hsn1) h1]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have c5 := mul_le_mul_of_nonneg_left hv.mse (by positivity : 0 ≤ smoothConst A c₀ * ℓ ^ 3)
  have c6 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ jumpConst A c₀ * ℓ)
  have c7 := mul_le_mul_of_nonneg_left hbias (by positivity : 0 ≤ jumpConst A c₀ * ℓ * 3 + 3 / c₀)
  have c8 : A * (B ^ 3 / 2 * (2 + 3 * B * r)) * r ≤ A * (B ^ 3 / 2 * (2 + 3 * B)) * r := by
    have : 3 * B * r ≤ 3 * B := mul_le_of_le_one_right (by positivity) hr1
    gcongr
  have e5 : sn * A * B ^ 3 * r ^ 2 / e * (e + 2 * (B * r) + 2 * d) = sn * A * (B ^ 3 * r ^ 2) * (1 / e) * (e + 2 * (B * r) + 2 * d) := by ring
  rw [e5]
  linarith

end

end CVNet.AnyLearner
