import CVNet.AnyLearner.Studentized.SeparateRadiiMean
/-! # Normal approximation and coverage with separate radii

Four numbers measure the ingredients: `r₀` the error of the Stein kernel and the probability of the bad event,
`r₁` the leave-one-out differences of the statistic, `r₂` the mean squared error and the leave-one-out
differences of the averaged variance estimator, `ς` the conditional standard deviation of the estimator given
the sample. The error is at most `C (√n r₁² + r₀ + ℓ r₂ + ℓ⁴ ς²)`: only the square of `r₁` is multiplied by
`√n`, the bias `r₂` of the variance estimator enters linearly, and its random error through its variance. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.AnyLearner

/-- Pure algebra: from the inequality for the Kolmogorov distance `d` of the studentized sum to the rate. -/
theorem collect_rate_radii {d dW sn r₀ r₁ r₂ ς ℓ A B K₁ K₂ κ a₀ a₂ Cs Cρ : ℝ} {k : ℕ} {hk : ℝ} (hsn : 0 < sn)
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂) (hς : 0 < ς) (hr₂ς : r₂ ≤ ς) (hℓ : 1 ≤ ℓ) (hA : 0 ≤ A) (hB : 0 < B)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hκ : 0 ≤ κ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hCs : 0 ≤ Cs) (hCρ : 0 ≤ Cρ)
    (hrad : r₁ ≤ Cρ * (sn * r₁ ^ 2 + r₀)) (hδ : sn * r₁ ^ 2 + r₀ ≤ 1) (hdW : dW ≤ Cs * (sn * r₁ ^ 2 + r₀))
    (hk1 : (k : ℝ) ≤ 3 * ℓ ^ 2) (_hk0 : 0 ≤ hk) (hk2 : hk ≤ ς)
    (h : d ≤ (a₀ * r₀ + a₂ * r₂ + K₁ * (ℓ ^ 3 * (4 * ς ^ 2 + r₂ ^ 2))
        + K₂ * (ℓ * (4 * (3 * ς) * (4 * (sn * (A + 1) * B ^ 3 * r₁ ^ 2) + 2 * dW)
          + 4 * k * (κ * ℓ) * (3 * ς) ^ 2 + 2 * hk * (3 * ς) + 3 * r₂)))
      + sn * (A + 1) * B ^ 3 * r₁ ^ 2 * (2 + 3 * B * (1 + A ^ 2))
      + sn * (A + 1) * B ^ 3 * r₁ ^ 2 / (4 * (sn * (A + 1) * B ^ 3 * r₁ ^ 2))
        * (4 * (sn * (A + 1) * B ^ 3 * r₁ ^ 2) + 2 * (B * r₁) + 2 * d) + 4 * (sn * (A + 1) * B ^ 3 * r₁ ^ 2)) :
    d ≤ (2 * (a₀ + a₂ + 5 * K₁ + K₂ * (9 + 108 * κ + 12 * (4 * (A + 1) * B ^ 3 + 2 * Cs)))
        + 2 * (A + 1) * B ^ 3 * (7 + 3 * B * (1 + A ^ 2)) + B * Cρ)
      * (sn * r₁ ^ 2 + r₀ + ℓ * r₂ + ℓ ^ 4 * ς ^ 2) := by
  have hℓ0 : 0 < ℓ := by linarith
  set M := sn * (A + 1) * B ^ 3 * r₁ ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have h1 := solve_rate hM0 rfl h
  set q := sn * r₁ ^ 2 with hq
  have hq0 : 0 < q := by positivity
  set δ := q + r₀ with hδd
  have hδ0 : 0 < δ := by positivity
  set w := ℓ ^ 4 * ς ^ 2 with hw
  have hw0 : 0 < w := by positivity
  set s := ℓ * r₂ with hs
  have hs0 : 0 ≤ s := by positivity
  have hrℓ : r₂ ≤ s := le_mul_of_one_le_left hr₂ hℓ
  set C' := 4 * (A + 1) * B ^ 3 + 2 * Cs with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have p34 : ℓ ^ 3 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have p14 : ℓ ≤ ℓ ^ 4 := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have p24 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have hr2 : r₂ ^ 2 ≤ ς ^ 2 := pow_le_pow_left₀ hr₂ hr₂ς 2
  have hς2 : 0 < ς ^ 2 := by positivity
  -- smooth part
  have b1 : K₁ * (ℓ ^ 3 * (4 * ς ^ 2 + r₂ ^ 2)) ≤ 5 * K₁ * w := by
    calc _ ≤ K₁ * (ℓ ^ 4 * (5 * ς ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul p34 (by linarith) (by positivity) (by positivity)) hK₁
      _ = _ := by rw [hw]; ring
  -- jump part
  have b2 : ℓ * (4 * (3 * ς) * (4 * M + 2 * dW)) ≤ 6 * C' * (w + δ) := by
    have c1 : 4 * M + 2 * dW ≤ C' * δ := by
      have c2 : M ≤ (A + 1) * B ^ 3 * δ := by
        have c3 : q ≤ δ := by linarith
        calc M = (A + 1) * B ^ 3 * q := by rw [hM, hq]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left c3 (by positivity)
      rw [hC']; linarith
    have c4 : ℓ * ς * δ ≤ (w + δ) / 2 := by
      have c5 : 0 ≤ (ℓ * ς - δ) ^ 2 := sq_nonneg _
      have c6 : (ℓ * ς) ^ 2 ≤ w := by
        rw [mul_pow, hw]; exact mul_le_mul_of_nonneg_right p24 hς2.le
      have c7 : δ ^ 2 ≤ δ := by nlinarith
      nlinarith
    calc ℓ * (4 * (3 * ς) * (4 * M + 2 * dW)) ≤ ℓ * (4 * (3 * ς) * (C' * δ)) := by gcongr
      _ = 12 * C' * (ℓ * ς * δ) := by ring
      _ ≤ 12 * C' * ((w + δ) / 2) := mul_le_mul_of_nonneg_left c4 (by positivity)
      _ = _ := by ring
  have b3 : ℓ * (4 * k * (κ * ℓ) * (3 * ς) ^ 2) ≤ 108 * κ * w := by
    calc ℓ * (4 * k * (κ * ℓ) * (3 * ς) ^ 2) = 36 * κ * (ℓ ^ 2 * ς ^ 2) * k := by ring
      _ ≤ 36 * κ * (ℓ ^ 2 * ς ^ 2) * (3 * ℓ ^ 2) := mul_le_mul_of_nonneg_left hk1 (by positivity)
      _ = _ := by rw [hw]; ring
  have b4 : ℓ * (2 * hk * (3 * ς)) ≤ 6 * w := by
    calc ℓ * (2 * hk * (3 * ς)) = 6 * (ℓ * ς) * hk := by ring
      _ ≤ 6 * (ℓ * ς) * ς := mul_le_mul_of_nonneg_left hk2 (by positivity)
      _ = 6 * (ℓ * ς ^ 2) := by ring
      _ ≤ 6 * (ℓ ^ 4 * ς ^ 2) := by gcongr
  have b5 : K₂ * (ℓ * (4 * (3 * ς) * (4 * M + 2 * dW) + 4 * k * (κ * ℓ) * (3 * ς) ^ 2 + 2 * hk * (3 * ς) + 3 * r₂))
      ≤ K₂ * (6 * C' * (w + δ) + 108 * κ * w + 6 * w + 3 * s) := by
    refine mul_le_mul_of_nonneg_left ?_ hK₂
    linarith
  have b6 : a₂ * r₂ ≤ a₂ * s := mul_le_mul_of_nonneg_left hrℓ ha₂
  have b7 : B * r₁ ≤ B * Cρ * δ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrad hB.le
  have hMq : 2 * M * (2 + 3 * B * (1 + A ^ 2) + 5) = 2 * (A + 1) * B ^ 3 * (7 + 3 * B * (1 + A ^ 2)) * q := by
    rw [hM, hq]; ring
  rw [hMq] at h1
  set E := 2 * (A + 1) * B ^ 3 * (7 + 3 * B * (1 + A ^ 2)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hBC : 0 ≤ B * Cρ := by positivity
  have g1 : 0 ≤ a₀ * q := by positivity
  have g2 : 0 ≤ a₀ * w := by positivity
  have g3 : 0 ≤ a₀ * s := by positivity
  have g4 : 0 ≤ a₂ * q := by positivity
  have g5 : 0 ≤ a₂ * w := by positivity
  have g6 : 0 ≤ a₂ * r₀ := by positivity
  have g7 : 0 ≤ K₁ * q := by positivity
  have g8 : 0 ≤ K₁ * r₀ := by positivity
  have g9 : 0 ≤ K₁ * s := by positivity
  have g10 : 0 ≤ K₂ * q := by positivity
  have g11 : 0 ≤ K₂ * r₀ := by positivity
  have g12 : 0 ≤ K₂ * s := by positivity
  have g13 : 0 ≤ K₂ * w := by positivity
  have g14 : 0 ≤ K₂ * κ * q := by positivity
  have g15 : 0 ≤ K₂ * κ * r₀ := by positivity
  have g16 : 0 ≤ K₂ * κ * s := by positivity
  have g17 : 0 ≤ K₂ * C' * w := by positivity
  have g18 : 0 ≤ K₂ * C' * q := by positivity
  have g19 : 0 ≤ K₂ * C' * r₀ := by positivity
  have g20 : 0 ≤ K₂ * C' * s := by positivity
  have g21 : 0 ≤ E * r₀ := by positivity
  have g22 : 0 ≤ E * s := by positivity
  have g23 : 0 ≤ E * w := by positivity
  have g24 : 0 ≤ B * Cρ * s := by positivity
  have g25 : 0 ≤ B * Cρ * w := by positivity
  have g26 : 0 ≤ K₂ * κ * w := by positivity
  have e1 : (2 * (a₀ + a₂ + 5 * K₁ + K₂ * (9 + 108 * κ + 12 * C')) + E + B * Cρ) * (δ + s + w)
      = 2 * (a₀ * q) + 2 * (a₀ * r₀) + 2 * (a₀ * s) + 2 * (a₀ * w) + 2 * (a₂ * q) + 2 * (a₂ * r₀) + 2 * (a₂ * s) + 2 * (a₂ * w)
        + 10 * (K₁ * q) + 10 * (K₁ * r₀) + 10 * (K₁ * s) + 10 * (K₁ * w)
        + 18 * (K₂ * q) + 18 * (K₂ * r₀) + 18 * (K₂ * s) + 18 * (K₂ * w)
        + 216 * (K₂ * κ * q) + 216 * (K₂ * κ * r₀) + 216 * (K₂ * κ * s) + 216 * (K₂ * κ * w)
        + 24 * (K₂ * C' * q) + 24 * (K₂ * C' * r₀) + 24 * (K₂ * C' * s) + 24 * (K₂ * C' * w)
        + E * q + E * r₀ + E * s + E * w + B * Cρ * δ + B * Cρ * s + B * Cρ * w := by rw [hδd]; ring
  rw [e1]
  have e2 : K₂ * (6 * C' * (w + δ) + 108 * κ * w + 6 * w + 3 * s)
      = 6 * (K₂ * C' * w) + 6 * (K₂ * C' * q) + 6 * (K₂ * C' * r₀) + 108 * (K₂ * κ * w) + 6 * (K₂ * w) + 3 * (K₂ * s) := by
    rw [hδd]; ring
  rw [e2] at b5
  linarith

/-- Constant in the normal approximation of the studentized sum, separate radii. -/
noncomputable def studConstRadii (A c₀ : ℝ) : ℝ :=
  2 * ((3 * rootBd c₀ ^ 2 + 3 + 4 * |A| * rootBd c₀)
        + (3 / |c₀| + |A| * (rootBd c₀ ^ 3 / 2 * (2 + 3 * rootBd c₀ * (2 + A ^ 2)))) + 5 * smoothConst A |c₀|
      + jumpConst A |c₀| * (9 + 108 * jumpScale c₀ + 12 * (4 * (|A| + 1) * rootBd c₀ ^ 3 + 2 * sumConstRadii A c₀)))
    + 2 * (|A| + 1) * rootBd c₀ ^ 3 * (7 + 3 * rootBd c₀ * (1 + A ^ 2)) + rootBd c₀ * ((|A| + 1 + A ^ 2) / |c₀|) + 1

theorem one_le_studConstRadii (A c₀ : ℝ) : 1 ≤ studConstRadii A c₀ := by
  have h1 := rootBd_nonneg c₀
  have h2 := smoothConst_nonneg' A c₀
  have h3 := jumpConst_nonneg' A c₀
  have h4 := zero_le_one.trans (one_le_sumConstRadii A c₀)
  have h5 := jumpScale_nonneg c₀
  unfold studConstRadii
  exact le_add_of_nonneg_left (by positivity)

section
variable {ι Z Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {J : ι → (ι → Z) → ℝ} {F : (ι → Z) → ℝ} {F' : ι → (ι → Z) → ℝ} {G : Set (ι → Z)}
  {v : (ι → Z) → Ω → ℝ} {v' : ι → (ι → Z) → Ω → ℝ} {m : (ι → Z) → ℝ} {m' : ι → (ι → Z) → ℝ} {A c₀ r₀ r₁ r₂ ς ℓ : ℝ}

theorem studentized_rate_radii_aux (h : LeaveOneOutRadii P J F F' G A c₀ r₀ r₁) (hv : VarianceEstimate P Q F G v v' m m' r₂ ς ℓ)
    (hr2 : 0 < r₂) (hrς : r₁ ≤ ς) (t : ℝ) :
    |((Measure.pi fun _ : ι => P).prod Q).real {q | F q.1 * invRoot c₀ (v q.1 q.2) ≤ t} - (gaussianReal 0 1).real (Set.Iic t)|
      ≤ studConstRadii A c₀ * (√(Fintype.card ι) * r₁ ^ 2 + r₀ + ℓ * r₂ + ℓ ^ 4 * ς ^ 2) := by
  have hc := h.c₀_pos
  have hr := h.r₁_pos
  have h0 := h.r₀_nonneg
  have hA := h.single.A_nonneg
  have hsn1 := h.single.one_le_sqrt
  have hB := rootBd_pos hc
  have hℓ := hv.one_le
  have hς : 0 < ς := hr.trans_le hrς
  have hC := one_le_studConstRadii A c₀
  have hCs := zero_le_one.trans (one_le_sumConstRadii A c₀)
  obtain ⟨d, hd0, hd1, hd, hsup⟩ := exists_kolm ((Measure.pi fun _ : ι => P).prod Q) fun q => F q.1 * invRoot c₀ (v q.1 q.2)
  refine (hd t).trans ?_
  have hsn0 : 0 < √(Fintype.card ι : ℝ) := by linarith
  have q0 : 0 ≤ √(Fintype.card ι : ℝ) * r₁ ^ 2 := by positivity
  have s0 : 0 ≤ ℓ * r₂ := by positivity
  have w0 : 0 ≤ ℓ ^ 4 * ς ^ 2 := by positivity
  have triv : 1 ≤ √(Fintype.card ι : ℝ) * r₁ ^ 2 + r₀ + ℓ * r₂ + ℓ ^ 4 * ς ^ 2 →
      d ≤ studConstRadii A c₀ * (√(Fintype.card ι : ℝ) * r₁ ^ 2 + r₀ + ℓ * r₂ + ℓ ^ 4 * ς ^ 2) := fun h1 =>
    hd1.trans (h1.trans (le_mul_of_one_le_left (by positivity) hC))
  rcases le_total 1 ς with hς1 | hς1
  · refine triv ?_
    have h1 : 1 ≤ ℓ ^ 4 * ς ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ) (one_le_pow₀ hς1)
    linarith
  rcases le_total 1 (√(Fintype.card ι : ℝ) * r₁ ^ 2 + r₀) with hδ | hδ
  · exact triv (by linarith)
  have hr1 : r₁ ≤ 1 := hrς.trans hς1
  have hrad := h.radius_le hr1
  obtain ⟨k, hk1, hk2⟩ := exists_layers hς hℓ hv.log_le
  -- the distance of the sum itself
  have hW : ∀ u : ℝ, |(Measure.pi fun _ : ι => P).real {x | F x * invRoot c₀ (secondMoment P F) ≤ u}
      - (gaussianReal 0 1).real (Set.Iic u)| ≤ sumConstRadii A c₀ * (√(Fintype.card ι : ℝ) * r₁ ^ 2 + r₀) := fun u => by
    have h1 := h.sum_rate u
    have hset : {x | F x / √(secondMoment P F) ≤ u} = {x | F x * invRoot c₀ (secondMoment P F) ≤ u} := by
      rw [invRoot_of_ge hc h.s2_ge]; rfl
    rwa [hset] at h1
  have hXm : Measurable fun q : (ι → Z) × Ω => F q.1 * invRoot c₀ (v q.1 q.2) :=
    (h.single.bm_F.1.comp measurable_fst).mul ((measurable_invRoot c₀).comp hv.bm_v.1)
  set sn := √(Fintype.card ι : ℝ) with hsn
  set B := rootBd c₀ with hBd
  set M := sn * (A + 1) * B ^ 3 * r₁ ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have he : 0 < 4 * M := by positivity
  have hMle : sn * A * B ^ 3 * r₁ ^ 2 ≤ M := by
    rw [hM]; have : sn * A ≤ sn * (A + 1) := by nlinarith
    gcongr
  set a₀ := 3 * B ^ 2 + 3 + 4 * A * B with ha₀
  set a₂ := 3 / c₀ + A * (B ^ 3 / 2 * (2 + 3 * B * (2 + A ^ 2))) with ha₂
  have ha₀0 : 0 ≤ a₀ := by positivity
  have ha₂0 : 0 ≤ a₂ := by positivity
  have hK1 := smoothConst_nonneg hc A
  have hK2 := jumpConst_nonneg hc A
  have key : d ≤ (a₀ * r₀ + a₂ * r₂ + smoothConst A c₀ * (ℓ ^ 3 * (4 * ς ^ 2 + r₂ ^ 2))
        + jumpConst A c₀ * (ℓ * (4 * (3 * ς) * (4 * M + 2 * (sumConstRadii A c₀ * (sn * r₁ ^ 2 + r₀)))
          + 4 * k * (jumpScale c₀ * ℓ) * (3 * ς) ^ 2 + 2 * (1 / 2) ^ k * (3 * ς) + 3 * r₂)))
      + M * (2 + 3 * B * (1 + A ^ 2)) + M / (4 * M) * (4 * M + 2 * (B * r₁) + 2 * d) + 4 * M := by
    refine hsup _ fun u => ?_
    refine Stein.kolm_of_ramp _ hXm he (fun z => ?_) u
    obtain ⟨g, g', H⟩ := exists_steinSol z he
    have h1 := studentized_stein_bound_radii h hv hr1 hrς hr2 he H hd hW k
    simp only [H.eqn] at h1
    rw [integral_sub (Stein.integrable_ramp _ hXm z _) (integrable_const _), integral_const, probReal_univ, one_smul] at h1
    refine h1.trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · exact mul_le_mul_of_nonneg_right hMle (by positivity)
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMle he.le) (by positivity)
  have hfin := collect_rate_radii hsn0 h0 hr hr2.le hς hv.r_le hℓ hA hB hK1 hK2 (jumpScale_nonneg c₀) ha₀0 ha₂0 hCs
    (by positivity : 0 ≤ (|A| + 1 + A ^ 2) / |c₀|) hrad hδ le_rfl hk1 (by positivity) hk2 key
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold studConstRadii
  rw [abs_of_nonneg hA, abs_of_pos hc, ← hBd, ← ha₀, ← ha₂]
  linarith

/-- The variance estimator falls below `c₀ / 2` with probability `O(r₀ + ς²)`. -/
theorem prob_small_variance_radii (h : LeaveOneOutRadii P J F F' G A c₀ r₀ r₁) (hv : VarianceEstimate P Q F G v v' m m' r₂ ς ℓ)
    (hr2 : 0 < r₂) : ((Measure.pi fun _ : ι => P).prod Q).real {q | v q.1 q.2 < c₀ / 2} ≤ r₀ + 8 / c₀ ^ 2 * ς ^ 2 := by
  have hc := h.c₀_pos
  have hS := h.s2_ge
  have hsn1 := h.single.one_le_sqrt
  have hmse := hv.mse
  have bmm := hv.bm_m
  set μ := Measure.pi fun _ : ι => P with hμ
  set S := secondMoment P F with hSd
  have hm : MeasurableSet {q : (ι → Z) × Ω | v q.1 q.2 < c₀ / 2} := measurableSet_lt hv.bm_v.1 measurable_const
  have bI : BM (Set.indicator {q : (ι → Z) × Ω | v q.1 q.2 < c₀ / 2} (1 : (ι → Z) × Ω → ℝ)) :=
    ⟨measurable_one.indicator hm, 1, fun q => by
      by_cases hq : q ∈ {q : (ι → Z) × Ω | v q.1 q.2 < c₀ / 2}
      · rw [Set.indicator_of_mem hq]; simp
      · rw [Set.indicator_of_notMem hq]; simp⟩
  have bmC : BM (Set.indicator Gᶜ (1 : (ι → Z) → ℝ)) :=
    ⟨measurable_one.indicator h.meas_G.compl, 1, fun x => by
      by_cases hx : x ∈ Gᶜ
      · rw [Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem hx]; simp⟩
  rw [← integral_indicator_one hm, integral_prod _ bI.integrable]
  have hpt : ∀ x, ∫ ω, Set.indicator {q : (ι → Z) × Ω | v q.1 q.2 < c₀ / 2} (1 : (ι → Z) × Ω → ℝ) (x, ω) ∂Q
      ≤ Set.indicator Gᶜ (1 : (ι → Z) → ℝ) x + (4 / c₀ ^ 2 * ς ^ 2 + 4 / c₀ ^ 2 * (m x - S) ^ 2) := by
    intro x
    have bs : BM fun ω => Set.indicator {q : (ι → Z) × Ω | v q.1 q.2 < c₀ / 2} (1 : (ι → Z) × Ω → ℝ) (x, ω) := bI.comp measurable_prodMk_left
    by_cases hx : x ∈ G
    · have hx' : x ∉ Gᶜ := fun hn => hn hx
      rw [Set.indicator_of_notMem hx', zero_add]
      have bv : BM fun ω => v x ω := hv.bm_v.comp measurable_prodMk_left
      have h1 : ∫ ω, Set.indicator {q : (ι → Z) × Ω | v q.1 q.2 < c₀ / 2} (1 : (ι → Z) × Ω → ℝ) (x, ω) ∂Q
          ≤ ∫ ω, 4 / c₀ ^ 2 * (v x ω - S) ^ 2 ∂Q := by
        refine integral_mono bs.integrable (((bv.sub (BM.const S)).pow 2).const_mul _).integrable fun ω => ?_
        by_cases hq : (x, ω) ∈ {q : (ι → Z) × Ω | v q.1 q.2 < c₀ / 2}
        · have h2 : v x ω < c₀ / 2 := hq
          show Set.indicator _ _ _ ≤ 4 / c₀ ^ 2 * (v x ω - S) ^ 2
          rw [Set.indicator_of_mem hq, Pi.one_apply, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
        · show Set.indicator _ _ _ ≤ 4 / c₀ ^ 2 * (v x ω - S) ^ 2
          rw [Set.indicator_of_notMem hq]; positivity
      refine h1.trans ?_
      rw [integral_const_mul, integral_sq_shift Q bv (hv.mean x) S, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left (hv.noise x hx) (by positivity)) le_rfl
    · have hx' : x ∈ Gᶜ := hx
      rw [Set.indicator_of_mem hx', Pi.one_apply]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      calc _ ≤ ∫ _ω : Ω, (1 : ℝ) ∂Q := integral_mono bs.integrable (integrable_const _) fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) _
        _ = 1 := by simp
  have bs2 : BM fun x => ∫ ω, Set.indicator {q : (ι → Z) × Ω | v q.1 q.2 < c₀ / 2} (1 : (ι → Z) × Ω → ℝ) (x, ω) ∂Q := BM.integral_right bI Q
  have b3 := ((bmm.sub (BM.const S)).pow 2).const_mul (4 / c₀ ^ 2)
  refine (integral_mono bs2.integrable (bmC.add ((BM.const (4 / c₀ ^ 2 * ς ^ 2)).add b3)).integrable hpt).trans ?_
  rw [integral_add bmC.integrable ((BM.const _).add b3).integrable, integral_add (BM.const _).integrable b3.integrable,
    integral_indicator_one h.meas_G.compl, integral_const, probReal_univ, one_smul, integral_const_mul]
  have h1 : μ.real Gᶜ ≤ r₀ := (le_mul_of_one_le_left measureReal_nonneg hsn1).trans h.bad
  have h2 : r₂ ^ 2 ≤ ς ^ 2 := pow_le_pow_left₀ hr2.le hv.r_le 2
  have h3 := mul_le_mul_of_nonneg_left (hmse.trans h2) (by positivity : 0 ≤ 4 / c₀ ^ 2)
  have h4 : 8 / c₀ ^ 2 * ς ^ 2 = 4 / c₀ ^ 2 * ς ^ 2 + 4 / c₀ ^ 2 * ς ^ 2 := by ring
  linarith

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [DecidableEq ι] in
/-- The conditional standard deviation `ς` may be replaced by a larger number. -/
theorem VarianceEstimate.enlarge [DecidableEq ι] (hv : VarianceEstimate P Q F G v v' m m' r₂ ς ℓ) (hr2 : 0 < r₂) {ς' : ℝ} (hς : ς ≤ ς') :
    VarianceEstimate P Q F G v v' m m' r₂ ς' ℓ := by
  have hς0 : 0 < ς := hr2.trans_le hv.r_le
  have h2 : ς ^ 2 ≤ ς' ^ 2 := pow_le_pow_left₀ hς0.le hς 2
  exact
    { bm_v := hv.bm_v, bm_v' := hv.bm_v', v'_free := hv.v'_free, mean := hv.mean, mean' := hv.mean', mse := hv.mse
      F_le := hv.F_le, stable := hv.stable, noise := fun x hx => (hv.noise x hx).trans h2
      noise_stable := fun x hx => (hv.noise_stable x hx).trans h2, r_le := hv.r_le.trans hς, one_le := hv.one_le
      log_le := (Real.log_le_log (one_div_pos.mpr (hς0.trans_le hς)) (one_div_le_one_div_of_le hς0 hς)).trans hv.log_le }

/-- **Normal approximation of the studentized sum, separate radii** (explicit constant). -/
theorem LeaveOneOutRadii.studentized_rate (h : LeaveOneOutRadii P J F F' G A c₀ r₀ r₁) (hv : VarianceEstimate P Q F G v v' m m' r₂ ς ℓ)
    (hr2 : 0 < r₂) (hℓn : r₁ ≤ ς ∨ ℓ ^ 4 ≤ √(Fintype.card ι)) (t : ℝ) :
    |((Measure.pi fun _ : ι => P).prod Q).real {q | F q.1 / √(max (v q.1 q.2) (c₀ / 2)) ≤ t} - (gaussianReal 0 1).real (Set.Iic t)|
      ≤ 2 * studConstRadii A c₀ * (√(Fintype.card ι) * r₁ ^ 2 + r₀ + ℓ * r₂ + ℓ ^ 4 * ς ^ 2) := by
  have hC := one_le_studConstRadii A c₀
  have h0 := h.r₀_nonneg
  have hℓ := hv.one_le
  have q0 : 0 ≤ √(Fintype.card ι : ℝ) * r₁ ^ 2 := by positivity
  have s0 : 0 ≤ ℓ * r₂ := by positivity
  have w0 : 0 ≤ ℓ ^ 4 * ς ^ 2 := by positivity
  by_cases hrς : r₁ ≤ ς
  · refine (studentized_rate_radii_aux h hv hr2 hrς t).trans ?_
    have : 0 ≤ studConstRadii A c₀ * (√(Fintype.card ι) * r₁ ^ 2 + r₀ + ℓ * r₂ + ℓ ^ 4 * ς ^ 2) := by positivity
    linarith
  · have hℓ4 := hℓn.resolve_left hrς
    have hv' := hv.enlarge hr2 (not_le.mp hrς).le
    refine (studentized_rate_radii_aux h hv' hr2 le_rfl t).trans ?_
    rw [mul_comm 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC)
    have h1 : ℓ ^ 4 * r₁ ^ 2 ≤ √(Fintype.card ι : ℝ) * r₁ ^ 2 := mul_le_mul_of_nonneg_right hℓ4 (sq_nonneg _)
    linarith

/-- **Coverage with rate, separate radii** (explicit constant). -/
theorem LeaveOneOutRadii.coverage_rate (h : LeaveOneOutRadii P J F F' G A c₀ r₀ r₁) (hv : VarianceEstimate P Q F G v v' m m' r₂ ς ℓ)
    (hr2 : 0 < r₂) (hℓn : r₁ ≤ ς ∨ ℓ ^ 4 ≤ √(Fintype.card ι)) {z α : ℝ} (hz : IsTwoSided z α) :
    |((Measure.pi fun _ : ι => P).prod Q).real {q | |F q.1| ≤ z * √(v q.1 q.2)} - (1 - α)|
      ≤ (4 * studConstRadii A c₀ + 1 + 8 / c₀ ^ 2) * (√(Fintype.card ι) * r₁ ^ 2 + r₀ + ℓ * r₂ + ℓ ^ 4 * ς ^ 2) := by
  have hc := h.c₀_pos
  have h0 := h.r₀_nonneg
  have hℓ := hv.one_le
  have h1 := coverage_transfer ((Measure.pi fun _ : ι => P).prod Q) (h.single.bm_F.1.comp measurable_fst) hv.bm_v.1 hc
    (h.studentized_rate hv hr2 hℓn) hz
  refine h1.trans ?_
  have h2 := prob_small_variance_radii h hv hr2
  have q0 : 0 ≤ √(Fintype.card ι : ℝ) * r₁ ^ 2 := by positivity
  have s0 : 0 ≤ ℓ * r₂ := by positivity
  have h3 : ς ^ 2 ≤ ℓ ^ 4 * ς ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hℓ)
  have h4 : 0 ≤ 8 / c₀ ^ 2 := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have h6 : 0 ≤ 8 / c₀ ^ 2 * (√(Fintype.card ι : ℝ) * r₁ ^ 2) := by positivity
  have h7 : 0 ≤ 8 / c₀ ^ 2 * (ℓ * r₂) := by positivity
  have h8 : 0 ≤ 8 / c₀ ^ 2 * r₀ := by positivity
  have h9 : 0 ≤ ℓ ^ 4 * ς ^ 2 := by positivity
  linarith

end

universe u₁ u₂ u₃

/-- **Normal approximation of the sum, separate radii**: error `C (√n r₁² + r₀)`. -/
theorem normal_approximation_radii (A c₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : Type u₂) [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] (P : Measure Z)
      [IsProbabilityMeasure P] (J : ι → (ι → Z) → ℝ) (F : (ι → Z) → ℝ) (F' : ι → (ι → Z) → ℝ)
      (G : Set (ι → Z)) (r₀ r₁ : ℝ), LeaveOneOutRadii P J F F' G A c₀ r₀ r₁ →
      ∀ t : ℝ, |(Measure.pi fun _ : ι => P).real {x | F x / √(secondMoment P F) ≤ t}
          - (gaussianReal 0 1).real (Set.Iic t)| ≤ C * (√(Fintype.card ι) * r₁ ^ 2 + r₀) :=
  ⟨sumConstRadii A c₀, zero_le_one.trans (one_le_sumConstRadii A c₀), fun _ _ _ _ _ _ _ _ _ _ _ _ _ h t => h.sum_rate t⟩

/-- **Normal approximation of the studentized sum, separate radii**: error
`C (√n r₁² + r₀ + ℓ r₂ + ℓ⁴ ς²)`. -/
theorem studentized_normal_approximation_radii (A c₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : Type u₂) (Ω : Type u₃) [Fintype ι] [DecidableEq ι] [MeasurableSpace Z]
      [MeasurableSpace Ω] (P : Measure Z) [IsProbabilityMeasure P] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (J : ι → (ι → Z) → ℝ) (F : (ι → Z) → ℝ) (F' : ι → (ι → Z) → ℝ)
      (G : Set (ι → Z)) (v : (ι → Z) → Ω → ℝ) (v' : ι → (ι → Z) → Ω → ℝ) (m : (ι → Z) → ℝ)
      (m' : ι → (ι → Z) → ℝ) (r₀ r₁ r₂ ς ℓ : ℝ), LeaveOneOutRadii P J F F' G A c₀ r₀ r₁ →
      VarianceEstimate P Q F G v v' m m' r₂ ς ℓ → 0 < r₂ → (r₁ ≤ ς ∨ ℓ ^ 4 ≤ √(Fintype.card ι)) →
      ∀ t : ℝ, |((Measure.pi fun _ : ι => P).prod Q).real
            {q | F q.1 / √(max (v q.1 q.2) (c₀ / 2)) ≤ t} - (gaussianReal 0 1).real (Set.Iic t)|
          ≤ C * (√(Fintype.card ι) * r₁ ^ 2 + r₀ + ℓ * r₂ + ℓ ^ 4 * ς ^ 2) :=
  ⟨2 * studConstRadii A c₀, by have := one_le_studConstRadii A c₀; positivity,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hv hr2 hℓn t => h.studentized_rate hv hr2 hℓn t⟩

/-- **Coverage with rate, separate radii**: error `C (√n r₁² + r₀ + ℓ r₂ + ℓ⁴ ς²)`. -/
theorem studentized_coverage_radii (A c₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : Type u₂) (Ω : Type u₃) [Fintype ι] [DecidableEq ι] [MeasurableSpace Z]
      [MeasurableSpace Ω] (P : Measure Z) [IsProbabilityMeasure P] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (J : ι → (ι → Z) → ℝ) (F : (ι → Z) → ℝ) (F' : ι → (ι → Z) → ℝ)
      (G : Set (ι → Z)) (v : (ι → Z) → Ω → ℝ) (v' : ι → (ι → Z) → Ω → ℝ) (m : (ι → Z) → ℝ)
      (m' : ι → (ι → Z) → ℝ) (r₀ r₁ r₂ ς ℓ : ℝ), LeaveOneOutRadii P J F F' G A c₀ r₀ r₁ →
      VarianceEstimate P Q F G v v' m m' r₂ ς ℓ → 0 < r₂ → (r₁ ≤ ς ∨ ℓ ^ 4 ≤ √(Fintype.card ι)) →
      ∀ z α : ℝ, IsTwoSided z α →
        |((Measure.pi fun _ : ι => P).prod Q).real {q | |F q.1| ≤ z * √(v q.1 q.2)} - (1 - α)|
          ≤ C * (√(Fintype.card ι) * r₁ ^ 2 + r₀ + ℓ * r₂ + ℓ ^ 4 * ς ^ 2) :=
  ⟨4 * studConstRadii A c₀ + 1 + 8 / c₀ ^ 2, by have := one_le_studConstRadii A c₀; positivity,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hv hr2 hℓn _ _ hz => h.coverage_rate hv hr2 hℓn hz⟩

end CVNet.AnyLearner
