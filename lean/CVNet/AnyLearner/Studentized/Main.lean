import CVNet.AnyLearner.Studentized.RateAlgebra
import CVNet.AnyLearner.Studentized.SteinMean
import CVNet.AnyLearner.Studentized.CoverageTransfer
/-! # Normal approximation with rate for a studentized sum, and coverage of the interval

`n` is the number of observations. If one observation moves the sum `F` by at most `r`, the Stein
kernel is within `r` of `s²`, the average `m` of the variance estimator over the added randomness is
within `r` of `s²` and stable, and the conditional variance of the estimator given the sample is at
most `ς²`, then the distribution function of the studentized sum is within
`C (√n r² + ℓ r + ℓ⁴ ς²)` of the standard normal one. The random error of the variance estimator
enters through its variance and not through its standard deviation. All constants are explicit
functions of the bound `A` of the summands and of the lower bound `c₀` of the variance. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.AnyLearner

/-- Constant in the normal approximation of the studentized sum. -/
noncomputable def studConst (A c₀ : ℝ) : ℝ :=
  2 * ((3 * rootBd c₀ ^ 2 + 3 / |c₀| + 3 + 4 * |A| * rootBd c₀
        + |A| * (rootBd c₀ ^ 3 / 2 * (2 + 3 * rootBd c₀ * (2 + A ^ 2)))) + 5 * smoothConst A |c₀|
      + jumpConst A |c₀| * (9 + 108 * jumpScale c₀ + 12 * (4 * (|A| + 1) * rootBd c₀ ^ 3 + 2 * sumConst A c₀)))
    + 2 * (|A| + 1) * rootBd c₀ ^ 3 * (7 + 3 * rootBd c₀ * (1 + A ^ 2)) + rootBd c₀ + 1

theorem smoothConst_nonneg' (A c : ℝ) : 0 ≤ smoothConst A |c| := by
  have h1 := rootBd_nonneg |c|
  have h2 : 0 ≤ shiftConst |c| := by unfold shiftConst; positivity
  unfold smoothConst; positivity

theorem jumpConst_nonneg' (A c : ℝ) : 0 ≤ jumpConst A |c| := by
  have h1 := rootBd_nonneg |c|
  unfold jumpConst; positivity

theorem one_le_studConst (A c₀ : ℝ) : 1 ≤ studConst A c₀ := by
  have h1 := rootBd_nonneg c₀
  have h2 := smoothConst_nonneg' A c₀
  have h3 := jumpConst_nonneg' A c₀
  have h4 := sumConst_nonneg A c₀
  have h5 := jumpScale_nonneg c₀
  unfold studConst
  exact le_add_of_nonneg_left (by positivity)

section
variable {ι Z Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {J : ι → (ι → Z) → ℝ} {F : (ι → Z) → ℝ} {F' : ι → (ι → Z) → ℝ} {G : Set (ι → Z)}
  {v : (ι → Z) → Ω → ℝ} {v' : ι → (ι → Z) → Ω → ℝ} {m : (ι → Z) → ℝ} {m' : ι → (ι → Z) → ℝ} {A c₀ r ς ℓ : ℝ}

theorem studentized_rate_aux (h : LeaveOneOut P J F F' G A c₀ r) (hv : VarianceEstimate P Q F G v v' m m' r ς ℓ) (t : ℝ) :
    |((Measure.pi fun _ : ι => P).prod Q).real {q | F q.1 * invRoot c₀ (v q.1 q.2) ≤ t} - (gaussianReal 0 1).real (Set.Iic t)|
      ≤ studConst A c₀ * (√(Fintype.card ι) * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2) := by
  have hc := h.c₀_pos
  have hr := h.r_pos
  have hA := h.A_nonneg
  have hsn1 := h.one_le_sqrt
  have hB := rootBd_pos hc
  have hℓ := hv.one_le
  have hς : 0 < ς := hr.trans_le hv.r_le
  have hC := one_le_studConst A c₀
  obtain ⟨d, hd0, hd1, hd, hsup⟩ := exists_kolm ((Measure.pi fun _ : ι => P).prod Q) fun q => F q.1 * invRoot c₀ (v q.1 q.2)
  refine (hd t).trans ?_
  set sn := √(Fintype.card ι : ℝ) with hsn
  have hsn0 : 0 < sn := by linarith
  have q0 : 0 ≤ sn * r ^ 2 := by positivity
  have s0 : 0 ≤ ℓ * r := by positivity
  have w0 : 0 ≤ ℓ ^ 4 * ς ^ 2 := by positivity
  have hrℓ : r ≤ ℓ * r := le_mul_of_one_le_left hr.le hℓ
  -- if one of the error terms exceeds one there is nothing to prove
  have triv : 1 ≤ sn * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2 → d ≤ studConst A c₀ * (sn * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2) := fun h1 =>
    hd1.trans (h1.trans (le_mul_of_one_le_left (by positivity) hC))
  rcases le_total 1 ς with hς1 | hς1
  · refine triv ?_
    have h1 : 1 ≤ ℓ ^ 4 * ς ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ) (one_le_pow₀ hς1)
    linarith
  rcases le_total 1 (sn * r ^ 2 + r) with hδ | hδ
  · exact triv (by linarith)
  have hr1 : r ≤ 1 := hv.r_le.trans hς1
  obtain ⟨k, hk1, hk2⟩ := exists_layers hς hℓ hv.log_le
  -- the distance of the sum itself
  have hW : ∀ u : ℝ, |(Measure.pi fun _ : ι => P).real {x | F x * invRoot c₀ (secondMoment P F) ≤ u}
      - (gaussianReal 0 1).real (Set.Iic u)| ≤ sumConst A c₀ * (sn * r ^ 2 + r) := fun u => by
    have h1 := h.sum_rate u
    have hset : {x | F x / √(secondMoment P F) ≤ u} = {x | F x * invRoot c₀ (secondMoment P F) ≤ u} := by
      rw [invRoot_of_ge hc h.s2_ge]; rfl
    rwa [hset] at h1
  have hXm : Measurable fun q : (ι → Z) × Ω => F q.1 * invRoot c₀ (v q.1 q.2) :=
    (h.bm_F.1.comp measurable_fst).mul ((measurable_invRoot c₀).comp hv.bm_v.1)
  set B := rootBd c₀ with hBd
  set M := sn * (A + 1) * B ^ 3 * r ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have he : 0 < 4 * M := by positivity
  have hMle : sn * A * B ^ 3 * r ^ 2 ≤ M := by
    rw [hM]; have : sn * A ≤ sn * (A + 1) := by nlinarith
    gcongr
  set a₁ := 3 * B ^ 2 + 3 / c₀ + 3 + 4 * A * B + A * (B ^ 3 / 2 * (2 + 3 * B * (2 + A ^ 2))) with ha₁
  have ha₁0 : 0 ≤ a₁ := by positivity
  have hK1 := smoothConst_nonneg hc A
  have hK2 := jumpConst_nonneg hc A
  have key : d ≤ (a₁ * r + smoothConst A c₀ * (ℓ ^ 3 * (4 * ς ^ 2 + r ^ 2))
        + jumpConst A c₀ * (ℓ * (4 * (3 * ς) * (4 * M + 2 * (sumConst A c₀ * (sn * r ^ 2 + r)))
          + 4 * k * (jumpScale c₀ * ℓ) * (3 * ς) ^ 2 + 2 * (1 / 2) ^ k * (3 * ς) + 3 * r)))
      + M * (2 + 3 * B * (1 + A ^ 2)) + M / (4 * M) * (4 * M + 2 * (B * r) + 2 * d) + 4 * M := by
    refine hsup _ fun u => ?_
    refine Stein.kolm_of_ramp _ hXm he (fun z => ?_) u
    obtain ⟨g, g', H⟩ := exists_steinSol z he
    have h1 := studentized_stein_bound h hv hr1 he H hd hW k
    simp only [H.eqn] at h1
    rw [integral_sub (Stein.integrable_ramp _ hXm z _) (integrable_const _), integral_const, probReal_univ, one_smul] at h1
    refine h1.trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · exact mul_le_mul_of_nonneg_right hMle (by positivity)
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMle he.le) (by positivity)
  have hfin := collect_rate hsn0 hr hv.r_le hℓ hA hB hK1 hK2 (jumpScale_nonneg c₀) ha₁0 (sumConst_nonneg A c₀) hδ le_rfl hk1
    (by positivity) hk2 key
  refine hfin.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold studConst
  rw [abs_of_nonneg hA, abs_of_pos hc, ← hBd, ← ha₁]
  linarith

/-- **Normal approximation of the studentized sum, with rate** (explicit constant). -/
theorem LeaveOneOut.studentized_rate (h : LeaveOneOut P J F F' G A c₀ r) (hv : VarianceEstimate P Q F G v v' m m' r ς ℓ) (t : ℝ) :
    |((Measure.pi fun _ : ι => P).prod Q).real {q | F q.1 / √(max (v q.1 q.2) (c₀ / 2)) ≤ t} - (gaussianReal 0 1).real (Set.Iic t)|
      ≤ studConst A c₀ * (√(Fintype.card ι) * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2) :=
  studentized_rate_aux h hv t

/-- The variance estimator falls below `c₀ / 2` with probability `O(r + ς²)`. -/
theorem prob_small_variance (h : LeaveOneOut P J F F' G A c₀ r) (hv : VarianceEstimate P Q F G v v' m m' r ς ℓ) :
    ((Measure.pi fun _ : ι => P).prod Q).real {q | v q.1 q.2 < c₀ / 2} ≤ r + 8 / c₀ ^ 2 * ς ^ 2 := by
  have hc := h.c₀_pos
  have hr := h.r_pos
  have hS := h.s2_ge
  have hsn1 := h.one_le_sqrt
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
  have h1 : μ.real Gᶜ ≤ r := (le_mul_of_one_le_left measureReal_nonneg hsn1).trans h.bad
  have h2 : r ^ 2 ≤ ς ^ 2 := pow_le_pow_left₀ hr.le hv.r_le 2
  have h3 := mul_le_mul_of_nonneg_left (hmse.trans h2) (by positivity : 0 ≤ 4 / c₀ ^ 2)
  have h4 : 8 / c₀ ^ 2 * ς ^ 2 = 4 / c₀ ^ 2 * ς ^ 2 + 4 / c₀ ^ 2 * ς ^ 2 := by ring
  linarith

/-- Constant in the coverage statement. -/
noncomputable def coverConst (A c₀ : ℝ) : ℝ := 2 * studConst A c₀ + 1 + 8 / c₀ ^ 2

theorem coverConst_nonneg (A c₀ : ℝ) : 0 ≤ coverConst A c₀ := by
  have := one_le_studConst A c₀; unfold coverConst; positivity

/-- **Coverage with rate** (explicit constant). -/
theorem LeaveOneOut.coverage_rate (h : LeaveOneOut P J F F' G A c₀ r) (hv : VarianceEstimate P Q F G v v' m m' r ς ℓ)
    {z α : ℝ} (hz : IsTwoSided z α) :
    |((Measure.pi fun _ : ι => P).prod Q).real {q | |F q.1| ≤ z * √(v q.1 q.2)} - (1 - α)|
      ≤ coverConst A c₀ * (√(Fintype.card ι) * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2) := by
  have hr := h.r_pos
  have hc := h.c₀_pos
  have hℓ := hv.one_le
  have h1 := coverage_transfer ((Measure.pi fun _ : ι => P).prod Q) (h.bm_F.1.comp measurable_fst) hv.bm_v.1 hc (studentized_rate_aux h hv) hz
  refine h1.trans ?_
  have h2 := prob_small_variance h hv
  have q0 : 0 ≤ √(Fintype.card ι : ℝ) * r ^ 2 := by positivity
  have hrℓ : r ≤ ℓ * r := le_mul_of_one_le_left hr.le hℓ
  have h3 : ς ^ 2 ≤ ℓ ^ 4 * ς ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hℓ)
  have h4 : 0 ≤ 8 / c₀ ^ 2 := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have h6 : 0 ≤ 8 / c₀ ^ 2 * (√(Fintype.card ι : ℝ) * r ^ 2) := by positivity
  have h7 : 0 ≤ 8 / c₀ ^ 2 * (ℓ * r) := by positivity
  have h8 : 0 ≤ ℓ ^ 4 * ς ^ 2 := by positivity
  unfold coverConst
  linarith

end

universe u₁ u₂ u₃

/-- **Normal approximation of the sum, with rate.**
`sup_t |P(F / s ≤ t) - Φ(t)| ≤ C (√n r² + r)`; `C` depends on `A` and `c₀` only. -/
theorem normal_approximation (A c₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : Type u₂) [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] (P : Measure Z)
      [IsProbabilityMeasure P] (J : ι → (ι → Z) → ℝ) (F : (ι → Z) → ℝ) (F' : ι → (ι → Z) → ℝ)
      (G : Set (ι → Z)) (r : ℝ), LeaveOneOut P J F F' G A c₀ r →
      ∀ t : ℝ, |(Measure.pi fun _ : ι => P).real {x | F x / √(secondMoment P F) ≤ t}
          - (gaussianReal 0 1).real (Set.Iic t)| ≤ C * (√(Fintype.card ι) * r ^ 2 + r) :=
  ⟨sumConst A c₀, sumConst_nonneg A c₀, fun _ _ _ _ _ _ _ _ _ _ _ _ h t => h.sum_rate t⟩

/-- **Normal approximation of the studentized sum, with rate.** The random error of the variance
estimator enters through its conditional variance `ς²`, not through `ς`. -/
theorem studentized_normal_approximation (A c₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : Type u₂) (Ω : Type u₃) [Fintype ι] [DecidableEq ι] [MeasurableSpace Z]
      [MeasurableSpace Ω] (P : Measure Z) [IsProbabilityMeasure P] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (J : ι → (ι → Z) → ℝ) (F : (ι → Z) → ℝ) (F' : ι → (ι → Z) → ℝ)
      (G : Set (ι → Z)) (v : (ι → Z) → Ω → ℝ) (v' : ι → (ι → Z) → Ω → ℝ) (m : (ι → Z) → ℝ)
      (m' : ι → (ι → Z) → ℝ) (r ς ℓ : ℝ), LeaveOneOut P J F F' G A c₀ r →
      VarianceEstimate P Q F G v v' m m' r ς ℓ →
      ∀ t : ℝ, |((Measure.pi fun _ : ι => P).prod Q).real
            {q | F q.1 / √(max (v q.1 q.2) (c₀ / 2)) ≤ t} - (gaussianReal 0 1).real (Set.Iic t)|
          ≤ C * (√(Fintype.card ι) * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2) :=
  ⟨studConst A c₀, zero_le_one.trans (one_le_studConst A c₀),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hv t => h.studentized_rate hv t⟩

/-- **Coverage with rate.** The interval `|F| ≤ z √v` (half-width zero if `v ≤ 0`). -/
theorem studentized_coverage (A c₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : Type u₂) (Ω : Type u₃) [Fintype ι] [DecidableEq ι] [MeasurableSpace Z]
      [MeasurableSpace Ω] (P : Measure Z) [IsProbabilityMeasure P] (Q : Measure Ω)
      [IsProbabilityMeasure Q] (J : ι → (ι → Z) → ℝ) (F : (ι → Z) → ℝ) (F' : ι → (ι → Z) → ℝ)
      (G : Set (ι → Z)) (v : (ι → Z) → Ω → ℝ) (v' : ι → (ι → Z) → Ω → ℝ) (m : (ι → Z) → ℝ)
      (m' : ι → (ι → Z) → ℝ) (r ς ℓ : ℝ), LeaveOneOut P J F F' G A c₀ r →
      VarianceEstimate P Q F G v v' m m' r ς ℓ →
      ∀ z α : ℝ, IsTwoSided z α →
        |((Measure.pi fun _ : ι => P).prod Q).real {q | |F q.1| ≤ z * √(v q.1 q.2)} - (1 - α)|
          ≤ C * (√(Fintype.card ι) * r ^ 2 + ℓ * r + ℓ ^ 4 * ς ^ 2) :=
  ⟨coverConst A c₀, coverConst_nonneg A c₀,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hv _ _ hz => h.coverage_rate hv hz⟩

/-- **Coverage with rate, no added randomness.** The variance estimator is a function of the sample. -/
theorem studentized_coverage_fixed (A c₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ι : Type u₁) (Z : Type u₂) [Fintype ι] [DecidableEq ι] [MeasurableSpace Z] (P : Measure Z)
      [IsProbabilityMeasure P] (J : ι → (ι → Z) → ℝ) (F : (ι → Z) → ℝ) (F' : ι → (ι → Z) → ℝ)
      (G : Set (ι → Z)) (V : (ι → Z) → ℝ) (V' : ι → (ι → Z) → ℝ) (r ℓ : ℝ),
      LeaveOneOut P J F F' G A c₀ r → BM V → (∀ i, BM (V' i)) →
      (∀ i x z, V' i (Function.update x i z) = V' i x) →
      ∫ x, (V x - secondMoment P F) ^ 2 ∂(Measure.pi fun _ : ι => P) ≤ r ^ 2 →
      (∀ x ∈ G, |F x| ≤ ℓ) → (∀ x ∈ G, ∑ i, (V x - V' i x) ^ 2 ≤ r ^ 2) →
      1 ≤ ℓ → Real.log (1 / r) ≤ ℓ ^ 2 →
      ∀ z α : ℝ, IsTwoSided z α →
        |(Measure.pi fun _ : ι => P).real {x | |F x| ≤ z * √(V x)} - (1 - α)|
          ≤ C * (√(Fintype.card ι) * r ^ 2 + ℓ * r + ℓ ^ 4 * r ^ 2) := by
  refine ⟨coverConst A c₀, coverConst_nonneg A c₀, ?_⟩
  intro ι Z _ _ _ P _ J F F' G V V' r ℓ h hV hV' hfree hmse hF hstable hℓ hlog z α hz
  have hr := h.r_pos
  have hv : VarianceEstimate P (Measure.dirac PUnit.unit : Measure PUnit.{1}) F G (fun x _ => V x) (fun i x _ => V' i x) V V' r r ℓ :=
    { bm_v := hV.comp measurable_fst
      bm_v' := fun i => (hV' i).comp measurable_fst
      v'_free := fun i x z _ => hfree i x z
      mean := fun x => by simp
      mean' := fun i x => by simp
      mse := hmse
      F_le := hF
      stable := hstable
      noise := fun x _ => by simp; positivity
      noise_stable := fun x _ => by simp; positivity
      r_le := le_rfl
      one_le := hℓ
      log_le := hlog }
  have h1 := h.coverage_rate hv hz
  have hm : MeasurableSet {x | |F x| ≤ z * √(V x)} := measurableSet_le h.bm_F.1.abs (hV.1.sqrt.const_mul z)
  have h2 : ((Measure.pi fun _ : ι => P).prod (Measure.dirac PUnit.unit : Measure PUnit.{1})).real {q | |F q.1| ≤ z * √(V q.1)}
      = (Measure.pi fun _ : ι => P).real {x | |F x| ≤ z * √(V x)} := by
    have h3 : {q : (ι → Z) × PUnit.{1} | |F q.1| ≤ z * √(V q.1)} = {x | |F x| ≤ z * √(V x)} ×ˢ Set.univ := by
      ext q; simp
    rw [h3, measureReal_prod_prod, probReal_univ, mul_one]
  rwa [h2] at h1

end CVNet.AnyLearner
