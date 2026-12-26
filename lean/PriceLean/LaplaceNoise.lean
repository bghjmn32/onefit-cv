import Mathlib
/-! # Double exponential noise: a shift changes every probability by a bounded factor -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PriceOfTable

/-- Density of the double exponential law. -/
noncomputable def lapDens (x : ℝ) : ℝ := Real.exp (-|x|) / 2

lemma lapDens_nonneg (x : ℝ) : 0 ≤ lapDens x := by unfold lapDens; positivity

@[fun_prop] lemma measurable_lapDens : Measurable lapDens := by unfold lapDens; fun_prop

lemma integral_lapDens : ∫ x, lapDens x = 1 := by
  have h := integral_comp_abs (f := fun x : ℝ => Real.exp (-x))
  unfold lapDens
  rw [integral_div, h, integral_exp_neg_Ioi_zero]; norm_num

lemma integrable_lapDens : Integrable lapDens := by
  by_contra h
  have := integral_undef h
  rw [integral_lapDens] at this
  exact one_ne_zero this

/-- The double exponential law. -/
noncomputable def lap : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (lapDens x)

lemma lap_apply {S : Set ℝ} (hS : MeasurableSet S) : lap S = ENNReal.ofReal (∫ x, S.indicator lapDens x) := by
  unfold lap
  rw [withDensity_apply _ hS, integral_indicator hS,
    ofReal_integral_eq_lintegral_ofReal integrable_lapDens.integrableOn (ae_of_all _ lapDens_nonneg)]

instance : IsProbabilityMeasure lap := ⟨by rw [lap_apply .univ, indicator_univ, integral_lapDens, ENNReal.ofReal_one]⟩

lemma integral_lap (f : ℝ → ℝ) : ∫ x, f x ∂lap = ∫ x, lapDens x * f x := by
  unfold lap
  rw [integral_withDensity_eq_integral_toReal_smul₀ measurable_lapDens.ennreal_ofReal.aemeasurable (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (lapDens_nonneg _), smul_eq_mul]

lemma sq_lap : ∫ x, x ^ 2 ∂lap = 2 := by
  have h := integral_comp_abs (f := fun x : ℝ => Real.exp (-x) * x ^ 2)
  have h2 : ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ 2 = 2 := by
    have h3 := Real.Gamma_eq_integral (s := 3) (by norm_num)
    have h4 : Real.Gamma 3 = 2 := by
      have := Real.Gamma_nat_eq_factorial 2
      norm_num [Nat.factorial] at this ⊢
    rw [h4] at h3
    rw [h3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show Real.exp (-x) * x ^ 2 = Real.exp (-x) * x ^ ((3 : ℝ) - 1)
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h2] at h
  have e : ∀ x : ℝ, lapDens x * x ^ 2 = Real.exp (-|x|) * |x| ^ 2 / 2 := fun x => by unfold lapDens; rw [sq_abs]; ring
  rw [integral_lap]
  simp only [e]
  rw [integral_div, h]; norm_num

lemma memLp_lap : MemLp (fun x : ℝ => x) 2 lap := by
  refine (memLp_two_iff_integrable_sq (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable).2 ?_
  by_contra h
  have := integral_undef h
  rw [sq_lap] at this
  exact two_ne_zero this

lemma mean_lap : ∫ x, x ∂lap = 0 := by
  rw [integral_lap]
  have h := integral_neg_eq_self (fun x : ℝ => lapDens x * x) volume
  have e : ∀ x : ℝ, lapDens (-x) * -x = -(lapDens x * x) := fun x => by unfold lapDens; rw [abs_neg]; ring
  simp only [e, integral_neg] at h
  linarith

section Pi
variable {ι : Type*} [Fintype ι]

/-- Independent double exponential numbers have the product density. -/
lemma pi_lap : Measure.pi (fun _ : ι => lap) = (volume : Measure (ι → ℝ)).withDensity fun x => ENNReal.ofReal (∏ i, lapDens (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hm : MeasurableSet (univ.pi s) := .univ_pi hs
  have e2 : ∀ x : ι → ℝ, (univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, lapDens (x i))) x
      = ENNReal.ofReal (∏ i, (s i).indicator lapDens (x i)) := fun x => by
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i trivial) _).symm
    · obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_pi] using hx
      rw [indicator_of_notMem hx, Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), ENNReal.ofReal_zero]
  have n1 : ∀ i x, 0 ≤ (s i).indicator lapDens x := fun i x => indicator_nonneg (fun x _ => lapDens_nonneg x) x
  have i1 : Integrable fun x : ι → ℝ => ∏ i, (s i).indicator lapDens (x i) :=
    Integrable.fintype_prod (f := fun i => (s i).indicator lapDens) fun i => integrable_lapDens.indicator (hs i)
  rw [withDensity_apply _ hm, ← lintegral_indicator hm]
  simp only [e2]
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => n1 i _),
    integral_fintype_prod_volume_eq_prod fun i => (s i).indicator lapDens,
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (n1 i)]
  exact Finset.prod_congr rfl fun i _ => (lap_apply (hs i)).symm

/-- **A shift by `h` multiplies every probability by at most `exp (∑ |h i|)`.** -/
theorem lap_shift (h : ι → ℝ) {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    Measure.pi (fun _ : ι => lap) {u | u + h ∈ S} ≤ ENNReal.ofReal (Real.exp (∑ i, |h i|)) * Measure.pi (fun _ : ι => lap) S := by
  have hS' : MeasurableSet {u : ι → ℝ | u + h ∈ S} := (measurable_add_const h) hS
  have m : Measurable fun x : ι → ℝ => ENNReal.ofReal (∏ i, lapDens (x i)) := by fun_prop
  rw [pi_lap, withDensity_apply _ hS', withDensity_apply _ hS, ← lintegral_indicator hS', ← lintegral_indicator hS,
    ← lintegral_const_mul _ (m.indicator hS)]
  have e : ∀ u : ι → ℝ, {u : ι → ℝ | u + h ∈ S}.indicator (fun x => ENNReal.ofReal (∏ i, lapDens (x i))) u
      = S.indicator (fun y => ENNReal.ofReal (∏ i, lapDens (y i - h i))) (u + h) := fun u => by
    by_cases hu : u + h ∈ S
    · rw [indicator_of_mem (show u ∈ {u : ι → ℝ | u + h ∈ S} from hu), indicator_of_mem hu]
      simp
    · rw [indicator_of_notMem (show u ∉ {u : ι → ℝ | u + h ∈ S} from hu), indicator_of_notMem hu]
  rw [lintegral_congr e, lintegral_add_right_eq_self (fun y => S.indicator (fun y => ENNReal.ofReal (∏ i, lapDens (y i - h i))) y) h]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ S
  · simp only [indicator_of_mem hy]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun i _ => lapDens_nonneg _) fun i _ => ?_)
    unfold lapDens
    rw [← mul_div_assoc, ← Real.exp_add]
    have := abs_sub_abs_le_abs_sub (y i) (h i)
    gcongr
    linarith
  · simp [hy]

end Pi

end PriceOfTable
