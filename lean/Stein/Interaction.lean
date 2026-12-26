import Stein.Gaussian

/-! # Variance of the projected covariance term through second-order interactions -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Chatterjee
variable {n : ℕ} {E : Type*} [MeasurableSpace E]
variable {μ : I n → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
variable {f g : (I n → E) → ℝ}

/-- Flattens two samples into `2n` independent coordinates and keeps the marginal laws. -/
def join : (Fin (n+n) → E) ≃ᵐ Pair n E :=
  MeasurableEquiv.piCongrLeft (fun _ => E) finSumFinEquiv.symm
def marg (μ : I n → Measure E) (i : Fin (n+n)) := both μ (finSumFinEquiv.symm i)
instance (μ : I n → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin (n+n)) :
    IsProbabilityMeasure (marg μ i) := by unfold marg; infer_instance

/-- Sum of the squared differences of `T` under coordinatewise re-integration. -/
def interactions (μ : I n → Measure E) (f : (I n → E) → ℝ) :=
  ∑ i : Fin (n+n), ∫ z,
    (T f (join z) - condExpExceptCoord (μs := marg μ) i (T f ∘ join) z)^2
    ∂Measure.pi (marg μ)

theorem projected_le_interactions (hf : MemLp f 4 (Measure.pi μ)) (hfm : Measurable f) :
    variance (projected μ f) (P μ) ≤ interactions μ f := by
  have hp : MeasurePreserving join (Measure.pi (marg μ)) (P μ) :=
    measurePreserving_piCongrLeft (α := fun _ => E) (both μ) finSumFinEquiv.symm
  have ht := T_lp hf
  have hw : Measurable (W f) := hfm.comp (mix_pres μ ∅).measurable
  have hv := integral_condVar_add_variance_condExp hw.comap_le ht
  rw [condVar, integral_condExp hw.comap_le] at hv
  refine le_trans (b := variance (T f) (P μ)) ?_ ?_
  · rw [← hv]
    exact le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))
  · have he := variance_map_equiv (μ := Measure.pi (marg μ)) (T f) join
    rw [hp.map_eq] at he
    rw [he]
    exact efronStein _ (ht.comp_measurePreserving hp)

theorem second_order (hf : MemLp f 4 (Measure.pi μ)) (hfm : Measurable f)
    (h0 : (∫ x, f x ∂Measure.pi μ) = 0) (h1 : variance f (Measure.pi μ) = 1)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ) {C L M : ℝ}
    (hb : ∀ x, |φ x| ≤ C) (hl : ∀ x, |deriv φ x| ≤ L)
    (hm : ∀ x, |iteratedDeriv 2 φ x| ≤ M) :
    |(∫ x, test φ (f x) ∂Measure.pi μ) - ∫ x, test φ x ∂gaussianReal 0 1| ≤
      L * Real.sqrt (interactions μ f) + M / 4 * third μ f :=
  (normal_approx hf hfm h0 h1 hc hb hl hm).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (projected_le_interactions hf hfm)) ((abs_nonneg _).trans (hl 0))) _)

/-- The remainder in the replacement identity for the distribution function. At the threshold it
uses the continuation provided by the library, so the jump is not treated as twice
differentiable. -/
def indicatorR (f : (I n → E) → ℝ) (u : ℝ) (z : Pair n E) :=
  steinSolutionDeriv u (W f z) * T f z - B (steinSolution u ∘ f) f z

theorem indicator_bridge (hf : MemLp f 4 (Measure.pi μ)) (hfm : Measurable f)
    (h0 : (∫ x, f x ∂Measure.pi μ) = 0) (h1 : variance f (Measure.pi μ) = 1) (u : ℝ) :
    |(Measure.pi μ).real {x | f x ≤ u} - cdf (gaussianReal 0 1) u| ≤
    2 * Real.sqrt (variance (projected μ f) (P μ)) +
      |∫ z, indicatorR f u z ∂P μ| := by
  let ψ := steinSolutionDeriv u
  let φ := steinSolution u
  have hψ := measurable_steinSolutionDeriv u
  have hφ : MemLp (φ ∘ f) 2 (Measure.pi μ) :=
    MemLp.of_bound ((continuous_steinSolution u).measurable.comp hfm).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le
        (abs_steinSolution_le_sqrt_two_pi_div_two u (f x)))
  have hf2 := hf.mono_exponent (show (2 : ENNReal) ≤ 4 by norm_num)
  have hc := conditional_term hf hfm h0 h1 hψ (by norm_num) (abs_steinSolutionDeriv_le_two u)
  have hi : Integrable (fun z => ψ (W f z) * T f z) (P μ) :=
    ((T_lp hf).integrable (by norm_num)).bdd_mul
      (hψ.comp (hfm.comp (mix_pres μ ∅).measurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le
        (abs_steinSolutionDeriv_le_two u (W f z)))
  have hm : Integrable (fun x => ψ (f x)) (Measure.pi μ) :=
    (MemLp.of_bound (p := 1) (hψ.comp hfm).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le
        (abs_steinSolutionDeriv_le_two u (f x)))).integrable le_rfl
  have hs : MeasurableSet {x | f x ≤ u} := measurableSet_le hfm measurable_const
  have hEq : (Measure.pi μ).real {x | f x ≤ u} - cdf (gaussianReal 0 1) u =
      (∫ x, ψ (f x) ∂Measure.pi μ) - ∫ x, (φ ∘ f) x * f x ∂Measure.pi μ := by
    have hh : Integrable (fun x => (φ ∘ f) x * f x) (Measure.pi μ) := hφ.integrable_mul hf2
    rw [← integral_sub hm hh, ← integral_indicator_one hs]
    have hi' : Integrable ({x | f x ≤ u}.indicator (1 : (I n → E) → ℝ)) (Measure.pi μ) :=
      (integrable_const _).indicator hs
    have hc' : cdf (gaussianReal 0 1) u =
        ∫ _x, cdf (gaussianReal 0 1) u ∂Measure.pi μ := by simp
    rw [hc', ← integral_sub hi' (integrable_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ψ,φ,steinSolutionDeriv,steinIntegrand,Set.indicator,Set.mem_ofPred_eq,
      Pi.one_apply,Function.comp_apply]
    ring
  unfold indicatorR
  rw [hEq, integral_sub hi (B_int hφ hf2), covariance hφ hf2 h0]
  exact (abs_sub_le _ (∫ z, ψ (W f z) * T f z ∂P μ) _).trans (add_le_add hc le_rfl)
end Chatterjee
