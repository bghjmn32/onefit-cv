import Stein.Histogram

/-! # From convergence of histograms in `L¹` to sums over the grid -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
namespace Histogram

lemma hist_abs (hb : 0 < b) (p q : Grid K b → ℝ) (x) :
    hist (fun t => |p t - q t|) x = |hist p x - hist q x| := by
  by_cases h : ∃ t : Grid K b, x ∈ cell t
  · obtain ⟨t,ht⟩ := h
    rw [hist_cell hb _ ht, hist_cell hb p ht,hist_cell hb q ht,← mul_sub,abs_mul,
      abs_of_nonneg (by unfold height; positivity : 0 ≤ height K b)]
  · push Not at h
    simp [hist,Set.indicator_of_notMem,h]

lemma scheffe {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {a : ℝ}
    (hi : Integrable g μ) (hj : ∀ b, Integrable (f b) μ)
    (hg : ∀ x, 0 ≤ g x) (h1 : (∫ x, g x ∂μ) = a)
    (hp : ∀ b x, 0 ≤ f b x) (hm : ∀ b : ℕ, 0 < b → (∫ x, f b x ∂μ) = a)
    (hl : ∀ x, Tendsto (fun b => f b x) atTop (𝓝 (g x))) :
    Tendsto (fun b => ∫ x, |f b x - g x| ∂μ) atTop (𝓝 0) := by
  let m (b : ℕ) (x) := min (f b x) (g x)
  have hmi (b : ℕ) : Integrable (m b) μ := (hj b).inf hi
  have ht : Tendsto (fun b => ∫ x, m b x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun b => (hmi b).aestronglyMeasurable) hi (fun b => Eventually.of_forall ?_)
      (Eventually.of_forall ?_)
    · intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp b x) (hg x))]
      exact min_le_right _ _
    · intro x
      simpa only [min_self] using (hl x).min (tendsto_const_nhds (x := g x))
  rw [h1] at ht
  have he : Tendsto (fun b => a + a - 2 * ∫ x, m b x ∂μ) atTop (𝓝 0) := by
    simpa only [show a+a-2*a = 0 by ring] using (tendsto_const_nhds (x := a+a)).sub (ht.const_mul 2)
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hh (x) : |f b x - g x| = f b x + g x - 2 * m b x := by
    unfold m; rcases le_total (f b x) (g x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
  simp_rw [hh]
  erw [integral_sub ((hj b).add hi) ((hmi b).const_mul 2),
    integral_add (hj b) hi, integral_const_mul, hm b hb,h1]

lemma l1_limit (p : ∀ b, Grid K b → ℝ) {g : (Fin K → ℝ) → ℝ}
    (hc : Continuous g) (hg : ∀ x, 0 ≤ g x) (h1 : (∫ x, g x) = 1)
    (hp : ∀ b s, 0 ≤ p b s) (hm : ∀ b, ∑ s, p b s = 1)
    (hl : Tendsto (fun b => ⨆ s, |height K b * p b s - g (point s)|) atTop (𝓝 0)) :
    Tendsto (fun b => ∫ x, |hist (p b) x - g x|) atTop (𝓝 0) := by
  have hi : Integrable g volume := by
    by_contra h; rw [integral_undef h] at h1; norm_num at h1
  exact scheffe (f := fun b => hist (p b)) hi (fun b => hist_int _) hg h1
    (fun b => hist_nn (hp b)) (fun b hb => (hist_mass hb _).trans (hm b)) (hist_limit p hc hl)

lemma grid_limit (p q : ∀ b, Grid K b → ℝ) {g h : (Fin K → ℝ) → ℝ}
    (hg : Integrable g volume) (hh : Integrable h volume)
    (h₀ : Tendsto (fun b => ∫ x, |hist (p b) x - g x|) atTop (𝓝 0))
    (h₁ : Tendsto (fun b => ∫ x, |hist (q b) x - h x|) atTop (𝓝 0)) :
    Tendsto (fun b => ∑ s, |p b s - q b s|) atTop (𝓝 (∫ x, |g x - h x|)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := h₀.add h₁
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hi := hist_int (p b)
  have hj := hist_int (q b)
  rw [Real.norm_eq_abs, ← hist_mass hb (fun s => |p b s - q b s|)]
  simp_rw [hist_abs hb (p b) (q b)]
  have he : Integrable (fun x => |hist (p b) x - hist (q b) x|) volume := (hi.sub hj).abs
  have hf : Integrable (fun x => |g x - h x|) volume := (hg.sub hh).abs
  rw [← integral_sub he hf]
  have ha : Integrable (fun x => |hist (p b) x - g x|) volume := (hi.sub hg).abs
  have hc : Integrable (fun x => |hist (q b) x - h x|) volume := (hj.sub hh).abs
  rw [← integral_add ha hc]
  refine abs_integral_le_integral_abs.trans (integral_mono (he.sub hf).abs (ha.add hc) ?_)
  intro x
  change abs (|hist (p b) x - hist (q b) x| - |g x - h x|) ≤ _
  apply (abs_abs_sub_abs_le _ _).trans
  rw [show hist (p b) x - hist (q b) x - (g x - h x) =
    (hist (p b) x - g x) - (hist (q b) x - h x) by ring]
  exact abs_sub _ _
end Histogram
end CVBasics.Statements.Section02
