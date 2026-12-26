import Stein.WeakDensity

/-! # Sums over the grid converge to integrals against the limit density -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
namespace Histogram

def step (b : ℕ) (f : (Fin K → ℝ) → ℝ) :=
  hist (fun s : Grid K b => f (point s) / height K b)

lemma step_lim {f : (Fin K → ℝ) → ℝ} (hc : Continuous f) (x) :
    Tendsto (fun b => step b f x) atTop (𝓝 (f x)) := by
  apply hist_limit (fun b s => f (point s) / height K b) hc _ x
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hh : height K b ≠ 0 := by unfold height; positivity
  simp [mul_div_cancel₀ _ hh]

lemma step_bound {f : (Fin K → ℝ) → ℝ} {M : ℝ} (hm : ∀ x, ‖f x‖ ≤ M) (b : ℕ) (x) :
    ‖step b f x‖ ≤ M := by
  have hM := (norm_nonneg _).trans (hm x)
  by_cases hb : 0 < b
  · have hh : height K b ≠ 0 := by unfold height; positivity
    by_cases h : ∃ t : Grid K b, x ∈ cell t
    · obtain ⟨s,hs⟩ := h
      rw [step,hist_cell hb _ hs, mul_div_cancel₀ _ hh]
      exact hm _
    · push Not at h
      simpa [step,hist,Set.indicator_of_notMem,h] using hM
  · have hw : width b = 0 := by simp [Nat.eq_zero_of_not_pos hb,width]
    by_cases hk : K = 0
    · subst K
      simp [step,hist,height,cell,Set.indicator,IsEmpty.forall_iff]
      exact hm _
    · have h (s : Grid K b) : x ∉ cell s := by
        intro he
        have h := he ⟨0, Nat.pos_of_ne_zero hk⟩ (Set.mem_univ _)
        simp [hw] at h
      simpa [step,hist,Set.indicator_of_notMem,h] using hM

lemma step_prod (hb : 0 < b) (p : Grid K b → ℝ) (f : (Fin K → ℝ) → ℝ) (x) :
    hist p x * step b f x = hist (fun s => p s * f (point s)) x := by
  have hh : height K b ≠ 0 := by unfold height; positivity
  by_cases h : ∃ t : Grid K b, x ∈ cell t
  · obtain ⟨s,hs⟩ := h
    rw [step,hist_cell hb p hs,hist_cell hb _ hs,hist_cell hb _ hs,mul_div_cancel₀ _ hh,mul_assoc]
  · push Not at h
    simp [step,hist,Set.indicator_of_notMem,h]

lemma weak_grid (p : ∀ b, Grid K b → ℝ) {g : (Fin K → ℝ) → ℝ}
    (hi : Integrable g volume)
    (hl : Tendsto (fun b => ∫ x, |hist (p b) x - g x|) atTop (𝓝 0))
    {f : (Fin K → ℝ) → ℝ} {M : ℝ} (hc : Continuous f) (hm : ∀ x, ‖f x‖ ≤ M) :
    Tendsto (fun b => ∑ s, p b s * f (point s)) atTop (𝓝 (∫ x, g x * f x)) := by
  have hm' (b : ℕ) : AEStronglyMeasurable (step b f) volume := (hist_int _).aestronglyMeasurable
  have hi' (b : ℕ) : Integrable (fun x => g x * step b f x) volume :=
    hi.mul_bdd (hm' b) (Eventually.of_forall (step_bound hm b))
  have ht : Tendsto (fun b => ∫ x, g x * step b f x) atTop (𝓝 (∫ x, g x * f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * M)
      (fun b => (hi' b).aestronglyMeasurable) (hi.norm.mul_const _) (fun b => Eventually.of_forall ?_)
      (Eventually.of_forall fun x => (step_lim hc x).const_mul _)
    intro x; rw [norm_mul]; gcongr; exact step_bound hm b x
  have hl' := hl.mul_const M
  rw [zero_mul] at hl'
  suffices hh : Tendsto (fun b => (∑ s, p b s * f (point s)) - ∫ x, g x * step b f x)
      atTop (𝓝 0) by simpa using hh.add ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl'
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [sub_zero,← hist_mass hb (fun s => p b s * f (point s))]
  simp_rw [← step_prod hb (p b) f]
  have hj : Integrable (fun x => hist (p b) x * step b f x) volume :=
    (hist_int _).mul_bdd (hm' b) (Eventually.of_forall (step_bound hm b))
  rw [← integral_sub hj (hi' b),← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hj.sub (hi' b)).norm
    (((hist_int (p b)).sub hi).abs.mul_const M) ?_)
  intro x
  change ‖hist (p b) x * step b f x - g x * step b f x‖ ≤ |hist (p b) x - g x| * M
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (step_bound hm b x) (abs_nonneg _)
end Histogram
end CVBasics.Statements.Section02
