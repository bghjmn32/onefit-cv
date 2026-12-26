import OpenInterp.Defs
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
/-! # Flows of strongly monotone vector fields

`γ' = -F(γ)` with `F` continuously differentiable and strongly monotone has a solution on all of `[0,∞)` from every starting
point, and the solution converges to the zero of `F`. Solutions of `γ' = v(γ)` with `v` continuously differentiable are
unique. -/
open Filter Topology Metric Set
open scoped NNReal RealInnerProductSpace

namespace OpenInterp
namespace Fit

/-- `γ` solves `γ' = v(γ)` on `[0,∞)`. -/
def Solves {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E → E) (γ : ℝ → E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ (v (γ t)) (Ici 0) t

section Unique
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Solves.continuousOn {v : E → E} {γ : ℝ → E} (h : Solves v γ) : ContinuousOn γ (Ici 0) :=
  fun t ht => (h t ht).continuousWithinAt

/-- **Uniqueness.** -/
theorem solves_unique [FiniteDimensional ℝ E] {v : E → E} (hv : ContDiff ℝ 1 v) {γ γ' : ℝ → E} (h : Solves v γ)
    (h' : Solves v γ') (h0 : γ 0 = γ' 0) : EqOn γ γ' (Ici 0) := fun T hT => by
  have hT' : (0 : ℝ) ≤ T := hT
  have c1 : ContinuousOn γ (Icc 0 T) := h.continuousOn.mono Icc_subset_Ici_self
  have c2 : ContinuousOn γ' (Icc 0 T) := h'.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn c1).union
    (isCompact_Icc.image_of_continuousOn c2)).isBounded.subset_closedBall (0 : E)
  obtain ⟨L, hL⟩ := (hv.contDiffOn (s := closedBall (0 : E) R)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have m : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (v (γ t)) (Ici t) t := fun t ht =>
    (h t ht.1).mono (Ici_subset_Ici.2 ht.1)
  have m' : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ' (v (γ' t)) (Ici t) t := fun t ht =>
    (h' t ht.1).mono (Ici_subset_Ici.2 ht.1)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => v) (s := fun _ => closedBall (0 : E) R) (fun _ _ => hL)
    c1 m (fun t ht => hR (Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩))
    c2 m' (fun t ht => hR (Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)) h0 (right_mem_Icc.2 hT')

/-- **Global existence** for bounded Lipschitz fields. -/
theorem solves_exists [CompleteSpace E] {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v) {M : ℝ≥0} (hM : ∀ x, ‖v x‖ ≤ M)
    (x₀ : E) : ∃ γ : ℝ → E, γ 0 = x₀ ∧ Solves v γ := by
  have ex : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt α (v (α t)) (Icc (0 : ℝ) n) t :=
    fun n => (IsPicardLindelof.of_time_independent (t₀ := ⟨0, le_rfl, n.cast_nonneg⟩) (x₀ := x₀) (a := M * n) (r := 0)
      (fun x _ => hM x) (hv.lipschitzOnWith) (by simp)).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α h0 hα using ex
  have cα : ∀ n : ℕ, ContinuousOn (α n) (Icc (0 : ℝ) n) := fun n t ht => (hα n t ht).continuousWithinAt
  have dα : ∀ n : ℕ, ∀ t ∈ Ico (0 : ℝ) n, HasDerivWithinAt (α n) (v (α n t)) (Ici t) t := fun n t ht =>
    (hα n t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have agree : ∀ m n : ℕ, m ≤ n → EqOn (α m) (α n) (Icc (0 : ℝ) m) := fun m n hmn => by
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ODE_solution_unique (v := fun _ => v) (fun _ => hv) (cα m) (dα m)
      ((cα n).mono (Icc_subset_Icc_right hmn')) (fun t ht => dα n t ⟨ht.1, ht.2.trans_le hmn'⟩) ((h0 m).trans (h0 n).symm)
  let γ : ℝ → E := fun t => α (⌊t⌋₊ + 1) t
  have key : ∀ n : ℕ, ∀ t ∈ Ico (0 : ℝ) n, γ t = α n t := fun n t ht => by
    have h1 : ⌊t⌋₊ + 1 ≤ n := (Nat.floor_lt ht.1).2 ht.2
    exact agree _ _ h1 ⟨ht.1, by push_cast; exact (Nat.lt_floor_add_one t).le⟩
  refine ⟨γ, ?_, fun t ht => ?_⟩
  · show α (⌊(0 : ℝ)⌋₊ + 1) 0 = x₀
    exact h0 _
  · have hn : t ∈ Ico (0 : ℝ) ((⌊t⌋₊ + 1 : ℕ) : ℝ) := ⟨ht, by push_cast; exact Nat.lt_floor_add_one t⟩
    have mem : Ico (0 : ℝ) ((⌊t⌋₊ + 1 : ℕ) : ℝ) ∈ 𝓝[Ici 0] t := by
      rw [← Ici_inter_Iio]
      exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn.2))
    have h1 := (hα (⌊t⌋₊ + 1) t (Ico_subset_Icc_self hn)).mono_of_mem_nhdsWithin
      (mem_of_superset mem Ico_subset_Icc_self)
    have h2 : γ =ᶠ[𝓝[Ici 0] t] α (⌊t⌋₊ + 1) := by
      filter_upwards [mem] with s hs using key _ s hs
    exact h1.congr_of_eventuallyEq h2 (key _ t hn)

end Unique

section Monotone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The flow of a strongly monotone field exists for all times and converges to the zero of the field.** -/
theorem flow_converges {F : E → E} (hF : ContDiff ℝ 1 F) {c : ℝ} (hc : 0 < c)
    (mono : ∀ x y, c * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫) {z : E} (hz : F z = 0) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ Solves (fun x => -F x) γ ∧ Tendsto γ atTop (𝓝 z) := by
  have hR : 0 < ‖x₀ - z‖ + 1 := by positivity
  let χ : ContDiffBump z := ⟨‖x₀ - z‖ + 1, ‖x₀ - z‖ + 2, hR, by linarith⟩
  let G : E → E := fun x => -(χ x • F x)
  have hG : ContDiff ℝ 1 G := (χ.contDiff.smul hF).neg
  have hcs : HasCompactSupport G := by
    have : HasCompactSupport fun x => χ x • F x := χ.hasCompactSupport.smul_right
    exact this.neg
  obtain ⟨L, hL⟩ := hG.lipschitzWith_of_hasCompactSupport hcs one_ne_zero
  obtain ⟨M, hM⟩ := hG.continuous.bounded_above_of_compact_support hcs
  obtain ⟨γ, h0, hs⟩ := solves_exists hL (M := M.toNNReal) (fun x => (hM x).trans (Real.le_coe_toNNReal M)) x₀
  have inn : ∀ x, c * ‖x - z‖ ^ 2 ≤ ⟪F x, x - z⟫ := fun x => by simpa [hz] using mono x z
  have du : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => ‖γ t - z‖ ^ 2) (2 * ⟪γ t - z, G (γ t)⟫) (Ici 0) t := fun t ht =>
    ((hs t ht).sub_const z).norm_sq
  have a1 : AntitoneOn (fun t => ‖γ t - z‖ ^ 2) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun t ht => (du t ht).continuousWithinAt)
      (fun t ht => (du t (interior_subset ht)).mono interior_subset) fun t _ => ?_
    have h1 : ⟪γ t - z, G (γ t)⟫ = -(χ (γ t) * ⟪F (γ t), γ t - z⟫) := by
      show ⟪γ t - z, -(χ (γ t) • F (γ t))⟫ = _
      rw [inner_neg_right, real_inner_smul_right, real_inner_comm]
    have h2 : 0 ≤ ⟪F (γ t), γ t - z⟫ := le_trans (by positivity) (inn (γ t))
    have h3 : 0 ≤ χ (γ t) := χ.nonneg
    rw [h1]
    nlinarith [mul_nonneg h3 h2]
  have near : ∀ t, 0 ≤ t → G (γ t) = -F (γ t) := fun t ht => by
    have h1 : ‖γ t - z‖ ^ 2 ≤ ‖γ 0 - z‖ ^ 2 := a1 (mem_Ici.2 le_rfl) ht ht
    rw [h0] at h1
    have h2 : ‖γ t - z‖ ≤ ‖x₀ - z‖ := le_of_sq_le_sq h1 (norm_nonneg _)
    have h3 : χ (γ t) = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_eq_norm]; show _ ≤ ‖x₀ - z‖ + 1; linarith)
    show -(χ (γ t) • F (γ t)) = _
    rw [h3, one_smul]
  have sol : Solves (fun x => -F x) γ := fun t ht => by have := hs t ht; rwa [near t ht] at this
  refine ⟨γ, h0, sol, ?_⟩
  have dw : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => Real.exp (2 * c * t) * ‖γ t - z‖ ^ 2)
      (Real.exp (2 * c * t) * (2 * c) * ‖γ t - z‖ ^ 2 + Real.exp (2 * c * t) * (2 * ⟪γ t - z, G (γ t)⟫)) (Ici 0) t :=
    fun t ht => by
      have h1 : HasDerivAt (fun t => Real.exp (2 * c * t)) (Real.exp (2 * c * t) * (2 * c)) t :=
        (((hasDerivAt_id t).const_mul (2 * c)).exp).congr_deriv (by simp)
      exact h1.hasDerivWithinAt.mul (du t ht)
  have a2 : AntitoneOn (fun t => Real.exp (2 * c * t) * ‖γ t - z‖ ^ 2) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (fun t ht => (dw t ht).continuousWithinAt)
      (fun t ht => (dw t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have ht' : 0 ≤ t := interior_subset ht
    rw [near t ht', inner_neg_right, real_inner_comm]
    have h1 := inn (γ t)
    have h2 := Real.exp_pos (2 * c * t)
    nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]
  have bd : ∀ t, 0 ≤ t → ‖γ t - z‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2 * Real.exp (-(2 * c * t)) := fun t ht => by
    have h1 : Real.exp (2 * c * t) * ‖γ t - z‖ ^ 2 ≤ Real.exp (2 * c * 0) * ‖γ 0 - z‖ ^ 2 := a2 (mem_Ici.2 le_rfl) ht ht
    rw [mul_zero, Real.exp_zero, one_mul, h0] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h1
  have lim : Tendsto (fun t => ‖x₀ - z‖ ^ 2 * Real.exp (-(2 * c * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 2 * c * t) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (‖x₀ - z‖ ^ 2)
  have sq : Tendsto (fun t => ‖γ t - z‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun t => by positivity)
      ((eventually_ge_atTop 0).mono fun t ht => bd t ht) lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp sq
  refine this.congr fun t => ?_
  show √(‖γ t - z‖ ^ 2) = _
  exact Real.sqrt_sq (norm_nonneg _)

end Monotone
end Fit
end OpenInterp
