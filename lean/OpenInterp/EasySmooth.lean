import OpenInterp.EasyEq
import Mathlib.Analysis.Calculus.ImplicitContDiff
/-! # The easy family: the solution depends smoothly on the shares and on the right-hand side -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
namespace Easy
open PriceOfTable TwoStepNetwork OpenPrice

section Implicit
variable {K b : ℕ} {A θ : ℝ} {k : Fin K}

/-- The equations of fold `k` as one map of `((shares, right-hand side), unknown)`. -/
noncomputable def HH (A θ : ℝ) (k : Fin K) (z : ((Typ K b → ℝ) × (Pt K b → ℝ)) × (Pt K b → ℝ)) (j : Pt K b) : ℝ :=
  if j.1 = k then z.2 j else Psi A θ z.1.1 z.2 j - z.1.2 j

lemma HH_zero_iff {q : (Typ K b → ℝ) × (Pt K b → ℝ)} {s : Pt K b → ℝ} : HH A θ k (q, s) = 0 ↔ IsSolW A θ q.1 q.2 k s := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := congrFun h j
      unfold HH at this
      rwa [ite_eq_left hj] at this
    · have := congrFun h j
      unfold HH at this
      rw [ite_eq_right hj] at this
      exact sub_eq_zero.1 this
  · intro h
    funext j
    unfold HH
    by_cases hj : j.1 = k
    · rw [ite_eq_left hj]; exact h.1 j hj
    · rw [ite_eq_right hj]; exact sub_eq_zero.2 (h.2 j hj)

lemma smooth_HH : ContDiff ℝ 1 (HH (K := K) (b := b) A θ k) := by
  refine contDiff_pi.2 fun j => ?_
  unfold HH
  by_cases hj : j.1 = k
  · simp only [hj, ite_true]; fun_prop
  · simp only [hj, ite_false]
    unfold Psi shr dt
    fun_prop

lemma dt_line (s h t : Pt K b → ℝ) (x : ℝ) : dt (s + x • h) t = dt s t + x * dt h t := by
  unfold dt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Derivative of the equations along a line in the unknown. -/
lemma HH_line (q : (Typ K b → ℝ) × (Pt K b → ℝ)) (s h : Pt K b → ℝ) :
    HasDerivAt (fun x : ℝ => HH A θ k (q, s + x • h)) (fun j => if j.1 = k then h j else
      A * ∑ l, h l + θ * ∑ σ, shr q.1 σ * (Real.cosh (dt s (sv σ)) * dt h (sv σ)) * sv σ j) 0 := by
  refine hasDerivAt_pi.2 fun j => ?_
  unfold HH
  by_cases hj : j.1 = k
  · simp only [hj, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h j)).const_add (s j)
  · simp only [hj, ite_false]
    unfold Psi
    have e1 : ∀ x : ℝ, ∑ l, (s + x • h) l = ∑ l, s l + x * ∑ l, h l := fun x => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; rfl
    simp only [e1, dt_line]
    have d1 : HasDerivAt (fun x : ℝ => ∑ l, s l + x * ∑ l, h l) (∑ l, h l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ l, h l)).const_add (∑ l, s l)
    have d2 : ∀ σ : Typ K b, HasDerivAt (fun x : ℝ => shr q.1 σ * (Real.sinh (dt s (sv σ) + x * dt h (sv σ)) * sv σ j))
        (shr q.1 σ * (Real.cosh (dt s (sv σ)) * dt h (sv σ)) * sv σ j) 0 := fun σ => by
      have h1 : HasDerivAt (fun x : ℝ => dt s (sv σ) + x * dt h (sv σ)) (dt h (sv σ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dt h (sv σ))).const_add (dt s (sv σ))
      have h2 := ((h1.sinh).mul_const (sv σ j)).const_mul (shr q.1 σ)
      simp only [zero_mul, add_zero] at h2
      rw [mul_assoc]; exact h2
    exact ((d1.const_mul A).add ((HasDerivAt.fun_sum fun σ _ => d2 σ).const_mul θ)).sub_const (q.2 j)

/-- The derivative of the equations in the unknown is injective. -/
lemma HH_inj (hA : 0 ≤ A) (hθ : 0 < θ) {q : (Typ K b → ℝ) × (Pt K b → ℝ)} (hw : ∀ σ, 0 < shr q.1 σ) (s : Pt K b → ℝ) :
    Function.Injective (fderiv ℝ (HH A θ k) (q, s) ∘L .inr ℝ ((Typ K b → ℝ) × (Pt K b → ℝ)) (Pt K b → ℝ)) := by
  refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
  have h1 : HasFDerivAt (HH A θ k) (fderiv ℝ (HH A θ k) (q, s)) ((fun x : ℝ => (q, s + x • h)) 0) := by
    simpa using (smooth_HH.differentiable one_ne_zero (q, s)).hasFDerivAt
  have h2 : HasDerivAt (fun x : ℝ => (q, s + x • h)) ((0 : (Typ K b → ℝ) × (Pt K b → ℝ)), h) 0 := by
    have : HasDerivAt (fun x : ℝ => s + x • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add s
    exact (hasDerivAt_const (0 : ℝ) q).prodMk this
  have h5 : HasDerivAt (fun x : ℝ => HH A θ k (q, s + x • h))
      (fderiv ℝ (HH A θ k) (q, s) ((0 : (Typ K b → ℝ) × (Pt K b → ℝ)), h)) 0 := by
    have h6 := HasFDerivAt.comp_hasDerivAt (l := HH A θ k) (f := fun x : ℝ => (q, s + x • h)) (0 : ℝ) h1 h2
    exact h6
  have h3 := h5.unique (HH_line q s h)
  have h4 : fderiv ℝ (HH A θ k) (q, s) ((0 : (Typ K b → ℝ) × (Pt K b → ℝ)), h) = 0 := hh
  rw [h4] at h3
  refine pair_zero hA hθ (d := h) (m := fun σ => shr q.1 σ * (Real.cosh (dt s (sv σ)) * dt h (sv σ))) (fun σ hσ => ?_)
    fun j => ?_
  · have c := Real.cosh_pos (dt s (sv σ))
    have : 0 < shr q.1 σ * Real.cosh (dt s (sv σ)) * dt h (sv σ) ^ 2 := mul_pos (mul_pos (hw σ) c) (by positivity)
    calc 0 < _ := this
      _ = _ := by ring
  · have := congrFun h3 j
    by_cases hj : j.1 = k
    · simp only [hj, ite_true] at this; exact Or.inl this.symm
    · simp only [hj, ite_false] at this; exact Or.inr this.symm

/-- **The solution is a `C¹` function** of the shares and of the right-hand side. -/
theorem contDiffAt_solW (hA : 0 ≤ A) (hθ : 0 < θ) {q₀ : (Typ K b → ℝ) × (Pt K b → ℝ)} (hw : ∀ σ, 0 < shr q₀.1 σ)
    {s : Pt K b → ℝ} (hs : IsSolW A θ q₀.1 q₀.2 k s) :
    ContDiffAt ℝ 1 (fun q : (Typ K b → ℝ) × (Pt K b → ℝ) => solW A θ q.1 q.2 k) q₀ := by
  set D := fderiv ℝ (HH A θ k) (q₀, s) ∘L .inr ℝ ((Typ K b → ℝ) × (Pt K b → ℝ)) (Pt K b → ℝ) with hD
  have inj : Function.Injective D := HH_inj hA hθ hw s
  have inv : D.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo (D : (Pt K b → ℝ) →ₗ[ℝ] (Pt K b → ℝ)) inj).toContinuousLinearEquiv, by ext; rfl⟩
  have cdf : ContDiffAt ℝ 1 (HH A θ k) (q₀, s) := smooth_HH.contDiffAt
  have h0 : HH A θ k (q₀, s) = 0 := HH_zero_iff.2 hs
  have e1 := cdf.eventually_apply_implicitFunction one_ne_zero inv
  have e2 : ∀ᶠ q in 𝓝 q₀, ∀ σ, 0 < shr q.1 σ := by
    refine eventually_all.2 fun σ => ?_
    have c : Continuous fun q : (Typ K b → ℝ) × (Pt K b → ℝ) => shr q.1 σ := by unfold shr; fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (hw σ))
  refine (cdf.contDiffAt_implicitFunction one_ne_zero inv).congr_of_eventuallyEq ?_
  filter_upwards [e1, e2] with q h1 h2
  rw [h0] at h1
  exact solW_eq hA hθ h2 (HH_zero_iff.1 h1)

end Implicit

/-! ## The table and the losses of the easy family as smooth perturbations of the normal numbers -/

section Maps
variable (π : IPrm) {K b : ℕ}

/-- Multipliers of fold `k`. -/
noncomputable def sE (ε : ℝ) (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) (k : Fin K) : Pt K b → ℝ :=
  solW 0 π.θ (fun σ => ε ^ 2 * v σ) (fun j => π.lam0 K b - ε * (ϑ + √(π.D K b) * g j)) k
/-- Held-out residuals are `λ₀ - ε (ϑ + YE)`. -/
noncomputable def YE (ε : ℝ) (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) (i : Pt K b) : ℝ :=
  √(π.D K b) * g i + π.θ * ε * ∑ σ, v σ * (Real.sinh (dt (sE π ε v ϑ g i.1) (sv σ)) * sv σ i)
/-- The part of the variance at a new point that comes from the noise features is `ε⁴ θ² WE` on average. -/
noncomputable def WE (ε : ℝ) (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) : ℝ :=
  (∑ k : Fin K, ∑ σ, shr (fun σ => ε ^ 2 * v σ) σ * Real.sinh (dt (sE π ε v ϑ g k) (sv σ)) ^ 2) / K
/-- Losses minus target in their own units. -/
noncomputable def ZE (ε : ℝ) (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) (i : Pt K b) : ℝ :=
  YE π ε v ϑ g i - ε / (2 * π.lam0 K b) *
    ((ϑ + YE π ε v ϑ g i) ^ 2 - ϑ ^ 2 - π.D K b - ε ^ 2 * π.θ ^ 2 * WE π ε v ϑ g)

/-- The space of all variables `((ε, (v, ϑ)), g)`. -/
abbrev Vars (K b : ℕ) := (ℝ × ((Typ K b → ℝ) × ℝ)) × (Pt K b → ℝ)

variable {π} (hθ : 0 < π.θ)
include hθ

lemma smooth_sE (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) (k : Fin K) (j : Pt K b) :
    ContDiffAt ℝ 1 (fun q : Vars K b => sE π q.1.1 q.1.2.1 q.1.2.2 q.2 k j) ((0, (v, ϑ)), g) := by
  let P : Vars K b → (Typ K b → ℝ) × (Pt K b → ℝ) := fun q =>
    (fun σ => q.1.1 ^ 2 * q.1.2.1 σ, fun j => π.lam0 K b - q.1.1 * (q.1.2.2 + √(π.D K b) * q.2 j))
  have cP : ContDiff ℝ 1 P := by
    refine ContDiff.prodMk (contDiff_pi.2 fun σ => ?_) (contDiff_pi.2 fun j => ?_) <;> fun_prop
  have eP : P ((0, (v, ϑ)), g) = (fun _ => 0, fun _ => π.lam0 K b) := by simp [P]
  have hs := contDiffAt_solW (A := 0) (θ := π.θ) (k := k) le_rfl hθ
    (q₀ := ((fun _ => 0 : Typ K b → ℝ), (fun _ => π.lam0 K b : Pt K b → ℝ))) (fun σ => by
      show 0 < (Fintype.card (Typ K b) : ℝ)⁻¹ + 0
      have := card_Typ_pos (K := K) (b := b)
      rw [add_zero]; positivity) (isSolW_base π.θ π.s₀ k)
  rw [← eP] at hs
  exact contDiffAt_pi.1 (hs.comp _ cP.contDiffAt) j

lemma smooth_YE (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) (i : Pt K b) :
    ContDiffAt ℝ 1 (fun q : Vars K b => YE π q.1.1 q.1.2.1 q.1.2.2 q.2 i) ((0, (v, ϑ)), g) := by
  have h := fun k j => smooth_sE hθ v ϑ g k j
  unfold YE dt
  fun_prop

lemma smooth_WE (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) :
    ContDiffAt ℝ 1 (fun q : Vars K b => WE π q.1.1 q.1.2.1 q.1.2.2 q.2) ((0, (v, ϑ)), g) := by
  have h := fun k j => smooth_sE hθ v ϑ g k j
  unfold WE dt shr
  fun_prop

lemma smooth_ZE (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) (i : Pt K b) :
    ContDiffAt ℝ 1 (fun q : Vars K b => ZE π q.1.1 q.1.2.1 q.1.2.2 q.2 i) ((0, (v, ϑ)), g) := by
  have h1 := smooth_YE hθ v ϑ g i
  have h2 := smooth_WE hθ v ϑ g
  unfold ZE
  fun_prop

omit hθ in
lemma YE_zero (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) (i : Pt K b) : YE π 0 v ϑ g i = √(π.D K b) * g i := by
  unfold YE; ring

omit hθ in
lemma ZE_zero (v : Typ K b → ℝ) (ϑ : ℝ) (g : Pt K b → ℝ) (i : Pt K b) : ZE π 0 v ϑ g i = √(π.D K b) * g i := by
  unfold ZE; rw [YE_zero]; ring

end Maps

end Easy
end OpenInterp
