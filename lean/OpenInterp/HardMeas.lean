import OpenInterp.HardSmooth
import OpenInterp.PatI
/-! # The hard family: measurability

For a fixed good sign matrix held-out residuals and target are continuous functions of the location and of the normal numbers. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
namespace Hard
open PriceOfTable TwoStepNetwork OpenPrice

section Meas
variable {π : IPrm} {K b p : ℕ}

/-- For a good sign matrix held-out residuals and target depend continuously on the location and the normal numbers. -/
theorem continuous_outH (hS : SolFacts) (hπ : π.Valid K b) (hp : 0 < p) {ζ : Fin p → Pt K b → ℝ} (hζ : Good ζ) :
    Continuous fun x : ℝ × (Pt K b → ℝ) => (π.outH x.1 x.2 ζ : (Pt K b → ℝ) × ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h := (hS K b p (π.θ / p) ζ (div_pos hπ.θ_pos hp') hζ).2
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ × (Pt K b → ℝ) → ℝ, A' = fun x => Ap π K b p x.1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ × (Pt K b → ℝ) → Pt K b → ℝ, r = fun x j => 1 - eps p * π.σ₀ * x.2 j := ⟨_, rfl⟩
  have cA : Continuous A' := by rw [hA']; unfold Ap; fun_prop
  have cr : Continuous r := by rw [hr]; fun_prop
  have cri : ∀ i, Continuous fun x => r x i := fun i => (continuous_apply i).comp cr
  have cs : ∀ k j, Continuous fun x => sol (A' x) (π.θ / p) ζ (r x) k j := fun k j =>
    (continuous_apply j).comp ((h k).comp_continuous (cA.prodMk cr) fun x =>
      ⟨by rw [hA']; exact Ap_nonneg hπ p x.1, Set.mem_univ _⟩)
  have cd : ∀ k u, Continuous fun x => Real.sinh (∑ j, sol (A' x) (π.θ / p) ζ (r x) k j * ζ u j) := fun k u =>
    Real.continuous_sinh.comp (continuous_finsetSum _ fun j _ => (cs k j).mul continuous_const)
  have cS : ∀ k, Continuous fun x => ∑ j, sol (A' x) (π.θ / p) ζ (r x) k j := fun k => continuous_finsetSum _ fun j _ => cs k j
  have cN : ∀ k i, Continuous fun x => ∑ u, Real.sinh (∑ j, sol (A' x) (π.θ / p) ζ (r x) k j * ζ u j) * ζ u i := fun k i =>
    continuous_finsetSum _ fun u _ => (cd k u).mul continuous_const
  have cV : ∀ k, Continuous fun x => ∑ u, Real.sinh (∑ j, sol (A' x) (π.θ / p) ζ (r x) k j * ζ u j) ^ 2 := fun k =>
    continuous_finsetSum _ fun u _ => (cd k u).pow 2
  have e : (fun x : ℝ × (Pt K b → ℝ) => (π.outH x.1 x.2 ζ : (Pt K b → ℝ) × ℝ))
      = fun x => (resI (A' x) (π.θ / p) ζ (r x), rskI (A' x) (π.θ / p) ζ (r x) 1 ((eps p * π.σ₀) ^ 2)) := by
    rw [hA', hr]; rfl
  rw [e]
  refine Continuous.prodMk (continuous_pi fun i => ?_) ?_
  · unfold resI Phi
    exact (cri i).sub ((cA.mul (cS i.1)).add (continuous_const.mul (cN i.1 i)))
  · unfold rskI meanI varI
    exact (continuous_finsetSum _ fun k _ => ((continuous_const.sub (cA.mul (cS k))).pow 2).add
      (continuous_const.add (continuous_const.mul (cV k)))).div_const _

/-- The location and the numbers of the points from `n + 1` normal numbers. -/
lemma continuous_split (τ : ℝ) : Continuous fun w : Option (Pt K b) → ℝ => (τ * w none, fun i => w (some i)) := by fun_prop

/-- For a good sign matrix the `n + 1` centred numbers are a measurable function of the normal numbers. -/
theorem measurable_Zh (hS : SolFacts) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 0 < p) {ζ : Fin p → Pt K b → ℝ}
    (hζ : Good ζ) : Measurable fun w : Option (Pt K b) → ℝ => Zh π ((eps p, cnt ζ), w) := by
  have he : eps p ≠ 0 := (eps_pos hp).ne'
  have hl : π.lam0 K b ≠ 0 := (lam_pos hπ).ne'
  have c := (continuous_outH hS hπ hp hζ).comp (continuous_split (K := K) (b := b) π.τH)
  have e : ∀ w : Option (Pt K b) → ℝ, π.outH (π.τH * w none) (fun i => w (some i)) ζ = π.post p (Zh π ((eps p, cnt ζ), w)) :=
    fun w => outH_eq hS hπ hK hb hp hζ w
  refine Measurable.of_eval fun t => ?_
  cases t with
  | some i =>
    have e2 : (fun w : Option (Pt K b) → ℝ => Zh π ((eps p, cnt ζ), w) (some i))
        = fun w => (π.lam0 K b - (π.outH (π.τH * w none) (fun i => w (some i)) ζ).1 i) / eps p := by
      funext w; rw [e w]; unfold IPrm.post; field_simp; ring
    rw [e2]
    exact ((continuous_const.sub ((continuous_apply i).comp (continuous_fst.comp c))).div_const _).measurable
  | none =>
    have e2 : (fun w : Option (Pt K b) → ℝ => Zh π ((eps p, cnt ζ), w) none)
        = fun w => (π.lam0 K b ^ 2 - (π.outH (π.τH * w none) (fun i => w (some i)) ζ).2) / (2 * π.lam0 K b * eps p) := by
      funext w; rw [e w]; unfold IPrm.post; field_simp; ring
    rw [e2]
    exact ((continuous_const.sub (continuous_snd.comp c)).div_const _).measurable

/-- The output on the good event is a measurable function of all random draws. -/
lemma measurable_gdOut (hS : SolFacts) (hπ : π.Valid K b) (hp : 0 < p) : Measurable
    fun c : (Fin p → Pt K b → ℝ) × (Option (Pt K b) → ℝ) =>
      gd c.1 (π.outH (π.τH * c.2 none) (fun i => c.2 (some i)) c.1 : (Pt K b → ℝ) × ℝ) :=
  (measurable_gd (X := Option (Pt K b) → ℝ)
    (F := fun w ζ => (π.outH (π.τH * w none) (fun i => w (some i)) ζ : (Pt K b → ℝ) × ℝ)) fun _ hζ =>
      ((continuous_outH hS hπ hp hζ).comp (continuous_split (K := K) (b := b) π.τH)).measurable).comp measurable_swap

/-- The good event together with bounded counts has probability close to one. -/
lemma good_counts (hP : PatAll K b) {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, ∀ᶠ p in atTop,
    (Measure.pi fun _ : Fin p => colLaw K b).real ({ζ | Good ζ} ∩ cnt ⁻¹' Metric.closedBall (0 : Typ K b → ℝ) R)ᶜ ≤ η := by
  obtain ⟨R, hR⟩ := counts_tight (K := K) (b := b) (η := η / 2) (by linarith)
  obtain ⟨p₀, h₀⟩ := hP (η / 2) (by linarith)
  refine ⟨R, ?_⟩
  filter_upwards [hR, eventually_ge_atTop p₀] with p h1 h2
  have m1 := measurableSet_good K b p
  have h3 := probReal_compl_eq_one_sub (μ := Measure.pi fun _ : Fin p => colLaw K b) m1
  have h4 := h₀ p h2
  rw [sumLaw_eq, map_measureReal_apply (measurable_cnt p) Metric.isClosed_closedBall.measurableSet.compl] at h1
  rw [Set.compl_inter]
  refine (measureReal_union_le _ _).trans ?_
  have h5 : (Measure.pi fun _ : Fin p => colLaw K b).real (cnt ⁻¹' Metric.closedBall (0 : Typ K b → ℝ) R)ᶜ ≤ η / 2 := h1
  linarith

lemma measurableSet_good_counts (R : ℝ) :
    MeasurableSet ({ζ : Fin p → Pt K b → ℝ | Good ζ} ∩ cnt ⁻¹' Metric.closedBall (0 : Typ K b → ℝ) R) :=
  (measurableSet_good K b p).inter (measurable_cnt p Metric.isClosed_closedBall.measurableSet)

end Meas

end Hard
end OpenInterp
