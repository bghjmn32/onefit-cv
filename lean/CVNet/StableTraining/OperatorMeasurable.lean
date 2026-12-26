import CVNet.Tangent.Measurable
import CVNet.Traj.Measurable
/-! # Measurability of data-dependent linear operators, applied to vectors

An operator-valued function is handled through its values at fixed vectors. The class is closed under
sums, scalar multiples, compositions and adjoints, and contains readings and derivatives of the
training gradient. -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet

section
variable {Ω : Type*} [MeasurableSpace Ω]
  {U V W : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- `ω ↦ T ω v` is measurable for every fixed vector `v`. -/
def OpMeasurable (T : Ω → V →L[ℝ] W) : Prop := ∀ v, Measurable fun ω => T ω v

theorem OpMeasurable.apply {T : Ω → V →L[ℝ] W} (hT : OpMeasurable T) {v : Ω → V} (hv : Measurable v) :
    Measurable fun ω => T ω (v ω) := by
  have e : (fun ω => T ω (v ω)) = fun ω => ∑ i, (inner ℝ (stdOrthonormalBasis ℝ V i) (v ω) : ℝ)
      • T ω (stdOrthonormalBasis ℝ V i) := by
    funext ω
    conv_lhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr (v ω), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, OrthonormalBasis.repr_apply_apply]
  rw [e]
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_const.inner hv).smul (hT _)

theorem OpMeasurable.comp {T : Ω → V →L[ℝ] W} {S : Ω → U →L[ℝ] V} (hT : OpMeasurable T) (hS : OpMeasurable S) :
    OpMeasurable fun ω => (T ω).comp (S ω) := fun v => hT.apply (hS v)

theorem OpMeasurable.adjoint {T : Ω → V →L[ℝ] W} (hT : OpMeasurable T) :
    OpMeasurable fun ω => ContinuousLinearMap.adjoint (T ω) := by
  intro w
  have e : (fun ω => ContinuousLinearMap.adjoint (T ω) w) = fun ω =>
      ∑ i, (inner ℝ (T ω (stdOrthonormalBasis ℝ V i)) w : ℝ) • stdOrthonormalBasis ℝ V i := by
    funext ω
    conv_lhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr (ContinuousLinearMap.adjoint (T ω) w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [e]
  exact Finset.measurable_fun_sum _ fun i _ => ((hT _).inner measurable_const).smul_const _

theorem OpMeasurable.const (T : V →L[ℝ] W) : OpMeasurable fun _ : Ω => T := fun _ => measurable_const

theorem OpMeasurable.add {T S : Ω → V →L[ℝ] W} (hT : OpMeasurable T) (hS : OpMeasurable S) :
    OpMeasurable fun ω => T ω + S ω := fun v => (hT v).add (hS v)

theorem OpMeasurable.sub {T S : Ω → V →L[ℝ] W} (hT : OpMeasurable T) (hS : OpMeasurable S) :
    OpMeasurable fun ω => T ω - S ω := fun v => (hT v).sub (hS v)

theorem OpMeasurable.const_smul {T : Ω → V →L[ℝ] W} (hT : OpMeasurable T) (c : ℝ) :
    OpMeasurable fun ω => c • T ω := fun v => (hT v).const_smul c

theorem OpMeasurable.sum {ι : Type*} (s : Finset ι) {T : ι → Ω → V →L[ℝ] W} (hT : ∀ i ∈ s, OpMeasurable (T i)) :
    OpMeasurable fun ω => ∑ i ∈ s, T i ω := by
  intro v
  simp only [sum_apply]
  exact Finset.measurable_fun_sum _ fun i hi => hT i hi v

variable {Z : Type*} [MeasurableSpace Z]

/-- Readings at a measurable sample. -/
theorem opMeasurable_read {read : Z → V →L[ℝ] W} (h : ∀ v, Measurable fun z => read z v) {z : Ω → Z}
    (hz : Measurable z) : OpMeasurable fun ω => read (z ω) := fun v => (h v).comp hz

/-- Derivative of a jointly measurable, differentiable family at a measurable point. -/
theorem opMeasurable_fderiv {g : Z → V → W} (hg : Measurable (Function.uncurry g)) (hd : ∀ z, Differentiable ℝ (g z))
    {z : Ω → Z} (hz : Measurable z) {y : Ω → V} (hy : Measurable y) :
    OpMeasurable fun ω => fderiv ℝ (g (z ω)) (y ω) := by
  intro v
  exact (tang_measurable_fderiv_uncurry g hg hd).comp (hz.prodMk (hy.prodMk measurable_const))

end
end CVNet
