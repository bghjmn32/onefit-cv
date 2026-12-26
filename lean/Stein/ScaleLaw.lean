import Stein.Scaling
import Stein.Shared

/-! # Least squares under a change of scale: laws of the tables and true variance -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open MomentRule
variable {v : ℝ}

theorem scale_table (hv : 0 < v) (hd : 0 < d) (l : ℝ) :
    (lsScaled K b hd l v).tableLaw = (lsStd K b hd (l/v)).tableLaw := by
  let Q := lsScaled K b hd l v
  have hp := sample_pres (K := K) (b := b) hv hd l
  have he : Q.lossTable ∘ scaleSample v = (lsStd K b hd (l/v)).lossTable :=
    funext fun ω => funext fun i => scaled_loss hv hd l i.1 ω (ω.1 i)
  change Q.law.map Q.lossTable = _
  rw [← hp.map_eq, Measure.map_map Q.measurable_lossTable hp.measurable, he]
  rfl

theorem scale_sSq (hv : 0 < v) (hd : 0 < d) (l : ℝ) :
    (lsScaled K b hd l v).sSq = (lsStd K b hd (l/v)).sSq := by
  let Q := lsScaled K b hd l v
  let U := lsStd K b hd (l/v)
  have he (ω) : Q.F (scaleSample v ω) = U.F ω := by
    have hr (t) : Q.R t (scaleSample v ω) = U.R t ω := by
      change (∫ x, Q.foldLoss t (scaleSample v ω) x ∂scaledRow d v) = _
      have hm : Measurable (Q.foldLoss t (scaleSample v ω)) :=
        measurable_chi.comp (measurable_id.inner measurable_const)
      rw [← (scaled_pres hv).map_eq, integral_map (scaled_pres hv).measurable.aemeasurable
        hm.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall (scaled_loss hv hd l t ω))
    have ht (i) : Q.e i (scaleSample v ω) = U.e i ω := scaled_loss hv hd l i.1 ω (ω.1 i)
    simp only [CVProblem.F, CVProblem.RBar, CVProblem.RHat, hr, ht]
  have hp := sample_pres (K := K) (b := b) hv hd l
  change (∫ ω, Q.F ω ^ 2 ∂Q.law) = _
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (Q.measurable_F.pow_const 2).aestronglyMeasurable]
  simp_rw [he]
  rfl
end CVBasics.Statements.Section02
