import Stein.WeakGrid

/-! # Weak convergence of the error counts, from local approximation -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BoundedContinuousFunction
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open Histogram

def stat (e : Slot K b → ℝ) : Row K := WithLp.toLp 2 (xs b fun t => foldCount e t)
lemma stat_meas : Measurable (stat (K:=K) (b:=b)) := by
  unfold stat xs foldCount; fun_prop

lemma test_sum (r : MomentRule d Unit) (f : Row K → ℝ) (hf : Measurable f) :
    let Q := r.cv (K:=K) (b:=b) (stdRow d) (Measure.dirac ())
    (∫ ω, f (stat (Q.lossTable ω)) ∂Q.law) =
      ∑ s : Grid K b, pm r (Measure.dirac ()) s * f (WithLp.toLp 2 (point s)) := by
  intro Q
  let P := Table.tableLaw K b d (Measure.dirac ()) (liftRule r)
  have he (s : Grid K b) :
      pm r (Measure.dirac ()) s =
        ∑ e ∈ univ.filter (fun e : Binary K b => indexOf e = s), P.real {e} := by
    rw [pm,count_transport,sum_measureReal_singleton]
    unfold P Table.tableLaw
    rw [measureReal_def,measureReal_def, Measure.map_apply (Table.measurable_table _)
      (Finset.finite_toSet _).measurableSet]
    congr 2
    ext ω
    simp [Table.counts_eq_tableCount, funext_iff, Fin.ext_iff, asNat,indexOf]
  have hm := (hf.comp (stat_meas (b:=b))).aestronglyMeasurable (μ:=Q.tableLaw)
  have h : (∫ ω, f (stat (Q.lossTable ω)) ∂Q.law) = ∫ e, f (stat e) ∂Q.tableLaw :=
    (integral_map Q.measurable_lossTable.aemeasurable hm).symm
  rw [h,show Q.tableLaw = P.map encode from table_transport _ _]
  erw [integral_map (f:=fun e => f (stat e)) encode_meas.aemeasurable
    (hf.comp stat_meas).aestronglyMeasurable,
    integral_fintype Integrable.of_finite,← sum_fiberwise univ indexOf]
  refine sum_congr rfl fun s _ => ?_
  rw [he,sum_mul]
  refine sum_congr rfl fun e h => ?_
  rw [smul_eq_mul,← (mem_filter.mp h).2]
  simp_rw [stat,count_encode]
  rfl

theorem weak_of_local {d : ℕ → ℕ} (r : ∀ b, MomentRule (d b) Unit)
    (hK : 2 ≤ K) {H : ℝ} (h₀ : 0 ≤ H) (h₁ : |H| ≤ 1) (hl : LocalApprox K r H) :
    let Q := fun b => (r b).cv (K:=K) (b:=b) (stdRow (d b)) (Measure.dirac ())
    ConvDistGaussian atTop (fun b => (Q b).law)
      (fun b ω => WithLp.toLp 2 (xs b fun t => foldCount ((Q b).lossTable ω) t)) 0 (GammaH K H) := by
  intro Q
  refine ⟨Eventually.of_forall fun b =>
    (stat_meas.comp (Q b).measurable_lossTable).aemeasurable, fun f => ?_⟩
  have ha := rule_l1 r hK h₀ h₁ hl
  have hh : Continuous (fun x : Fin K → ℝ => f (WithLp.toLp 2 x)) := by fun_prop
  rw [gauss_test (gamma_psd hK h₀ ((le_abs_self _).trans h₁)) (gamma_pos hK h₁) f f.continuous.measurable]
  exact (weak_grid (fun b => pm (K:=K) (b:=b) (r b) (Measure.dirac ()))
    ha.1 ha.2 hh (M:=‖f‖) (fun x => f.norm_coe_le_norm _)).congr'
      (Eventually.of_forall fun b => (test_sum (b:=b) (r b) f f.continuous.measurable).symm)
end CVBasics.Statements.Section02
