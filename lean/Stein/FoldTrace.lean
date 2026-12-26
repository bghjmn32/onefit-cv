import Stein.Weak
import Stein.Correlation

/-! # Second moment of the error counts of one fold -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
open SignPair

lemma proj_pres (r : Lattice.MomentRule d Unit) (a : Fin K) :
    MeasurePreserving (fun ω => Lattice.proj r ω a)
      (Lattice.fullLaw K b d (Measure.dirac ())) (Z b) := by
  have hm : Measurable (fun ω : Lattice.Data K b d × (Fin K → Unit) => Lattice.proj r ω a) :=
    Measurable.of_eval fun i => Lattice.measurable_proj r a i
  have : IsProbabilityMeasure ((Lattice.fullLaw K b d (Measure.dirac ())).map (fun ω => Lattice.proj r ω a)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm, Measure.eq_of_le_of_isProbabilityMeasure (Measure.le_iff.mpr fun s hs => ?_)⟩
  rw [Measure.map_apply hm hs]
  apply Lattice.fullLaw_le_of_section _ (hs.preimage hm) a
  intro z ξ
  let u := Lattice.direction r z ξ a
  have hu : Lattice.dot u u = 1 := r.unit_dir _ _ _
  have he : (fun x : Fin b → Lattice.Row d =>
      Lattice.proj r (Function.update z a x,ξ) a) = fun x i => Lattice.dot (x i) u := by
    funext x i
    simp [Lattice.proj,Lattice.direction_update,u]
  change (Measure.pi fun _ : Fin b => Lattice.rowLaw d)
    ((fun x => Lattice.proj r (Function.update z a x,ξ) a) ⁻¹' s) ≤ _
  rw [he, ← Measure.map_apply (Lattice.measurable_projFold u) hs, Lattice.map_projFold hu]

lemma fold_stat (r : Lattice.MomentRule d Unit) (a : Fin K)
    (ω : Lattice.Data K b d × (Fin K → Unit)) :
    stat (encode (Lattice.table r ω)) a = -(avg sgn (Lattice.proj r ω a)) / 2 := by
  have he (i : Fin b) : encode (Lattice.table r ω) (a,i) = (1 - sgn (Lattice.proj r ω a i)) / 2 := by
    simp [Lattice.table,encode,sgn]
    split <;> norm_num
  change ((∑ i, encode (Lattice.table r ω) (a,i)) - b / 2) / Real.sqrt b = _
  simp_rw [he]
  rw [← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,avg]
  ring

lemma pm_second (r : MomentRule d Unit) (hb : 0 < b) (a : Fin K) :
    (∑ s : Grid K b, pm r (Measure.dirac ()) s * (point s a)^2) = 1 / 4 := by
  let Q := r.cv (K:=K) (b:=b) (stdRow d) (Measure.dirac ())
  let h : Row K → ℝ := fun x => (x a)^2
  have hm : Measurable h := by unfold h; fun_prop
  have ht := test_sum (b:=b) r h hm
  let R := liftRule r
  let μ := Lattice.fullLaw K b d (Measure.dirac ())
  have H : (∫ ω, h (stat (Q.lossTable ω)) ∂Q.law) = ∫ e, h (stat e) ∂Q.tableLaw :=
    (integral_map Q.measurable_lossTable.aemeasurable (hm.comp stat_meas).aestronglyMeasurable).symm
  change (∑ s : Grid K b, pm r (Measure.dirac ()) s * h (WithLp.toLp 2 (point s))) = _
  rw [← ht,H,show Q.tableLaw = (Table.tableLaw K b d (Measure.dirac ()) R).map encode from
    table_transport r _]
  erw [integral_map encode_meas.aemeasurable (hm.comp stat_meas).aestronglyMeasurable,
    Table.tableLaw, integral_map (Table.measurable_table _).aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable)]
  have he (ω : Lattice.Data K b d × (Fin K → Unit)) :
      h (stat (encode (Lattice.table R ω))) = (avg sgn (Lattice.proj R ω a))^2 / 4 := by
    unfold h; rw [fold_stat]; ring
  change (∫ ω, h (stat (encode (Lattice.table R ω))) ∂μ) = _
  simp_rw [he]
  have hp := proj_pres (b:=b) R a
  have hx : Measurable (fun z : Fin b → ℝ => (avg sgn z)^2) := by
    unfold avg
    apply Measurable.pow_const
    have hsum : Measurable (fun z : Fin b → ℝ => ∑ i, sgn (z i)) := by
      apply Finset.measurable_sum; intro i _; exact sgn_meas.comp (measurable_pi_apply i)
    exact measurable_const.mul hsum
  rw [integral_div, ← integral_map hp.measurable.aemeasurable hx.aestronglyMeasurable,
    hp.map_eq, avg_sgn_sq hb]
end CVBasics.Statements.Section02
