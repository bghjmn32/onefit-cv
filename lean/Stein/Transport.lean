import Stein.SecBase
import Stein.PilotLatticeLB

/-! # The same table law in two descriptions of the sample -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]

def liftRule (r : MomentRule d Ξ) : Lattice.MomentRule d Ξ where
  dir m S ξ := (r.dir (WithLp.toLp 2 m) (Matrix.of S) ξ).ofLp
  measurable_dir := by
    have hh : Measurable (fun p : Lattice.Row d × (Fin d → Fin d → ℝ) × Ξ =>
        (WithLp.toLp 2 p.1, Matrix.of p.2.1, p.2.2) :
        _ → Row d × Matrix (Fin d) (Fin d) ℝ × Ξ) := by
      exact (by fun_prop : Measurable (fun m : Lattice.Row d => (WithLp.toLp 2 m : Row d))).comp
        measurable_fst |>.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)
    exact (by fun_prop : Measurable (fun x : Row d => x.ofLp)).comp (r.measurable_dir.comp hh)
  unit_dir := by
    intro m S ξ
    have he := real_inner_self_eq_norm_sq (r.dir (WithLp.toLp 2 m) (Matrix.of S) ξ)
    rw [r.norm_dir, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at he
    simpa [dotProduct,Lattice.dot] using he

def flatten (z : Lattice.Data K b d) (i : Slot K b) : Row d :=
  WithLp.toLp 2 (z i.1 i.2)
lemma flatten_pres : MeasurePreserving (flatten (K := K) (b := b) (d := d))
    (Lattice.dataLaw K b d) (Measure.pi fun _ => stdRow d) := by
  have hr : MeasurePreserving (fun m : Lattice.Row d => (WithLp.toLp 2 m : Row d))
      (Lattice.rowLaw d) (stdRow d) :=
    ⟨by fun_prop, by rw [stdRow, multivariateGaussian_zero_one]; exact map_pi_eq_stdGaussian⟩
  let unc := fun (z : Lattice.Data K b d) (i : Slot K b) => z i.1 i.2
  have h : MeasurePreserving unc (Lattice.dataLaw K b d)
      (Measure.pi fun _ => Lattice.rowLaw d) := by
    have hu : Measurable unc := by unfold unc; fun_prop
    refine ⟨hu, (Measure.pi_eq ?_).symm⟩
    intro s hs
    rw [Measure.map_apply hu (MeasurableSet.univ_pi hs)]
    have he : unc ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun i => Set.univ.pi (fun j => s (i,j))) := by
      ext z; simp [unc, Set.mem_pi, Prod.forall]
    rw [he, Lattice.dataLaw, Measure.pi_pi, Fintype.prod_prod_type]
    simp_rw [Measure.pi_pi]
  exact (measurePreserving_pi (fun _ : Slot K b => Lattice.rowLaw d)
    (fun _ => stdRow d) (f := fun _ => WithLp.toLp 2) (fun _ => hr)).comp h

lemma fold_sum (t : Fin K) (v : Slot K b → ℝ) :
    ∑ i ∈ trainSet t, v i = ∑ a ∈ univ.erase t, ∑ i, v (a,i) := by
  rw [trainSet, sum_filter, Fintype.sum_prod_type, show univ.erase t =
    univ.filter (fun a => a ≠ t) by ext; simp, sum_filter]
  exact sum_congr rfl fun a _ => by by_cases h : a = t <;> simp [h]

lemma mean_eq (z : Lattice.Data K b d) (t : Fin K) :
    MomentRule.trainMean (trainSet t) (flatten z) =
    WithLp.toLp 2 (Lattice.trainMean z t) := by
  ext j
  simp only [MomentRule.trainMean, trainSize, PiLp.smul_apply, smul_eq_mul, Lattice.trainMean]
  rw [show (∑ i ∈ trainSet t, flatten z i) j =
    ∑ i ∈ trainSet t, flatten z i j from map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) j) _ _,
    fold_sum]
  rfl

lemma cov_eq (z : Lattice.Data K b d) (t : Fin K) :
    MomentRule.trainCov (trainSet t) (flatten z) = Matrix.of (Lattice.trainCov z t) := by
  ext j l
  simp only [MomentRule.trainCov, mean_eq, Matrix.of_apply, trainSize, fold_sum]
  rfl

def encode (e : Fin K → Fin b → Bool) (i : Slot K b) : ℝ := if e i.1 i.2 then 1 else 0
lemma encode_meas : Measurable (encode (K := K) (b := b)) := Measurable.of_discrete

lemma table_transport (r : MomentRule d Ξ) (ν : Measure Ξ) [IsProbabilityMeasure ν] :
    (r.cv (K := K) (b := b) (stdRow d) ν).tableLaw =
    (Table.tableLaw K b d ν (liftRule r)).map encode := by
  let F := Prod.map (flatten (K := K) (b := b) (d := d)) (id : (Fin K → Ξ) → _)
  let Q := r.cv (K := K) (b := b) (stdRow d) ν
  have hF : MeasurePreserving F (Lattice.fullLaw K b d ν) Q.law :=
    flatten_pres.prod (MeasurePreserving.id _)
  have he : Q.lossTable ∘ F = encode ∘ Lattice.table (liftRule r) := by
    funext ω i
    change chi (inner ℝ (flatten ω.1 i)
      (r.dir (MomentRule.trainMean (trainSet i.1) (flatten ω.1))
        (MomentRule.trainCov (trainSet i.1) (flatten ω.1)) (ω.2 i.1))) = _
    rw [mean_eq, cov_eq, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [chi, encode, Lattice.table, Lattice.proj, Lattice.dot, Lattice.direction,
      liftRule, flatten, dotProduct]
    split_ifs with h h' <;> grind
  change Q.law.map Q.lossTable = _
  rw [← hF.map_eq, Measure.map_map Q.measurable_lossTable hF.measurable, he,
    Table.tableLaw, Measure.map_map encode_meas (Table.measurable_table _)]
end CVBasics.Statements.Section02
