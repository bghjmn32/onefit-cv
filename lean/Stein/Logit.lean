import Stein.Assemble

/-! # Ridge logistic regression: tables with equal error counts are equally likely -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
namespace LogPair
open RidgeLogistic
variable {l : ℝ}

lemma dir_perm (hd : 0 < d) (l : ℝ) (t : Fin K) (σ : Fin K → Equiv.Perm (Fin b))
    (z : Lattice.Data K b d) :
    dirFold hd l t (flatten (Table.permData σ z)) = dirFold hd l t (flatten z) := by
  have he : ridgeObj logLoss l (trainSet t) (flatten (Table.permData σ z)) =
      ridgeObj logLoss l (trainSet t) (flatten z) := by
    funext w
    unfold ridgeObj
    refine congrArg (fun y : ℝ => ((trainSize K b : ℕ) : ℝ)⁻¹ * y + l * ‖w‖ ^ 2 / 2) ?_
    rw [fold_sum,fold_sum]
    exact sum_congr rfl fun a _ => Equiv.sum_comp (σ a)
      (fun i => logLoss (inner ℝ (flatten z (a,i)) w))
  unfold dirFold wFold model ridgeFit
  dsimp only
  rw [he]

abbrev Ω (K b d : ℕ) := Lattice.Data K b d × (Fin K → Unit)
abbrev law (K b d : ℕ) := Lattice.fullLaw K b d (Measure.dirac ())
def pack (ω : Ω K b d) := (flatten ω.1,ω.2)
lemma pack_pres (hd : 0 < d) (hl : 0 < l) :
    MeasurePreserving pack (law K b d) (cv K b hd l hl).law :=
  flatten_pres.prod (MeasurePreserving.id _)

def tab (hd : 0 < d) (hl : 0 < l) (ω : Ω K b d) :=
  decode ((cv K b hd l hl).lossTable (pack ω))
lemma tab_meas (hd : 0 < d) (hl : 0 < l) :
    Measurable (tab (K:=K) (b:=b) hd hl) := by
  have hm : Measurable (decode (K:=K) (b:=b)) := by
    refine measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun i => measurable_to_bool ?_
    simp only [decode]
    rw [show (fun E : Slot K b → ℝ => decide (E (t,i) = 1)) ⁻¹' {true} =
      {E | E (t,i) = 1} by ext; simp]
    exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  exact hm.comp ((cv K b hd l hl).measurable_lossTable.comp (pack_pres hd hl).measurable)

lemma tab_perm (hd : 0 < d) (hl : 0 < l) (σ : Fin K → Equiv.Perm (Fin b)) (ω : Ω K b d)
    (a : Fin K) (i : Fin b) :
    tab hd hl (Table.permFull σ ω) a i = tab hd hl ω a (σ a i) := by
  simp only [tab,decode,CVProblem.lossTable,cv_e,pack,Table.permFull,dir_perm]
  rfl

def P (K b : ℕ) (hd : 0 < d) (hl : 0 < l) := (law K b d).map (tab hd hl)
instance (hd : 0 < d) (hl : 0 < l) : IsProbabilityMeasure (P K b hd hl) :=
  (Measure.isProbabilityMeasure_map_iff (tab_meas hd hl).aemeasurable).mpr inferInstance

lemma tab_law (hd : 0 < d) (hl : 0 < l) :
    (cv K b hd l hl).tableLaw = (P K b hd hl).map encode := by
  have hp := pack_pres (K:=K) (b:=b) hd hl
  have he : (cv K b hd l hl).lossTable ∘ pack = encode ∘ tab hd hl := by
    funext ω
    symm
    apply encode_decode
    intro i
    rw [CVProblem.lossTable,cv_e,chi]; split <;> simp
  rw [CVProblem.tableLaw, ← hp.map_eq,
    Measure.map_map (cv K b hd l hl).measurable_lossTable hp.measurable,
    he,P,Measure.map_map encode_meas (tab_meas hd hl)]

lemma equal_mass (hd : 0 < d) (hl : 0 < l) {e e' : Binary K b}
    (h : Table.tableCount e = Table.tableCount e') :
    (P K b hd hl).real {e'} = (P K b hd hl).real {e} := by
  choose σ hσ using fun a => Table.exists_perm_of_count_eq (f := e a) (g := e' a) (congrFun h a)
  have he : (tab hd hl) ⁻¹' ({e'} : Set (Binary K b)) =
      Table.permFull (fun a => (σ a).symm) ⁻¹' ((tab hd hl) ⁻¹' {e}) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_singleton_iff,funext_iff,tab_perm]
    constructor
    · intro h' a i
      rw [h' a ((σ a).symm i), hσ a, Equiv.apply_symm_apply]
    · intro h' a i
      rw [hσ a i, ← h' a (σ a i), Equiv.symm_apply_apply]
  rw [P,measureReal_def,measureReal_def,Measure.map_apply (tab_meas hd hl) (measurableSet_singleton _),
    Measure.map_apply (tab_meas hd hl) (measurableSet_singleton _),he,
    (Table.measurePreserving_permFull (Measure.dirac ()) _).measure_preimage
      ((measurableSet_singleton _).preimage (tab_meas hd hl)).nullMeasurableSet]

lemma logit_atom (hd : 0 < d) (hl : 0 < l) (e : Binary K b) :
    (P K b hd hl).real {e} = (cv K b hd l hl).tableLaw.real (countIs (Table.tableCount e)) /
      Table.compatCount K b (Table.tableCount e) := by
  let s := Table.tableCount e
  let A := univ.filter (fun t : Binary K b => Table.tableCount t = s)
  have he : encode ⁻¹' (countIs (b:=b) s) = (A : Set (Binary K b)) := by
    ext t
    simp [countIs,A,count_encode,funext_iff]
  have hc : ∀ t ∈ A, (P K b hd hl).real {t} = (P K b hd hl).real {e} :=
    fun t ht => equal_mass hd hl (mem_filter.mp ht).2.symm
  have hM : (Table.compatCount K b s : ℝ) ≠ 0 := by
    have hh : 0 < Table.compatCount K b s := card_pos.mpr ⟨e,by simp [s]⟩
    exact_mod_cast hh.ne'
  rw [tab_law,measureReal_def (μ := (P K b hd hl).map encode),
    Measure.map_apply encode_meas (count_meas _),he,← measureReal_def,← sum_measureReal_singleton,
    sum_congr rfl hc, sum_const,nsmul_eq_mul]
  exact (mul_div_cancel_left₀ _ hM).symm
end LogPair
end CVBasics.Statements.Section02
