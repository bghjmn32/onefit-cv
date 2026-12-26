import BW.Reduce
/-! # Measurability of the classification rule -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

/-- The error bit of a classification rule. -/
def betaF {X : Type*} (f : Clf X) (S : Multiset (X × Bool)) (z : X × Bool) : Bool := xor (f S z.1) z.2

lemma ellB_betaF {X : Type*} (f : Clf X) : ellB (betaF f) = err01 f := by
  funext S z
  unfold ellB betaF bit err01
  cases f S z.1 <;> cases z.2 <;> simp

section fixed
variable {K b N : ℕ}

/-- For given identifiers, the space of random numbers: those of the training points and those of
the test point. -/
abbrev Gs (K b N : ℕ) := (Pt K b → Rnd N) × Rnd N

/-- The sample with identifiers `id`. -/
def mkD (id : Pt K b → Fin N) (g : Pt K b → Rnd N) : Pt K b → Dat N := fun a => (id a, g a)

lemma ms_foldU (O : Finset (Pt K b)) (id : Pt K b → Fin N) :
    Measurable fun g : Gs K b N => rep (foldU (O.val.map (mkD id g.1))) := by
  have e : (fun g : Gs K b N => rep (foldU (O.val.map (mkD id g.1)))) = fun g => rep (hsh (fun a => (g.1 a).2.2) id O) := by
    funext g; exact congrArg rep (foldU_map (mkD id g.1) O)
  rw [e]
  refine measurable_rep.comp ?_
  unfold hsh
  exact Finset.measurable_fun_sum _ fun a _ => by fun_prop

lemma ms_swOn (O : Finset (Pt K b)) (id : Pt K b → Fin N) (i : Fin N) (q : ℝ) :
    MeasurableSet {g : Gs K b N | swOn K q (O.val.map (mkD id g.1)) ((i, g.2) : Dat N)} := by
  classical
  have e : {g : Gs K b N | swOn K q (O.val.map (mkD id g.1)) ((i, g.2) : Dat N)}
      = ⋃ A ∈ O.powersetCard (K - 1), {g | rep (g.2.2.1 (insert i (A.image id))
        + ∑ a ∈ A, (g.1 a).2.1 (insert i (A.image id))) < q} := by
    ext g
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    exact swOn_map (mkD id g.1) O q ((i, g.2) : Dat N)
  rw [e]
  refine Finset.measurableSet_biUnion _ fun A _ => ?_
  have m1 : Measurable fun g : Gs K b N => g.2.2.1 (insert i (A.image id)) := by fun_prop
  have m2 : Measurable fun g : Gs K b N => ∑ a ∈ A, (g.1 a).2.1 (insert i (A.image id)) :=
    Finset.measurable_fun_sum _ fun a _ => by fun_prop
  exact (measurable_rep.comp (m1.add m2)) measurableSet_Iio

lemma ms_errR (O : Finset (Pt K b)) (id : Pt K b → Fin N) (i : Fin N) (m : Bool) (q p δ : ℝ) :
    Measurable fun g : Gs K b N => errR K m q p δ (O.val.map (mkD id g.1)) ((i, g.2) : Dat N) := by
  classical
  have mv : Measurable fun g : Gs K b N => rep (vOf ((i, g.2) : Dat N)) := measurable_rep.comp (by unfold vOf; fun_prop)
  have mc : Measurable fun g : Gs K b N => rep (cOf ((i, g.2) : Dat N)) := measurable_rep.comp (by unfold cOf; fun_prop)
  have hc : ∀ g : Gs K b N, (O.val.map (mkD id g.1)).map Prod.fst = O.val.map id := fun g => by
    rw [Multiset.map_map]; rfl
  unfold errR
  simp_rw [hc]
  refine Measurable.ite (measurableSet_le mv ((ms_foldU O id).const_mul δ)) measurable_const ?_
  refine Measurable.ite (.const _) ?_ ?_
  · exact Measurable.ite (ms_swOn O id i q) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_lt mc measurable_const) measurable_const measurable_const

/-- Splits a sample into identifiers and random numbers. -/
def spl (w : (Pt K b → Dat N) × Dat N) : ((Pt K b → Fin N) × Fin N) × Gs K b N :=
  ((fun a => (w.1 a).1, w.2.1), (fun a => (w.1 a).2, w.2.2))

lemma measurable_spl : Measurable (spl : (Pt K b → Dat N) × Dat N → _) := by unfold spl; fun_prop

/-- The error rule on identifiers and random numbers. -/
noncomputable def errS (O : Finset (Pt K b)) (m : Bool) (q p δ : ℝ) (w : ((Pt K b → Fin N) × Fin N) × Gs K b N) : ℝ :=
  errR K m q p δ (O.val.map (mkD w.1.1 w.2.1)) ((w.1.2, w.2.2) : Dat N)

lemma measurable_errS (O : Finset (Pt K b)) (m : Bool) (q p δ : ℝ) :
    Measurable (errS (N := N) O m q p δ) := by
  refine measurable_from_prod_countable_right fun id => ?_
  unfold errS
  exact ms_errR O id.1 id.2 m q p δ

lemma errS_spl (O : Finset (Pt K b)) (m : Bool) (q p δ : ℝ) (w : (Pt K b → Dat N) × Dat N) :
    errR K m q p δ (O.val.map w.1) w.2 = errS O m q p δ (spl w) := by
  unfold errS spl
  have h : mkD (fun a => (w.1 a).1) (fun a => (w.1 a).2) = w.1 := rfl
  dsimp only
  rw [h]

lemma measurable_errR (O : Finset (Pt K b)) (m : Bool) (q p δ : ℝ) :
    Measurable fun w : (Pt K b → Dat N) × Dat N => errR K m q p δ (O.val.map w.1) w.2 := by
  simp_rw [errS_spl]
  exact (measurable_errS O m q p δ).comp measurable_spl

end fixed

theorem measB_clf {K b N : ℕ} (q p δ : ℝ) : MeasB K b (betaF (clf K N q p δ)) := by
  classical
  intro m
  let D : (Pt K b → Inp N × Bool) × (Inp N × Bool) → (Pt K b → Dat N) × Dat N := fun w => (fun a => (w.1 a).1.2, w.2.1.2)
  have mD : Measurable D := by unfold D; fun_prop
  have T : ∀ md : Bool, Measurable fun w : (Pt K b → Inp N × Bool) × (Inp N × Bool) =>
      errR K md q p δ ((setO K b m).val.map (D w).1) (D w).2 := fun md => (measurable_errR (setO K b m) md q p δ).comp mD
  have mm : Measurable fun w : (Pt K b → Inp N × Bool) × (Inp N × Bool) => w.2.1.1.1 := by fun_prop
  have mu : Measurable fun w : (Pt K b → Inp N × Bool) × (Inp N × Bool) => w.2.1.1.2 := by fun_prop
  have my : Measurable fun w : (Pt K b → Inp N × Bool) × (Inp N × Bool) => w.2.2 := by fun_prop
  have e : ∀ w : (Pt K b → Inp N × Bool) × (Inp N × Bool), ((setO K b m).val.map w.1).map (fun z => z.1.2) = (setO K b m).val.map (D w).1 :=
    fun w => by rw [Multiset.map_map]; rfl
  have E : Measurable fun w : (Pt K b → Inp N × Bool) × (Inp N × Bool) =>
      errR K w.2.1.1.1 q p δ (((setO K b m).val.map w.1).map fun z => z.1.2) w.2.1.2 := by
    have h : (fun w : (Pt K b → Inp N × Bool) × (Inp N × Bool) =>
        errR K w.2.1.1.1 q p δ (((setO K b m).val.map w.1).map fun z => z.1.2) w.2.1.2)
        = fun w => if w.2.1.1.1 = true then errR K true q p δ ((setO K b m).val.map (D w).1) (D w).2
            else errR K false q p δ ((setO K b m).val.map (D w).1) (D w).2 := by
      funext w
      rw [e]
      cases h : w.2.1.1.1
      · rw [ite_eq_right (by simp)]
      · rw [ite_eq_left rfl]
    rw [h]
    exact Measurable.ite (measurableSet_eq_fun mm measurable_const) (T true) (T false)
  have C : Measurable fun w : (Pt K b → Inp N × Bool) × (Inp N × Bool) => clf K N q p δ ((setO K b m).val.map w.1) w.2.1 := by
    unfold clf
    exact Measurable.ite (measurableSet_eq_fun E measurable_const) (Measurable.of_discrete.comp mu) mu
  exact (Measurable.of_discrete (f := fun c : Bool × Bool => xor c.1 c.2)).comp (C.prodMk my)

end PriceOfTable.BW
