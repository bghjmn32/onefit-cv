import Secret.Main
import Secret.Mix
/-! # The law block from its four pieces (linear margin loss) -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open PriceOfTable (TVLe)
open NetPrice (gs dot tvLe_one tvLe_kernel measurable_dot₂)
open scoped ENNReal NNReal

namespace Secret

section
variable {K b d : ℕ}

/-- For the linear margin loss the risk is `⟨u, w⟩`. -/
theorem risk_id (u w : Fin d → ℝ) : risk (fun x => x) u w = dot u w := by
  have h1 : ∀ j : Fin d, Integrable (fun x : Fin d → ℝ => x j) (Measure.pi fun j => gaussianReal (u j) 1) := fun j =>
    integrable_comp_eval (μ := fun j => gaussianReal (u j) 1) (i := j) (f := fun x : ℝ => x)
      ((memLp_id_gaussianReal (μ := u j) (v := 1) 1).integrable (by simp))
  have h2 : ∀ j : Fin d, ∫ x : Fin d → ℝ, x j ∂(Measure.pi fun j => gaussianReal (u j) 1) = u j := fun j => by
    rw [integral_comp_eval (μ := fun j => gaussianReal (u j) 1) (i := j) (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable]
    exact integral_id_gaussianReal
  unfold risk pop
  rw [integral_fun_fst (μ := Measure.pi fun j => gaussianReal (u j) 1) (ν := gs (Fin d)) (fun x : Fin d → ℝ => dot x w)]
  simp only [probReal_univ, one_smul, dot]
  rw [integral_finsetSum _ fun j _ => (h1 j).mul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, h2]

theorem errW_id (u : Fin d → ℝ) (x : Pt K b → Raw d) (W : Fin K → Fin d → ℝ) : errW (fun x => x) u x W = linErr u x W := by
  unfold errW linErr RhatW RbarW
  simp only [risk_id]

theorem Measurable.postv {A : Type*} [MeasurableSpace A] {x : A → Pt K b → Raw d} {g : A → Fin d → ℝ} (hx : Measurable x)
    (hg : Measurable g) : Measurable fun a => postv (x a) (g a) := by
  unfold Secret.postv total
  fun_prop

theorem Measurable.linErr {A : Type*} [MeasurableSpace A] {u : A → Fin d → ℝ} {x : A → Pt K b → Raw d}
    {W : A → Fin K → Fin d → ℝ} (hu : Measurable u) (hx : Measurable x) (hW : Measurable W) :
    Measurable fun a => linErr (u a) (x a) (W a) := by
  simp only [← errW_id]
  exact Measurable.errW measurable_id hu hx hW

theorem measurable_tauOf : Measurable fun W : Fin K → Fin d → ℝ => tauOf W b := by
  unfold tauOf dot
  fun_prop

theorem measurable_tau2 : Measurable fun t : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => tauOf t.2 b := by
  have h1 : Measurable fun t : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => t.2 := measurable_snd
  have h := (measurable_tauOf (K := K) (b := b) (d := d)).comp h1
  exact h

theorem Measurable.wcirc {A : Type*} [MeasurableSpace A] (hard : Bool) (e0 : ℝ) (κ : ℕ) {x : A → Pt K b → Raw d}
    {y : A → Hid K d → ℝ} (hx : Measurable x) (hy : Measurable y) : Measurable fun a => wcirc hard e0 κ (x a) (y a) :=
  Measurable.wvec hard e0 κ (hy.prodMk (Measurable.postv hx measurable_const)) hx

theorem Measurable.fcirc {A : Type*} [MeasurableSpace A] (hard : Bool) (e0 : ℝ) (κ : ℕ) {x : A → Pt K b → Raw d}
    {y : A → Hid K d → ℝ} (hx : Measurable x) (hy : Measurable y) : Measurable fun a => fcirc hard e0 κ (x a) (y a) := by
  unfold Secret.fcirc
  refine (Measurable.linErr (measurable_meanOf.comp (Measurable.postv hx measurable_const)) hx (Measurable.wcirc hard e0 κ hx hy)).sub ?_
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun k _ => Measurable.const_mul ?_ _) _
  exact measurable_dot₂ (measurable_sig.comp hy) ((measurable_avec k).comp hx)

instance : IsProbabilityMeasure (dataLaw K b d) := by
  unfold dataLaw
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.shift measurable_fst measurable_snd).aemeasurable).2 inferInstance

/-- Table and error as a function of (raw data, (hidden constants, posterior noise)). -/
noncomputable def postMap (hard : Bool) (e0 : ℝ) (κ : ℕ) (q : (Pt K b → Raw d) × ((Hid K d → ℝ) × (Fin d → ℝ))) :
    ((Pt K b → Raw d) × (Fin K → Fin d → ℝ)) × ℝ :=
  ((q.1, wvec hard e0 κ (q.2.1, postv q.1 q.2.2) q.1), linErr (meanOf (postv q.1 q.2.2)) q.1 (wvec hard e0 κ (q.2.1, postv q.1 q.2.2) q.1))

theorem measurable_postMap (hard : Bool) (e0 : ℝ) (κ : ℕ) : Measurable (postMap (K := K) (b := b) (d := d) hard e0 κ) := by
  have h1 : Measurable fun q : (Pt K b → Raw d) × ((Hid K d → ℝ) × (Fin d → ℝ)) => postv q.1 q.2.2 :=
    Measurable.postv measurable_fst (measurable_snd.comp measurable_snd)
  have h2 : Measurable fun q : (Pt K b → Raw d) × ((Hid K d → ℝ) × (Fin d → ℝ)) => wvec hard e0 κ (q.2.1, postv q.1 q.2.2) q.1 :=
    Measurable.wvec hard e0 κ ((measurable_fst.comp measurable_snd).prodMk h1) measurable_fst
  exact (measurable_fst.prodMk h2).prodMk (Measurable.linErr (measurable_meanOf.comp h1) measurable_fst h2)

/-- The joint law, seen from the raw data. -/
theorem jointLaw_eq (hconj : ((gs (Fin d)).prod (sampleLaw K b (pop 0))).map (fun q => (shift q.1 q.2, q.1))
      = ((dataLaw K b d).prod (gs (Fin d))).map fun q => (q.1, postv q.1 q.2)) (hard : Bool) (e0 : ℝ) (κ : ℕ) :
    jointLaw (fun x => x) hard e0 κ K b d = ((dataLaw K b d).prod ((gs (Hid K d)).prod (gs (Fin d)))).map (postMap hard e0 κ) := by
  let Ψ : (Hid K d → ℝ) × ((Pt K b → Raw d) × (Fin d → ℝ)) → ((Pt K b → Raw d) × (Fin K → Fin d → ℝ)) × ℝ :=
    fun q => ((q.2.1, wvec hard e0 κ (q.1, q.2.2) q.2.1), linErr (meanOf q.2.2) q.2.1 (wvec hard e0 κ (q.1, q.2.2) q.2.1))
  have hΨ : Measurable Ψ := by
    have h1 : Measurable fun q : (Hid K d → ℝ) × ((Pt K b → Raw d) × (Fin d → ℝ)) => q.2.1 := measurable_fst.comp measurable_snd
    have h2 : Measurable fun q : (Hid K d → ℝ) × ((Pt K b → Raw d) × (Fin d → ℝ)) => wvec hard e0 κ (q.1, q.2.2) q.2.1 :=
      Measurable.wvec hard e0 κ (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) h1
    exact (h1.prodMk h2).prodMk (Measurable.linErr (measurable_meanOf.comp (measurable_snd.comp measurable_snd)) h1 h2)
  have m1 : Measurable fun q : (Fin d → ℝ) × (Pt K b → Raw d) => (shift q.1 q.2, q.1) :=
    (Measurable.shift measurable_fst measurable_snd).prodMk measurable_fst
  have m2 : Measurable fun q : (Pt K b → Raw d) × (Fin d → ℝ) => (q.1, postv q.1 q.2) :=
    measurable_fst.prodMk (Measurable.postv measurable_fst measurable_snd)
  have a1 : (((gs (Hid K d)).prod (gs (Fin d))).prod (sampleLaw K b (pop (0 : Fin d → ℝ)))).map MeasurableEquiv.prodAssoc
      = (gs (Hid K d)).prod ((gs (Fin d)).prod (sampleLaw K b (pop 0))) := (measurePreserving_prodAssoc _ _ _).map_eq
  have e1 : jointLaw (fun x => x) hard e0 κ K b d
      = ((gs (Hid K d)).prod (((gs (Fin d)).prod (sampleLaw K b (pop (0 : Fin d → ℝ)))).map fun q => (shift q.1 q.2, q.1))).map Ψ := by
    have h3 := Measure.map_prod_map (gs (Hid K d)) ((gs (Fin d)).prod (sampleLaw K b (pop (0 : Fin d → ℝ)))) measurable_id m1
    rw [Measure.map_id] at h3
    rw [h3, Measure.map_map hΨ (measurable_id.prodMap m1), ← a1,
      Measure.map_map (hΨ.comp (measurable_id.prodMap m1)) MeasurableEquiv.prodAssoc.measurable]
    unfold jointLaw prior
    simp only [errW_id]
    rfl
  have h4 := Measure.map_prod_map (gs (Hid K d)) ((dataLaw K b d).prod (gs (Fin d))) measurable_id m2
  rw [Measure.map_id] at h4
  rw [e1, hconj, h4, Measure.map_map hΨ (measurable_id.prodMap m2)]
  -- move the raw data to the front
  have b1 : ((dataLaw K b d).prod ((gs (Hid K d)).prod (gs (Fin d)))).map (fun q => (q.2.1, (q.1, q.2.2)))
      = (gs (Hid K d)).prod ((dataLaw K b d).prod (gs (Fin d))) := by
    have c1 : ((dataLaw K b d).prod ((gs (Hid K d)).prod (gs (Fin d)))).map MeasurableEquiv.prodAssoc.symm
        = ((dataLaw K b d).prod (gs (Hid K d))).prod (gs (Fin d)) := (measurePreserving_prodAssoc _ _ _).symm.map_eq
    have c2 := Measure.map_prod_map ((dataLaw K b d).prod (gs (Hid K d))) (gs (Fin d)) measurable_swap measurable_id
    rw [Measure.map_id, Measure.prod_swap] at c2
    have c3 : (((gs (Hid K d)).prod (dataLaw K b d)).prod (gs (Fin d))).map MeasurableEquiv.prodAssoc
        = (gs (Hid K d)).prod ((dataLaw K b d).prod (gs (Fin d))) := (measurePreserving_prodAssoc _ _ _).map_eq
    rw [← c3, c2, ← c1, Measure.map_map (measurable_swap.prodMap measurable_id) MeasurableEquiv.prodAssoc.symm.measurable,
      Measure.map_map MeasurableEquiv.prodAssoc.measurable ((measurable_swap.prodMap measurable_id).comp MeasurableEquiv.prodAssoc.symm.measurable)]
    rfl
  rw [← b1, Measure.map_map (hΨ.comp (measurable_id.prodMap m2)) (by fun_prop)]
  rfl

/-- Table and error of the reference law as a function of (raw data, (hidden constants, (error,
extra noise))). -/
noncomputable def refMap (e0 : ℝ) (κ : ℕ) (q : (Pt K b → Raw d) × ((Hid K d → ℝ) × (ℝ × ℝ))) :
    ((Pt K b → Raw d) × (Fin K → Fin d → ℝ)) × ℝ :=
  ((q.1, wcirc false e0 κ q.1 q.2.1), q.2.2.1 + tauOf (wcirc false e0 κ q.1 q.2.1) b * q.2.2.2)

theorem measurable_refMap (e0 : ℝ) (κ : ℕ) : Measurable (refMap (K := K) (b := b) (d := d) e0 κ) := by
  have h2 : Measurable fun q : (Pt K b → Raw d) × ((Hid K d → ℝ) × (ℝ × ℝ)) => wcirc false e0 κ q.1 q.2.1 :=
    Measurable.wcirc false e0 κ measurable_fst (measurable_fst.comp measurable_snd)
  have h3 : Measurable fun q : (Pt K b → Raw d) × ((Hid K d → ℝ) × (ℝ × ℝ)) => tauOf (wcirc false e0 κ q.1 q.2.1) b := by
    have h := (measurable_tauOf (K := K) (b := b) (d := d)).comp h2
    exact h
  have h4 : Measurable fun q : (Pt K b → Raw d) × ((Hid K d → ℝ) × (ℝ × ℝ)) => q.2.2.1 := by fun_prop
  have h5 : Measurable fun q : (Pt K b → Raw d) × ((Hid K d → ℝ) × (ℝ × ℝ)) => q.2.2.2 := by fun_prop
  exact (measurable_fst.prodMk h2).prodMk (h4.add (h3.mul h5))

/-- Law of (raw data, output weights) on the easy family with the unknown mean replaced by its
posterior mean. -/
noncomputable def tableHat (e0 : ℝ) (κ K b d : ℕ) : Measure ((Pt K b → Raw d) × (Fin K → Fin d → ℝ)) :=
  ((dataLaw K b d).prod (gs (Hid K d))).map fun q => (q.1, wcirc false e0 κ q.1 q.2)

theorem measurable_tableHat (e0 : ℝ) (κ : ℕ) :
    Measurable fun q : (Pt K b → Raw d) × (Hid K d → ℝ) => (q.1, wcirc false e0 κ q.1 q.2) :=
  measurable_fst.prodMk (Measurable.wcirc false e0 κ measurable_fst measurable_snd)

/-- The reference law of `LawBlock` written with `refMap`. -/
theorem spread_tableHat (e0 : ℝ) (κ : ℕ) (v : ℝ≥0) :
    spread (fun t : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => tauOf t.2 b) v (tableHat e0 κ K b d)
      = ((dataLaw K b d).prod ((gs (Hid K d)).prod ((gaussianReal 0 v).prod (gaussianReal 0 1)))).map (refMap e0 κ) := by
  have mt := measurable_tau2 (K := K) (b := b) (d := d)
  have h1 := Measure.map_prod_map ((dataLaw K b d).prod (gs (Hid K d))) ((gaussianReal 0 v).prod (gaussianReal 0 1))
    (measurable_tableHat e0 κ) measurable_id
  rw [Measure.map_id] at h1
  have h2 : (((dataLaw K b d).prod (gs (Hid K d))).prod ((gaussianReal 0 v).prod (gaussianReal 0 1))).map MeasurableEquiv.prodAssoc
      = (dataLaw K b d).prod ((gs (Hid K d)).prod ((gaussianReal 0 v).prod (gaussianReal 0 1))) := (measurePreserving_prodAssoc _ _ _).map_eq
  unfold spread tableHat
  rw [h1, Measure.map_map (measurable_spreadMap mt) ((measurable_tableHat e0 κ).prodMap measurable_id), ← h2,
    Measure.map_map (measurable_refMap e0 κ) MeasurableEquiv.prodAssoc.measurable]
  rfl

/-- One raw-data point: the law of (weights, error) on the hard family against the reference. -/
theorem fibre_hard {e0 : ℝ} {κ : ℕ} {v : ℝ≥0} {x : Pt K b → Raw d} {r : ℝ}
    (hP : TVLe (condLaw true e0 κ x) (((hatLaw true e0 κ x).prod (gaussianReal 0 1)).map fun q => (q.1.1, q.1.2 + tauOf q.1.1 b * q.2)) r)
    (hC : TVLe (hatLaw true e0 κ x) ((hatLaw false e0 κ x).fst.prod (gaussianReal 0 v)) r) :
    TVLe (((gs (Hid K d)).prod (gs (Fin d))).map fun q => postMap true e0 κ (x, q))
      (((gs (Hid K d)).prod ((gaussianReal 0 v).prod (gaussianReal 0 1))).map fun q => refMap e0 κ (x, q)) (2 * r) := by
  have mc : ∀ hard : Bool, Measurable fun y : Hid K d → ℝ => (wcirc hard e0 κ x y, fcirc hard e0 κ x y) := fun hard =>
    (Measurable.wcirc hard e0 κ measurable_const measurable_id).prodMk (Measurable.fcirc hard e0 κ measurable_const measurable_id)
  have i1 : ∀ hard : Bool, IsProbabilityMeasure (hatLaw hard e0 κ x) := fun hard =>
    (Measure.isProbabilityMeasure_map_iff (mc hard).aemeasurable).2 inferInstance
  have mA : Measurable fun q : ((Fin K → Fin d → ℝ) × ℝ) × ℝ => (q.1.1, q.1.2 + tauOf q.1.1 b * q.2) := by
    have h : Measurable fun q : ((Fin K → Fin d → ℝ) × ℝ) × ℝ => tauOf q.1.1 b := by
      have h' := (measurable_tauOf (K := K) (b := b) (d := d)).comp
        (measurable_fst.comp measurable_fst : Measurable fun q : ((Fin K → Fin d → ℝ) × ℝ) × ℝ => q.1.1)
      exact h'
    fun_prop
  have mB : Measurable fun q : (Fin K → Fin d → ℝ) × ℝ => ((x, q.1), q.2) := by fun_prop
  have h1 := (hP.trans ((hC.prod_right (gaussianReal 0 1)).map mA)).map mB
  have mp : Measurable fun q : (Hid K d → ℝ) × (Fin d → ℝ) => (wvec true e0 κ (q.1, postv x q.2) x,
      linErr (meanOf (postv x q.2)) x (wvec true e0 κ (q.1, postv x q.2) x)) := by
    have h2 : Measurable fun q : (Hid K d → ℝ) × (Fin d → ℝ) => postv x q.2 := Measurable.postv measurable_const measurable_snd
    have h3 : Measurable fun q : (Hid K d → ℝ) × (Fin d → ℝ) => wvec true e0 κ (q.1, postv x q.2) x :=
      Measurable.wvec true e0 κ (measurable_fst.prodMk h2) measurable_const
    exact h3.prodMk (Measurable.linErr (measurable_meanOf.comp h2) measurable_const h3)
  have e1 : (condLaw true e0 κ x).map (fun q => ((x, q.1), q.2))
      = ((gs (Hid K d)).prod (gs (Fin d))).map fun q => postMap true e0 κ (x, q) := by
    unfold condLaw
    rw [Measure.map_map mB mp]
    rfl
  have e2 : (hatLaw false e0 κ x).fst = (gs (Hid K d)).map (wcirc false e0 κ x) := by
    unfold hatLaw Measure.fst
    rw [Measure.map_map measurable_fst (mc false)]
    rfl
  have mw : Measurable (wcirc false e0 κ x) := Measurable.wcirc false e0 κ measurable_const measurable_id
  have e3 : ((((hatLaw false e0 κ x).fst.prod (gaussianReal 0 v)).prod (gaussianReal 0 1)).map
      fun q => (q.1.1, q.1.2 + tauOf q.1.1 b * q.2)).map (fun q => ((x, q.1), q.2))
      = ((gs (Hid K d)).prod ((gaussianReal 0 v).prod (gaussianReal 0 1))).map fun q => refMap e0 κ (x, q) := by
    have a1 := Measure.map_prod_map (gs (Hid K d)) (gaussianReal 0 v) mw measurable_id
    rw [Measure.map_id] at a1
    have a2 := Measure.map_prod_map ((gs (Hid K d)).prod (gaussianReal 0 v)) (gaussianReal 0 1) (mw.prodMap measurable_id) measurable_id
    rw [Measure.map_id] at a2
    have a3 : (((gs (Hid K d)).prod (gaussianReal 0 v)).prod (gaussianReal 0 1)).map MeasurableEquiv.prodAssoc
        = (gs (Hid K d)).prod ((gaussianReal 0 v).prod (gaussianReal 0 1)) := (measurePreserving_prodAssoc _ _ _).map_eq
    have mr : Measurable fun q : (Hid K d → ℝ) × (ℝ × ℝ) => refMap (K := K) (b := b) e0 κ (x, q) :=
      (measurable_refMap e0 κ).comp measurable_prodMk_left
    rw [e2, a1, a2, Measure.map_map mA ((mw.prodMap measurable_id).prodMap measurable_id),
      Measure.map_map mB (mA.comp ((mw.prodMap measurable_id).prodMap measurable_id)), ← a3,
      Measure.map_map mr MeasurableEquiv.prodAssoc.measurable]
    rfl
  rw [e1, e3] at h1
  exact h1.mono (by linarith)

/-- One raw-data point: the law of the weights on the easy family. -/
theorem fibre_easy {e0 : ℝ} {κ : ℕ} {x : Pt K b → Raw d} {r : ℝ}
    (hP : TVLe (condLaw false e0 κ x) (((hatLaw false e0 κ x).prod (gaussianReal 0 1)).map fun q => (q.1.1, q.1.2 + tauOf q.1.1 b * q.2)) r) :
    TVLe (((gs (Hid K d)).prod (gs (Fin d))).map fun q => (postMap false e0 κ (x, q)).1)
      ((gs (Hid K d)).map fun y => (x, wcirc false e0 κ x y)) r := by
  have mc : Measurable fun y : Hid K d → ℝ => (wcirc false e0 κ x y, fcirc false e0 κ x y) :=
    (Measurable.wcirc false e0 κ measurable_const measurable_id).prodMk (Measurable.fcirc false e0 κ measurable_const measurable_id)
  have i1 : IsProbabilityMeasure (hatLaw false e0 κ x) := (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  have mA : Measurable fun q : ((Fin K → Fin d → ℝ) × ℝ) × ℝ => (q.1.1, q.1.2 + tauOf q.1.1 b * q.2) := by
    have h : Measurable fun q : ((Fin K → Fin d → ℝ) × ℝ) × ℝ => tauOf q.1.1 b := by
      have h' := (measurable_tauOf (K := K) (b := b) (d := d)).comp
        (measurable_fst.comp measurable_fst : Measurable fun q : ((Fin K → Fin d → ℝ) × ℝ) × ℝ => q.1.1)
      exact h'
    fun_prop
  have mB : Measurable fun q : (Fin K → Fin d → ℝ) × ℝ => (x, q.1) := by fun_prop
  have h1 := hP.map mB
  have mp : Measurable fun q : (Hid K d → ℝ) × (Fin d → ℝ) => (wvec false e0 κ (q.1, postv x q.2) x,
      linErr (meanOf (postv x q.2)) x (wvec false e0 κ (q.1, postv x q.2) x)) := by
    have h2 : Measurable fun q : (Hid K d → ℝ) × (Fin d → ℝ) => postv x q.2 := Measurable.postv measurable_const measurable_snd
    have h3 : Measurable fun q : (Hid K d → ℝ) × (Fin d → ℝ) => wvec false e0 κ (q.1, postv x q.2) x :=
      Measurable.wvec false e0 κ (measurable_fst.prodMk h2) measurable_const
    exact h3.prodMk (Measurable.linErr (measurable_meanOf.comp h2) measurable_const h3)
  have e1 : (condLaw false e0 κ x).map (fun q => (x, q.1))
      = ((gs (Hid K d)).prod (gs (Fin d))).map fun q => (postMap false e0 κ (x, q)).1 := by
    unfold condLaw
    rw [Measure.map_map mB mp]
    rfl
  have e2 : (((hatLaw false e0 κ x).prod (gaussianReal 0 1)).map fun q => (q.1.1, q.1.2 + tauOf q.1.1 b * q.2)).map (fun q => (x, q.1))
      = (gs (Hid K d)).map fun y => (x, wcirc false e0 κ x y) := by
    have a1 : ((hatLaw false e0 κ x).prod (gaussianReal 0 1)).map Prod.fst = hatLaw false e0 κ x := Measure.fst_prod
    have m3 : Measurable fun q : (Fin K → Fin d → ℝ) × ℝ => (x, q.1) := by fun_prop
    have a2 : (hatLaw false e0 κ x).map (fun q => (x, q.1)) = (gs (Hid K d)).map fun y => (x, wcirc false e0 κ x y) := by
      unfold hatLaw
      rw [Measure.map_map m3 mc]
      rfl
    rw [← a2]
    conv_rhs => rw [← a1]
    rw [Measure.map_map mB mA, Measure.map_map m3 measurable_fst]
    rfl
  rw [e1, e2] at h1
  exact h1

end

/-- **The law block for the linear margin loss from its four pieces.** -/
theorem lawBlock_id (hJ : ConjBlock) (hP : PosteriorBlock) (hC : CovBlock) (hR : RawBlock) : LawBlock fun _ x => x := by
  intro K hK ρ hρ
  obtain ⟨R, hR0, H1⟩ := hR K hK (ρ / 5) (by linarith)
  refine ((H1.and ((hP K hK R hR0 (ρ / 5) (by linarith)).and (hC K hK R hR0 (ρ / 5) (by linarith)))).and
    (Ev.of_forall (P := fun _ κ b => 1 ≤ κ ∧ 2 ≤ b) fun e κ b _ _ h1 h2 => ⟨h1, h2⟩)).mono ?_
  rintro e0 κ b ⟨⟨hraw, hpost, hcov⟩, hκ, hb⟩
  have hd : 1 ≤ dim K b κ := by
    unfold dim
    exact Nat.mul_pos hκ (Nat.mul_pos (by omega) (by omega))
  have hconj := hJ K b _ hd
  generalize dim K b κ = d at *
  refine ⟨fun t => tauOf t.2 b, measurable_tau2, ?_⟩
  obtain ⟨G, mG, hG, HG⟩ : ∃ G : Set (Pt K b → Raw d), MeasurableSet G ∧ (dataLaw K b d).real Gᶜ ≤ ρ / 5 ∧ ∀ x ∈ G, RawGood R κ x := by
    refine ⟨(toMeasurable (dataLaw K b d) {x | ¬ RawGood R κ x})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun x hx => ?_⟩
    · rw [compl_compl, measureReal_def, measure_toMeasurable, ← measureReal_def]; exact hraw
    · by_contra h
      exact hx (subset_toMeasurable _ _ h)
  have hρ5 : 0 ≤ ρ / 5 := by linarith
  have s1 : TVLe (jointLaw (fun x => x) true e0 κ K b d)
      (spread (fun t : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => tauOf t.2 b) (vRef K e0) (tableHat e0 κ K b d)) (2 * (ρ / 5) + ρ / 5) := by
    rw [jointLaw_eq hconj, spread_tableHat]
    exact tvLe_mix _ _ _ (measurable_postMap true e0 κ) (measurable_refMap e0 κ) mG (by linarith) hG
      fun x hx => fibre_hard (hpost x (HG x hx) true) (hcov x (HG x hx))
  have s2 : TVLe (jointLaw (fun x => x) false e0 κ K b d).fst (tableHat e0 κ K b d) (ρ / 5 + ρ / 5) := by
    rw [jointLaw_eq hconj]
    unfold Measure.fst tableHat
    rw [Measure.map_map measurable_fst (measurable_postMap false e0 κ)]
    exact tvLe_mix _ _ _ (measurable_fst.comp (measurable_postMap false e0 κ)) (measurable_tableHat e0 κ) mG hρ5 hG
      fun x hx => fibre_easy (hpost x (HG x hx) false)
  have mt := measurable_tau2 (K := K) (b := b) (d := d)
  have i1 : IsProbabilityMeasure (jointLaw (fun x => x) false e0 κ K b d).fst := by
    rw [jointLaw_eq hconj]
    have := (Measure.isProbabilityMeasure_map_iff (μ := (dataLaw K b d).prod ((gs (Hid K d)).prod (gs (Fin d))))
      (measurable_postMap (K := K) (b := b) (d := d) false e0 κ).aemeasurable).2 inferInstance
    infer_instance
  have i2 : IsProbabilityMeasure (tableHat e0 κ K b d) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_tableHat e0 κ).aemeasurable).2 inferInstance
  have s3 : TVLe (spread (fun t : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => tauOf t.2 b) (vRef K e0) (tableHat e0 κ K b d))
      (spread (fun t : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) => tauOf t.2 b) (vRef K e0) (jointLaw (fun x => x) false e0 κ K b d).fst)
      (ρ / 5 + ρ / 5) := (s2.symm.prod_right _).map (measurable_spreadMap mt)
  exact (s1.trans s3).mono (by linarith)

/-- **The theorem for the linear margin loss from the pieces.** -/
theorem statement_id (hR : RecordBlock fun _ x => x) (hJ : ConjBlock) (hP : PosteriorBlock) (hV : CovBlock) (hW : RawBlock)
    (hM : MomentBlock fun _ x => x) (hN : NormBlock) (hC : ClassBlock fun _ x => x) (hO : ReadoutBlock fun _ x => x) :
    Statement fun _ x => x :=
  statement_of_blocks (fun _ => measurable_id) hR (lawBlock_id hJ hP hV hW) hM hN hC hO

end Secret
