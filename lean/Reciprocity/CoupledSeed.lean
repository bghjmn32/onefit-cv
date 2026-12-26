import Reciprocity.RowReadings
/-! # Random maps with the same law

A fit is a random map: with the randomness `u` it sends the rows at the `m` places of its training list and a new row to a loss. Several fits
are several maps on one probability space, with no condition on how they depend on each other. If the maps have the same law, and this law
does not change when the places are permuted, then the second moment of the mean centred loss given some of the training rows is the same
function of the number of these rows for all fits (`exists_common_curve`). The centred loss is replaced by the difference of the losses at
two new rows, so that only the joint law of four values of the map is used. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (put avgOver diag Free Pt dataLaw)

namespace Reciprocity

section Def
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {m : ℕ}

/-- The random map is measurable and square integrable at `m` training rows and a new row. -/
structure MapL2 (f : Ω → (Fin m → Z) → Z → ℝ) (P : Measure Z) (ν : Measure Ω) : Prop where
  meas : Measurable fun q : Ω × (Fin m → Z) × Z => f q.1 q.2.1 q.2.2
  sq : MemLp (fun q : Ω × (Fin m → Z) × Z => f q.1 q.2.1 q.2.2) 2 (ν.prod ((Measure.pi fun _ : Fin m => P).prod P))

/-- After any permutation of the training places the first random map has the law of the second. -/
def SameLaw (f g : Ω → (Fin m → Z) → Z → ℝ) (ν : Measure Ω) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), IdentDistrib (fun u (q : (Fin m → Z) × Z) => f u (q.1 ∘ σ) q.2) (fun u (q : (Fin m → Z) × Z) => g u q.1 q.2) ν ν

/-- The centred loss, at a fresh row, of the model that has the rows `x (o 0), …, x (o (m - 1))` at its places. -/
noncomputable def cen {ι : Type*} (f : Ω → (Fin m → Z) → Z → ℝ) (P : Measure Z) (o : Fin m → ι) (q : (ι → Z) × (Ω × Z)) : ℝ :=
  f q.2.1 (q.1 ∘ o) q.2.2 - ∫ ζ, f q.2.1 (q.1 ∘ o) ζ ∂P

/-- The mean over the randomness of a product of differences: two training lists, two new rows. -/
noncomputable def gam (f : Ω → (Fin m → Z) → Z → ℝ) (ν : Measure Ω) (s s' : Fin m → Z) (z : Z × Z) : ℝ :=
  ∫ u, (f u s z.1 - f u s z.2) * (f u s' z.1 - f u s' z.2) ∂ν

omit [MeasurableSpace Z] in
lemma SameLaw.gam_eq {f g : Ω → (Fin m → Z) → Z → ℝ} {ν : Measure Ω} (h : SameLaw f g ν) (σ : Equiv.Perm (Fin m)) (s s' : Fin m → Z)
    (z : Z × Z) : gam f ν (s ∘ σ) (s' ∘ σ) z = gam g ν s s' z := by
  have M : Measurable fun φ : (Fin m → Z) × Z → ℝ => (φ (s, z.1) - φ (s, z.2)) * (φ (s', z.1) - φ (s', z.2)) := by
    have a : ∀ q, Measurable fun φ : (Fin m → Z) × Z → ℝ => φ q := fun q => measurable_pi_apply q
    exact ((a (s, z.1)).sub (a (s, z.2))).mul ((a (s', z.1)).sub (a (s', z.2)))
  exact ((h σ).comp M).integral_eq

end Def

section Place
variable {Z Ω ι : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype ι] {m : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {f : Ω → (Fin m → Z) → Z → ℝ} {o : Fin m → ι}

lemma mp_place (ho : Function.Injective o) : MeasurePreserving (fun q : (ι → Z) × (Ω × Z) => (q.2.1, (q.1 ∘ o, q.2.2)))
    ((Measure.pi fun _ : ι => P).prod (ν.prod P)) (ν.prod ((Measure.pi fun _ : Fin m => P).prod P)) :=
  (mp_left_comm (Measure.pi fun _ : Fin m => P) ν P).comp ((PriceOfTable.mp_comp_inj P ho).prod (MeasurePreserving.id (ν.prod P)))

lemma MapL2.raw (h : MapL2 f P ν) (ho : Function.Injective o) : Measurable (fun q : (ι → Z) × (Ω × Z) => f q.2.1 (q.1 ∘ o) q.2.2) ∧
    MemLp (fun q : (ι → Z) × (Ω × Z) => f q.2.1 (q.1 ∘ o) q.2.2) 2 ((Measure.pi fun _ : ι => P).prod (ν.prod P)) :=
  ⟨h.meas.comp (mp_place (P := P) (ν := ν) ho).measurable, h.sq.comp_measurePreserving (mp_place ho)⟩

lemma MapL2.risk (h : MapL2 f P ν) (ho : Function.Injective o) : Measurable (fun q : (ι → Z) × Ω => ∫ ζ, f q.2 (q.1 ∘ o) ζ ∂P) ∧
    MemLp (fun q : (ι → Z) × Ω => ∫ ζ, f q.2 (q.1 ∘ o) ζ ∂P) 2 ((Measure.pi fun _ : ι => P).prod ν) := by
  have a := Ladder.mp_assoc (Measure.pi fun _ : ι => P) ν P
  have M : Measurable fun q : ((ι → Z) × Ω) × Z => f q.1.2 (q.1.1 ∘ o) q.2 := (h.raw ho).1.comp a.measurable
  exact ⟨(M.stronglyMeasurable.integral_prod_right' (ν := P)).measurable,
    Ladder.memLp_integral_right M ((h.raw ho).2.comp_measurePreserving a)⟩

lemma MapL2.cen (h : MapL2 f P ν) (ho : Function.Injective o) : Measurable (Reciprocity.cen f P o) ∧
    MemLp (Reciprocity.cen f P o) 2 ((Measure.pi fun _ : ι => P).prod (ν.prod P)) := by
  have a := Ladder.mp_assoc' (Measure.pi fun _ : ι => P) ν P
  exact ⟨(h.raw ho).1.sub (((h.risk (P := P) (ν := ν) ho).1.comp measurable_fst).comp a.measurable),
    (h.raw ho).2.sub (((h.risk ho).2.comp_measurePreserving measurePreserving_fst).comp_measurePreserving a)⟩

omit [MeasurableSpace Ω] [Fintype ι] in
lemma cen_mean (x : ι → Z) (u : Ω) : ∫ z, cen f P o (x, (u, z)) ∂P = 0 := PriceOfTable.integral_center _

omit [Fintype ι] in
lemma ord_mem [DecidableEq ι] {S : Finset ι} (ho : univ.image o = S) (j : Fin m) : o j ∈ S := by
  rw [← ho]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

omit [Fintype ι] in
/-- A list of the rows `S`, without repetition. -/
lemma ord_inj [DecidableEq ι] {S : Finset ι} (hS : S.card = m) (ho : univ.image o = S) : Function.Injective o := fun i j h =>
  Finset.card_image_iff.1 (show (univ.image o).card = (univ : Finset (Fin m)).card by rw [ho, hS, Finset.card_univ, Fintype.card_fin])
    (by simp) (by simp) h

end Place

section TwoRows
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {F : (Pt K b → Z) × (Ω × Z) → ℝ}

/-- The difference of the values at two new rows. -/
def twoRows (F : (Pt K b → Z) × (Ω × Z) → ℝ) (q : (Pt K b → Z) × (Ω × (Z × Z))) : ℝ :=
  F (q.1, (q.2.1, q.2.2.1)) - F (q.1, (q.2.1, q.2.2.2))

lemma mp_new₁ : MeasurePreserving (fun q : (Pt K b → Z) × (Ω × (Z × Z)) => (q.1, (q.2.1, q.2.2.1)))
    ((dataLaw K b P).prod (ν.prod (P.prod P))) ((dataLaw K b P).prod (ν.prod P)) :=
  (MeasurePreserving.id _).prod ((MeasurePreserving.id ν).prod measurePreserving_fst)

lemma mp_new₂ : MeasurePreserving (fun q : (Pt K b → Z) × (Ω × (Z × Z)) => (q.1, (q.2.1, q.2.2.2)))
    ((dataLaw K b P).prod (ν.prod (P.prod P))) ((dataLaw K b P).prod (ν.prod P)) :=
  (MeasurePreserving.id _).prod ((MeasurePreserving.id ν).prod measurePreserving_snd)

/-- For a function with mean zero over the new row, the difference at two new rows has twice the second moment, also after averaging. -/
theorem avg2_twoRows (h : L2 P (ν.prod P) F) (h0 : ∀ x u, ∫ z, F (x, (u, z)) ∂P = 0) (A : Finset (Pt K b)) :
    L2 P (ν.prod (P.prod P)) (twoRows F) ∧ avg2 P (ν.prod (P.prod P)) A (twoRows F) = 2 * avg2 P (ν.prod P) A F := by
  have p₁ := mp_new₁ (K := K) (b := b) (P := P) (ν := ν)
  have p₂ := mp_new₂ (K := K) (b := b) (P := P) (ν := ν)
  have h₁ : L2 P (ν.prod (P.prod P)) fun q : (Pt K b → Z) × (Ω × (Z × Z)) => F (q.1, (q.2.1, q.2.2.1)) :=
    ⟨h.meas.comp p₁.measurable, h.sq.comp_measurePreserving p₁⟩
  have h₂ : L2 P (ν.prod (P.prod P)) fun q : (Pt K b → Z) × (Ω × (Z × Z)) => F (q.1, (q.2.1, q.2.2.2)) :=
    ⟨h.meas.comp p₂.measurable, h.sq.comp_measurePreserving p₂⟩
  refine ⟨h₁.sub h₂, ?_⟩
  have C := h.avg A
  have c₁ : L2 P (ν.prod (P.prod P)) fun q : (Pt K b → Z) × (Ω × (Z × Z)) => avgOver P A F (q.1, (q.2.1, q.2.2.1)) := h₁.avg A
  have c₂ : L2 P (ν.prod (P.prod P)) fun q : (Pt K b → Z) × (Ω × (Z × Z)) => avgOver P A F (q.1, (q.2.1, q.2.2.2)) := h₂.avg A
  -- the average of the difference
  have i₁ := ((Ladder.mp_putR P (ν.prod (P.prod P)) A).integrable_comp_of_integrable (h₁.sq.integrable one_le_two)).prod_right_ae
  have i₂ := ((Ladder.mp_putR P (ν.prod (P.prod P)) A).integrable_comp_of_integrable (h₂.sq.integrable one_le_two)).prod_right_ae
  have e : avg2 P (ν.prod (P.prod P)) A (twoRows F) = ∫ q : (Pt K b → Z) × (Ω × (Z × Z)),
      (avgOver P A F (q.1, (q.2.1, q.2.2.1)) ^ 2 + avgOver P A F (q.1, (q.2.1, q.2.2.2)) ^ 2
        + (-2) * (avgOver P A F (q.1, (q.2.1, q.2.2.1)) * avgOver P A F (q.1, (q.2.1, q.2.2.2)))) ∂(dataLaw K b P).prod (ν.prod (P.prod P)) := by
    refine integral_congr_ae ?_
    filter_upwards [i₁, i₂] with q q₁ q₂
    have : avgOver P A (twoRows F) q = avgOver P A F (q.1, (q.2.1, q.2.2.1)) - avgOver P A F (q.1, (q.2.1, q.2.2.2)) := integral_sub q₁ q₂
    show avgOver P A (twoRows F) q ^ 2 = _
    rw [this]; ring
  -- the two new rows are independent and `F` has mean zero over a new row
  have θ : MeasurePreserving (fun q : (((Pt K b → Z) × Ω) × Z) × Z => (q.1.1.1, (q.1.1.2, (q.2, q.1.2))))
      ((((dataLaw K b P).prod ν).prod P).prod P) ((dataLaw K b P).prod (ν.prod (P.prod P))) :=
    ((measurePreserving_prodAssoc (dataLaw K b P) ν (P.prod P)).comp
      ((MeasurePreserving.id ((dataLaw K b P).prod ν)).prod (Measure.measurePreserving_swap (μ := P) (ν := P)))).comp
      (measurePreserving_prodAssoc ((dataLaw K b P).prod ν) P P)
  have z : ∫ q : (Pt K b → Z) × (Ω × (Z × Z)), avgOver P A F (q.1, (q.2.1, q.2.2.1)) * avgOver P A F (q.1, (q.2.1, q.2.2.2))
      ∂(dataLaw K b P).prod (ν.prod (P.prod P)) = 0 := by
    have s := avg_adj h₁ c₂ (ignores_avg A fun q : (Pt K b → Z) × (Ω × (Z × Z)) => F (q.1, (q.2.1, q.2.2.2)))
    have i := h₁.mul c₂
    refine s.symm.trans ?_
    rw [← Ladder.mp_integral θ i.aestronglyMeasurable]
    refine (integral_prod _ (θ.integrable_comp_of_integrable i)).trans (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_))
    show ∫ y, F (q.1.1, (q.1.2, y)) * avgOver P A F (q.1.1, (q.1.2, q.2)) ∂P = 0
    rw [integral_mul_const, h0, zero_mul]
  rw [e, Ladder.integral_comb3 c₁.sq.integrable_sq c₂.sq.integrable_sq ((c₁.mul c₂).const_mul _), integral_const_mul, z]
  have e₁ := Ladder.mp_integral p₁ C.sq.integrable_sq.aestronglyMeasurable
  have e₂ := Ladder.mp_integral p₂ C.sq.integrable_sq.aestronglyMeasurable
  unfold avg2
  rw [e₁, e₂]; ring

/-- The second moment of an average as a mean over two independent copies, with the randomness integrated first. -/
theorem avg2_two_copies {Y : Type*} [MeasurableSpace Y] {τ : Measure Y} [IsProbabilityMeasure τ] {G : (Pt K b → Z) × (Ω × Y) → ℝ}
    (h : L2 P (ν.prod τ) G) (A : Finset (Pt K b)) :
    Integrable (fun w : ((Pt K b → Z) × ((Pt K b → Z) × (Pt K b → Z))) × Y =>
      ∫ u, G (put A w.1.1 w.1.2.1, (u, w.2)) * G (put A w.1.1 w.1.2.2, (u, w.2)) ∂ν)
      (((dataLaw K b P).prod ((dataLaw K b P).prod (dataLaw K b P))).prod τ) ∧
    avg2 P (ν.prod τ) A G = ∫ w : ((Pt K b → Z) × ((Pt K b → Z) × (Pt K b → Z))) × Y,
      ∫ u, G (put A w.1.1 w.1.2.1, (u, w.2)) * G (put A w.1.1 w.1.2.2, (u, w.2)) ∂ν
        ∂((dataLaw K b P).prod ((dataLaw K b P).prod (dataLaw K b P))).prod τ := by
  have g₁ := h.sq.comp_measurePreserving ((Ladder.mp_putR P (ν.prod τ) A).comp
    ((MeasurePreserving.id ((dataLaw K b P).prod (ν.prod τ))).prod (measurePreserving_fst (μ := dataLaw K b P) (ν := dataLaw K b P))))
  have g₂ := h.sq.comp_measurePreserving ((Ladder.mp_putR P (ν.prod τ) A).comp
    ((MeasurePreserving.id ((dataLaw K b P).prod (ν.prod τ))).prod (measurePreserving_snd (μ := dataLaw K b P) (ν := dataLaw K b P))))
  have i : Integrable (fun q : ((Pt K b → Z) × (Ω × Y)) × ((Pt K b → Z) × (Pt K b → Z)) =>
      G (put A q.1.1 q.2.1, q.1.2) * G (put A q.1.1 q.2.2, q.1.2))
      (((dataLaw K b P).prod (ν.prod τ)).prod ((dataLaw K b P).prod (dataLaw K b P))) := Ladder.int_mul g₁ g₂
  have θ : MeasurePreserving (fun q : (((Pt K b → Z) × ((Pt K b → Z) × (Pt K b → Z))) × Y) × Ω => ((q.1.1.1, (q.2, q.1.2)), q.1.1.2))
      ((((dataLaw K b P).prod ((dataLaw K b P).prod (dataLaw K b P))).prod τ).prod ν)
      (((dataLaw K b P).prod (ν.prod τ)).prod ((dataLaw K b P).prod (dataLaw K b P))) :=
    ((Ladder.mp_right_comm (dataLaw K b P) ((dataLaw K b P).prod (dataLaw K b P)) (ν.prod τ)).comp
      ((MeasurePreserving.id ((dataLaw K b P).prod ((dataLaw K b P).prod (dataLaw K b P)))).prod
        (Measure.measurePreserving_swap (μ := τ) (ν := ν)))).comp
      (measurePreserving_prodAssoc ((dataLaw K b P).prod ((dataLaw K b P).prod (dataLaw K b P))) τ ν)
  have j := θ.integrable_comp_of_integrable i
  refine ⟨j.integral_prod_left, ?_⟩
  refine Eq.trans ?_ ((Ladder.mp_integral θ i.aestronglyMeasurable).symm.trans (integral_prod _ j))
  rw [integral_prod _ i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  show avgOver P A G q ^ 2 = _
  rw [sq]
  exact (integral_prod_mul (μ := dataLaw K b P) (ν := dataLaw K b P) (fun y => G (put A q.1 y, q.2)) fun y => G (put A q.1 y, q.2)).symm

end TwoRows

section Law
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b m : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {f g : Ω → (Fin m → Z) → Z → ℝ} {ord : Finset (Pt K b) → Fin m → Pt K b} {S S' B B' : Finset (Pt K b)}

/-- The random map as the loss of a model that reads the rows `S` of a sample; `ord S` lists these rows. -/
noncomputable def placed (ord : Finset (Pt K b) → Fin m → Pt K b) (f : Ω → (Fin m → Z) → Z → ℝ) (u : Ω) (S : Finset (Pt K b))
    (x : Pt K b → Z) (z : Z) : ℝ := if S.card = m then f u (x ∘ ord S) z else 0

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma cl_placed (hS : S.card = m) : cl (placed ord f) P S = cen f P (ord S) := by
  have e : ∀ u x z, placed ord f u S x z = f u (x ∘ ord S) z := fun u x z => ite_eq_left hS
  funext q
  show placed ord f q.2.1 S q.1 q.2.2 - ∫ ζ, placed ord f q.2.1 S q.1 ζ ∂P = _
  simp only [e]; rfl

lemma MapL2.rowFit (h : MapL2 f P ν) (hord : ∀ S, S.card = m → univ.image (ord S) = S) : RowFit (placed ord f) P ν m := by
  have e : ∀ S : Finset (Pt K b), S.card = m → ∀ u x z, placed ord f u S x z = f u (x ∘ ord S) z := fun S hS u x z => ite_eq_left hS
  refine ⟨fun u S x y z hxy => ?_, fun S hS => ?_, fun S hS => ?_⟩
  · by_cases hS : S.card = m
    · rw [e S hS, e S hS, show x ∘ ord S = y ∘ ord S from funext fun j => hxy _ (ord_mem (hord S hS) j)]
    · rw [show placed ord f u S x z = 0 from ite_eq_right hS, show placed ord f u S y z = 0 from ite_eq_right hS]
  · simp only [e S hS]; exact (h.raw (ord_inj hS (hord S hS))).1
  · simp only [e S hS]; exact (h.raw (ord_inj hS (hord S hS))).2

/-- Two lists of rows with the same number of rows kept have the same second moment, also for two random maps with the same law. -/
theorem avg2_law (hf : MapL2 f P ν) (hg : MapL2 g P ν) (law : SameLaw f g ν) (hord : ∀ S, S.card = m → univ.image (ord S) = S)
    (hS : S.card = m) (hS' : S'.card = m) (hB : B ⊆ S) (hB' : B' ⊆ S') (hc : B.card = B'.card) :
    avg2 P (ν.prod P) (univ \ B) (cen f P (ord S)) = avg2 P (ν.prod P) (univ \ B') (cen g P (ord S')) := by
  have key : ∀ {f : Ω → (Fin m → Z) → Z → ℝ} {S : Finset (Pt K b)} (_ : MapL2 f P ν) (_ : S.card = m) (A : Finset (Pt K b)),
      Integrable (fun w : ((Pt K b → Z) × ((Pt K b → Z) × (Pt K b → Z))) × (Z × Z) =>
        gam f ν (put A w.1.1 w.1.2.1 ∘ ord S) (put A w.1.1 w.1.2.2 ∘ ord S) w.2)
        (((dataLaw K b P).prod ((dataLaw K b P).prod (dataLaw K b P))).prod (P.prod P)) ∧
      2 * avg2 P (ν.prod P) A (cen f P (ord S)) = ∫ w : ((Pt K b → Z) × ((Pt K b → Z) × (Pt K b → Z))) × (Z × Z),
        gam f ν (put A w.1.1 w.1.2.1 ∘ ord S) (put A w.1.1 w.1.2.2 ∘ ord S) w.2
          ∂((dataLaw K b P).prod ((dataLaw K b P).prod (dataLaw K b P))).prod (P.prod P) := by
    intro f S hf hS A
    have l : L2 P (ν.prod P) (cen f P (ord S)) := ⟨(hf.cen (ord_inj hS (hord S hS))).1, (hf.cen (ord_inj hS (hord S hS))).2⟩
    obtain ⟨t1, t2⟩ := avg2_twoRows l cen_mean A
    obtain ⟨c1, c2⟩ := avg2_two_copies t1 A
    have e : ∀ (x : Pt K b → Z) (u : Ω) (z : Z × Z), twoRows (cen f P (ord S)) (x, (u, z)) = f u (x ∘ ord S) z.1 - f u (x ∘ ord S) z.2 :=
      fun x u z => sub_sub_sub_cancel_right _ _ _
    simp only [e] at c1 c2
    exact ⟨c1, t2.symm.trans c2⟩
  obtain ⟨-, k1⟩ := key hf hS (univ \ B)
  obtain ⟨-, k2⟩ := key hg hS' (univ \ B')
  obtain ⟨i1, -⟩ := key hf hS (univ \ B)
  obtain ⟨τ, t1, t2⟩ := exists_perm (hS.trans hS'.symm) hc hB hB'
  -- the permutation of the places
  have ex : ∀ j, ∃ i, ord S' i = τ (ord S j) := fun j => by
    have : τ (ord S j) ∈ S' := by
      rw [← t1]; exact Finset.mem_map_of_mem τ.toEmbedding (ord_mem (hord S hS) j)
    rw [← hord S' hS'] at this
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
    exact ⟨i, hi⟩
  choose s hs using ex
  have sj : Function.Injective s := fun i j h => ord_inj hS (hord S hS) (τ.injective (by rw [← hs, ← hs, h]))
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin m), ∀ j, σ j = s j := ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 sj), fun _ => rfl⟩
  have pu : ∀ x y : Pt K b → Z, (put (univ \ B') x y ∘ ord S') ∘ σ = put (univ \ B) (x ∘ τ) (y ∘ τ) ∘ ord S := fun x y => by
    funext j
    show put (univ \ B') x y (ord S' (σ j)) = put (univ \ B) (x ∘ τ) (y ∘ τ) (ord S j)
    rw [hσ, hs, ← t2]
    by_cases hj : ord S j ∈ B <;> simp [put, hj]
  have p : MeasurePreserving (fun x : Pt K b → Z => x ∘ τ) (dataLaw K b P) (dataLaw K b P) := PriceOfTable.mp_comp_inj P τ.injective
  have mp := (p.prod (p.prod p)).prod (MeasurePreserving.id (P.prod P))
  have E : 2 * avg2 P (ν.prod P) (univ \ B') (cen g P (ord S')) = 2 * avg2 P (ν.prod P) (univ \ B) (cen f P (ord S)) := by
    rw [k1, k2, ← Ladder.mp_integral mp i1.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show gam g ν (put (univ \ B') w.1.1 w.1.2.1 ∘ ord S') (put (univ \ B') w.1.1 w.1.2.2 ∘ ord S') w.2
      = gam f ν (put (univ \ B) (w.1.1 ∘ τ) (w.1.2.1 ∘ τ) ∘ ord S) (put (univ \ B) (w.1.1 ∘ τ) (w.1.2.2 ∘ τ) ∘ ord S) w.2
    rw [← law.gam_eq σ, pu, pu]
  linarith

/-- **One curve for all fits.** -/
theorem exists_common_curve {ϑ : Type*} [Nonempty ϑ] {fit : ϑ → Ω → (Fin m → Z) → Z → ℝ} (hf : ∀ t, MapL2 (fit t) P ν)
    (law : ∀ t t', SameLaw (fit t) (fit t') ν) (hord : ∀ S, S.card = m → univ.image (ord S) = S) :
    ∃ R : ℕ → ℝ, ∀ t, IsCurve (placed ord (fit t)) P ν m R := by
  classical
  obtain ⟨t₀⟩ := (inferInstance : Nonempty ϑ)
  refine ⟨fun c => if t : ∃ q : Finset (Pt K b) × Finset (Pt K b), q.1.card = m ∧ q.2 ⊆ q.1 ∧ q.2.card = c
    then avg2 P (ν.prod P) (univ \ t.choose.2) (cen (fit t₀) P (ord t.choose.1)) else 0, fun t S B hS hB => ?_⟩
  have h : ∃ q : Finset (Pt K b) × Finset (Pt K b), q.1.card = m ∧ q.2 ⊆ q.1 ∧ q.2.card = B.card := ⟨(S, B), hS, hB, rfl⟩
  show _ = if t : ∃ q : Finset (Pt K b) × Finset (Pt K b), q.1.card = m ∧ q.2 ⊆ q.1 ∧ q.2.card = B.card
    then avg2 P (ν.prod P) (univ \ t.choose.2) (cen (fit t₀) P (ord t.choose.1)) else 0
  rw [dite_eq_left h, cl_placed hS]
  obtain ⟨c1, c2, c3⟩ := h.choose_spec
  exact avg2_law (hf t) (hf t₀) (law t t₀) hord hS c1 hB c2 c3.symm

end Law

end Reciprocity
