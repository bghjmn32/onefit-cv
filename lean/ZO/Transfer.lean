import ZO.Rule01
/-! # Total variation between the actual law and the ideal law -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PriceOfTable.ZO

set_option linter.unusedSectionVars false

/-- (loss table, fold risks). -/
abbrev TR (K b : ℕ) := (Pt K b → ℝ) × (Fin K → ℝ)

/-- The joint law of (loss table, fold risks) in the actual problem. -/
noncomputable def fullLaw {Z : Type*} [MeasurableSpace Z] (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) : Measure (TR K b) :=
  (sampleLaw K b P).map fun x => (lossTable ℓ x, foldRisk ℓ P x)

/-- The ideal world: law of the underlying random numbers. -/
noncomputable def idBase (K b : ℕ) : Measure ((Tup K b → ℝ) × (Pt K b → ℝ) × Smo K b) :=
  (swLaw (Tup K b)).prod ((swLaw (Pt K b)).prod (smoLaw K b))

instance (K b : ℕ) : IsProbabilityMeasure (idBase K b) := by unfold idBase; infer_instance

/-- The base errors: the hard mode looks at the switches, the easy mode at the coins. -/
noncomputable def zMode (K b : ℕ) (m : Bool) (q p : ℝ) (w : (Tup K b → ℝ) × (Pt K b → ℝ) × Smo K b) : Pt K b → ℝ :=
  if m = true then zHard K b q w.1 else zEasy K b p w.2.1

/-- (error table, fold risks) in the ideal world. -/
noncomputable def idOut (K b : ℕ) (m : Bool) (q p δ : ℝ) (w : (Tup K b → ℝ) × (Pt K b → ℝ) × Smo K b) : TR K b :=
  (eTab δ (zMode K b m q p w) w.2.2, rTab δ p w.2.2)

/-- The ideal law. -/
noncomputable def idLaw (K b : ℕ) (m : Bool) (q p δ : ℝ) : Measure (TR K b) := (idBase K b).map (idOut K b m q p δ)

section
variable {K b N : ℕ}

lemma measurable_zMode (m : Bool) (q p : ℝ) : Measurable (zMode K b m q p) := by
  unfold zMode
  cases m
  · simp only [Bool.false_eq_true, ite_false]
    exact measurable_zEasy.comp (measurable_fst.comp measurable_snd)
  · simp only [ite_true]
    exact measurable_zHard.comp measurable_fst

lemma measurable_idOut (m : Bool) (q p δ : ℝ) : Measurable (idOut K b m q p δ) := by
  unfold idOut
  have h1 := measurable_eTab (K := K) (b := b) (measurable_id (α := Pt K b → ℝ)) δ
  exact (h1.comp ((measurable_zMode m q p).prodMk (measurable_snd.comp measurable_snd))).prodMk
    ((measurable_rTab δ p).comp (measurable_snd.comp measurable_snd))

instance (m : Bool) (q p δ : ℝ) : IsProbabilityMeasure (idLaw K b m q p δ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_idOut m q p δ).aemeasurable).2 inferInstance

/-- Takes the representative of every coordinate. -/
noncomputable def repT (K b : ℕ) (w : Tgt K b) : (Tup K b → ℝ) × (Pt K b → ℝ) × Smo K b :=
  (fun E => rep (w.1 E), fun i => rep (w.2.1 i), fun t => (rep (w.2.2 t).1, fun i => rep ((w.2.2 t).2 i)))

lemma repT_mp : MeasurePreserving (repT K b) volume (idBase K b) := by
  have h1 : MeasurePreserving (fun (x : Tup K b → 𝕋) E => rep (x E)) volume (swLaw (Tup K b)) :=
    measurePreserving_pi _ _ fun _ => rep_mp
  have h2 : MeasurePreserving (fun (x : Pt K b → 𝕋) E => rep (x E)) volume (swLaw (Pt K b)) :=
    measurePreserving_pi _ _ fun _ => rep_mp
  have h3 : MeasurePreserving (fun (x : Fin b → 𝕋) E => rep (x E)) volume (Measure.pi fun _ => unif) :=
    measurePreserving_pi _ _ fun _ => rep_mp
  have h4 : MeasurePreserving (fun (w : 𝕋 × (Fin b → 𝕋)) => (rep w.1, fun i => rep (w.2 i))) volume (foldLaw b) :=
    rep_mp.prod h3
  have h5 : MeasurePreserving (fun (w : Fin K → 𝕋 × (Fin b → 𝕋)) t => (rep (w t).1, fun i => rep ((w t).2 i))) volume
      (smoLaw K b) := measurePreserving_pi _ _ fun _ => h4
  exact h1.prod (h2.prod h5)

/-- Assembles a sample from identifiers and random numbers. -/
def mkS (id : Pt K b → Fin N) (g : Pt K b → Rnd N) : Pt K b → Dat N := fun i => (id i, g i)

lemma mm_card (k : Fin K) : (outFold K b k).card.choose (K - 1) = mm K b := by rw [card_outFold]; rfl

lemma risk_sample [NeZero N] (m : Bool) {q δ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    (x : Pt K b → Dat N) (k : Fin K) :
    foldRisk (errR K m q (pp K b q) δ) (datLaw N) x k
      = δ * rep (foldU (trainSet x k)) + (1 - δ * rep (foldU (trainSet x k))) * pp K b q :=
  risk_exact m q0 q1 d0 d1 x (outFold K b k) (by rw [mm_card]; rfl)

lemma sample_eq [NeZero N] (m : Bool) {q δ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    {id : Pt K b → Fin N} (hid : Function.Injective id) (g : Pt K b → Rnd N) :
    (lossTable (errR K m q (pp K b q) δ) (mkS id g), foldRisk (errR K m q (pp K b q) δ) (datLaw N) (mkS id g))
      = idOut K b m q (pp K b q) δ (repT K b (hom K b N id g)) := by
  classical
  have hU : ∀ k : Fin K, foldU (trainSet (mkS id g) k) = hsh (fun a => (g a).2.2) id (outFold K b k) := fun k =>
    foldU_map (mkS id g) (outFold K b k)
  refine Prod.ext ?_ ?_
  · funext i
    show errR K m q (pp K b q) δ (trainSet (mkS id g) i.1) (mkS id g i) = _
    have hN : (((mkS id g) i).1 ::ₘ (trainSet (mkS id g) i.1).map Prod.fst).Nodup := by
      refine (nodup_map (mkS id g) (outFold K b i.1) (mkS id g i)).2 ⟨fun h => ?_, fun a _ c _ h => hid h⟩
      obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
      have : a = i := hid e
      subst this; simp [outFold] at ha
    have hsw : swOn K q (trainSet (mkS id g) i.1) (mkS id g i)
        ↔ ∃ E ∈ fam i, rep (hsh (fun a => (g a).2.1) id E.1) < q := by
      rw [show trainSet (mkS id g) i.1 = (outFold K b i.1).val.map (mkS id g) from rfl, swOn_map]
      constructor
      · rintro ⟨A, hA, h⟩
        refine ⟨mkT i A, mem_fam.2 ⟨A, hA, rfl⟩, ?_⟩
        have : hsh (fun a => (g a).2.1) id (insert i A) = (g i).2.1 (insert (id i) (A.image id))
            + ∑ a ∈ A, (g a).2.1 (insert (id i) (A.image id)) := by
          unfold hsh; rw [Finset.sum_insert (self_notMem hA), Finset.image_insert]
        show rep (hsh (fun a => (g a).2.1) id (insert i A)) < q
        rw [this]; exact h
      · rintro ⟨E, hE, h⟩
        obtain ⟨A, hA, e⟩ := mem_fam.1 hE
        refine ⟨A, hA, ?_⟩
        have : hsh (fun a => (g a).2.1) id (insert i A) = (g i).2.1 (insert (id i) (A.image id))
            + ∑ a ∈ A, (g a).2.1 (insert (id i) (A.image id)) := by
          unfold hsh; rw [Finset.sum_insert (self_notMem hA), Finset.image_insert]
        rw [← e, this] at h; exact h
    unfold errR
    rw [hU]
    show _ = if rep (g (i.1, i.2)).1.1 ≤ δ * rep (hsh (fun a => (g a).2.2) id (outFold K b i.1)) then (1 : ℝ)
      else zMode K b m q (pp K b q) (repT K b (hom K b N id g)) i
    have ev : rep (vOf (mkS id g i)) = rep (g (i.1, i.2)).1.1 := rfl
    rw [ev]
    split_ifs with h1 h2 h3 h4
    · rfl
    ·
      have hz : zMode K b m q (pp K b q) (repT K b (hom K b N id g)) i
          = any (sw q) (fam i) (repT K b (hom K b N id g)).1 := by unfold zMode; rw [ite_eq_left h2.1]; rfl
      rw [hz]
      symm
      rw [any_eq_one_iff (sw_01 q)]
      obtain ⟨E, hE, h⟩ := hsw.1 h3
      refine ⟨E, hE, ?_⟩
      show sw q (rep (hsh (fun a => (g a).2.1) id E.1)) = 1
      unfold sw; rw [ite_eq_left h]
    · have hz : zMode K b m q (pp K b q) (repT K b (hom K b N id g)) i
          = any (sw q) (fam i) (repT K b (hom K b N id g)).1 := by unfold zMode; rw [ite_eq_left h2.1]; rfl
      rw [hz]
      symm
      refine (any_01 (sw_01 q) (fam i) _).resolve_right fun h => h3 (hsw.2 ?_)
      obtain ⟨E, hE, h⟩ := (any_eq_one_iff (sw_01 q) _ _).1 h
      refine ⟨E, hE, ?_⟩
      have h' : sw q (rep (hsh (fun a => (g a).2.1) id E.1)) = 1 := h
      unfold sw at h'
      by_contra hc
      rw [ite_eq_right hc] at h'; norm_num at h'
    · have hm : ¬ m = true := fun hm => h2 ⟨hm, hN⟩
      have hz : zMode K b m q (pp K b q) (repT K b (hom K b N id g)) i = sw (pp K b q) (rep (g i).1.2) := by
        unfold zMode; rw [ite_eq_right hm]; rfl
      have h4' : rep (g i).1.2 < pp K b q := h4
      rw [hz]; unfold sw; rw [ite_eq_left h4']
    · have hm : ¬ m = true := fun hm => h2 ⟨hm, hN⟩
      have hz : zMode K b m q (pp K b q) (repT K b (hom K b N id g)) i = sw (pp K b q) (rep (g i).1.2) := by
        unfold zMode; rw [ite_eq_right hm]; rfl
      have h4' : ¬ rep (g i).1.2 < pp K b q := h4
      rw [hz]; unfold sw; rw [ite_eq_right h4']
  · funext k
    show foldRisk (errR K m q (pp K b q) δ) (datLaw N) (mkS id g) k = _
    rw [risk_sample m q0 q1 d0 d1, hU]
    rfl

lemma measurable_out [NeZero N] (m : Bool) {q δ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) :
    Measurable fun w : (Pt K b → Fin N) × (Pt K b → Rnd N) =>
      (lossTable (errR K m q (pp K b q) δ) (mkS w.1 w.2),
        foldRisk (errR K m q (pp K b q) δ) (datLaw N) (mkS w.1 w.2)) := by
  classical
  refine measurable_from_prod_countable_right fun id => ?_
  have mF : ∀ (T : Finset (Fin N)) (a : Pt K b), Measurable fun g : Pt K b → Rnd N => (g a).2.1 T := fun T a => by fun_prop
  have mF' : ∀ (T : Finset (Fin N)) (a : Pt K b), Measurable fun g : Pt K b → Rnd N => (g a).2.2 T := fun T a => by fun_prop
  have mU : ∀ k : Fin K, Measurable fun g : Pt K b → Rnd N => rep (foldU (trainSet (mkS id g) k)) := fun k => by
    have : (fun g : Pt K b → Rnd N => rep (foldU (trainSet (mkS id g) k)))
        = fun g => rep (hsh (fun a => (g a).2.2) id (outFold K b k)) := by
      funext g; exact congrArg rep (foldU_map (mkS id g) (outFold K b k))
    rw [this]
    refine measurable_rep.comp ?_
    unfold hsh
    exact Finset.measurable_fun_sum _ fun a _ => mF' _ a
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun k => ?_)
  · show Measurable fun g : Pt K b → Rnd N => errR K m q (pp K b q) δ (trainSet (mkS id g) i.1) (mkS id g i)
    unfold errR
    refine Measurable.ite (measurableSet_le (measurable_rep.comp ?_) ((mU i.1).const_mul δ)) measurable_const ?_
    · show Measurable fun g : Pt K b → Rnd N => (g i).1.1
      fun_prop
    · have hc : ∀ g : Pt K b → Rnd N, (m = true ∧ ((mkS id g i).1 ::ₘ (trainSet (mkS id g) i.1).map Prod.fst).Nodup)
          = (m = true ∧ (id i ::ₘ (outFold K b i.1).val.map id).Nodup) := fun g => by
        have : (trainSet (mkS id g) i.1).map Prod.fst = (outFold K b i.1).val.map id := by
          unfold trainSet; rw [Multiset.map_map]; rfl
        rw [this]; rfl
      simp_rw [hc]
      refine Measurable.ite (.const _) ?_ ?_
      · refine Measurable.ite ?_ measurable_const measurable_const
        have : {g : Pt K b → Rnd N | swOn K q (trainSet (mkS id g) i.1) (mkS id g i)}
            = ⋃ A ∈ (outFold K b i.1).powersetCard (K - 1), {g | rep ((g i).2.1 (insert (id i) (A.image id))
              + ∑ a ∈ A, (g a).2.1 (insert (id i) (A.image id))) < q} := by
          ext g
          simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
          exact swOn_map (mkS id g) (outFold K b i.1) q (mkS id g i)
        rw [this]
        refine Finset.measurableSet_biUnion _ fun A _ => ?_
        have mm : Measurable fun g : Pt K b → Rnd N => rep ((g i).2.1 (insert (id i) (A.image id))
              + ∑ a ∈ A, (g a).2.1 (insert (id i) (A.image id))) :=
          measurable_rep.comp ((mF _ i).add (Finset.measurable_fun_sum _ fun a _ => mF _ a))
        exact mm measurableSet_Iio
      · refine Measurable.ite ?_ measurable_const measurable_const
        have mm : Measurable fun g : Pt K b → Rnd N => rep (g i).1.2 := measurable_rep.comp (by fun_prop)
        exact mm measurableSet_Iio
  · show Measurable fun g : Pt K b → Rnd N => foldRisk (errR K m q (pp K b q) δ) (datLaw N) (mkS id g) k
    simp_rw [risk_sample m q0 q1 d0 d1]
    have := mU k
    fun_prop

lemma id_collision [NeZero N] :
    (Measure.pi fun _ : Pt K b => uniformOn (univ : Set (Fin N))).real {id | Function.Injective id}ᶜ
      ≤ ((K * b : ℕ) : ℝ) ^ 2 / N := by
  have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := collision (K := K) (b := b) (N := N)
  have mp : MeasurePreserving (fun (δ : Pt K b → Disc N) a => (δ a).1) (discAll K b N)
      (Measure.pi fun _ : Pt K b => uniformOn (univ : Set (Fin N))) := by
    unfold discAll discLaw
    exact measurePreserving_pi _ _ fun _ => measurePreserving_fst
  have e : (Measure.pi fun _ : Pt K b => uniformOn (univ : Set (Fin N))) {id | Function.Injective id}ᶜ
      = discAll K b N {δ | ¬ Good δ} := by
    rw [← mp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]; rfl
  rw [measureReal_def, e]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by have := NeZero.pos N; exact_mod_cast this), ENNReal.ofReal_natCast]
  congr 1
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem transfer [NeZero N] (hK : 2 ≤ K) (hb : 0 < b) (m : Bool) {q δ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (d0 : 0 ≤ δ)
    (d1 : δ ≤ 1) :
    TVLe (fullLaw K b (errR K m q (pp K b q) δ) (datLaw N)) (idLaw K b m q (pp K b q) δ) (((K * b : ℕ) : ℝ) ^ 2 / N) := by
  have ms := measurable_out (K := K) (b := b) (N := N) m q0 q1 d0 d1
  have h := tvLe_mixture (Measure.pi fun _ : Pt K b => uniformOn (univ : Set (Fin N)))
    (volume : Measure (Pt K b → Rnd N)) ms (idLaw K b m q (pp K b q) δ) (G := {id | Function.Injective id})
    .of_discrete id_collision (fun id hid => by
      have e : (fun g : Pt K b → Rnd N => (lossTable (errR K m q (pp K b q) δ) (mkS id g),
          foldRisk (errR K m q (pp K b q) δ) (datLaw N) (mkS id g)))
          = idOut K b m q (pp K b q) δ ∘ (repT K b ∘ hom K b N id) := by
        funext g; exact sample_eq m q0 q1 d0 d1 hid g
      show Measure.map (fun g : Pt K b → Rnd N => (lossTable (errR K m q (pp K b q) δ) (mkS id g),
          foldRisk (errR K m q (pp K b q) δ) (datLaw N) (mkS id g))) volume = _
      have mp := repT_mp.comp (hom_mp hK hb hid)
      rw [e, ← Measure.map_map (measurable_idOut _ _ _ _) mp.measurable, mp.map_eq]
      rfl)
  have mp := measurePreserving_arrowProdEquivProdArrow (Fin N) (Rnd N) (Pt K b)
    (fun _ => uniformOn (univ : Set (Fin N))) fun _ => (volume : Measure (Rnd N))
  have e : fullLaw K b (errR K m q (pp K b q) δ) (datLaw N)
      = ((Measure.pi fun _ : Pt K b => uniformOn (univ : Set (Fin N))).prod (volume : Measure (Pt K b → Rnd N))).map
        fun w => (lossTable (errR K m q (pp K b q) δ) (mkS w.1 w.2),
          foldRisk (errR K m q (pp K b q) δ) (datLaw N) (mkS w.1 w.2)) := by
    have mp' : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow (Fin N) (Rnd N) (Pt K b)) (sampleLaw K b (datLaw N))
      ((Measure.pi fun _ : Pt K b => uniformOn (univ : Set (Fin N))).prod (volume : Measure (Pt K b → Rnd N))) := mp
    rw [← mp'.map_eq, Measure.map_map ms (MeasurableEquiv.measurable _)]
    rfl
  rw [e]; exact h

end

end PriceOfTable.ZO
