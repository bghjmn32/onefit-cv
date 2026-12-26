import PriceLean.Sharp
import PriceLean.Inj
/-! # Two populations with exactly the same law of the loss table

In the extremal family (`Rule`, `Pop`, `Member`) two populations differ in the law of the loss table only through collisions of identifiers.
Given which identifiers coincide, the law of the table does not depend on the number `N` of identifiers (`idTable_congr`). The probabilities of
the finitely many patterns of collisions tend to zero as `N` grows, so for one large `N` they are a combination of those for finitely many
other `N` with small coefficients (`small_comb`). A seed that draws `N` makes the two laws equal. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PriceOfTable
variable {K b M N : ℕ}

section Embed

/-- The fair law of the signs is a product of fair coins. -/
lemma uniform_signs (κ : Type*) [Fintype κ] [DecidableEq κ] :
    (uniformOn univ : Measure (κ → Bool)) = Measure.pi fun _ => (uniformOn univ : Measure Bool) := by
  refine Measure.ext_of_singleton fun s => ?_
  rw [Measure.pi_singleton, uniformOn_univ, Measure.count_singleton]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fun]
  rw [one_div, one_div, ← ENNReal.inv_pow]
  push_cast; rfl

/-- Laws of the identifiers and of the signs of all rows. -/
noncomputable def idsLaw (K b N : ℕ) : Measure (Pt K b → Fin N) := Measure.pi fun _ => uniformOn univ
noncomputable def sgnLaw (K b N : ℕ) : Measure (Pt K b → Key N → Bool) := Measure.pi fun _ => uniformOn univ

instance [NeZero N] : IsProbabilityMeasure (idsLaw K b N) := by unfold idsLaw; infer_instance
instance : IsProbabilityMeasure (sgnLaw K b N) := by unfold sgnLaw; infer_instance

/-- The loss table as a function of the signs and the normal coordinates, for given identifiers. -/
noncomputable def idFun (π : Par) (i : Pt K b → Fin N) (q : (Pt K b → Key N → Bool) × (Pt K b → Coord N → ℝ)) : Pt K b → ℝ :=
  lossTable (hashRule K N) (sample π (fun a => (i a, q.1 a)) q.2)

lemma measurable_idFun (π : Par) (i : Pt K b → Fin N) : Measurable (idFun π i) := by
  have h : Measurable fun q : (Pt K b → Key N → Bool) × (Pt K b → Coord N → ℝ) => ((fun a => (i a, q.1 a) : Pt K b → Disc N), q.2) := by
    fun_prop
  exact measurable_lossTable.comp ((measurable_sample π).comp h)

/-- Law of the loss table for given identifiers. -/
noncomputable def idTable (π : Par) (i : Pt K b → Fin N) : Measure (Pt K b → ℝ) :=
  ((sgnLaw K b N).prod (gaussCoord (Pt K b) (Coord N))).map (idFun π i)

instance (π : Par) (i : Pt K b → Fin N) : IsProbabilityMeasure (idTable π i) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_idFun π i).aemeasurable).2 inferInstance

/-- A larger set of identifiers does not change the law of the table. -/
theorem idTable_embed (π : Par) (i : Pt K b → Fin M) {j : Fin M → Fin N} (hj : Function.Injective j) :
    idTable π (fun a => j (i a)) = idTable π i := by
  let f : Key M → Key N := Finset.map ⟨j, hj⟩
  have hf : Function.Injective f := Finset.map_injective _
  let g : Coord M → Coord N := Sum.map id f
  have hg : Function.Injective g := Function.injective_id.sumMap hf
  have m1 : MeasurePreserving (fun (s : Pt K b → Key N → Bool) a => s a ∘ f) (sgnLaw K b N) (sgnLaw K b M) := by
    unfold sgnLaw
    rw [uniform_signs, uniform_signs]
    exact measurePreserving_pi (fun _ : Pt K b => Measure.pi fun _ : Key N => (uniformOn univ : Measure Bool))
      (fun _ : Pt K b => Measure.pi fun _ : Key M => (uniformOn univ : Measure Bool)) fun _ => mp_comp_inj _ hf
  have m2 : MeasurePreserving (fun (γ : Pt K b → Coord N → ℝ) a => γ a ∘ g) (gaussCoord (Pt K b) (Coord N))
      (gaussCoord (Pt K b) (Coord M)) :=
    measurePreserving_pi (fun _ : Pt K b => Measure.pi fun _ : Coord N => gaussianReal 0 1)
      (fun _ : Pt K b => Measure.pi fun _ : Coord M => gaussianReal 0 1) fun _ => mp_comp_inj _ hg
  have key_eq : ∀ (s : Pt K b → Key N → Bool) (s' : Pt K b → Key M → Bool) (E : Finset (Pt K b)),
      key (fun a => (j (i a), s a)) E = f (key (fun a => (i a, s' a)) E) := fun s s' E => by
    simp only [key, f, Finset.map_eq_image, Finset.image_image]; rfl
  have e : idFun π (fun a => j (i a)) = idFun π i ∘ Prod.map (fun (s : Pt K b → Key N → Bool) a => s a ∘ f)
      (fun (γ : Pt K b → Coord N → ℝ) a => γ a ∘ g) := by
    funext q p
    have k1 : ∀ E : Finset (Pt K b), key (fun a => (j (i a), q.1 a)) E = f (key (fun a => (i a, q.1 a ∘ f)) E) := key_eq _ _
    show lossTable (hashRule K N) (sample π (fun a => (j (i a), q.1 a)) q.2) p
      = lossTable (hashRule K M) (sample π (fun a => (i a, q.1 a ∘ f)) fun a => q.2 a ∘ g) p
    rw [lossTable_eq, lossTable_eq]
    have k2 : kerF (disc (sample π (fun a => (j (i a), q.1 a)) q.2)) (sample π (fun a => (j (i a), q.1 a)) q.2) p
        = kerF (disc (sample π (fun a => (i a, q.1 a ∘ f)) fun a => q.2 a ∘ g)) (sample π (fun a => (i a, q.1 a ∘ f)) fun a => q.2 a ∘ g) p := by
      show kerF (fun a => (j (i a), q.1 a)) _ p = kerF (fun a => (i a, q.1 a ∘ f)) _ p
      unfold kerF sgn
      simp only [k1]
      rfl
    rw [k2]
    rfl
  unfold idTable
  rw [e, ← Measure.map_map (measurable_idFun π i) (m1.prod m2).measurable, (m1.prod m2).map_eq]

/-- **The law of the table depends on the identifiers only through which of them coincide**, for any two numbers of identifiers. -/
theorem idTable_congr (π : Par) (i : Pt K b → Fin M) (i' : Pt K b → Fin N) (h : ∀ a c, i a = i c ↔ i' a = i' c) :
    idTable π i = idTable π i' := by
  classical
  let u : Fin M → Fin M ⊕ Fin N := Sum.inl
  let v : Fin N → Fin M ⊕ Fin N := fun x => if hx : ∃ p, i' p = x then Sum.inl (i hx.choose) else Sum.inr x
  have hv : Function.Injective v := fun x y hxy => by
    by_cases hx : ∃ p, i' p = x <;> by_cases hy : ∃ p, i' p = y <;> simp only [v, hx, hy, dite_true, dite_false, reduceCtorEq] at hxy
    · have := (h _ _).1 (Sum.inl_injective hxy)
      rw [hx.choose_spec, hy.choose_spec] at this; exact this
    · exact Sum.inr_injective hxy
  have e : ∀ a, v (i' a) = u (i a) := fun a => by
    have hx : ∃ p, i' p = i' a := ⟨a, rfl⟩
    simp only [v, hx, dite_true, u]
    exact congrArg _ ((h _ _).2 hx.choose_spec)
  have h1 := idTable_embed π i (j := finSumFinEquiv ∘ u) (finSumFinEquiv.injective.comp Sum.inl_injective)
  have h2 := idTable_embed π i' (j := finSumFinEquiv ∘ v) (finSumFinEquiv.injective.comp hv)
  rw [← h1, ← h2]
  simp only [Function.comp, e]

/-- With distinct identifiers two members of the family have the same law of the table. -/
theorem idTable_good (hK : 2 ≤ K) (hb : 1 ≤ b) {π π' : Par} {i : Pt K b → Fin N} (hi : Function.Injective i) {D c c' B B' A : ℝ}
    (hπ : Calib K b π D c B A) (hπ' : Calib K b π' D c' B' A) (hθ : π.θ = π'.θ) (ht : c + 2 * B = c' + 2 * B') :
    idTable π i = idTable π' i := by
  have key : ∀ (π : Par) {S : Set (Pt K b → ℝ)}, MeasurableSet S →
      idTable π i S = ∫⁻ s, condTable π (fun a => (i a, s a)) S ∂sgnLaw K b N := fun π S hS => by
    unfold idTable
    rw [Measure.map_apply (measurable_idFun π i) hS, Measure.prod_apply (measurable_idFun π i hS)]
    refine lintegral_congr fun s => ?_
    unfold condTable
    rw [Measure.map_apply (by exact (measurable_addConst _).comp (measurable_linFam _)) hS]
    congr 1
    ext γ
    have : idFun π i (s, γ) = fun p => π.θ + lin (tabV π (fun a => (i a, s a)) p) γ := funext fun p => lossTable_sample π _ γ p
    simp only [mem_preimage, this]
  refine Measure.ext fun S hS => ?_
  rw [key π hS, key π' hS]
  refine lintegral_congr fun s => ?_
  rw [condTable_same hK hb (δ := fun a => (i a, s a)) (δ' := fun a => (i a, s a)) hi hi hπ hπ' hθ ht]

end Embed

section Patterns

/-- Identifiers, signs and normal coordinates are independent. -/
lemma mp_ids [NeZero N] : MeasurePreserving (fun q : (Pt K b → Fin N) × (Pt K b → Key N → Bool) × (Pt K b → Coord N → ℝ) =>
    ((fun a => (q.1 a, q.2.1 a) : Pt K b → Disc N), q.2.2)) ((idsLaw K b N).prod ((sgnLaw K b N).prod (gaussCoord (Pt K b) (Coord N))))
    ((discAll K b N).prod (gaussCoord (Pt K b) (Coord N))) := by
  have h2 := measurePreserving_arrowProdEquivProdArrow (Fin N) (Key N → Bool) (Pt K b)
    (fun _ => (uniformOn univ : Measure (Fin N))) (fun _ => (uniformOn univ : Measure (Key N → Bool)))
  have h3 : MeasurePreserving (fun q : (Pt K b → Fin N) × (Pt K b → Key N → Bool) => (fun a => (q.1 a, q.2 a) : Pt K b → Disc N))
      ((idsLaw K b N).prod (sgnLaw K b N)) (discAll K b N) :=
    h2.symm (MeasurableEquiv.arrowProdEquivProdArrow (Fin N) (Key N → Bool) (Pt K b))
  exact (h3.prod (MeasurePreserving.id (gaussCoord (Pt K b) (Coord N)))).comp
    ((measurePreserving_prodAssoc (idsLaw K b N) (sgnLaw K b N) (gaussCoord (Pt K b) (Coord N))).symm _)

lemma measurable_tableFun (π : Par) : Measurable fun q : (Pt K b → Disc N) × (Pt K b → Coord N → ℝ) =>
    lossTable (hashRule K N) (sample π q.1 q.2) := measurable_lossTable.comp (measurable_sample π)

/-- The law of the table is the average over the identifiers. -/
lemma tableLaw_ids [NeZero N] (π : Par) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) :
    tableLaw K b (hashRule K N) (pop N π) S = ∫⁻ i, idTable π i S ∂idsLaw K b N := by
  have m := measurable_tableFun (K := K) (b := b) (N := N) π
  have h := mp_ids (K := K) (b := b) (N := N)
  rw [tableLaw_mix, Measure.map_apply m hS, ← h.measure_preimage (m hS).nullMeasurableSet, Measure.prod_apply (h.measurable (m hS))]
  refine lintegral_congr fun i => ?_
  unfold idTable
  rw [Measure.map_apply (measurable_idFun π i) hS]
  rfl

/-- One law of the table for each pattern of coincidences, whatever the number of identifiers. -/
lemma exists_patTable (π : Par) : ∃ t : (Pt K b → Pt K b → Prop) → Measure (Pt K b → ℝ),
    ∀ (N : ℕ) (i : Pt K b → Fin N), idTable π i = t fun a c => i a = i c := by
  classical
  refine ⟨fun R => if h : ∃ x : (N : ℕ) × (Pt K b → Fin N), (fun a c => x.2 a = x.2 c) = R then idTable π h.choose.2 else 0, fun N i => ?_⟩
  have h : ∃ x : (N : ℕ) × (Pt K b → Fin N), (fun a c => x.2 a = x.2 c) = fun a c => i a = i c := ⟨⟨N, i⟩, rfl⟩
  show _ = dite _ _ _
  rw [dite_eq_left h]
  exact idTable_congr π _ _ fun a c => (iff_of_eq (congrFun (congrFun h.choose_spec a) c)).symm

/-- Probability of a pattern of coincidences among `N` identifiers. -/
noncomputable def patWt (K b N : ℕ) (R : Pt K b → Pt K b → Prop) : ℝ := (idsLaw K b N).real {i | (fun a c => i a = i c) = R}

open Classical in
lemma tableLaw_pat [NeZero N] (π : Par) {t : (Pt K b → Pt K b → Prop) → Measure (Pt K b → ℝ)}
    (ht : ∀ (N : ℕ) (i : Pt K b → Fin N), idTable π i = t fun a c => i a = i c) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) :
    (tableLaw K b (hashRule K N) (pop N π)).real S = ∑ R, patWt K b N R * (t R).real S := by
  have h1 : (tableLaw K b (hashRule K N) (pop N π)).real S = ∑ i, (idsLaw K b N).real {i} * (idTable π i).real S := by
    rw [measureReal_def, tableLaw_ids π hS, lintegral_fintype, ENNReal.toReal_sum fun i _ => by finiteness]
    exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.toReal_mul, mul_comm]; rfl
  rw [h1, ← Finset.sum_fiberwise Finset.univ fun i : Pt K b → Fin N => (fun a c => i a = i c : Pt K b → Pt K b → Prop)]
  refine Finset.sum_congr rfl fun R _ => ?_
  have h2 : patWt K b N R = ∑ i with (fun a c => i a = i c) = R, (idsLaw K b N).real {i} := by
    rw [sum_measureReal_singleton]; unfold patWt; congr 1; ext i; simp
  rw [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ht, (Finset.mem_filter.1 hi).2]

/-- Collisions become rare. -/
lemma ids_collision_tendsto : Tendsto (fun n : ℕ => (idsLaw K b (n + 1)).real {i | ¬Function.Injective i}) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat (((K * b : ℕ) : ℝ) ^ 2)).comp (tendsto_add_atTop_nat 1))
  have mp : MeasurePreserving (fun (δ : Pt K b → Disc (n + 1)) a => (δ a).1) (discAll K b (n + 1)) (idsLaw K b (n + 1)) :=
    measurePreserving_pi (fun _ : Pt K b => discLaw (n + 1)) (fun _ : Pt K b => (uniformOn univ : Measure (Fin (n + 1))))
      fun _ => measurePreserving_fst
  refine le_trans ?_ (collision_real (K := K) (b := b) (N := n + 1))
  rw [← mp.measureReal_preimage (MeasurableSet.of_discrete.nullMeasurableSet)]
  exact measureReal_mono fun δ hδ hg => hδ hg

/-- Patterns with a coincidence become rare. -/
lemma patWt_tendsto {R : Pt K b → Pt K b → Prop} (hR : R ≠ fun a c => a = c) :
    Tendsto (fun n : ℕ => patWt K b (n + 1) R) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) (ids_collision_tendsto (K := K) (b := b))
  refine measureReal_mono fun i hi (hg : Function.Injective i) => hR ?_
  rw [← show (fun a c => i a = i c) = R from hi]
  funext a c
  exact propext hg.eq_iff

end Patterns

end PriceOfTable
