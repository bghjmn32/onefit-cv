import PriceLean.Blind
/-! # Three classes of learners that are blind to the split -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

section Shift

lemma exists_perm_fix {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) {A A' : Finset ι} (hA : A ⊆ S)
    (hA' : A' ⊆ S) (hc : A.card = A'.card) :
    ∃ σ : Equiv.Perm ι, (∀ i, i ∉ S → σ i = i) ∧ (∀ i, σ i ∈ S ↔ i ∈ S) ∧ A.map σ.toEmbedding = A' := by
  classical
  have c1 : ∀ B : Finset ι, B ⊆ S → (B.subtype (· ∈ S)).card = B.card := fun B hB => by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi => hB hi]
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq (A.subtype (· ∈ S)) (A'.subtype (· ∈ S))
    (by rw [c1 A hA, c1 A' hA', hc])
  have o1 : ∀ i (hi : i ∈ S), Equiv.Perm.ofSubtype τ i = τ ⟨i, hi⟩ := fun i hi =>
    Equiv.Perm.ofSubtype_apply_of_mem τ hi
  have o2 : ∀ i, i ∉ S → Equiv.Perm.ofSubtype τ i = i := fun i hi =>
    Equiv.Perm.ofSubtype_apply_of_not_mem τ hi
  refine ⟨Equiv.Perm.ofSubtype τ, o2, fun i => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · by_contra hi; rw [o2 i hi] at h; exact hi h
  · rw [o1 i h]; exact (τ ⟨i, h⟩).2
  · refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) (by rw [Finset.card_map, hc])
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    show Equiv.Perm.ofSubtype τ i ∈ A'
    rw [o1 i (hA hi)]
    have : τ ⟨i, hA hi⟩ ∈ A'.subtype (· ∈ S) := by
      rw [← hτ]; exact Finset.mem_map.2 ⟨⟨i, hA hi⟩, Finset.mem_subtype.2 hi, rfl⟩
    exact Finset.mem_subtype.1 this

lemma avg_shift {𝒲 𝒱 Z ι : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒱] [MeasurableSpace Z] [Fintype ι]
    [DecidableEq ι] {ω : Measure 𝒲} {P : Measure Z} [IsProbabilityMeasure P] {v v' : 𝒲 → 𝒱}
    (hv : Measurable v) (hv' : Measurable v') (hl : ω.map v' = ω.map v) {J₀ : 𝒱 × (ι → Z) → ℝ}
    (hJ : Measurable J₀) {ρ : Equiv.Perm ι} (hρ : ∀ w x, J₀ (v' w, x) = J₀ (v w, x ∘ ρ)) (S : Finset ι) :
    ∫ w, two P (fun x => J₀ (v w, x)) (fun x => J₀ (v w, x)) (S.map ρ.toEmbedding) ∂ω
      = ∫ w, two P (fun x => J₀ (v w, x)) (fun x => J₀ (v w, x)) S ∂ω := by
  let Ψ : 𝒱 → ℝ := fun a => two P (fun x => J₀ (a, x)) (fun x => J₀ (a, x)) (S.map ρ.toEmbedding)
  have mΨ : StronglyMeasurable Ψ := by
    have m : Measurable fun q : 𝒱 × (ι ⊕ ι → Z) =>
        J₀ (q.1, q.2 ∘ Sum.inl) * J₀ (q.1, q.2 ∘ gl (S.map ρ.toEmbedding)) :=
      (hJ.comp (measurable_fst.prodMk ((measurable_comp_idx _).comp measurable_snd))).mul
        (hJ.comp (measurable_fst.prodMk ((measurable_comp_idx _).comp measurable_snd)))
    exact m.stronglyMeasurable.integral_prod_right'
  have h1 : ∫ w, Ψ (v w) ∂ω = ∫ a, Ψ a ∂(ω.map v) :=
    (integral_map hv.aemeasurable mΨ.aestronglyMeasurable).symm
  have h2 : ∫ w, Ψ (v' w) ∂ω = ∫ a, Ψ a ∂(ω.map v') :=
    (integral_map hv'.aemeasurable mΨ.aestronglyMeasurable).symm
  have h3 : ∀ w, Ψ (v' w) = two P (fun x => J₀ (v w, x)) (fun x => J₀ (v w, x)) S := fun w => by
    show two P (fun x => J₀ (v' w, x)) (fun x => J₀ (v' w, x)) (S.map ρ.toEmbedding) = _
    simp only [hρ]
    exact two_perm (F := fun x => J₀ (v w, x)) (H := fun x => J₀ (v w, x))
      (hJ.comp measurable_prodMk_left) (hJ.comp measurable_prodMk_left) ρ S
  calc _ = ∫ w, Ψ (v w) ∂ω := rfl
    _ = ∫ w, Ψ (v' w) ∂ω := by rw [h1, h2, hl]
    _ = _ := integral_congr_ae (ae_of_all _ h3)

variable {𝒲 𝒱 Z : Type*} [MeasurableSpace 𝒲] [MeasurableSpace 𝒱] [MeasurableSpace Z] {K b : ℕ}
  {ω : Measure 𝒲} {P : Measure Z} [IsProbabilityMeasure P] {g : Learner 𝒲 Z K b}

lemma avgSym_of (v : Fin K → 𝒲 → 𝒱) (J₀ : Pt K b → 𝒱 × (Pt K b → Z) → ℝ) (hv : ∀ k, Measurable (v k))
    (hJ : ∀ p, Measurable (J₀ p)) (hfac : ∀ p w x, gResid g P w p x = J₀ p (v p.1 w, x))
    (hx : ∀ (p : Pt K b) (σ : Equiv.Perm (Pt K b)), (∀ q, q ∉ outFold K b p.1 → σ q = q) →
      (∀ q, σ q ∈ outFold K b p.1 ↔ q ∈ outFold K b p.1) →
      ∃ v' : 𝒲 → 𝒱, Measurable v' ∧ ω.map v' = ω.map (v p.1) ∧
        ∀ w x, J₀ p (v' w, x) = J₀ p (v p.1 w, x ∘ σ)) : AvgSym ω P g := by
  intro p A A' hA hA' hc
  obtain ⟨σ, h1, h2, h3⟩ := exists_perm_fix (outFold K b p.1) hA hA' hc
  obtain ⟨v', mv', hl, hs⟩ := hx p σ h1 h2
  have e := avg_shift (P := P) (hv p.1) mv' hl (hJ p) hs (insert p A)
  have e1 : (insert p A).map σ.toEmbedding = insert p A' := by
    rw [Finset.map_insert, h3]; congr 1; exact h1 p (notMem_outFold p)
  rw [e1] at e
  have e2 : ∀ w, gResid g P w p = fun x => J₀ p (v p.1 w, x) := fun w => funext (hfac p w)
  unfold gGam gam
  simp only [e2]
  exact e.symm

end Shift

section Sym
variable {𝒲 Z : Type*} {K b : ℕ}

/-- Given the exogenous state `w`, fold `k` uses the rule `r w k`. -/
def gSym (b : ℕ) (r : 𝒲 → Fin K → Rule Z) : Learner 𝒲 Z K b := fun w k x z => r w k (trainSet x k) z

lemma trainSet_congr {k : Fin K} {x x' : Pt K b → Z} (h : ∀ q : Pt K b, q.1 ≠ k → x q = x' q) :
    trainSet x k = trainSet x' k :=
  Multiset.map_congr rfl fun q hq => h q (mem_outFold.1 hq)

lemma trainSet_perm {k : Fin K} (x : Pt K b → Z) {σ : Equiv.Perm (Pt K b)}
    (hσ : ∀ q, σ q ∈ outFold K b k ↔ q ∈ outFold K b k) : trainSet (x ∘ σ) k = trainSet x k := by
  have e : (outFold K b k).map σ.toEmbedding = outFold K b k :=
    Finset.eq_of_subset_of_card_le (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj; exact (hσ i).2 hi) (by rw [Finset.card_map])
  unfold trainSet
  conv_rhs => rw [← e, Finset.map_val, Multiset.map_map]
  rfl

variable [MeasurableSpace 𝒲] [MeasurableSpace Z] {ω : Measure 𝒲} [IsProbabilityMeasure ω] {P : Measure Z}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure ω] [IsProbabilityMeasure P] in
lemma held_sym {r : 𝒲 → Fin K → Rule Z}
    (hm : ∀ p : Pt K b, Measurable fun u : 𝒲 × (Pt K b → Z) => r u.1 p.1 (trainSet u.2 p.1) (u.2 p))
    (h2 : ∀ p : Pt K b, MemLp (fun u : 𝒲 × (Pt K b → Z) => r u.1 p.1 (trainSet u.2 p.1) (u.2 p)) 2
      (ω.prod (sampleLaw K b P))) : Held ω P (gSym b r) :=
  ⟨fun w k x x' hx => funext fun z => by
    show r w k (trainSet x k) z = r w k (trainSet x' k) z
    rw [trainSet_congr hx], hm, h2⟩

lemma avgSym_sym {r : 𝒲 → Fin K → Rule Z} (h : Held ω P (gSym b r)) : AvgSym ω P (gSym b r) := by
  refine avgSym_of (𝒱 := 𝒲) (fun _ => id) (fun p u => gResid (gSym b r) P u.1 p u.2)
    (fun _ => measurable_id) (fun p => (h.resid p).1) (fun p w x => rfl) fun p σ h1 h2' =>
    ⟨id, measurable_id, rfl, fun w x => ?_⟩
  show r w p.1 (trainSet x p.1) (x p) - ∫ z, r w p.1 (trainSet x p.1) z ∂P
    = r w p.1 (trainSet (x ∘ σ) p.1) ((x ∘ σ) p) - ∫ z, r w p.1 (trainSet (x ∘ σ) p.1) z ∂P
  rw [trainSet_perm x h2', Function.comp_apply, h1 p (notMem_outFold p)]

theorem blind_bounds_sym (hK : 2 ≤ K) (hb : 1 ≤ b) (r : 𝒲 → Fin K → Rule Z)
    (hm : ∀ p : Pt K b, Measurable fun u : 𝒲 × (Pt K b → Z) => r u.1 p.1 (trainSet u.2 p.1) (u.2 p))
    (h2 : ∀ p : Pt K b, MemLp (fun u : 𝒲 × (Pt K b → Z) => r u.1 p.1 (trainSet u.2 p.1) (u.2 p)) 2
      (ω.prod (sampleLaw K b P))) :
    TwoSided ω P (gSym b r) :=
  blind_bounds hK hb (held_sym hm h2) (avgSym_sym (held_sym hm h2))

end Sym

/-- Permutations of a finite set: all subsets are measurable. -/
instance permMeasurableSpace {ι : Type*} : MeasurableSpace (Equiv.Perm ι) := ⊤
instance permDiscrete {ι : Type*} : DiscreteMeasurableSpace (Equiv.Perm ι) := ⟨fun _ => trivial⟩

section Order
variable {𝒰 Z : Type*} {K b : ℕ}

/-- The points outside fold `k`, numbered `0,…,L-1` in a fixed order. -/
noncomputable def slot (K b : ℕ) (k : Fin K) : Fin ((K - 1) * b) ≃ {q // q ∈ outFold K b k} :=
  ((outFold K b k).equivFinOfCardEq (card_outFold k)).symm

/-- An order-dependent learner: `f u k s z` trains on the ordered sequence `s`; the exogenous
state consists of the seed `u` and the training order `o` of every fold. -/
noncomputable def gOrd (f : 𝒰 → Fin K → (Fin ((K - 1) * b) → Z) → Z → ℝ) :
    Learner (𝒰 × (Fin K → Equiv.Perm (Fin ((K - 1) * b)))) Z K b :=
  fun w k x z => f w.1 k (fun j => x (slot K b k (w.2 k j))) z

variable [MeasurableSpace 𝒰] [MeasurableSpace Z]

lemma uniformOn_mul_left {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun o : Equiv.Perm (Fin n) => τ * o) (uniformOn univ) (uniformOn univ) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, uniformOn_univ, uniformOn_univ]
  congr 1
  have e : (fun o : Equiv.Perm (Fin n) => τ * o) ⁻¹' s = (Equiv.mulLeft τ) ⁻¹' s := rfl
  rw [e, Measure.count_apply (MeasurableSet.of_discrete), Measure.count_apply hs,
    Set.encard_preimage_of_bijective (Equiv.mulLeft τ).bijective]

variable {ν : Measure (𝒰 × (Fin K → Equiv.Perm (Fin ((K - 1) * b))))} [IsProbabilityMeasure ν]
  {P : Measure Z} [IsProbabilityMeasure P]

lemma measurable_slots (k : Fin K) : Measurable fun q : Equiv.Perm (Fin ((K - 1) * b)) × (Pt K b → Z) =>
    fun j => q.2 (slot K b k (q.1 j)) :=
  measurable_from_prod_countable_right fun o => Measurable.of_eval fun j =>
    measurable_pi_apply ((slot K b k (o j) : {q // q ∈ outFold K b k}) : Pt K b)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure P] in
lemma held_order {f : 𝒰 → Fin K → (Fin ((K - 1) * b) → Z) → Z → ℝ}
    (hf : ∀ k, Measurable fun t : 𝒰 × (Fin ((K - 1) * b) → Z) × Z => f t.1 k t.2.1 t.2.2)
    (h2 : ∀ p : Pt K b, MemLp (fun u : (𝒰 × (Fin K → Equiv.Perm (Fin ((K - 1) * b)))) × (Pt K b → Z) =>
      gTable (gOrd f) u.1 u.2 p) 2 (ν.prod (sampleLaw K b P))) : Held ν P (gOrd f) := by
  refine ⟨fun w k x x' hx => ?_, fun p => ?_, h2⟩
  · funext z
    show f w.1 k (fun j => x (slot K b k (w.2 k j))) z = f w.1 k (fun j => x' (slot K b k (w.2 k j))) z
    congr 1
    exact funext fun j => hx _ (mem_outFold.1 (slot K b k (w.2 k j)).2)
  · have ms : Measurable fun u : (𝒰 × (Fin K → Equiv.Perm (Fin ((K - 1) * b)))) × (Pt K b → Z) =>
        fun j => u.2 (slot K b p.1 (u.1.2 p.1 j)) :=
      have mo : Measurable fun u : (𝒰 × (Fin K → Equiv.Perm (Fin ((K - 1) * b)))) × (Pt K b → Z) => u.1.2 p.1 :=
        (measurable_pi_apply p.1).comp (measurable_snd.comp measurable_fst)
      (measurable_slots (K := K) (b := b) (Z := Z) p.1).comp (mo.prodMk measurable_snd)
    exact (hf p.1).comp ((measurable_fst.comp measurable_fst).prodMk
      (ms.prodMk ((measurable_pi_apply p).comp measurable_snd)))

lemma avgSym_order {f : 𝒰 → Fin K → (Fin ((K - 1) * b) → Z) → Z → ℝ}
    (hf : ∀ k, Measurable fun t : 𝒰 × (Fin ((K - 1) * b) → Z) × Z => f t.1 k t.2.1 t.2.2)
    (hu : ∀ k, ν.map (fun w => (w.1, w.2 k)) = (ν.map Prod.fst).prod (uniformOn univ)) :
    AvgSym ν P (gOrd f) := by
  let v : Fin K → 𝒰 × (Fin K → Equiv.Perm (Fin ((K - 1) * b))) → 𝒰 × Equiv.Perm (Fin ((K - 1) * b)) :=
    fun k w => (w.1, w.2 k)
  have mv : ∀ k, Measurable (v k) := fun k => measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
  let J₀ : Pt K b → (𝒰 × Equiv.Perm (Fin ((K - 1) * b))) × (Pt K b → Z) → ℝ := fun p q =>
    f q.1.1 p.1 (fun j => q.2 (slot K b p.1 (q.1.2 j))) (q.2 p)
      - ∫ z, f q.1.1 p.1 (fun j => q.2 (slot K b p.1 (q.1.2 j))) z ∂P
  have ms' : ∀ p : Pt K b, Measurable fun q : (𝒰 × Equiv.Perm (Fin ((K - 1) * b))) × (Pt K b → Z) =>
      fun j => q.2 (slot K b p.1 (q.1.2 j)) := fun p =>
    (measurable_slots p.1).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have m1 : ∀ p : Pt K b, Measurable fun q : (𝒰 × Equiv.Perm (Fin ((K - 1) * b))) × (Pt K b → Z) =>
      f q.1.1 p.1 (fun j => q.2 (slot K b p.1 (q.1.2 j))) (q.2 p) := fun p =>
    (hf p.1).comp ((measurable_fst.comp measurable_fst).prodMk
      ((ms' p).prodMk ((measurable_pi_apply p).comp measurable_snd)))
  have mJ : ∀ p, Measurable (J₀ p) := fun p => by
    refine (m1 p).sub ?_
    have m2 : Measurable fun t : ((𝒰 × Equiv.Perm (Fin ((K - 1) * b))) × (Pt K b → Z)) × Z =>
        f t.1.1.1 p.1 (fun j => t.1.2 (slot K b p.1 (t.1.1.2 j))) t.2 :=
      (hf p.1).comp (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
        (((ms' p).comp measurable_fst).prodMk measurable_snd))
    exact (m2.stronglyMeasurable.integral_prod_right').measurable
  refine avgSym_of v J₀ mv mJ (fun p w x => rfl) fun p σ h1 h2' => ?_
  let τ : Equiv.Perm (Fin ((K - 1) * b)) :=
    ((slot K b p.1).trans (σ.subtypePerm h2')).trans (slot K b p.1).symm
  have hτ : ∀ j, ((slot K b p.1 (τ j) : {q // q ∈ outFold K b p.1}) : Pt K b) = σ (slot K b p.1 j) := fun j => by
    show ((slot K b p.1 ((slot K b p.1).symm (σ.subtypePerm h2' (slot K b p.1 j))) :
      {q // q ∈ outFold K b p.1}) : Pt K b) = _
    rw [Equiv.apply_symm_apply]; rfl
  have mT : MeasurePreserving (fun a : 𝒰 × Equiv.Perm (Fin ((K - 1) * b)) => (a.1, τ * a.2))
      ((ν.map Prod.fst).prod (uniformOn univ)) ((ν.map Prod.fst).prod (uniformOn univ)) :=
    (MeasurePreserving.id _).prod (uniformOn_mul_left τ)
  refine ⟨fun w => (w.1, τ * w.2 p.1), mT.measurable.comp (mv p.1), ?_, fun w x => ?_⟩
  · have e : (fun w : 𝒰 × (Fin K → Equiv.Perm (Fin ((K - 1) * b))) => (w.1, τ * w.2 p.1))
        = (fun a : 𝒰 × Equiv.Perm (Fin ((K - 1) * b)) => (a.1, τ * a.2)) ∘ v p.1 := rfl
    rw [e, ← Measure.map_map mT.measurable (mv p.1)]
    show Measure.map _ (ν.map fun w => (w.1, w.2 p.1)) = ν.map fun w => (w.1, w.2 p.1)
    rw [hu p.1, mT.map_eq]
  · have e : (fun j => x (slot K b p.1 ((τ * w.2 p.1) j))) = fun j => (x ∘ σ) (slot K b p.1 (w.2 p.1 j)) :=
      funext fun j => congrArg x (hτ (w.2 p.1 j))
    show f w.1 p.1 (fun j => x (slot K b p.1 ((τ * w.2 p.1) j))) (x p)
        - ∫ z, f w.1 p.1 (fun j => x (slot K b p.1 ((τ * w.2 p.1) j))) z ∂P
      = f w.1 p.1 (fun j => (x ∘ σ) (slot K b p.1 (w.2 p.1 j))) ((x ∘ σ) p)
        - ∫ z, f w.1 p.1 (fun j => (x ∘ σ) (slot K b p.1 (w.2 p.1 j))) z ∂P
    rw [e, Function.comp_apply (f := x) (g := σ) (x := p), h1 p (notMem_outFold p)]

theorem blind_bounds_order (hK : 2 ≤ K) (hb : 1 ≤ b) (f : 𝒰 → Fin K → (Fin ((K - 1) * b) → Z) → Z → ℝ)
    (hf : ∀ k, Measurable fun t : 𝒰 × (Fin ((K - 1) * b) → Z) × Z => f t.1 k t.2.1 t.2.2)
    (hu : ∀ k, ν.map (fun w => (w.1, w.2 k)) = (ν.map Prod.fst).prod (uniformOn univ))
    (h2 : ∀ p : Pt K b, MemLp (fun u : (𝒰 × (Fin K → Equiv.Perm (Fin ((K - 1) * b)))) × (Pt K b → Z) =>
      gTable (gOrd f) u.1 u.2 p) 2 (ν.prod (sampleLaw K b P))) :
    TwoSided ν P (gOrd f) :=
  blind_bounds hK hb (held_order hf h2) (avgSym_order hf hu)

end Order

section Split
variable {𝒲 ℰ Z : Type*} {K b : ℕ}

/-- A learner with a random split. `π w p` is the original number of the point in cell `p`, and
`E w k` is the exogenous information available to fold `k` (training order, seed). The model of
fold `k` reads only `E w k`, the set of original numbers of its training set and the data at
these numbers. `x` is the data read by cells and `x ∘ (π w)⁻¹` the data by original numbers;
since the data are i.i.d. and independent of `w`, both readings have the same law. -/
def gSplit (π : 𝒲 → Equiv.Perm (Pt K b)) (E : 𝒲 → Fin K → ℰ)
    (h : ℰ → Fin K → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ) : Learner 𝒲 Z K b :=
  fun w k x z => h (E w k) k ((outFold K b k).map (π w).toEmbedding) (x ∘ (π w).symm) z

variable [MeasurableSpace 𝒲] [MeasurableSpace ℰ] [MeasurableSpace Z] {ω : Measure 𝒲} [IsProbabilityMeasure ω]
  {P : Measure Z} [IsProbabilityMeasure P]

lemma measurable_split {h : ℰ → Fin K → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ}
    (hh : ∀ k S, Measurable fun t : ℰ × (Pt K b → Z) × Z => h t.1 k S t.2.1 t.2.2) (p : Pt K b) :
    Measurable fun q : (Equiv.Perm (Pt K b) × ℰ) × (Pt K b → Z) =>
      h q.1.2 p.1 ((outFold K b p.1).map q.1.1.toEmbedding) (q.2 ∘ q.1.1.symm) (q.2 p) := by
  have mfix : Measurable fun q : Equiv.Perm (Pt K b) × (ℰ × (Pt K b → Z)) =>
      h q.2.1 p.1 ((outFold K b p.1).map q.1.toEmbedding) (q.2.2 ∘ q.1.symm) (q.2.2 p) :=
    measurable_from_prod_countable_right fun ρ =>
      (hh p.1 ((outFold K b p.1).map ρ.toEmbedding)).comp
        (measurable_fst.prodMk (((measurable_comp_idx ρ.symm).comp measurable_snd).prodMk
          ((measurable_pi_apply p).comp measurable_snd)))
  exact mfix.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

omit [IsProbabilityMeasure ω] [IsProbabilityMeasure P] in
lemma held_split {π : 𝒲 → Equiv.Perm (Pt K b)} {E : 𝒲 → Fin K → ℰ}
    (mπ : Measurable π) (mE : ∀ k, Measurable fun w => E w k)
    {h : ℰ → Fin K → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ}
    (hh : ∀ k S, Measurable fun t : ℰ × (Pt K b → Z) × Z => h t.1 k S t.2.1 t.2.2)
    (hdep : ∀ e k S y y', (∀ i ∈ S, y i = y' i) → h e k S y = h e k S y')
    (h2 : ∀ p : Pt K b, MemLp (fun u : 𝒲 × (Pt K b → Z) => gTable (gSplit π E h) u.1 u.2 p) 2
      (ω.prod (sampleLaw K b P))) : Held ω P (gSplit π E h) := by
  refine ⟨fun w k x x' hx => ?_, fun p => ?_, h2⟩
  · refine hdep _ _ _ _ _ fun i hi => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hi
    show x ((π w).symm (π w q)) = x' ((π w).symm (π w q))
    rw [Equiv.symm_apply_apply]; exact hx q (mem_outFold.1 hq)
  · exact (measurable_split hh p).comp
      (((mπ.prodMk (mE p.1)).comp measurable_fst).prodMk measurable_snd)

omit [IsProbabilityMeasure ω] in
lemma avgSym_split {π : 𝒲 → Equiv.Perm (Pt K b)} {E : 𝒲 → Fin K → ℰ}
    (mπ : Measurable π) (mE : ∀ k, Measurable fun w => E w k)
    {h : ℰ → Fin K → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ}
    (hh : ∀ k S, Measurable fun t : ℰ × (Pt K b → Z) × Z => h t.1 k S t.2.1 t.2.2)
    (hu : ∀ k (σ : Equiv.Perm (Pt K b)), (∀ q : Pt K b, q.1 = k → σ q = q) →
      ω.map (fun w => (π w * σ, E w k)) = ω.map (fun w => (π w, E w k))) :
    AvgSym ω P (gSplit π E h) := by
  let v : Fin K → 𝒲 → Equiv.Perm (Pt K b) × ℰ := fun k w => (π w, E w k)
  have mv : ∀ k, Measurable (v k) := fun k => mπ.prodMk (mE k)
  let J₀ : Pt K b → (Equiv.Perm (Pt K b) × ℰ) × (Pt K b → Z) → ℝ := fun p q =>
    h q.1.2 p.1 ((outFold K b p.1).map q.1.1.toEmbedding) (q.2 ∘ q.1.1.symm) (q.2 p)
      - ∫ z, h q.1.2 p.1 ((outFold K b p.1).map q.1.1.toEmbedding) (q.2 ∘ q.1.1.symm) z ∂P
  have mre : Measurable fun q : (Equiv.Perm (Pt K b) × ℰ) × (Pt K b → Z) => (q.1.1, (q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have mfixR : ∀ p : Pt K b, Measurable fun q : Equiv.Perm (Pt K b) × (ℰ × (Pt K b → Z)) =>
      ∫ z, h q.2.1 p.1 ((outFold K b p.1).map q.1.toEmbedding) (q.2.2 ∘ q.1.symm) z ∂P := fun p =>
    measurable_from_prod_countable_right fun ρ => by
      have m2 : Measurable fun t : (ℰ × (Pt K b → Z)) × Z =>
          h t.1.1 p.1 ((outFold K b p.1).map ρ.toEmbedding) (t.1.2 ∘ ρ.symm) t.2 :=
        (hh p.1 ((outFold K b p.1).map ρ.toEmbedding)).comp
          ((measurable_fst.comp measurable_fst).prodMk
            (((measurable_comp_idx ρ.symm).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
      exact (m2.stronglyMeasurable.integral_prod_right').measurable
  have mJ : ∀ p, Measurable (J₀ p) := fun p => (measurable_split hh p).sub ((mfixR p).comp mre)
  refine avgSym_of v J₀ mv mJ (fun p w x => rfl) fun p σ h1 h2' => ?_
  have h1' : ∀ q : Pt K b, q.1 = p.1 → σ⁻¹ q = q := fun q hq => by
    have : σ q = q := h1 q fun hh => mem_outFold.1 hh hq
    rw [Equiv.Perm.inv_eq_iff_eq]; exact this.symm
  have hS : (outFold K b p.1).map (σ⁻¹).toEmbedding = outFold K b p.1 :=
    Finset.eq_of_subset_of_card_le (fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
      refine (h2' _).1 ?_
      show σ (σ⁻¹ i) ∈ _
      have : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
      rw [this]; exact hi) (by rw [Finset.card_map])
  refine ⟨fun w => (π w * σ⁻¹, E w p.1), ?_, hu p.1 σ⁻¹ h1', fun w x => ?_⟩
  · exact (Measurable.of_discrete (f := fun ρ : Equiv.Perm (Pt K b) => ρ * σ⁻¹)).comp mπ |>.prodMk (mE p.1)
  · have e1 : (outFold K b p.1).map (π w * σ⁻¹).toEmbedding = (outFold K b p.1).map (π w).toEmbedding := by
      conv_rhs => rw [← hS, Finset.map_map]
      rfl
    have e2 : x ∘ (π w * σ⁻¹).symm = (x ∘ σ) ∘ (π w).symm := by
      funext i
      show x ((π w * σ⁻¹)⁻¹ i) = x (σ ((π w)⁻¹ i))
      rw [mul_inv_rev, inv_inv]; rfl
    show h (E w p.1) p.1 ((outFold K b p.1).map (π w * σ⁻¹).toEmbedding) (x ∘ (π w * σ⁻¹).symm) (x p)
        - ∫ z, h (E w p.1) p.1 ((outFold K b p.1).map (π w * σ⁻¹).toEmbedding) (x ∘ (π w * σ⁻¹).symm) z ∂P
      = h (E w p.1) p.1 ((outFold K b p.1).map (π w).toEmbedding) ((x ∘ σ) ∘ (π w).symm) ((x ∘ σ) p)
        - ∫ z, h (E w p.1) p.1 ((outFold K b p.1).map (π w).toEmbedding) ((x ∘ σ) ∘ (π w).symm) z ∂P
    rw [e1, e2, Function.comp_apply (f := x) (g := σ) (x := p), h1 p (notMem_outFold p)]

theorem blind_bounds_split (hK : 2 ≤ K) (hb : 1 ≤ b) {π : 𝒲 → Equiv.Perm (Pt K b)} {E : 𝒲 → Fin K → ℰ}
    (mπ : Measurable π) (mE : ∀ k, Measurable fun w => E w k)
    (h : ℰ → Fin K → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ)
    (hh : ∀ k S, Measurable fun t : ℰ × (Pt K b → Z) × Z => h t.1 k S t.2.1 t.2.2)
    (hdep : ∀ e k S y y', (∀ i ∈ S, y i = y' i) → h e k S y = h e k S y')
    (hu : ∀ k (σ : Equiv.Perm (Pt K b)), (∀ q : Pt K b, q.1 = k → σ q = q) →
      ω.map (fun w => (π w * σ, E w k)) = ω.map (fun w => (π w, E w k)))
    (h2 : ∀ p : Pt K b, MemLp (fun u : 𝒲 × (Pt K b → Z) => gTable (gSplit π E h) u.1 u.2 p) 2
      (ω.prod (sampleLaw K b P))) :
    TwoSided ω P (gSplit π E h) :=
  blind_bounds hK hb (held_split mπ mE hh hdep h2) (avgSym_split mπ mE hh hu)

end Split

end PriceOfTable
