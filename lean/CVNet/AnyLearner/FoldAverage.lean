import CVNet.AnyLearner.Interface
/-! # Replacing the held-out points of one fold

`refill k x y` replaces the points of fold `k` in `x` by those of an independent copy `y`. The models
trained without fold `k` do not see the difference, so an average over a new point is an average
over the `b` points of the fold. This turns a bound for a sum over a fold, valid on an event of high
probability, into a bound for the expectation at a new point (`new_point_le`). -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- `x` with the points of fold `k` replaced by those of `y`. -/
def refill (k : Fin K) (x y : Pt K b → Z) : Pt K b → Z := fun p => if p.1 = k then y p else x p

theorem refill_same (k : Fin K) (x y : Pt K b → Z) (i : Fin b) : refill k x y (k, i) = y (k, i) := by
  simp [refill]

theorem refill_other {k : Fin K} (x y : Pt K b → Z) {p : Pt K b} (h : p.1 ≠ k) :
    refill k x y p = x p := by simp [refill, h]

theorem measurable_refill (k : Fin K) :
    Measurable fun q : (Pt K b → Z) × (Pt K b → Z) => refill k q.1 q.2 := by
  refine Measurable.of_eval fun p => ?_
  by_cases h : p.1 = k
  · simp only [refill, h, ite_true]
    exact (measurable_pi_apply p).comp measurable_snd
  · simp only [refill, h, ite_false]
    exact (measurable_pi_apply p).comp measurable_fst

variable (P : Measure Z) [IsProbabilityMeasure P]

theorem map_refill (k : Fin K) :
    ((sampleLaw K b P).prod (sampleLaw K b P)).map (fun q => refill k q.1 q.2) = sampleLaw K b P := by
  symm
  unfold sampleLaw
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_refill k) (MeasurableSet.univ_pi hs)]
  have h : (fun q : (Pt K b → Z) × (Pt K b → Z) => refill k q.1 q.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi fun p => if p.1 = k then Set.univ else s p)
        ×ˢ (Set.univ.pi fun p => if p.1 = k then s p else Set.univ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      constructor <;> intro p <;> have := h p <;> by_cases hp : p.1 = k <;> simp_all [refill]
    · rintro ⟨h1, h2⟩ p
      have h1 := h1 p
      have h2 := h2 p
      by_cases hp : p.1 = k <;> simp_all [refill]
  rw [h, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.1 = k <;> simp [hp]

theorem integral_refill (k : Fin K) {F : (Pt K b → Z) → ℝ} (hF : BM F) :
    ∫ x, F x ∂sampleLaw K b P = ∫ x, (∫ y, F (refill k x y) ∂sampleLaw K b P) ∂sampleLaw K b P := by
  conv_lhs => rw [← map_refill P k]
  rw [integral_map (measurable_refill k).aemeasurable hF.1.aestronglyMeasurable, integral_prod]
  exact (hF.comp (measurable_refill k)).integrable

theorem integral_eval_sample (p : Pt K b) {g : Z → ℝ} (hg : Measurable g) :
    ∫ y, g (y p) ∂sampleLaw K b P = ∫ ζ, g ζ ∂P := by
  have h := (measurePreserving_eval (fun _ : Pt K b => P) p).map_eq
  unfold sampleLaw
  conv_rhs => rw [← h]
  rw [integral_map (measurable_pi_apply p).aemeasurable hg.aestronglyMeasurable]

/-- Probability of the event `E` when the points of fold `k` are drawn again. -/
noncomputable def foldProb (E : Set (Pt K b → Z)) (k : Fin K) (x : Pt K b → Z) : ℝ :=
  ∫ y, E.indicator (fun _ => (1 : ℝ)) (refill k x y) ∂sampleLaw K b P

omit [IsProbabilityMeasure P] in
theorem bm_indicator_one {E : Set (Pt K b → Z)} (hE : MeasurableSet E) :
    BM (E.indicator fun _ => (1 : ℝ)) :=
  ⟨measurable_const.indicator hE, 1, fun x => by
    by_cases h : x ∈ E <;> simp [h]⟩

theorem bm_foldProb {E : Set (Pt K b → Z)} (hE : MeasurableSet E) (k : Fin K) :
    BM (foldProb P E k) :=
  BM.integral_right (F := fun q : (Pt K b → Z) × (Pt K b → Z) =>
    E.indicator (fun _ => (1 : ℝ)) (refill k q.1 q.2))
    ((bm_indicator_one hE).comp (measurable_refill k)) (sampleLaw K b P)

theorem foldProb_nonneg (E : Set (Pt K b → Z)) (k : Fin K) (x : Pt K b → Z) : 0 ≤ foldProb P E k x :=
  integral_nonneg fun _y => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem foldProb_le_one {E : Set (Pt K b → Z)} (hE : MeasurableSet E) (k : Fin K) (x : Pt K b → Z) :
    foldProb P E k x ≤ 1 := by
  have h : foldProb P E k x ≤ ∫ _y, (1 : ℝ) ∂sampleLaw K b P := by
    refine integral_mono ?_ (integrable_const _) fun y => ?_
    · exact ((bm_indicator_one hE).comp ((measurable_refill k).comp
        (measurable_const.prodMk measurable_id))).integrable
    · by_cases h : refill k x y ∈ E <;> simp [h]
  simpa using h

theorem integral_foldProb {E : Set (Pt K b → Z)} (hE : MeasurableSet E) (k : Fin K) :
    ∫ x, foldProb P E k x ∂sampleLaw K b P = (sampleLaw K b P).real E := by
  unfold foldProb
  rw [← integral_refill P k (bm_indicator_one hE), integral_indicator_const _ hE]
  simp

/-- **From a fold to a new point.** `G x ζ` depends on `x` only through the points outside fold `k`. If
the sum of `G` over the points of the fold is at most `T` on `E` and at most `T'` everywhere, then
`b E_ζ G(x, ζ) ≤ T + T' P(Eᶜ | points outside fold k)`, for every `x`. -/
theorem new_point_le (k : Fin K) {G : (Pt K b → Z) → Z → ℝ} (hG : BM fun q : (Pt K b → Z) × Z => G q.1 q.2)
    (hup : ∀ x y, G (refill k x y) = G x) {E : Set (Pt K b → Z)} (hE : MeasurableSet E) {T T' : ℝ}
    (_hT' : 0 ≤ T') (h1 : ∀ x ∈ E, ∑ i : Fin b, G x (x (k, i)) ≤ T)
    (h2 : ∀ x, ∑ i : Fin b, G x (x (k, i)) ≤ T + T') (x : Pt K b → Z) :
    b * ∫ ζ, G x ζ ∂P ≤ T + T' * foldProb P Eᶜ k x := by
  have bG : BM (G x) := hG.comp (measurable_const.prodMk measurable_id)
  have e : ∫ y, ∑ i : Fin b, G x (y (k, i)) ∂sampleLaw K b P = b * ∫ ζ, G x ζ ∂P := by
    rw [integral_finsetSum _ fun i _ => (bG.comp (measurable_pi_apply (k, i))).integrable]
    simp only [integral_eval_sample P _ bG.1]
    simp
  rw [← e]
  have b1 : BM fun y => (Eᶜ).indicator (fun _ => (1 : ℝ)) (refill k x y) :=
    (bm_indicator_one hE.compl).comp ((measurable_refill k).comp (measurable_const.prodMk measurable_id))
  have h3 : ∫ y, ∑ i : Fin b, G x (y (k, i)) ∂sampleLaw K b P
      ≤ ∫ y, (T + T' * (Eᶜ).indicator (fun _ => (1 : ℝ)) (refill k x y)) ∂sampleLaw K b P := by
    refine integral_mono (BM.sum _ fun i _ => bG.comp (measurable_pi_apply (k, i))).integrable
      ((BM.const T).add (b1.const_mul T')).integrable fun y => ?_
    have h4 : ∑ i : Fin b, G x (y (k, i)) = ∑ i : Fin b, G (refill k x y) (refill k x y (k, i)) := by
      simp only [hup, refill_same]
    show ∑ i : Fin b, G x (y (k, i)) ≤ T + T' * (Eᶜ).indicator (fun _ => (1 : ℝ)) (refill k x y)
    rw [h4]
    by_cases h : refill k x y ∈ E
    · have := h1 _ h
      simpa [h] using this
    · have := h2 (refill k x y)
      simpa [h] using this
  refine h3.trans (le_of_eq ?_)
  rw [integral_add (BM.const T).integrable (b1.const_mul T').integrable, integral_const_mul]
  simp [foldProb]

end

end CVNet
