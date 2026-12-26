import Reciprocity.SurplusOrder
import Reciprocity.HeadlineOwnSwap
/-! # The parts for fits that draw their own randomness

The learner reads its rows as a list and draws `w` afresh for each fit. The mean of its centred loss when some rows are given, taken over
the other rows and over `w`, is `avg` of the averaged learner, and the parts are those of the averaged learner. The mean variance over `w`
is the difference of the two second moments. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity.Surplus

attribute [local irreducible] gl glL

section Means
variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {θ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure θ] {n j : ℕ}

/-- The mean of the centred loss when the rows `A` of `t` are given. -/
theorem mean_given (h : SqAtL T P (ν.prod θ) n) (hQ : IsMean T θ Q) {M : 𝒰 → List Z → Z → ℝ}
    (hM : ∀ u l z, M u l z = ∫ q : (Fin (n - l.length) → Z) × 𝒲, glL T P (u, q.2) (l ++ List.ofFn q.1) z ∂(Measure.pi fun _ => P).prod θ)
    (hj : j ≤ n) (A : Finset (Fin j)) :
    ∀ᵐ q : 𝒰 × (Fin j → Z) × Z ∂ν.prod ((Measure.pi fun _ => P).prod P),
      M q.1 (A.sort.map q.2.1) q.2.2 = avg Q P (n - A.card) q.1 (A.val.map q.2.1) q.2.2 := by
  have hM' : ∀ (r : ℕ) u l z, n - l.length = r →
      M u l z = ∫ q : (Fin r → Z) × 𝒲, glL T P (u, q.2) (l ++ List.ofFn q.1) z ∂(Measure.pi fun _ => P).prod θ := by
    rintro _ u l z rfl
    exact hM u l z
  have hs : ((A.sort : List (Fin j)) : Multiset (Fin j)) = A.val := Finset.sort_eq A (· ≤ ·)
  obtain ⟨t, t1, -, t3⟩ := enumL (Z := Z) hs rfl
  obtain ⟨m, m1, m2⟩ := layout P ν (rest hj A)
  have mp := m1.comp (((MeasurePreserving.id ν).prod ((Measure.measurePreserving_swap.comp
    ((PriceOfTable.mp_comp_inj P t1).prod (MeasurePreserving.id P))))).prod (MeasurePreserving.id (Measure.pi fun _ : Fin (n - A.card) => P)))
  have a := (own_partial h hQ mp (U := fun w => w.1) (L := fun q => A.sort.map q.1.2.1 ++ List.ofFn q.2) (z := fun w => w.2.2) fun q => by
    obtain ⟨k1, k2, k3⟩ := m2 ((q.1.1, (q.1.2.2, q.1.2.1 ∘ t)), q.2)
    refine ⟨k1, k2.trans ?_, k3⟩
    show List.ofFn (q.1.2.1 ∘ t) ++ List.ofFn q.2 = A.sort.map q.1.2.1 ++ List.ofFn q.2
    rw [t3]).2
  filter_upwards [a] with q hq
  rw [hM' (n - A.card) _ _ _ (by rw [List.length_map, Finset.length_sort]), hq]
  unfold avg
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show gl Q P q.1 ((A.sort.map q.2.1 ++ List.ofFn y : List Z) : Multiset Z) q.2.2 = gl Q P q.1 (A.val.map q.2.1 + rows y) q.2.2
  rw [rows_ofFn, ← Multiset.coe_add, coe_map hs]

/-- The parts in the statements, which are written with lists, are the parts of the averaged learner. -/
theorem part_given (h : SqAtL T P (ν.prod θ) n) (hQ : IsMean T θ Q) {M : 𝒰 → List Z → Z → ℝ}
    (hM : ∀ u l z, M u l z = ∫ q : (Fin (n - l.length) → Z) × 𝒲, glL T P (u, q.2) (l ++ List.ofFn q.1) z ∂(Measure.pi fun _ => P).prod θ)
    {H : (j : ℕ) → 𝒰 → (Fin j → Z) → Z → ℝ}
    (hH : ∀ j u t z, H j u t z = ∑ A : Finset (Fin j), (-1) ^ (j - A.card) * M u (A.sort.map t) z) (hj : j ≤ n) :
    ∀ᵐ q : 𝒰 × (Fin j → Z) × Z ∂ν.prod ((Measure.pi fun _ => P).prod P), H j q.1 q.2.1 q.2.2 = part Q P n j q.1 q.2.1 q.2.2 := by
  filter_upwards [ae_all_iff.2 fun A : Finset (Fin j) => mean_given h hQ hM hj A] with q hq
  rw [hH]
  exact Finset.sum_congr rfl fun A _ => by rw [hq A]

omit [MeasurableSpace 𝒰] in
lemma avg_zero (u : 𝒰) (S : Multiset Z) (z : Z) : avg Q P 0 u S z = gl Q P u S z := by
  unfold avg
  have e : ∀ y : Fin 0 → Z, rows y = 0 := fun y => rfl
  simp only [e, add_zero, integral_const, probReal_univ, one_smul]

/-- The centred loss of the averaged learner has the second moment `ov n n`. -/
lemma mean_second (h : SqAt Q P ν n) :
    MemLp (fun q : 𝒰 × (Fin n → Z) × Z => gl Q P q.1 (rows q.2.1) q.2.2) 2 (ν.prod ((Measure.pi fun _ => P).prod P)) ∧
    ∫ q : 𝒰 × (Fin n → Z) × Z, gl Q P q.1 (rows q.2.1) q.2.2 ^ 2 ∂ν.prod ((Measure.pi fun _ => P).prod P) = ov Q P ν n n := by
  refine ⟨h.gsq, ?_⟩
  have e := avg_mul h (univ : Finset (Fin n)) univ (r := 0) (r' := 0) (by simp) (by simp)
  rw [Finset.inter_self, Finset.card_univ, Fintype.card_fin] at e
  simp only [avg_zero] at e
  simp only [sq]
  exact e

/-- The mean variance over the fresh randomness. -/
theorem own_var (h : SqAtL T P (ν.prod θ) n) (hQ : IsMean T θ Q) :
    ∫ q : 𝒰 × (Fin n → Z) × Z, Var[fun w => glL T P (q.1, w) (List.ofFn q.2.1) q.2.2; θ] ∂ν.prod ((Measure.pi fun _ => P).prod P)
      = ownD T P (ν.prod θ) n - ov Q P ν n n := by
  obtain ⟨g1, g2⟩ := glL_avg h hQ (Ladder.mp_assoc' ν (Measure.pi fun _ : Fin n => P) P) (U := fun q => q.1)
    (L := fun q => List.ofFn q.2.1) (z := fun q => q.2.2) fun q => ⟨rfl, rfl, rfl⟩
  have mp := Ladder.mp_right_comm ν ((Measure.pi fun _ : Fin n => P).prod P) θ
  have m : Measurable fun q : (𝒰 × (Fin n → Z) × Z) × 𝒲 => glL T P (q.1.1, q.2) (List.ofFn q.1.2.1) q.1.2.2 := h.gmeas.comp mp.measurable
  have i := g1.integrable_sq
  have e : ∫ q : 𝒰 × (Fin n → Z) × Z, ∫ w, glL T P (q.1, w) (List.ofFn q.2.1) q.2.2 ^ 2 ∂θ ∂ν.prod ((Measure.pi fun _ => P).prod P)
      = ownD T P (ν.prod θ) n :=
    (integral_prod _ i).symm.trans (Ladder.mp_integral mp h.gsq.integrable_sq.aestronglyMeasurable)
  obtain ⟨s1, s2⟩ := mean_second (h.mean hQ)
  rw [← e, ← s2, ← integral_sub i.integral_prod_left s1.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [g2, i.prod_right_ae] with q hq hi
  have hm : Measurable fun w => glL T P (q.1, w) (List.ofFn q.2.1) q.2.2 := m.comp measurable_prodMk_left
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi), rows_ofFn, ← hq.2]
  rfl

end Means

end Reciprocity.Surplus
