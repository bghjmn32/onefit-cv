import Reciprocity.OwnFolds
/-! # Error bars when every fit draws its own randomness

The within-fold sample variance reads the within part. The mean product of a fold model and of one more fit is that of the averaged
learners, so their mean squared difference is known exactly when both have the same size, and from below when rows are removed. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Late
variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  {μ₁ : Measure α} {μ₂ : Measure β} {μ₃ : Measure γ} {μ₄ : Measure δ}
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄]

/-- The last coordinate is moved next to the second. -/
lemma mp_late : MeasurePreserving (fun q : (α × (β × γ)) × δ => (q.1.1, ((q.1.2.1, q.2), q.1.2.2)))
    ((μ₁.prod (μ₂.prod μ₃)).prod μ₄) (μ₁.prod ((μ₂.prod μ₄).prod μ₃)) := by
  have a1 := measurePreserving_prodAssoc μ₁ (μ₂.prod μ₃) μ₄
  have a2 := measurePreserving_prodAssoc μ₂ μ₃ μ₄
  have a3 := (MeasurePreserving.id μ₂).prod (Measure.measurePreserving_swap (μ := μ₃) (ν := μ₄))
  have a4 := (measurePreserving_prodAssoc μ₂ μ₄ μ₃).symm MeasurableEquiv.prodAssoc
  exact ((MeasurePreserving.id μ₁).prod (a4.comp (a3.comp a2))).comp a1

end Late

section Own
variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {n n' K b : ℕ}

/-- The sample variance of the held-out losses of one model. -/
theorem one_readingL {𝒮 : Type*} [MeasurableSpace 𝒮] {σ : Measure 𝒮} [IsProbabilityMeasure σ] {T : 𝒮 → List Z → Z → ℝ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {B A : Finset ι} {l : List ι} (h : SqAtL T P σ n) (hl : (l : Multiset ι) = A.val) (hA : A.card = n)
    (hB2 : 2 ≤ B.card) (hB : ∀ p ∈ B, p ∉ A) :
    Integrable (fun w : (ι → Z) × 𝒮 => svar B fun p => T w.2 (l.map w.1) (w.1 p)) ((Measure.pi fun _ : ι => P).prod σ) ∧
    ∫ w : (ι → Z) × 𝒮, svar B (fun p => T w.2 (l.map w.1) (w.1 p)) ∂(Measure.pi fun _ : ι => P).prod σ = ownD T P σ n := by
  rw [← (h.train hl hA).2.2]
  refine (unseenL h hl hA hB).reading hB2 (d := fun p w => T w.2 (l.map w.1) (w.1 p))
    (s := fun w => ∫ ζ, T w.2 (l.map w.1) ζ ∂P) fun p _ w => ?_
  show _ = (T w.2 (l.map w.1) (w.1 p) - ∫ ζ, T w.2 (l.map w.1) ζ ∂P) + _
  ring

/-- The sample variance of the differences of the held-out losses of two models. -/
theorem two_readingL {𝒮 : Type*} [MeasurableSpace 𝒮] {σ : Measure 𝒮} [IsProbabilityMeasure σ] {T T' : 𝒮 → List Z → Z → ℝ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {B A A' : Finset ι} {l l' : List ι} (h : SqAtL T P σ n) (h' : SqAtL T' P σ n')
    (hl : (l : Multiset ι) = A.val) (hl' : (l' : Multiset ι) = A'.val) (hA : A.card = n) (hA' : A'.card = n')
    (hB2 : 2 ≤ B.card) (hB : ∀ p ∈ B, p ∉ A) (hB' : ∀ p ∈ B, p ∉ A') :
    Integrable (fun w : (ι → Z) × 𝒮 => svar B fun p => T w.2 (l.map w.1) (w.1 p) - T' w.2 (l'.map w.1) (w.1 p))
      ((Measure.pi fun _ : ι => P).prod σ) ∧
    ∫ w : (ι → Z) × 𝒮, svar B (fun p => T w.2 (l.map w.1) (w.1 p) - T' w.2 (l'.map w.1) (w.1 p)) ∂(Measure.pi fun _ : ι => P).prod σ
      = ∫ w, (freshL T P l w - freshL T' P l' w) ^ 2 ∂(Measure.pi fun _ : ι => P).prod (σ.prod P) := by
  refine (unseen_diffL h h' hl hl' hA hA' hB hB').reading hB2
    (d := fun p w => T w.2 (l.map w.1) (w.1 p) - T' w.2 (l'.map w.1) (w.1 p))
    (s := fun w => ∫ ζ, T w.2 (l.map w.1) ζ ∂P - ∫ ζ, T' w.2 (l'.map w.1) ζ ∂P) fun p _ w => ?_
  show _ = (T w.2 (l.map w.1) (w.1 p) - ∫ ζ, T w.2 (l.map w.1) ζ ∂P)
    - (T' w.2 (l'.map w.1) (w.1 p) - ∫ ζ, T' w.2 (l'.map w.1) ζ ∂P) + _
  ring

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] in
/-- The deviation of the cross-validation average from the mean risk of the fold models, for a family of learners. -/
lemma family_dev {𝒮 : Type*} [MeasurableSpace 𝒮] (F : Fin K → 𝒮 → List Z → Z → ℝ) (l : Fin K → List (Fin K × Fin b)) (hK : 1 ≤ K)
    (hb : 1 ≤ b) (q : (Fin K × Fin b → Z) × 𝒮) :
    (∑ p : Fin K × Fin b, F p.1 q.2 ((l p.1).map q.1) (q.1 p)) / (K * b) - (∑ k, ∫ ζ, F k q.2 ((l k).map q.1) ζ ∂P) / K
      = (∑ p : Fin K × Fin b, atRow (freshL (F p.1) P (l p.1)) p q) / (K * b) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have e : ∑ p : Fin K × Fin b, atRow (freshL (F p.1) P (l p.1)) p q
      = ∑ p : Fin K × Fin b, F p.1 q.2 ((l p.1).map q.1) (q.1 p) - b * ∑ k, ∫ ζ, F k q.2 ((l k).map q.1) ζ ∂P := by
    unfold atRow freshL glL
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type (f := fun p : Fin K × Fin b => ∫ ζ, F p.1 q.2 ((l p.1).map q.1) ζ ∂P)]
    simp [Finset.mul_sum]
  rw [e]; field_simp

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] [MeasurableSpace 𝒲] in
lemma fresh_foldFit {ι : Type*} (l : List ι) (k : Fin K) (x : ι → Z) (u : 𝒰) (s : (Fin K → 𝒲) × 𝒲) (z : Z) :
    freshL (foldFit T k) P l (x, ((u, s), z)) = freshL T P l (x, ((u, s.1 k), z)) := rfl

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] [MeasurableSpace 𝒲] in
lemma fresh_newFit {ι : Type*} (l : List ι) (x : ι → Z) (u : 𝒰) (s : (Fin K → 𝒲) × 𝒲) (z : Z) :
    freshL (newFit K T) P l (x, ((u, s), z)) = freshL T P l (x, ((u, s.2), z)) := rfl

attribute [local irreducible] gl glL

lemma ownD_newFit (h : SqAtL T P (ν.prod κ) n) : ownD (newFit K T) P (seedLaw ν κ K) n = ownD T P (ν.prod κ) n :=
  ownD_reseed (T := T) (φ := fun s : 𝒰 × ((Fin K → 𝒲) × 𝒲) => (s.1, s.2.2)) mp_new_seed h

/-- Averaging over the fresh seed reduces the second moment. -/
theorem own_mean_le (h : SqAtL T P (ν.prod κ) n) (hQ : IsMean T κ Q) : ov Q P ν n n ≤ ownD T P (ν.prod κ) n := by
  have hl : ((List.finRange n : List (Fin n)) : Multiset (Fin n)) = (univ : Finset (Fin n)).val := rfl
  have hA : (univ : Finset (Fin n)).card = n := by rw [Finset.card_univ, Fintype.card_fin]
  obtain ⟨F1, F2, F3⟩ := h.train hl hA
  have mp := mp_late (μ₁ := Measure.pi fun _ : Fin n => P) (μ₂ := ν) (μ₃ := P) (μ₄ := κ)
  have j := partial_mean_sq (F1.comp mp.measurable) (F2.comp_measurePreserving mp)
  have eR : ∫ q : ((Fin n → Z) × (𝒰 × Z)) × 𝒲, freshL T P (List.finRange n) (q.1.1, ((q.1.2.1, q.2), q.1.2.2)) ^ 2
      ∂((Measure.pi fun _ : Fin n => P).prod (ν.prod P)).prod κ = ownD T P (ν.prod κ) n :=
    (Ladder.mp_integral mp F2.integrable_sq.aestronglyMeasurable).trans F3
  rw [← eR, ← fresh_sq (h.mean hQ) hA]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) j
  filter_upwards [fresh_avg h hQ hl hA] with q hq
  rw [← hq.2]; rfl

section Two
variable {ι : Type*} [Fintype ι] {A A' : Finset ι} {l l' : List ι}

/-- The mean product of a fold model and of one more fit is that of the averaged learners. -/
theorem own_fit_cross (h : SqAtL T P (ν.prod κ) n) (h' : SqAtL T P (ν.prod κ) n') (hQ : IsMean T κ Q) (hl : (l : Multiset ι) = A.val)
    (hl' : (l' : Multiset ι) = A'.val) (hA : A.card = n) (hA' : A'.card = n') (k : Fin K) :
    ∫ w, freshL (foldFit T k) P l w * freshL (newFit K T) P l' w ∂(Measure.pi fun _ : ι => P).prod ((seedLaw ν κ K).prod P)
      = ∫ q, fresh Q P A q * fresh Q P A' q ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) := by
  have s1 : MemLp (fun q : ((ι → Z) × (𝒰 × Z)) × 𝒲 => freshL T P l (q.1.1, ((q.1.2.1, q.2), q.1.2.2))) 2
      (((Measure.pi fun _ : ι => P).prod (ν.prod P)).prod κ) := (h.train hl hA).2.1.comp_measurePreserving mp_late
  have s2 : MemLp (fun q : ((ι → Z) × (𝒰 × Z)) × 𝒲 => freshL T P l' (q.1.1, ((q.1.2.1, q.2), q.1.2.2))) 2
      (((Measure.pi fun _ : ι => P).prod (ν.prod P)).prod κ) := (h'.train hl' hA').2.1.comp_measurePreserving mp_late
  obtain ⟨t1, t2⟩ := two_copies s1 s2
  have m1 := (MeasurePreserving.id ((Measure.pi fun _ : ι => P).prod (ν.prod P))).prod
    ((measurePreserving_eval (fun _ : Fin K => κ) k).prod (MeasurePreserving.id κ))
  have m2 := mp_late (μ₁ := Measure.pi fun _ : ι => P) (μ₂ := ν) (μ₃ := P) (μ₄ := (Measure.pi fun _ : Fin K => κ).prod κ)
  have i : Integrable (fun w => freshL (foldFit T k) P l w * freshL (newFit K T) P l' w)
      ((Measure.pi fun _ : ι => P).prod ((seedLaw ν κ K).prod P)) :=
    Ladder.int_mul ((h.foldFit (K := K) k).train hl hA).2.1 ((h'.newFit (K := K)).train hl' hA').2.1
  have e : ∫ q : ((ι → Z) × (𝒰 × Z)) × ((Fin K → 𝒲) × 𝒲), freshL T P l (q.1.1, ((q.1.2.1, q.2.1 k), q.1.2.2))
        * freshL T P l' (q.1.1, ((q.1.2.1, q.2.2), q.1.2.2))
        ∂((Measure.pi fun _ : ι => P).prod (ν.prod P)).prod ((Measure.pi fun _ : Fin K => κ).prod κ)
      = ∫ q, fresh Q P A q * fresh Q P A' q ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) := by
    refine (Ladder.mp_integral m1 t1.aestronglyMeasurable).trans (t2.trans (integral_congr_ae ?_))
    filter_upwards [fresh_avg h hQ hl hA, fresh_avg h' hQ hl' hA'] with q h1 h2
    exact congrArg₂ (· * ·) h1.2 h2.2
  rw [← Ladder.mp_integral m2 i.aestronglyMeasurable, ← e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  show freshL (foldFit T k) P l (q.1.1, ((q.1.2.1, q.2), q.1.2.2)) * freshL (newFit K T) P l' (q.1.1, ((q.1.2.1, q.2), q.1.2.2)) = _
  rw [fresh_foldFit, fresh_newFit]

/-- The mean squared difference of a fold model and of one more fit. -/
theorem own_diff_sq (h : SqAtL T P (ν.prod κ) n) (h' : SqAtL T P (ν.prod κ) n') (hQ : IsMean T κ Q) (hl : (l : Multiset ι) = A.val)
    (hl' : (l' : Multiset ι) = A'.val) (hA : A.card = n) (hA' : A'.card = n') (k : Fin K) :
    ∫ w, (freshL (foldFit T k) P l w - freshL (newFit K T) P l' w) ^ 2 ∂(Measure.pi fun _ : ι => P).prod ((seedLaw ν κ K).prod P)
      = ownD T P (ν.prod κ) n + ownD T P (ν.prod κ) n'
        + (-2) * ∫ q, fresh Q P A q * fresh Q P A' q ∂(Measure.pi fun _ : ι => P).prod (ν.prod P) := by
  obtain ⟨-, a2, a3⟩ := (h.foldFit (K := K) k).train hl hA
  obtain ⟨-, b2, b3⟩ := (h'.newFit (K := K)).train hl' hA'
  have e : ∀ w, (freshL (foldFit T k) P l w - freshL (newFit K T) P l' w) ^ 2 = freshL (foldFit T k) P l w ^ 2
      + freshL (newFit K T) P l' w ^ 2 + (-2) * (freshL (foldFit T k) P l w * freshL (newFit K T) P l' w) := fun w => by ring
  simp only [e]
  rw [Ladder.integral_comb3 a2.integrable_sq b2.integrable_sq ((Ladder.int_mul a2 b2).const_mul _), integral_const_mul, a3, b3,
    ownD_foldFit h k, ownD_newFit h', own_fit_cross h h' hQ hl hl' hA hA' k]

variable [DecidableEq ι]

/-- Two fits of the same size that share `c` rows and draw their own seeds. -/
theorem own_diff_eq (h : SqAtL T P (ν.prod κ) n) (hQ : IsMean T κ Q) (hl : (l : Multiset ι) = A.val) (hl' : (l' : Multiset ι) = A'.val)
    (hA : A.card = n) (hA' : A'.card = n) {c : ℕ} (hc : (A ∩ A').card = c) (k : Fin K) :
    ∫ w, (freshL (foldFit T k) P l w - freshL (newFit K T) P l' w) ^ 2 ∂(Measure.pi fun _ : ι => P).prod ((seedLaw ν κ K).prod P)
      = 2 * (ownD T P (ν.prod κ) n - ov Q P ν n c) := by
  rw [own_diff_sq h h hQ hl hl' hA hA' k, show ∫ q, fresh Q P A q * fresh Q P A' q ∂(Measure.pi fun _ : ι => P).prod (ν.prod P)
    = ov Q P ν n c from ov_sets (h.mean hQ) hA hA' hc]
  ring

/-- A fit and a further fit without some of its rows. -/
theorem own_drop_sq (h : SqAtL T P (ν.prod κ) n) (h' : SqAtL T P (ν.prod κ) n') (hQ : IsMean T κ Q) (hl : (l : Multiset ι) = A.val)
    (hl' : (l' : Multiset ι) = A'.val) (hA : A.card = n) (hA' : A'.card = n') (hs : A' ⊆ A) (k : Fin K) :
    ownD T P (ν.prod κ) n - ov Q P ν n n'
      ≤ ∫ w, (freshL (foldFit T k) P l w - freshL (newFit K T) P l' w) ^ 2
          ∂(Measure.pi fun _ : ι => P).prod ((seedLaw ν κ K).prod P) := by
  have q := h.mean hQ
  have q' := h'.mean hQ
  have a : MemLp (fresh Q P A) 2 ((Measure.pi fun _ : ι => P).prod (ν.prod P)) := (q.train A hA).2
  have a' : MemLp (fresh Q P A') 2 ((Measure.pi fun _ : ι => P).prod (ν.prod P)) := (q'.train A' hA').2
  have d := drop_sq q q' hA hA' hs
  have e : ∀ w, (fresh Q P A w - fresh Q P A' w) ^ 2
      = fresh Q P A w ^ 2 + fresh Q P A' w ^ 2 + (-2) * (fresh Q P A w * fresh Q P A' w) := fun w => by ring
  simp only [e] at d
  rw [Ladder.integral_comb3 a.integrable_sq a'.integrable_sq ((Ladder.int_mul a a').const_mul _), integral_const_mul, fresh_sq q hA,
    fresh_sq q' hA'] at d
  rw [own_diff_sq h h' hQ hl hl' hA hA' k]
  have := own_mean_le h' hQ
  linarith

end Two

/-- The average within-fold sample variance is unbiased for the within part. -/
theorem own_dhat_mean (h : SqAtL T P (ν.prod κ) ((K - 1) * b)) (hK : 1 ≤ K) (hb : 2 ≤ b) {l : Fin K → List (Fin K × Fin b)}
    (hl : ∀ k, (l k : Multiset (Fin K × Fin b)) = (outFold K b k).val) :
    Integrable (fun w : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) =>
      (∑ k, svar (foldRows b k) fun p => foldFit T k w.2 ((l k).map w.1) (w.1 p)) / K) ((Measure.pi fun _ => P).prod (seedLaw ν κ K)) ∧
    ∫ w : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)),
      (∑ k, svar (foldRows b k) fun p => foldFit T k w.2 ((l k).map w.1) (w.1 p)) / K
        ∂(Measure.pi fun _ => P).prod (seedLaw ν κ K) = ownD T P (ν.prod κ) ((K - 1) * b) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have r := fun k : Fin K => one_readingL (B := foldRows b k) (h.foldFit k) (hl k) (card_outFold k) (by rw [card_foldRows]; exact hb)
    fun p hp => foldRows_out hp
  have v := fun k : Fin K => (r k).2.trans (ownD_foldFit h k)
  refine ⟨(integrable_finsetSum _ fun k _ => (r k).1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun k _ => (r k).1, Finset.sum_congr rfl fun k _ => v k, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  field_simp

/-- The variance of cross-validation with own seeds, when a further independent choice is part of the probability space. -/
theorem own_cv_var_forget {𝒱 : Type*} [MeasurableSpace 𝒱] {ρ : Measure 𝒱} [IsProbabilityMeasure ρ]
    (h : SqAtL T P (ν.prod κ) ((K - 1) * b)) (hQ : IsMean T κ Q) (hK : 1 ≤ K) (hb : 1 ≤ b) {l : Fin K → List (Fin K × Fin b)}
    (hl : ∀ k, (l k : Multiset (Fin K × Fin b)) = (outFold K b k).val) :
    Var[fun ω : (Fin K × Fin b → Z) × ((𝒰 × ((Fin K → 𝒲) × 𝒲)) × 𝒱) => √((K : ℝ) * b) *
        ((∑ p : Fin K × Fin b, foldFit T p.1 ω.2.1 ((l p.1).map ω.1) (ω.1 p)) / (K * b)
          - (∑ k, ∫ ζ, foldFit T k ω.2.1 ((l k).map ω.1) ζ ∂P) / K);
        (Measure.pi fun _ : Fin K × Fin b => P).prod ((seedLaw ν κ K).prod ρ)]
      = ownD T P (ν.prod κ) ((K - 1) * b) + ((K - 1) * b : ℕ) * recip Q P ν ((K - 1) * b) ((K - 2) * b) := by
  have m : AEMeasurable (fun q : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) => √((K : ℝ) * b) *
      ((∑ p : Fin K × Fin b, atRow (freshL (foldFit T p.1) P (l p.1)) p q) / (K * b)))
      ((Measure.pi fun _ : Fin K × Fin b => P).prod (seedLaw ν κ K)) := by
    refine (((Finset.measurable_fun_sum _ fun p _ => ?_).div_const _).const_mul _).aemeasurable
    exact ((h.foldFit p.1).train (hl p.1) (card_outFold p.1)).1.comp
      (measurable_fst.prodMk (measurable_snd.prodMk ((measurable_pi_apply p).comp measurable_fst)))
  have e : (fun ω : (Fin K × Fin b → Z) × ((𝒰 × ((Fin K → 𝒲) × 𝒲)) × 𝒱) => √((K : ℝ) * b) *
        ((∑ p : Fin K × Fin b, foldFit T p.1 ω.2.1 ((l p.1).map ω.1) (ω.1 p)) / (K * b)
          - (∑ k, ∫ ζ, foldFit T k ω.2.1 ((l k).map ω.1) ζ ∂P) / K))
      = fun ω => √((K : ℝ) * b) *
        ((∑ p : Fin K × Fin b, atRow (freshL (foldFit T p.1) P (l p.1)) p (ω.1, ω.2.1)) / (K * b)) :=
    funext fun ω => by rw [← family_dev (foldFit T) l hK hb (ω.1, ω.2.1)]
  rw [e]
  exact (mp_forget.variance_fun_comp m).trans (own_cv_var h hQ hK hb hl)

end Own

end Reciprocity
