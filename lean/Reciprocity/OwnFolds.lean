import Reciprocity.OwnMean
import Reciprocity.Mix
/-! # Cross-validation when every fit draws its own randomness

`u` is shared by all fits; the fit of fold `k` uses the further seed `w k`, and one more fit uses `w'`. Pairs of losses in different
folds have the covariance of the averaged learner; the within part keeps the seeds. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Pairs
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K b : ℕ}

/-- The variance of an average over folds from the covariances of its pairs. -/
theorem var_of_pairs (hK : 1 ≤ K) (hb : 1 ≤ b) {J : Fin K × Fin b → X → ℝ} (h2 : ∀ p, MemLp (J p) 2 μ) (h0 : ∀ p, ∫ x, J p x ∂μ = 0)
    {D c : ℝ} (hd : ∀ p, ∫ x, J p x ^ 2 ∂μ = D) (hs : ∀ p q, q.1 = p.1 → q ≠ p → ∫ x, J p x * J q x ∂μ = 0)
    (hc : ∀ p q, q.1 ≠ p.1 → ∫ x, J p x * J q x ∂μ = c) :
    Var[fun x => √((K : ℝ) * b) * ((∑ p, J p x) / (K * b)); μ] = D + ((K - 1) * b : ℕ) * c := by
  have hn : (0 : ℝ) < K * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have m2 : MemLp (fun x => ∑ p, J p x) 2 μ := memLp_finsetSum _ fun p _ => h2 p
  have e1 : ∫ x, (∑ p, J p x) ^ 2 ∂μ = ∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, ∫ x, J p x * J q x ∂μ := by
    simp only [sq]; exact Ladder.integral_sum_mul_sum univ univ (fun p _ => h2 p) fun p _ => h2 p
  have e2 : ∀ p : Fin K × Fin b, ∑ q : Fin K × Fin b, ∫ x, J p x * J q x ∂μ = ((K - 1) * b : ℕ) * c + D := fun p => by
    rw [← Finset.sum_filter_add_sum_filter_not univ fun q : Fin K × Fin b => q.1 ≠ p.1,
      Finset.sum_congr rfl fun q hq => hc p q (Finset.mem_filter.1 hq).2, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_eq_single_of_mem p (by simp) fun q hq hne => hs p q (not_not.1 (Finset.mem_filter.1 hq).2) hne, ← hd p]
    have : (univ.filter fun q : Fin K × Fin b => q.1 ≠ p.1).card = (K - 1) * b := card_outFold p.1
    rw [this]; simp only [sq]
  have z : ∫ x, ∑ p, J p x ∂μ = 0 := by
    rw [integral_finsetSum _ fun p _ => (h2 p).integrable one_le_two]
    exact Finset.sum_eq_zero fun p _ => h0 p
  have e : (fun x => √((K : ℝ) * b) * ((∑ p, J p x) / (K * b))) = fun x => √((K : ℝ) * b) / (K * b) * ∑ p, J p x := by
    funext x; ring
  rw [e, variance_of_integral_eq_zero (m2.aestronglyMeasurable.aemeasurable.const_mul _) (by rw [integral_const_mul, z, mul_zero])]
  simp only [mul_pow]
  rw [integral_const_mul, e1, Finset.sum_congr rfl fun p _ => e2 p, Finset.sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt hn.le,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  field_simp
  ring

end Pairs

section Seeds
variable {𝒰 𝒲 : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {K : ℕ}

/-- The law of the shared seed, the seeds of the folds and the seed of one more fit. -/
noncomputable abbrev seedLaw (ν : Measure 𝒰) (κ : Measure 𝒲) (K : ℕ) : Measure (𝒰 × ((Fin K → 𝒲) × 𝒲)) :=
  ν.prod ((Measure.pi fun _ : Fin K => κ).prod κ)

lemma mp_fold_seed (k : Fin K) : MeasurePreserving (fun s : 𝒰 × ((Fin K → 𝒲) × 𝒲) => (s.1, s.2.1 k)) (seedLaw ν κ K) (ν.prod κ) :=
  (MeasurePreserving.id ν).prod ((measurePreserving_eval (fun _ : Fin K => κ) k).comp measurePreserving_fst)

lemma mp_new_seed : MeasurePreserving (fun s : 𝒰 × ((Fin K → 𝒲) × 𝒲) => (s.1, s.2.2)) (seedLaw ν κ K) (ν.prod κ) :=
  (MeasurePreserving.id ν).prod measurePreserving_snd

lemma mp_two_seeds {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {k l : Fin K} (hkl : k ≠ l) :
    MeasurePreserving (fun q : α × (𝒰 × ((Fin K → 𝒲) × 𝒲)) => ((q.1, q.2.1), (q.2.2.1 k, q.2.2.1 l))) (μ.prod (seedLaw ν κ K))
      ((μ.prod ν).prod (κ.prod κ)) := by
  have a := ((mp_point κ).prod (mp_point κ)).comp (mp_two κ (e₁ := fun _ : Unit => k) (e₂ := fun _ : Unit => l)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _) fun _ _ => hkl)
  exact ((measurePreserving_prodAssoc μ ν (κ.prod κ)).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id μ).prod ((MeasurePreserving.id ν).prod (a.comp measurePreserving_fst)))

end Seeds

section Unseen
variable {Z 𝒮 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒮] {P : Measure Z} {σ : Measure 𝒮} [IsProbabilityMeasure P]
  [IsProbabilityMeasure σ] {ι : Type*} [Fintype ι] [DecidableEq ι] {B A A' : Finset ι} {l l' : List ι} {p : ι} {n n' : ℕ}
  {T T' : 𝒮 → List Z → Z → ℝ}

/-- A loss at a row that the model has not seen has mean zero after centring. -/
lemma Unseen.mean_zero {F : (ι → Z) × (𝒮 × Z) → ℝ} (hF : Unseen P σ B F) (hp : p ∈ B) :
    ∫ w, atRow F p w ∂(Measure.pi fun _ : ι => P).prod σ = 0 := by
  have I := (hF.atRow_sq hp).1.integrable one_le_two
  rw [← Ladder.mp_integral (mp_upd p) I.aestronglyMeasurable]
  simp only [hF.self hp]
  have a := measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) σ P
  have i := hF.sq.integrable one_le_two
  rw [← Ladder.mp_integral a i.aestronglyMeasurable]
  exact (integral_prod _ (a.integrable_comp_of_integrable i)).trans (integral_eq_zero_of_ae hF.mean)

omit [MeasurableSpace 𝒮] [IsProbabilityMeasure P] [Fintype ι] in
lemma freshL_upd (hp : p ∉ l) (x : ι → Z) (y : Z) (w : 𝒮 × Z) : freshL T P l (Function.update x p y, w) = freshL T P l (x, w) := by
  show glL T P w.1 (l.map (Function.update x p y)) w.2 = glL T P w.1 (l.map x) w.2
  rw [List.map_congr_left fun k hk => Function.update_of_ne (fun h : k = p => hp (h ▸ hk)) _ _]

lemma mem_of_coe {ι : Type*} {l : List ι} {A : Finset ι} (hl : (l : Multiset ι) = A.val) {p : ι} : p ∈ l ↔ p ∈ A := by
  rw [← Finset.mem_val, ← hl, Multiset.mem_coe]

lemma unseenL (h : SqAtL T P σ n) (hl : (l : Multiset ι) = A.val) (hA : A.card = n) (hB : ∀ p ∈ B, p ∉ A) :
    Unseen P σ B (freshL T P l) where
  meas := (h.train hl hA).1
  sq := (h.train hl hA).2.1
  mean := Filter.Eventually.of_forall fun w => by
    show ∫ z, glL T P w.2 (l.map w.1) z ∂P = 0
    exact glL_mean _ _
  free p hp x y w := freshL_upd (fun h => hB p hp ((mem_of_coe hl).1 h)) x y w

omit [DecidableEq ι] in
/-- For almost every sample and seed the loss is integrable over a fresh row. -/
lemma freshL_ae (h : SqAtL T P σ n) (hl : (l : Multiset ι) = A.val) (hA : A.card = n) :
    ∀ᵐ w : (ι → Z) × 𝒮 ∂(Measure.pi fun _ : ι => P).prod σ, Integrable (glL T P w.2 (l.map w.1)) P :=
  ((measurePreserving_prodAssoc (Measure.pi fun _ : ι => P) σ P).integrable_comp_of_integrable
    ((h.train hl hA).2.1.integrable one_le_two)).prod_right_ae

lemma unseen_diffL (h : SqAtL T P σ n) (h' : SqAtL T' P σ n') (hl : (l : Multiset ι) = A.val) (hl' : (l' : Multiset ι) = A'.val)
    (hA : A.card = n) (hA' : A'.card = n') (hB : ∀ p ∈ B, p ∉ A) (hB' : ∀ p ∈ B, p ∉ A') :
    Unseen P σ B fun w => freshL T P l w - freshL T' P l' w where
  meas := (h.train hl hA).1.sub (h'.train hl' hA').1
  sq := (h.train hl hA).2.1.sub (h'.train hl' hA').2.1
  mean := by
    filter_upwards [freshL_ae h hl hA, freshL_ae h' hl' hA'] with w h1 h2
    show ∫ z, (glL T P w.2 (l.map w.1) z - glL T' P w.2 (l'.map w.1) z) ∂P = 0
    rw [integral_sub h1 h2, glL_mean, glL_mean, sub_zero]
  free p hp x y w := by
    show freshL T P l _ - freshL T' P l' _ = freshL T P l _ - freshL T' P l' _
    rw [freshL_upd (fun h => hB p hp ((mem_of_coe hl).1 h)), freshL_upd (fun h => hB' p hp ((mem_of_coe hl').1 h))]

end Unseen

section Folds
variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {n K b : ℕ}

/-- The learner with the seed of fold `k`. -/
abbrev foldFit (T : 𝒰 × 𝒲 → List Z → Z → ℝ) (k : Fin K) : 𝒰 × ((Fin K → 𝒲) × 𝒲) → List Z → Z → ℝ := fun s => T (s.1, s.2.1 k)

/-- The learner with the seed of one more fit. -/
abbrev newFit (K : ℕ) (T : 𝒰 × 𝒲 → List Z → Z → ℝ) : 𝒰 × ((Fin K → 𝒲) × 𝒲) → List Z → Z → ℝ := fun s => T (s.1, s.2.2)

lemma SqAtL.foldFit (h : SqAtL T P (ν.prod κ) n) (k : Fin K) : SqAtL (Reciprocity.foldFit T k) P (seedLaw ν κ K) n :=
  SqAtL.reseed (T := T) (φ := fun s : 𝒰 × ((Fin K → 𝒲) × 𝒲) => (s.1, s.2.1 k)) (mp_fold_seed k) h

lemma SqAtL.newFit (h : SqAtL T P (ν.prod κ) n) : SqAtL (Reciprocity.newFit K T) P (seedLaw ν κ K) n :=
  SqAtL.reseed (T := T) (φ := fun s : 𝒰 × ((Fin K → 𝒲) × 𝒲) => (s.1, s.2.2)) mp_new_seed h

lemma ownD_foldFit (h : SqAtL T P (ν.prod κ) n) (k : Fin K) : ownD (foldFit T k) P (seedLaw ν κ K) n = ownD T P (ν.prod κ) n :=
  ownD_reseed (T := T) (φ := fun s : 𝒰 × ((Fin K → 𝒲) × 𝒲) => (s.1, s.2.1 k)) (mp_fold_seed k) h

/-- Two losses from fits of different folds have the covariance of the averaged learner. -/
theorem own_pair (h : SqAtL T P (ν.prod κ) n) (hQ : IsMean T κ Q) {ι : Type*} [Fintype ι] {A A' : Finset ι} {l l' : List ι}
    (hl : (l : Multiset ι) = A.val) (hl' : (l' : Multiset ι) = A'.val) (hA : A.card = n) (hA' : A'.card = n) {i j : ι}
    (hi : i ∉ A) (hj : j ∉ A') {k k' : Fin K} (hkk : k ≠ k') :
    ∫ q, atRow (freshL (foldFit T k) P l) i q * atRow (freshL (foldFit T k') P l') j q ∂(Measure.pi fun _ : ι => P).prod (seedLaw ν κ K)
      = ∫ q, held Q P A i q * held Q P A' j q ∂(Measure.pi fun _ : ι => P).prod ν := by
  obtain ⟨s1, a1⟩ := held_avg h hQ hl hA hi
  obtain ⟨s2, a2⟩ := held_avg h hQ hl' hA' hj
  obtain ⟨t1, t2⟩ := two_copies s1 s2
  have e := (Ladder.mp_integral (mp_two_seeds (μ := Measure.pi fun _ : ι => P) (ν := ν) (κ := κ) hkk) t1.aestronglyMeasurable).trans t2
  refine Eq.trans ?_ (e.trans ?_)
  · rfl
  · refine integral_congr_ae ?_
    filter_upwards [a1, a2] with q h1 h2
    show (∫ w, glL T P (q.2, w) (l.map q.1) (q.1 i) ∂κ) * (∫ w, glL T P (q.2, w) (l'.map q.1) (q.1 j) ∂κ) = _
    rw [h1, h2]

/-- The variance of cross-validation when every fit draws its own seed. -/
theorem own_cv_var (h : SqAtL T P (ν.prod κ) ((K - 1) * b)) (hQ : IsMean T κ Q) (hK : 1 ≤ K) (hb : 1 ≤ b)
    {l : Fin K → List (Fin K × Fin b)} (hl : ∀ k, (l k : Multiset (Fin K × Fin b)) = (outFold K b k).val) :
    Var[fun q : (Fin K × Fin b → Z) × (𝒰 × ((Fin K → 𝒲) × 𝒲)) => √((K : ℝ) * b) *
        ((∑ p, atRow (freshL (foldFit T p.1) P (l p.1)) p q) / (K * b)); (Measure.pi fun _ => P).prod (seedLaw ν κ K)]
      = ownD T P (ν.prod κ) ((K - 1) * b) + ((K - 1) * b : ℕ) * recip Q P ν ((K - 1) * b) ((K - 2) * b) := by
  have u := fun k : Fin K => unseenL (B := foldRows b k) (h.foldFit k) (hl k) (card_outFold k) fun p hp => foldRows_out hp
  have mem : ∀ p : Fin K × Fin b, p ∈ foldRows b p.1 := fun p => Finset.mem_map.2 ⟨p.2, Finset.mem_univ _, rfl⟩
  refine var_of_pairs hK hb (fun p => ((u p.1).atRow_sq (mem p)).1) (fun p => (u p.1).mean_zero (mem p))
    (fun p => ((u p.1).atRow_sq (mem p)).2.trans ((((h.foldFit p.1).train (hl p.1) (card_outFold _)).2.2).trans (ownD_foldFit h p.1)))
    (fun p q hpq hne => ?_) fun p q hpq => ?_
  · have mq : q ∈ foldRows b p.1 := hpq ▸ mem q
    have := (u p.1).orth (mem p) mq hne.symm
    rw [hpq]
    exact this
  · rw [own_pair h hQ (hl _) (hl _) (card_outFold _) (card_outFold _) (notMem_own p) (notMem_own q) hpq.symm]
    exact cross_fold (h.mean hQ) hpq

end Folds

end Reciprocity
