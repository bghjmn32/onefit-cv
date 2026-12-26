import DoubleDifference.Moments
import Reciprocity.OwnReadings
/-! # Repeated cross-validation when every fit draws its own seed

`u` is shared by all fits; the model of the fold `k` in round `r` uses the further seed `w (r, k)`. Two losses from different fits have the mean
product of the learner that is averaged over the fresh seed, and this learner is covered by the first part. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt SqAtL IsMean held ov recip glL freshL ownD atRow unseenL two_copies held_avg)

namespace DoubleDifference

section Seeds
variable {𝒰 𝒲 Θ : Type*} [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] [Fintype Θ] {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ]

/-- The law of the common seed and of one seed for every fit. -/
noncomputable abbrev seeds (ν : Measure 𝒰) (κ : Measure 𝒲) (Θ : Type*) [Fintype Θ] : Measure (𝒰 × (Θ → 𝒲)) :=
  ν.prod (Measure.pi fun _ : Θ => κ)

lemma mp_seed (θ : Θ) : MeasurePreserving (fun s : 𝒰 × (Θ → 𝒲) => (s.1, s.2 θ)) (seeds ν κ Θ) (ν.prod κ) :=
  (MeasurePreserving.id ν).prod (measurePreserving_eval (fun _ : Θ => κ) θ)

lemma mp_two_fits {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {θ θ' : Θ} (h : θ ≠ θ') :
    MeasurePreserving (fun q : α × (𝒰 × (Θ → 𝒲)) => ((q.1, q.2.1), (q.2.2 θ, q.2.2 θ'))) (μ.prod (seeds ν κ Θ))
      ((μ.prod ν).prod (κ.prod κ)) := by
  have a := ((Reciprocity.mp_point κ).prod (Reciprocity.mp_point κ)).comp (Reciprocity.mp_two κ (e₁ := fun _ : Unit => θ)
    (e₂ := fun _ : Unit => θ') (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _) fun _ _ => h)
  exact ((measurePreserving_prodAssoc μ ν (κ.prod κ)).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id μ).prod ((MeasurePreserving.id ν).prod a))

variable {Z : Type*} [MeasurableSpace Z] {T : 𝒰 × 𝒲 → List Z → Z → ℝ} {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} [IsProbabilityMeasure P] {n : ℕ}

/-- The learner with the seed of the fit `θ`. -/
abbrev fitAt (T : 𝒰 × 𝒲 → List Z → Z → ℝ) (θ : Θ) : 𝒰 × (Θ → 𝒲) → List Z → Z → ℝ := fun s => T (s.1, s.2 θ)

lemma sq_fit (h : SqAtL T P (ν.prod κ) n) (θ : Θ) : SqAtL (fitAt T θ) P (seeds ν κ Θ) n :=
  SqAtL.reseed (T := T) (φ := fun s : 𝒰 × (Θ → 𝒲) => (s.1, s.2 θ)) (mp_seed θ) h

lemma ownD_fit (h : SqAtL T P (ν.prod κ) n) (θ : Θ) : ownD (fitAt T θ) P (seeds ν κ Θ) n = ownD T P (ν.prod κ) n :=
  Reciprocity.ownD_reseed (T := T) (φ := fun s : 𝒰 × (Θ → 𝒲) => (s.1, s.2 θ)) (mp_seed θ) h

/-- Two losses from different fits have the mean product of the averaged learner. -/
theorem two_fits (h : SqAtL T P (ν.prod κ) n) (hQ : IsMean T κ Q) {ι : Type*} [Fintype ι] {A A' : Finset ι} {l l' : List ι}
    (hl : (l : Multiset ι) = A.val) (hl' : (l' : Multiset ι) = A'.val) (hA : A.card = n) (hA' : A'.card = n) {i j : ι}
    (hi : i ∉ A) (hj : j ∉ A') {θ θ' : Θ} (hθ : θ ≠ θ') :
    ∫ q, atRow (freshL (fitAt T θ) P l) i q * atRow (freshL (fitAt T θ') P l') j q ∂(Measure.pi fun _ : ι => P).prod (seeds ν κ Θ)
      = ∫ q, held Q P A i q * held Q P A' j q ∂(Measure.pi fun _ : ι => P).prod ν := by
  obtain ⟨s1, a1⟩ := held_avg h hQ hl hA hi
  obtain ⟨s2, a2⟩ := held_avg h hQ hl' hA' hj
  obtain ⟨t1, t2⟩ := two_copies s1 s2
  have e := (Ladder.mp_integral (mp_two_fits (μ := Measure.pi fun _ : ι => P) (ν := ν) (κ := κ) hθ) t1.aestronglyMeasurable).trans t2
  refine Eq.trans ?_ (e.trans ?_)
  · rfl
  · refine integral_congr_ae ?_
    filter_upwards [a1, a2] with q h1 h2
    show (∫ w, glL T P (q.2, w) (l.map q.1) (q.1 i) ∂κ) * (∫ w, glL T P (q.2, w) (l'.map q.1) (q.1 j) ∂κ) = _
    rw [h1, h2]

end Seeds

section Rounds
variable {Z 𝒰 𝒲 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒲] {T : 𝒰 × 𝒲 → List Z → Z → ℝ}
  {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} {κ : Measure 𝒲} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] {K R a n : ℕ} {f : Fin R → Fin n → Fin K}

/-- The loss at the row `i` in round `r` minus the risk of the same model. The training rows are listed in the order `ord`. -/
noncomputable def ownJ (T : 𝒰 × 𝒲 → List Z → Z → ℝ) (P : Measure Z) (f : Fin R → Fin n → Fin K) (ord : Finset (Fin n) → List (Fin n)) (r : Fin R)
    (i : Fin n) : (Fin n → Z) × (𝒰 × (Fin R × Fin K → 𝒲)) → ℝ := atRow (freshL (fitAt T (r, f r i)) P (ord (tr f r (f r i)))) i

/-- **The mean products when every fit draws its own seed** are those of the averaged learner, except for a row with itself in one round. -/
theorem own_products (h : SqAtL T P (ν.prod κ) ((K - 1) * (K * a))) (hQ : IsMean T κ Q) (hf : Balanced f a) (hR : 2 ≤ R)
    {ord : Finset (Fin n) → List (Fin n)} (hord : ∀ S, (ord S : Multiset (Fin n)) = S.val) :
    Products ((Measure.pi fun _ => P).prod (seeds ν κ (Fin R × Fin K))) f (ownJ T P f ord) (ownD T P (ν.prod κ) ((K - 1) * (K * a)))
      (ov Q P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a))) (recip Q P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)))
      (recip Q P ν ((K - 1) * (K * a)) ((K - 2) * (K * a))) := by
  have u := fun (r : Fin R) (k : Fin K) => unseenL (B := te f r k) (sq_fit h (r, k)) (hord (tr f r k)) (hf.tr_card hR r k)
    fun p hp hp' => mem_tr.1 hp' (mem_te.1 hp)
  have mem : ∀ r (i : Fin n), i ∈ te f r (f r i) := fun r i => mem_te.2 rfl
  have hq := h.mean hQ
  refine ⟨fun r i => ((u r (f r i)).atRow_sq (mem r i)).1, fun r i => (u r (f r i)).mean_zero (mem r i), fun r i => ?_, fun r s i hrs => ?_,
    fun r i j hij => ?_, fun r s i j hrs hij => ?_⟩
  · simp only [← sq]
    exact ((u r (f r i)).atRow_sq (mem r i)).2.trans
      (((sq_fit h (r, f r i)).train (hord _) (hf.tr_card hR _ _)).2.2.trans (ownD_fit h (r, f r i)))
  · refine (two_fits h hQ (hord _) (hord _) (hf.tr_card hR _ _) (hf.tr_card hR _ _) notMem_tr notMem_tr
      fun e => hrs (Prod.ext_iff.1 e).1).trans ?_
    rw [two_rounds hq hf hR hrs, ite_eq_left rfl, ite_eq_right fun hm => notMem_tr (Finset.mem_inter.1 hm).1, add_zero]
  · by_cases e : f r i = f r j
    · have o := (u r (f r i)).orth (mem r i) (mem_te.2 e.symm) hij
      rw [apart, ite_eq_left e, mul_zero, ← o]
      unfold ownJ
      rw [← e]
    · refine (two_fits h hQ (hord _) (hord _) (hf.tr_card hR _ _) (hf.tr_card hR _ _) notMem_tr notMem_tr
        fun e' => e (Prod.ext_iff.1 e').2).trans ?_
      rw [one_round hq hf hR, ite_eq_right hij, zero_add, ite_eq_left (mem_tr.2 (Ne.symm e)), apart, ite_eq_right e, mul_one]
  · refine (two_fits h hQ (hord _) (hord _) (hf.tr_card hR _ _) (hf.tr_card hR _ _) notMem_tr notMem_tr
      fun e => hrs (Prod.ext_iff.1 e).1).trans ?_
    rw [two_rounds hq hf hR hrs, ite_eq_right hij, zero_add]
    unfold apart
    by_cases e1 : f r i = f r j
    · rw [ite_eq_left e1, zero_mul, mul_zero, ite_eq_right fun hm => mem_tr.1 (Finset.mem_inter.1 hm).1 e1.symm]
    · by_cases e2 : f s i = f s j
      · rw [ite_eq_left e2, mul_zero, mul_zero, ite_eq_right fun hm => mem_tr.1 (Finset.mem_inter.1 hm).2 e2.symm]
      · rw [ite_eq_right e1, ite_eq_right e2, one_mul, mul_one,
          ite_eq_left (Finset.mem_inter.2 ⟨mem_tr.2 (Ne.symm e1), mem_tr.2 (Ne.symm e2)⟩)]

/-- The chord inequality with the within part of the randomised learner. -/
lemma own_cross_abs (h : SqAtL T P (ν.prod κ) ((K - 1) * (K * a))) (hQ : IsMean T κ Q) (hK : 2 ≤ K) (ha : 1 ≤ a) :
    |((K - 1) * (K * a) : ℕ) * recip Q P ν ((K - 1) * (K * a)) ((K - 2) * (K * a))|
      ≤ K * (ownD T P (ν.prod κ) ((K - 1) * (K * a)) - ov Q P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a))) :=
  (cross_abs (h.mean hQ) hK ha).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (Reciprocity.own_mean_le h hQ) _) (Nat.cast_nonneg K))

end Rounds

end DoubleDifference
