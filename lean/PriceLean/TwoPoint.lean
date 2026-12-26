import PriceLean.Blind
/-! # A population with two points: `C ≥ 0` -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

/-- The centred function on a two-point space. -/
noncomputable def psiB (P : Measure Bool) (z : Bool) : ℝ := (if z then 1 else 0) - P.real {true}

lemma center_bool (P : Measure Bool) [IsProbabilityMeasure P] (f : Bool → ℝ) (z : Bool) :
    f z - ∫ w, f w ∂P = psiB P z * (f true - f false) := by
  have h1 : ∫ w, f w ∂P = P.real {true} * f true + P.real {false} * f false := by
    rw [integral_fintype Integrable.of_finite]; simp
  have h2 : P.real {false} = 1 - P.real {true} := by
    have := probReal_compl_eq_one_sub (μ := P) (measurableSet_singleton true)
    rwa [show ({true}ᶜ : Set Bool) = {false} by ext z; cases z <;> simp] at this
  rw [h1, h2]
  unfold psiB
  cases z <;> simp <;> ring

section Main
variable {K b : ℕ} {P : Measure Bool} [IsProbabilityMeasure P]

/-- The multiset left after removing one entry from the training set. -/
def dropTrain (k : Fin K) (q : Pt K b) (x : Pt K b → Bool) : Multiset Bool := ((outFold K b k).erase q).val.map x

omit [IsProbabilityMeasure P] in
lemma trainSet_update_mem {k : Fin K} {q : Pt K b} (hq : q ∈ outFold K b k) (x : Pt K b → Bool) (t : Bool) :
    trainSet (Function.update x q t) k = t ::ₘ dropTrain k q x := by
  unfold trainSet dropTrain
  conv_lhs => rw [← Finset.insert_erase hq, Finset.insert_val_of_notMem (Finset.notMem_erase q _), Multiset.map_cons,
    Function.update_self]
  congr 1
  refine Multiset.map_congr rfl fun r hr => ?_
  exact Function.update_of_ne (Finset.mem_erase.1 hr).1 _ _

lemma dropTrain_congr {k : Fin K} {q : Pt K b} {x x' : Pt K b → Bool}
    (h : ∀ r ∈ (outFold K b k).erase q, x r = x' r) : dropTrain k q x = dropTrain k q x' :=
  Multiset.map_congr rfl fun r hr => h r hr

/-- Integral over the removed entry. -/
noncomputable def innerB (ℓ : Rule Bool) (P : Measure Bool) (T : Multiset Bool) : ℝ :=
  ∫ t, psiB P t * (ℓ (t ::ₘ T) true - ℓ (t ::ₘ T) false) ∂P

lemma cross_inner (ℓ : Rule Bool) {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    ∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P
      = ∫ x, innerB ℓ P (dropTrain p.1 q x) * innerB ℓ P (dropTrain q.1 p x) ∂sampleLaw K b P := by
  have hne : p ≠ q := fun h => hpq (by rw [h])
  have hq : q ∈ outFold K b p.1 := mem_outFold.2 (Ne.symm hpq)
  have hp : p ∈ outFold K b q.1 := mem_outFold.2 hpq
  have step : ∀ (r : Pt K b) (G : (Pt K b → Bool) → ℝ), ∫ x, G x ∂sampleLaw K b P
      = ∫ x, ∫ s, G (Function.update x r s) ∂P ∂sampleLaw K b P := fun r G => by
    have mp := update_mp' (ι := Pt K b) P r
    unfold sampleLaw
    conv_lhs => rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    exact integral_prod _ Integrable.of_finite
  have J : ∀ (x : Pt K b → Bool) (r : Pt K b), resid ℓ P x r
      = psiB P (x r) * (ℓ (trainSet x r.1) true - ℓ (trainSet x r.1) false) := fun x r =>
    center_bool P (ℓ (trainSet x r.1)) (x r)
  rw [step p, step q]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show ∫ t, ∫ s, resid ℓ P (Function.update (Function.update x q t) p s) p
      * resid ℓ P (Function.update (Function.update x q t) p s) q ∂P ∂P = _
  have e1 : ∀ t s, resid ℓ P (Function.update (Function.update x q t) p s) p
      = psiB P s * (ℓ (t ::ₘ dropTrain p.1 q x) true - ℓ (t ::ₘ dropTrain p.1 q x) false) := fun t s => by
    have : trainSet (Function.update (Function.update x q t) p s) p.1 = t ::ₘ dropTrain p.1 q x := by
      rw [trainSet_update_self, trainSet_update_mem hq]
    rw [J, this, Function.update_self]
  have e2 : ∀ t s, resid ℓ P (Function.update (Function.update x q t) p s) q
      = psiB P t * (ℓ (s ::ₘ dropTrain q.1 p x) true - ℓ (s ::ₘ dropTrain q.1 p x) false) := fun t s => by
    have : trainSet (Function.update (Function.update x q t) p s) q.1 = s ::ₘ dropTrain q.1 p x := by
      rw [Function.update_comm hne.symm, trainSet_update_self, trainSet_update_mem hp]
    rw [J, this, Function.update_of_ne hne.symm, Function.update_self]
  have e3 : ∀ t s, resid ℓ P (Function.update (Function.update x q t) p s) p
      * resid ℓ P (Function.update (Function.update x q t) p s) q
      = (psiB P t * (ℓ (t ::ₘ dropTrain p.1 q x) true - ℓ (t ::ₘ dropTrain p.1 q x) false))
        * (psiB P s * (ℓ (s ::ₘ dropTrain q.1 p x) true - ℓ (s ::ₘ dropTrain q.1 p x) false)) := fun t s => by
    rw [e1, e2]; ring
  simp only [e3, integral_const_mul]
  rw [integral_mul_const]
  rfl

/-- Exchanges two folds and the points `p` and `q`; the other folds stay fixed. -/
def swapFold (p q r : Pt K b) : Pt K b :=
  if r.1 = p.1 then (q.1, Equiv.swap p.2 q.2 r.2) else if r.1 = q.1 then (p.1, Equiv.swap p.2 q.2 r.2) else r

lemma swapFold_invol {p q : Pt K b} (hpq : p.1 ≠ q.1) : Function.Involutive (swapFold p q) := fun r => by
  unfold swapFold
  by_cases h1 : r.1 = p.1
  · simp only [h1, ite_true, Ne.symm hpq, ite_false, Equiv.swap_apply_self]
    rw [← h1]
  · by_cases h2 : r.1 = q.1
    · simp only [h2, Ne.symm hpq, ite_false, ite_true, Equiv.swap_apply_self]
      rw [← h2]
    · simp only [h1, h2, ite_false]

theorem two_point_cross (ℓ : Rule Bool) {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    0 ≤ ∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P := by
  classical
  rw [cross_inner ℓ hpq]
  let F : (Pt K b → Bool) → ℝ := fun x => innerB ℓ P (dropTrain p.1 q x)
  let F' : (Pt K b → Bool) → ℝ := fun x => innerB ℓ P (dropTrain q.1 p x)
  have mF : Measurable F := measurable_of_finite _
  have mF' : Measurable F' := measurable_of_finite _
  have F2 : MemLp F 2 (Measure.pi fun _ : Pt K b => P) :=
    (memLp_two_iff_integrable_sq mF.aestronglyMeasurable).2 Integrable.of_finite
  set B := outFold K b p.1 ∩ outFold K b q.1 with hB
  have dF : ∀ x x' : Pt K b → Bool, (∀ r ∈ (outFold K b p.1).erase q, x r = x' r) → F x = F x' := fun x x' h => by
    show innerB ℓ P _ = innerB ℓ P _; rw [dropTrain_congr h]
  have dF' : ∀ x x' : Pt K b → Bool, (∀ r ∈ (outFold K b q.1).erase p, x r = x' r) → F' x = F' x' := fun x x' h => by
    show innerB ℓ P _ = innerB ℓ P _; rw [dropTrain_congr h]
  have hS : (outFold K b q.1).erase p ∩ (outFold K b p.1).erase q = B := by
    ext r
    simp only [hB, Finset.mem_inter, Finset.mem_erase, mem_outFold]
    constructor
    · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun h => h1 (by rw [h]), h2⟩, ⟨fun h => h2 (by rw [h]), h1⟩⟩
  have s1 : ∫ x, F x * F' x ∂sampleLaw K b P = two P F F' B := by
    have h1 : ∫ x, F x * F' x ∂sampleLaw K b P = two P F F' Finset.univ := (two_univ mF mF').symm
    rw [h1, two_dep_right dF', two_dep_left mF mF' dF, Finset.univ_inter, hS]
  let σ : Equiv.Perm (Pt K b) := (swapFold_invol hpq).toPerm
  have σB : ∀ r ∈ B, σ r = r := fun r hr => by
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hr
    show swapFold p q r = r
    unfold swapFold
    rw [ite_eq_right (mem_outFold.1 h1), ite_eq_right (mem_outFold.1 h2)]
  have σmap : ((outFold K b p.1).erase q).map σ.toEmbedding = (outFold K b q.1).erase p := by
    ext r
    rw [Finset.mem_map_equiv]
    have : σ.symm r = swapFold p q r := rfl
    rw [this, Finset.mem_erase, Finset.mem_erase, mem_outFold, mem_outFold]
    unfold swapFold
    by_cases h1 : r.1 = p.1
    · rw [ite_eq_left h1]
      have : r.1 ≠ q.1 := fun h => hpq (h1.symm.trans h)
      simp only [ne_eq, this, not_false_eq_true, and_true, Ne.symm hpq]
      refine not_congr ⟨fun h => ?_, fun h => ?_⟩
      · refine Prod.ext h1 ?_
        have h3 : Equiv.swap p.2 q.2 r.2 = q.2 := congrArg Prod.snd h
        have h4 := congrArg (Equiv.swap p.2 q.2) h3
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at h4
      · rw [h, Equiv.swap_apply_left]
    · by_cases h2 : r.1 = q.1
      · rw [ite_eq_right h1, ite_eq_left h2]
        simp [h2]
      · rw [ite_eq_right h1, ite_eq_right h2]
        simp only [ne_eq, h1, h2, not_false_eq_true, and_true]
        exact ⟨fun _ h => h1 (by rw [h]), fun _ h => h2 (by rw [h])⟩
  have hF' : ∀ x, F' x = F (x ∘ σ) := fun x => by
    show innerB ℓ P (dropTrain q.1 p x) = innerB ℓ P (dropTrain p.1 q (x ∘ σ))
    unfold dropTrain
    rw [← σmap, Finset.map_val, Multiset.map_map]; rfl
  have s2 : two P F F' B = two P F F B := by
    have e : F' = fun x => F (x ∘ σ) := funext hF'
    rw [e]
    unfold two
    refine int_pattern (a := Sum.inl) (a' := fun i => gl B (σ i)) mF mF Sum.inl_injective
      ((gl_injective B).comp σ.injective) Sum.inl_injective (gl_injective B) fun i j => ?_
    rw [inl_eq_gl, inl_eq_gl]
    constructor
    · rintro ⟨h1, h2⟩
      have : σ j = j := σ.injective (σB _ h2)
      rw [this] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rw [σB j h2]; exact ⟨h1, h2⟩
  have h0 := two_comb (P := P) (Finset.univ : Finset Unit) (F := fun _ => F) (fun _ => mF) (fun _ => F2)
    (fun _ => 1) fun _ => B
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, Finset.inter_self] at h0
  show 0 ≤ ∫ x, F x * F' x ∂sampleLaw K b P
  rw [s1, s2]; exact h0

theorem two_point_nonneg (ℓ : Rule Bool) : 0 ≤ Cn K b ℓ P := by
  unfold Cn
  refine div_nonneg (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_) (by positivity)
  split_ifs with h
  · exact le_rfl
  · exact two_point_cross ℓ h

end Main

end PriceOfTable
