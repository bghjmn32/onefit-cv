import EchoFit.Defs
/-! # Learners that treat all folds alike

`EqualPairs` holds for every learner that is applied by the same rule in every fold and does not look at the order of its
training points: a permutation of the folds carries any pair of folds to any other pair and preserves the law of the sample. -/

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- Relabelling the folds of the data relabels the models: the model of fold `k` trained on the relabelled data is the model
of fold `σ k` trained on the original data. -/
def FoldSymmetric (A : CVNet.CVArray Z K b) : Prop :=
  ∀ (σ : Equiv.Perm (Fin K)) (x : CVNet.Pt K b → Z) (k : Fin K) (ζ : Z),
    A.φ (fun p => x (σ p.1, p.2)) k ∅ ζ = A.φ x (σ k) ∅ ζ

namespace BlkD

/-- A permutation of the folds that carries one pair of folds to another. -/
theorem exists_perm {k q k' q' : Fin K} (h : k ≠ q) (h' : k' ≠ q') : ∃ σ : Equiv.Perm (Fin K), σ k = k' ∧ σ q = q' := by
  have h1 : Equiv.swap k k' q ≠ k' := fun e => h ((Equiv.swap k k').injective ((Equiv.swap_apply_left k k').trans e.symm))
  refine ⟨(Equiv.swap k k').trans (Equiv.swap (Equiv.swap k k' q) q'), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1.symm h']
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- Relabelling the folds, as a permutation of the data points. -/
def relabel (b : ℕ) (σ : Equiv.Perm (Fin K)) : Equiv.Perm (CVNet.Pt K b) := Equiv.prodCongr σ (Equiv.refl _)

/-- The law of an i.i.d. sample does not change when the folds are relabelled. -/
theorem integral_relabel (P : Measure Z) [IsProbabilityMeasure P] (σ : Equiv.Perm (Fin K)) (f : (CVNet.Pt K b → Z) → ℝ) :
    ∫ x, f (fun p => x (σ p.1, p.2)) ∂CVNet.sampleLaw K b P = ∫ x, f x ∂CVNet.sampleLaw K b P := by
  have h := measurePreserving_piCongrLeft (fun _ : CVNet.Pt K b => P) (relabel b σ).symm
  have e : ∀ x : CVNet.Pt K b → Z, MeasurableEquiv.piCongrLeft (fun _ => Z) (relabel b σ).symm x
      = fun p => x (σ p.1, p.2) := fun x => funext fun p => by
    have h1 := Equiv.piCongrLeft_apply_apply (fun _ : CVNet.Pt K b => Z) (relabel b σ).symm x (relabel b σ p)
    rw [Equiv.symm_apply_apply] at h1
    exact h1
  have h2 := h.integral_comp' f
  simp only [e] at h2
  exact h2

end BlkD

/-- **Equal pairs, for learners that treat all folds alike.** -/
theorem equalPairs_of_foldSymmetric (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]
    (hA : FoldSymmetric A) : EqualPairs A P := by
  intro k q k' q' hkq hkq'
  obtain ⟨σ, rfl, rfl⟩ := BlkD.exists_perm hkq hkq'
  have hJ : ∀ (x : CVNet.Pt K b → Z) (k : Fin K) (i : Fin b),
      A.J P (fun p => x (σ p.1, p.2)) (k, i) ∅ = A.J P x (σ k, i) ∅ := fun x k i => by
    unfold CVNet.CVArray.J CVNet.CVArray.loss CVNet.CVArray.risk
    simp only [hA σ x k]
  have h := BlkD.integral_relabel P σ fun x => (∑ i, A.J P x (k, i) ∅) * ∑ j, A.J P x (q, j) ∅
  simp only [hJ] at h
  exact h.symm

/-- **Equal pairs, for every learner whose model is a function of the multiset of its training points.** -/
theorem equalPairs_of_train (A : CVNet.CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] (train : Multiset Z → Z → ℝ)
    (hA : ∀ (x : CVNet.Pt K b → Z) (k : Fin K) (ζ : Z),
      A.φ x k ∅ ζ = train ((univ.filter fun p : CVNet.Pt K b => p.1 ≠ k).val.map x) ζ) : EqualPairs A P := by
  refine equalPairs_of_foldSymmetric A P fun σ x k ζ => ?_
  rw [hA, hA]
  congr 1
  have h : (univ.filter fun p : CVNet.Pt K b => p.1 ≠ σ k)
      = (univ.filter fun p : CVNet.Pt K b => p.1 ≠ k).map (BlkD.relabel b σ).toEmbedding := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    exact not_congr (Equiv.symm_apply_eq σ).symm
  rw [h, Finset.map_val, Multiset.map_map]
  rfl

end EchoFit
