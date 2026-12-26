import CVNet.TwoFolds.Defs
/-! # Exchangeability of fold pairs -/

open MeasureTheory Finset

namespace CVNet
universe u

/-- Action on points of a renumbering of the folds: `(k, i) ↦ (π k, i)`. -/
def foldPerm {K : ℕ} (b : ℕ) (π : Equiv.Perm (Fin K)) : Equiv.Perm (Pt K b) := Equiv.prodCongr π (Equiv.refl _)

theorem foldPerm_apply {K b : ℕ} (π : Equiv.Perm (Fin K)) (p : Pt K b) : foldPerm b π p = (π p.1, p.2) := rfl

theorem mp_comp_perm {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] (P : Measure Z) [IsProbabilityMeasure P] (e : Equiv.Perm ι) :
    MeasurePreserving (fun x : ι → Z => x ∘ e) (Measure.pi fun _ => P) (Measure.pi fun _ => P) := by
  have m : Measurable fun x : ι → Z => x ∘ e := Measurable.of_eval fun j => measurable_pi_apply (e j)
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (.univ_pi hs)]
  have e1 : (fun x : ι → Z => x ∘ e) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => s (e.symm i) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (e.symm i), fun h j => by simpa using h (e j)⟩
  rw [e1, Measure.pi_pi]
  exact Equiv.prod_comp e.symm fun i => P (s i)

/-- The renumbering is a measurable isomorphism of the sample space. -/
def compPerm {Z ι : Type*} [MeasurableSpace Z] (e : Equiv.Perm ι) : (ι → Z) ≃ᵐ (ι → Z) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  measurable_toFun := Measurable.of_eval fun j => measurable_pi_apply (e j)
  measurable_invFun := Measurable.of_eval fun j => measurable_pi_apply (e.symm j)

theorem exists_perm_pair {K : ℕ} {k l k' l' : Fin K} (h : k ≠ l) (h' : k' ≠ l') :
    ∃ π : Equiv.Perm (Fin K), π k = k' ∧ π l = l' := by
  refine ⟨Equiv.swap (Equiv.swap k k' l) l' * Equiv.swap k k', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne (fun e => h ?_) h'
    have e2 : Equiv.swap k k' k = Equiv.swap k k' l := by rw [Equiv.swap_apply_left]; exact e
    exact (Equiv.swap k k').injective e2
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

namespace CVArray
variable (A : CVArray Z K b) (P : Measure Z)

/-- Equivariance in the fold numbers: after renumbering, the model of fold `k` is the original
model of fold `π k` (deleted points are renumbered as well). -/
def FoldEqv : Prop :=
  ∀ (π : Equiv.Perm (Fin K)) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)),
    A.φ (x ∘ foldPerm b π) k B = A.φ x (π k) (B.map (foldPerm b π).toEmbedding)

variable {A}

theorem FoldEqv.J (hA : A.FoldEqv) (π : Equiv.Perm (Fin K)) (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) :
    A.J P (x ∘ foldPerm b π) p B = A.J P x (foldPerm b π p) (B.map (foldPerm b π).toEmbedding) := by
  unfold CVArray.J CVArray.loss CVArray.risk
  rw [hA π x p.1 B]
  rfl

theorem FoldEqv.dJ (hA : A.FoldEqv) (π : Equiv.Perm (Fin K)) (x : Pt K b → Z) (p q : Pt K b) :
    A.dJ P (x ∘ foldPerm b π) p q ∅ = A.dJ P x (foldPerm b π p) (foldPerm b π q) ∅ := by
  unfold CVArray.dJ
  rw [hA.J, hA.J, Finset.map_insert, Finset.map_empty]
  rfl

theorem FoldEqv.Cpair_eq (hA : A.FoldEqv) [IsProbabilityMeasure P] {k l k' l' : Fin K} (h : k ≠ l) (h' : k' ≠ l') :
    A.Cpair P k l = A.Cpair P k' l' := by
  obtain ⟨π, h1, h2⟩ := exists_perm_pair h h'
  have hm : MeasurePreserving (fun x : Pt K b → Z => x ∘ foldPerm b π) (sampleLaw K b P) (sampleLaw K b P) :=
    mp_comp_perm P (foldPerm b π)
  have h3 : ∫ x, 2 / ((K : ℝ) * b) * ∑ i : Fin b, ∑ j : Fin b,
        A.dJ P (x ∘ foldPerm b π) (k, i) (l, j) ∅ * A.dJ P (x ∘ foldPerm b π) (l, j) (k, i) ∅ ∂sampleLaw K b P
      = ∫ x, 2 / ((K : ℝ) * b) * ∑ i : Fin b, ∑ j : Fin b, A.dJ P x (k, i) (l, j) ∅ * A.dJ P x (l, j) (k, i) ∅
          ∂sampleLaw K b P :=
    hm.integral_comp (compPerm (Z := Z) (foldPerm b π)).measurableEmbedding fun x => 2 / ((K : ℝ) * b) *
      ∑ i : Fin b, ∑ j : Fin b, A.dJ P x (k, i) (l, j) ∅ * A.dJ P x (l, j) (k, i) ∅
  have h4 : ∀ (x : Pt K b → Z) (i j : Fin b),
      A.dJ P (x ∘ foldPerm b π) (k, i) (l, j) ∅ * A.dJ P (x ∘ foldPerm b π) (l, j) (k, i) ∅
        = A.dJ P x (k', i) (l', j) ∅ * A.dJ P x (l', j) (k', i) ∅ := by
    intro x i j
    rw [hA.dJ P π x (k, i) (l, j), hA.dJ P π x (l, j) (k, i), foldPerm_apply, foldPerm_apply, ← h1, ← h2]
  simp only [h4] at h3
  exact h3.symm

theorem integrable_pair (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
    (k l : Fin K) : Integrable (fun x => 2 / ((K : ℝ) * b) * ∑ i : Fin b, ∑ j : Fin b,
      A.dJ P x (k, i) (l, j) ∅ * A.dJ P x (l, j) (k, i) ∅) (sampleLaw K b P) := by
  have h1 : ∀ i j : Fin b, Integrable (fun x => A.dJ P x (k, i) (l, j) ∅ * A.dJ P x (l, j) (k, i) ∅) (sampleLaw K b P) :=
    fun i j => ((A.bm_dJ P hM (k, i) (l, j) ∅).mul (A.bm_dJ P hM (l, j) (k, i) ∅)).integrable
  have h2 : ∀ i : Fin b, Integrable (fun x => ∑ j : Fin b, A.dJ P x (k, i) (l, j) ∅ * A.dJ P x (l, j) (k, i) ∅)
      (sampleLaw K b P) := fun i => integrable_finsetSum _ fun j _ => h1 i j
  have h3 : Integrable (fun x => ∑ i : Fin b, ∑ j : Fin b, A.dJ P x (k, i) (l, j) ∅ * A.dJ P x (l, j) (k, i) ∅)
      (sampleLaw K b P) := integrable_finsetSum _ fun i _ => h2 i
  exact h3.const_mul _

theorem Cn_eq_sum_pair (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) :
    A.Cn P = (∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else A.Cpair P k l) / 2 := by
  have hb : ∀ p q : Pt K b, Integrable (fun x => A.dJ P x p q ∅ * A.dJ P x q p ∅) (sampleLaw K b P) := fun p q =>
    ((A.bm_dJ P hM p q ∅).mul (A.bm_dJ P hM q p ∅)).integrable
  have h1 : ∀ k l : Fin K, A.Cpair P k l = 2 / ((K : ℝ) * b) * ∑ i : Fin b, ∑ j : Fin b,
      ∫ x, A.dJ P x (k, i) (l, j) ∅ * A.dJ P x (l, j) (k, i) ∅ ∂sampleLaw K b P := fun k l => by
    unfold CVArray.Cpair
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hb (k, i) (l, j)]
    congr 1
    exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hb (k, i) (l, j)
  have h2 : (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else ∫ x, A.dJ P x p q ∅ * A.dJ P x q p ∅ ∂sampleLaw K b P)
      = ∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else ∑ i : Fin b, ∑ j : Fin b,
        ∫ x, A.dJ P x (k, i) (l, j) ∅ * A.dJ P x (l, j) (k, i) ∅ ∂sampleLaw K b P := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    by_cases hkl : k = l
    · simp [hkl]
    · simp only [hkl, ite_false]
  have h3 : ∀ k l : Fin K, (if k = l then 0 else A.Cpair P k l) = 2 / ((K : ℝ) * b) * (if k = l then 0 else
      ∑ i : Fin b, ∑ j : Fin b, ∫ x, A.dJ P x (k, i) (l, j) ∅ * A.dJ P x (l, j) (k, i) ∅ ∂sampleLaw K b P) := fun k l => by
    rw [h1 k l, mul_ite, mul_zero]
  rw [A.Cn_eq P hM, h2]
  simp only [h3, ← mul_sum]
  ring

end CVArray

variable {Θ E : Type*}
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

theorem trainPts_perm (π : Equiv.Perm (Fin K)) (k : Fin K) (B : Finset (Pt K b)) :
    trainPts (π k) (B.map (foldPerm b π).toEmbedding) = (trainPts k B).map (foldPerm b π).toEmbedding := by
  ext p
  simp only [trainPts, mem_filter, mem_univ, true_and, mem_map_equiv]
  have h1 : ((foldPerm b π).symm p).1 = π.symm p.1 := rfl
  rw [h1, Ne, Ne, Equiv.symm_apply_eq]

theorem gsum_perm (hw : AlignedWt S.wt) (π : Equiv.Perm (Fin K)) (x : Pt K b → Z) (k : Fin K)
    (B : Finset (Pt K b)) (t : ℕ) (θ : Θ) :
    S.gsum (x ∘ foldPerm b π) k B t θ = S.gsum x (π k) (B.map (foldPerm b π).toEmbedding) t θ := by
  obtain ⟨v, hv⟩ := hw
  unfold gsum
  rw [trainPts_perm, sum_map]
  refine congrArg _ (sum_congr rfl fun s hs => ?_)
  have h1 : s.1 ≠ k := (mem_filter.1 hs).2.1
  have h2 : ((foldPerm b π).toEmbedding s).1 ≠ π k := fun h => h1 (π.injective h)
  rw [hv k t s h1, hv (π k) t _ h2]
  rfl

theorem run_perm (hi : ∀ k k', S.init k = S.init k') (hw : AlignedWt S.wt) (π : Equiv.Perm (Fin K))
    (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    S.run (x ∘ foldPerm b π) k B t = S.run x (π k) (B.map (foldPerm b π).toEmbedding) t := by
  induction t with
  | zero => show (S.init k, (0 : Θ)) = (S.init (π k), 0); rw [hi k (π k)]
  | succ t ih => simp only [run, ih, S.gsum_perm hw]

theorem foldEqv (hi : ∀ k k', S.init k = S.init k') (hw : AlignedWt S.wt) (T : ℕ) : (S.toCV T).FoldEqv := by
  intro π x k B
  funext ζ
  show S.phi T (x ∘ foldPerm b π) k B ζ = S.phi T x (π k) (B.map (foldPerm b π).toEmbedding) ζ
  unfold phi par
  rw [S.run_perm hi hw]

end GDSpec
end

variable {κ : Const}

/-- All pairs of folds contribute equally. For symmetric training (`Inst.FoldSym`: one initial
value for all folds, sample weights that depend only on the position inside the fold; full batch
is a special case) `E[(2/n) ∑_{i∈I_k, j∈I_l} Δ_ij Δ_ji]` does not depend on the pair `{k, l}`,
and therefore `C_n = K(K-1)/2 · E[(2/n) ∑_{i∈I_k, j∈I_l} Δ_ij Δ_ji]` for every pair fixed in
advance. -/
theorem pair_exchange (I : Inst.{u} κ) (hI : I.FoldSym) :
    (∀ k l k' l' : Fin κ.K, k ≠ l → k' ≠ l' → I.cv.Cpair I.P k l = I.cv.Cpair I.P k' l') ∧
    ∀ k l : Fin κ.K, k ≠ l → I.cv.Cn I.P = (κ.K : ℝ) * ((κ.K : ℝ) - 1) / 2 * I.cv.Cpair I.P k l := by
  have hA : I.cv.FoldEqv := I.S.foldEqv hI.1 hI.2 κ.T
  have h1 : ∀ k l k' l' : Fin κ.K, k ≠ l → k' ≠ l' → I.cv.Cpair I.P k l = I.cv.Cpair I.P k' l' :=
    fun k l k' l' h h' => hA.Cpair_eq I.P h h'
  refine ⟨h1, fun k l hkl => ?_⟩
  rw [CVArray.Cn_eq_sum_pair I.cv I.P (cond_bdd κ I)]
  have h2 : ∀ m : Fin κ.K, (∑ m' : Fin κ.K, if m = m' then 0 else I.cv.Cpair I.P m m') = ((κ.K : ℝ) - 1) * I.cv.Cpair I.P k l := by
    intro m
    have h3 : ∀ m' : Fin κ.K, (if m = m' then (0 : ℝ) else I.cv.Cpair I.P m m')
        = I.cv.Cpair I.P k l - if m = m' then I.cv.Cpair I.P k l else 0 := by
      intro m'
      by_cases hm : m = m'
      · simp [hm]
      · simp only [hm, ite_false, sub_zero]; exact h1 _ _ _ _ hm hkl
    simp only [h3, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true]
    ring
  simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end CVNet
