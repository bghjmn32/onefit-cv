import CVNet.Estimable.Trace
import CVNet.Variance.SampleVariance
/-! # The variance estimate and the variance itself

* `Learner.integral_Vhat_sub_s2`: the exact bias of `V̂ = D̂ + Q(P_b d)`. The within-fold part is unbiased, and the
  cross-fold part is unbiased for the covariance of two models which have each lost one training point. So the bias
  is `L` times the change of that covariance when both training sets lose one point; there is no other term.
* `kfold_s2_estimable_iff`: the variance `s² = n E(R̂ - R̄)²` of a run on `K b` observations has an unbiased
  estimator from `N` observations if and only if `K b + 2 ≤ N`. -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u v w

/-- The within-fold sample variance is unbiased for `D`. -/
theorem CVArray.integral_Dhat {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)
    [IsProbabilityMeasure P] {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hb : 2 ≤ b) :
    ∫ x, A.Dhat x ∂sampleLaw K b P = A.Dn P := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h : ∀ k, ∫ x, A.Dfold x k ∂sampleLaw K b P = ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P := fun k => by
    have bc := A.bm_condVar P hM k ∅
    have b1 : ∀ i : Fin b, BM fun x => A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅ := fun i =>
      ((A.bm_J P hM (k, i) ∅).pow 2).sub bc
    have b2 : BM fun x => (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 / (b : ℝ) :=
      ((BM.sum _ fun i _ => A.bm_J P hM (k, i) ∅).pow 2).div_const _
    have b3 := ((BM.sum univ fun i _ => b1 i).sub b2).add bc
    have e : ∀ x, A.Dfold x k = A.condVar P x k ∅ + (∑ i : Fin b, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅)
        - (∑ i : Fin b, A.J P x (k, i) ∅) ^ 2 / b + A.condVar P x k ∅) / ((b : ℝ) - 1) := fun x => by
      have := A.Dfold_sub P hb x k
      linarith
    have z : ∀ i : Fin b, ∫ x, (A.J P x (k, i) ∅ ^ 2 - A.condVar P x k ∅) ∂sampleLaw K b P = 0 := fun i => by
      rw [integral_sub ((A.bm_J P hM (k, i) ∅).pow 2).integrable bc.integrable, A.integral_J_sq P hM (k, i) ∅, sub_self]
    simp only [e]
    rw [integral_add bc.integrable (b3.div_const _).integrable, integral_div,
      integral_add ((BM.sum univ fun i _ => b1 i).sub b2).integrable bc.integrable,
      integral_sub (BM.sum univ fun i _ => b1 i).integrable b2.integrable,
      integral_finsetSum _ fun i _ => (b1 i).integrable, integral_div, A.integral_foldSum_sq P hM k]
    simp only [z, Finset.sum_const_zero]
    rw [mul_div_cancel_left₀ _ hb0]
    simp
  unfold CVArray.Dn
  simp only [A.Dhat_eq]
  rw [integral_div, integral_finsetSum _ fun k _ => (A.bm_Dfold hM k).integrable]
  simp only [h]

namespace Learner
variable {Z : Type u} [MeasurableSpace Z] (A : Learner Z) (P : Measure Z) [IsProbabilityMeasure P] {K b : ℕ}

/-- The expectation of `V̂`: the within-fold term, and the cross-fold term for training sets which have each lost one
point. -/
theorem integral_Vhat (hb : 2 ≤ b) {k l : Fin K} (hkl : k ≠ l) {i j i' j' : Fin b} (hi : i' ≠ i) (hj : j' ≠ j) :
    ∫ x, (A.kfold K b).Vhat x ∂sampleLaw K b P = (A.kfold K b).Dn P + ((K : ℝ) - 1) * b *
      A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j') := by
  obtain ⟨M, hM⟩ := A.kfold_bdd (K := K) (b := b)
  unfold CVArray.Vhat
  rw [integral_add ((A.kfold K b).bm_Dhat hM).integrable A.bm_trace.integrable,
    (A.kfold K b).integral_Dhat P hM hb, A.integral_trace P hb hkl hi hj]

/-- **The exact bias of the variance estimate.** `E V̂ - s² = L · {c(S_k \ (l,j), S_l \ (k,i)) - c(S_k, S_l)}`: the only
difference is that each of the two training sets has one point less. -/
theorem integral_Vhat_sub_s2 (hK : 2 ≤ K) (hb : 2 ≤ b) {k l : Fin K} (hkl : k ≠ l) {i j i' j' : Fin b} (hi : i' ≠ i)
    (hj : j' ≠ j) :
    ∫ x, (A.kfold K b).Vhat x ∂sampleLaw K b P - (A.kfold K b).s2 P = ((K : ℝ) - 1) * b *
      (A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j')
        - A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l ∅) (k, i') (l, j')) := by
  obtain ⟨M, hM⟩ := A.kfold_bdd (K := K) (b := b)
  rw [A.integral_Vhat P hb hkl hi hj, (s2_decomp hK (by omega) P (A.kfold K b) hM).1, A.Cn_kfold P k l hkl i' j']
  ring

/-! ## The loss variance of one model -/

/-- Loss variance of the model trained on `S`, at an independent new point, in expectation over the training
sample. -/
noncomputable def lossVar {ι : Type v} [Fintype ι] (S : Finset ι) : ℝ :=
  ∫ x, (∫ z, A.J P x S z ^ 2 ∂P) ∂Measure.pi fun _ : ι => P

/-- Half the squared difference of two held-out losses of one model. -/
noncomputable def halfSq {ι : Type v} (S : Finset ι) (a b : ι) (x : ι → Z) : ℝ := (A.fit x S (x a) - A.fit x S (x b)) ^ 2 / 2

theorem bm_halfSq {ι : Type v} (S : Finset ι) (a b : ι) : BM (A.halfSq S a b) :=
  (((A.bm_fit S a).sub (A.bm_fit S b)).pow 2).div_const _

theorem bm_J_right {ι : Type v} (S : Finset ι) (x : ι → Z) : BM fun z => A.J P x S z :=
  (A.bm_fit_right S x).sub (BM.const _)

theorem bm_condSq {ι : Type v} (S : Finset ι) : BM fun x : ι → Z => ∫ z, A.J P x S z ^ 2 ∂P := by
  obtain ⟨M, hM⟩ := A.bdd_fit (ι := ι) S
  obtain ⟨hr, R, hR⟩ := A.bm_risk (ι := ι) P S
  exact BM.integral_right (F := fun q : (ι → Z) × Z => A.J P q.1 S q.2 ^ 2)
    (BM.pow ⟨(A.measurable_fit S).sub (hr.comp measurable_fst), M + R, fun q => (abs_sub _ _).trans
      (add_le_add (hM q.1 q.2) (hR q.1))⟩ 2) P

theorem integral_halfSq {ι : Type v} [Fintype ι] [DecidableEq ι] {S : Finset ι} {a b : ι} (ha : a ∉ S) (hb : b ∉ S)
    (hab : a ≠ b) : ∫ x, A.halfSq S a b x ∂Measure.pi (fun _ : ι => P) = A.lossVar P S := by
  have mJ : ∀ x : ι → Z, ∫ z, A.J P x S z ∂P = 0 := fun x => by
    unfold J
    rw [integral_sub (A.bm_fit_right S x).integrable (BM.const _).integrable]
    simp [risk]
  have s1 : ∀ x : ι → Z, ∫ z, A.halfSq S a b (Function.update x a z) ∂P
      = (∫ z, A.J P x S z ^ 2 ∂P + A.J P x S (x b) ^ 2) / 2 := fun x => by
    have e : ∀ z, A.halfSq S a b (Function.update x a z)
        = (A.J P x S z ^ 2 - 2 * A.J P x S (x b) * A.J P x S z + A.J P x S (x b) ^ 2) / 2 := fun z => by
      unfold halfSq
      rw [A.fit_update ha, Function.update_self, Function.update_of_ne hab.symm]
      unfold J; ring
    have b1 := A.bm_J_right P S x
    simp only [e]
    rw [integral_div, integral_add ((b1.pow 2).sub (b1.const_mul _)).integrable (BM.const _).integrable,
      integral_sub (b1.pow 2).integrable (b1.const_mul _).integrable, integral_const_mul, mJ]
    simp
  have s2 : ∀ x : ι → Z, ∫ z, (∫ y, A.J P (Function.update x b z) S y ^ 2 ∂P
      + A.J P (Function.update x b z) S (Function.update x b z b) ^ 2) / 2 ∂P = ∫ y, A.J P x S y ^ 2 ∂P := fun x => by
    simp only [A.J_update P hb, Function.update_self]
    rw [integral_div, integral_add (BM.const _).integrable ((A.bm_J_right P S x).pow 2).integrable]
    simp
  rw [integral_resample P a (A.bm_halfSq S a b)]
  simp only [s1]
  rw [integral_resample P b (((A.bm_condSq P S).add ((A.bm_J P S b).pow 2)).div_const 2)]
  simp only [s2]
  rfl

theorem lossVar_map {α : Type v} {β : Type w} [Fintype α] [Fintype β] (f : α ↪ β) (S : Finset α) :
    A.lossVar P (S.map f) = A.lossVar P S := by
  have hm : Measurable fun (x : β → Z) (a : α) => x (f a) := Measurable.of_eval fun a => measurable_pi_apply _
  unfold lossVar
  rw [← map_comp_pi P f, integral_map hm.aemeasurable (A.bm_condSq P S).1.aestronglyMeasurable]
  simp only [A.J_map]

/-- The loss variance depends only on the size of the training set. -/
theorem lossVar_eq_of_card {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ] {S : Finset ι} {R : Finset κ}
    (h : S.card = R.card) : A.lossVar P S = A.lossVar P R := by
  let e : S ≃ R := Finset.equivOfCardEq h
  let f₁ : S ↪ ι := Function.Embedding.subtype _
  let f₂ : S ↪ κ := e.toEmbedding.trans (Function.Embedding.subtype _)
  have h1 : (univ : Finset S).map f₁ = S := by ext v; simp [f₁]
  have h2 : (univ : Finset S).map f₂ = R := by
    ext v
    simp only [f₂, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Function.Embedding.subtype_apply]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ (e a).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
  rw [← h1, A.lossVar_map P f₁, ← A.lossVar_map P f₂, h2]

/-- For a symmetric learner `D` is the loss variance of any one fold model. -/
theorem Dn_kfold (k : Fin K) : (A.kfold K b).Dn P = A.lossVar P (GDSpec.trainPts (b := b) k ∅) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := k.2; omega)
  have h : ∀ k' : Fin K, ∫ x, (A.kfold K b).condVar P x k' ∅ ∂sampleLaw K b P
      = A.lossVar P (GDSpec.trainPts (b := b) k ∅) := fun k' =>
    (show _ = A.lossVar P (GDSpec.trainPts (b := b) k' ∅) from rfl).trans
      (A.lossVar_eq_of_card P (by rw [card_trainPts, card_trainPts]))
  unfold CVArray.Dn
  simp only [h]
  simp [hK]

end Learner

/-- **The variance of the cross-validation error is itself exactly two observations short.** `s² = n E(R̂ - R̄)²` for a run on
`n = K b` observations has an unbiased estimator from `N` observations, for all symmetric learners with bounded loss and
all populations, if and only if `K b + 2 ≤ N`. -/
theorem kfold_s2_estimable_iff {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (N : ℕ) :
    (∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P => (A.kfold K b).s2 P) ↔ K * b + 2 ≤ N := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨_q, r, _, dr, hr⟩ := allOnes_poly (K := K) (b := b) hK hb
    obtain ⟨𝒰, m, ν, hν, T, hT⟩ := h Bool allOnes
    exact no_unbiased_of_degree (ι := Fin N) (by rw [dr, Fintype.card_fin]; omega)
      (Set.infinite_univ_iff.2 (Set.infinite_coe_iff.2 (Set.Icc_infinite (zero_lt_one' ℝ)))) ν T
      fun p _ => by rw [← (hr p).2]; exact hT (biasedCoin p)
  · intro hN Z _ A
    let k : Fin K := ⟨0, by omega⟩
    let l : Fin K := ⟨1, by omega⟩
    let i : Fin b := ⟨0, by omega⟩
    have hkl : k ≠ l := by simp [k, l]
    have hmi := testPoint_mem (b := b) hkl (i := i) (B := ∅) (Finset.notMem_empty _)
    have hmj := testPoint_mem (b := b) hkl.symm (i := i) (B := ∅) (Finset.notMem_empty _)
    obtain ⟨U, V, k', l', a, c, -, -, -, hT⟩ := crossCov_estimable.{0} hmi hmj (n := N)
      (by rw [union_trainPts hkl, card_points]; exact hN)
    -- a training set of the size of `S_k` and two free points for the loss variance
    have hcard : (GDSpec.trainPts (b := b) k ∅).card + 2 ≤ N := by
      have : (GDSpec.trainPts (b := b) k ∅).card ≤ K * b := by
        rw [← card_points (K := K) (b := b)]; exact Finset.card_le_card (Finset.subset_univ _)
      omega
    let R : Finset (Fin N) := univ.filter fun y => (y : ℕ) < (GDSpec.trainPts (b := b) k ∅).card
    have hR : (GDSpec.trainPts (b := b) k ∅).card = R.card := by
      simp only [R]; rw [Fin.card_filter_val_lt]; omega
    let a' : Fin N := ⟨(GDSpec.trainPts (b := b) k ∅).card, by omega⟩
    let c' : Fin N := ⟨(GDSpec.trainPts (b := b) k ∅).card + 1, by omega⟩
    have ha' : a' ∉ R := by simp [R, a']
    have hc' : c' ∉ R := by simp [R, c']
    have hac' : a' ≠ c' := by simp [a', c']
    let T : (Fin N → Z) → ℝ := fun x => A.halfSq R a' c' x + ((K : ℝ) - 1) * b * A.pairStat U V k' l' a c x
    have bT : BM T := (A.bm_halfSq R a' c').add ((hT Z A).1.const_mul _)
    refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun q => T q.1, fun P _ => ⟨?_, ?_⟩⟩
    · exact (bT.integrable (μ := Measure.pi fun _ : Fin N => P)).comp_fst _
    · obtain ⟨M, hM⟩ := A.kfold_bdd (K := K) (b := b)
      rw [integral_fun_fst (fun x => T x)]
      simp only [T]
      rw [integral_add (A.bm_halfSq R a' c').integrable ((hT Z A).1.const_mul _).integrable, integral_const_mul,
        (hT Z A).2 P, A.integral_halfSq P ha' hc' hac', ← A.lossVar_eq_of_card P hR, ← A.Dn_kfold P k,
        ← A.Cn_kfold P k l hkl i i, (s2_decomp hK hb P (A.kfold K b) hM).1]
      simp

end CVNet
