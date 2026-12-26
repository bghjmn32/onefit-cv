import CVNet.Estimable.Variance
/-! # Randomised training

Random initial values, random order of the training points, random mini-batches, dropout. For one fixed seed such a
procedure need not be symmetric in the training points; what is needed is symmetry on average over the seed. `φ w` is the `K`-fold procedure
under the seed `w`; in a run, the models of fold `k`, the deletion refits included, use the seed `w k`, and the seeds of
different folds are independent (`withSeeds`). If the expected loss over the seed is that of a symmetric learner `A`
(`SymmetricInMean`), then the exact identities for the trace and for the variance estimate hold with the covariances
of `A` (`integral_trace_randomised`, `integral_Vhat_sub_s2_randomised`). `Learner.exists_randomOrder`: training in a
uniformly random order has this property, whatever the training procedure does with the ordered sample. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

section Seeds
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {𝒲 : Type w} [MeasurableSpace 𝒲]

/-- The run in which every model of fold `k` is trained with the seed `w k`. -/
def withSeeds (φ : 𝒲 → CVArray Z K b) (w : Fin K → 𝒲) : CVArray Z K b where
  φ x k B ζ := (φ (w k)).φ x k B ζ
  reads k B B' x x' hB hx := (φ (w k)).reads k B B' x x' hB hx
  meas k B := (φ (w k)).meas k B

/-- Randomised training with bounded loss whose expected loss over the seed is that of the symmetric learner `A`. -/
structure SymmetricInMean (φ : 𝒲 → CVArray Z K b) (ν : Measure 𝒲) (A : Learner Z) : Prop where
  meas : ∀ k B, Measurable fun q : 𝒲 × ((Pt K b → Z) × Z) => (φ q.1).φ q.2.1 k B q.2.2
  bdd : ∃ M : ℝ, ∀ w x k B ζ, |(φ w).φ x k B ζ| ≤ M
  mean : ∀ x k B ζ, ∫ w, (φ w).φ x k B ζ ∂ν = A.fit x (GDSpec.trainPts k B) ζ

/-- Functions of the seeds of two different folds are independent. -/
theorem integral_two_seeds (ν : Measure 𝒲) [IsProbabilityMeasure ν] {k l : Fin K} (hkl : k ≠ l) (f g : 𝒲 → ℝ) :
    ∫ w, f (w k) * g (w l) ∂Measure.pi (fun _ : Fin K => ν) = (∫ s, f s ∂ν) * ∫ s, g s ∂ν := by
  let F : Fin K → 𝒲 → ℝ := fun v s => if v = k then f s else if v = l then g s else 1
  have h1 : ∀ w : Fin K → 𝒲, f (w k) * g (w l) = ∏ v, F v (w v) := fun w => by
    rw [Finset.prod_eq_mul k l hkl (fun v _ hv => by simp [F, hv.1, hv.2]) (fun h => absurd (mem_univ _) h)
      (fun h => absurd (mem_univ _) h)]
    simp [F, hkl.symm]
  simp only [h1]
  rw [integral_fintype_prod_eq_prod, Finset.prod_eq_mul k l hkl (fun v _ hv => by simp [F, hv.1, hv.2])
    (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h)]
  simp [F, hkl.symm]

/-- `C` in terms of the centred losses themselves. -/
theorem CVArray.Cn_eq_J (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
    (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) : A.Cn P = (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else
      ∫ x, A.J P x p ∅ * A.J P x q ∅ ∂sampleLaw K b P) / ((K : ℝ) * b) := by
  rw [A.Cn_eq P hM]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.1 = q.1
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, A.integral_J_mul_diff P hM h]

namespace SymmetricInMean
variable {φ : 𝒲 → CVArray Z K b} {ν : Measure 𝒲} {A : Learner Z} (h : SymmetricInMean φ ν A)
include h

theorem bm_phi (k : Fin K) (B : Finset (Pt K b)) :
    BM fun q : 𝒲 × ((Pt K b → Z) × Z) => (φ q.1).φ q.2.1 k B q.2.2 :=
  ⟨h.meas k B, h.bdd.imp fun _ hM _ => hM _ _ _ _ _⟩

theorem bm_seed (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z) : BM fun s => (φ s).φ x k B ζ :=
  (h.bm_phi k B).comp (φ := fun s : 𝒲 => (s, (x, ζ))) (measurable_id.prodMk measurable_const)

theorem bm_loss (p : Pt K b) (B : Finset (Pt K b)) :
    BM fun q : (Fin K → 𝒲) × (Pt K b → Z) => (withSeeds φ q.1).loss q.2 p B :=
  (h.bm_phi p.1 B).comp (φ := fun q : (Fin K → 𝒲) × (Pt K b → Z) => (q.1 p.1, (q.2, q.2 p)))
    (((measurable_pi_apply p.1).comp measurable_fst).prodMk
      (measurable_snd.prodMk ((measurable_pi_apply p).comp measurable_snd)))

theorem bm_J (P : Measure Z) [IsProbabilityMeasure P] (p : Pt K b) :
    BM fun q : (Fin K → 𝒲) × (Pt K b → Z) => (withSeeds φ q.1).J P q.2 p ∅ := by
  have h1 : BM fun r : ((Fin K → 𝒲) × (Pt K b → Z)) × Z => (φ (r.1.1 p.1)).φ r.1.2 p.1 ∅ r.2 :=
    (h.bm_phi p.1 ∅).comp (φ := fun r : ((Fin K → 𝒲) × (Pt K b → Z)) × Z => (r.1.1 p.1, (r.1.2, r.2)))
      (((measurable_pi_apply p.1).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (h.bm_loss p ∅).sub (BM.integral_right h1 P)

theorem bm_centered (p q : Pt K b) :
    BM fun r : (Fin K → 𝒲) × (Pt K b → Z) => center ((withSeeds φ r.1).delTable r.2) p q := by
  have e : ∀ r : (Fin K → 𝒲) × (Pt K b → Z), center ((withSeeds φ r.1).delTable r.2) p q
      = ∑ u, looWeight p.2 u * (withSeeds φ r.1).delTable r.2 (p.1, u) q := fun r => center_eq_sum _ _ _
  simp only [e]
  refine BM.sum _ fun u _ => BM.const_mul _ ?_
  unfold CVArray.delTable
  exact BM.ite _ (fun _ => (h.bm_loss (p.1, u) ∅).sub (h.bm_loss (p.1, u) {q})) fun _ => BM.const 0

theorem bm_trace : BM fun r : (Fin K → 𝒲) × (Pt K b → Z) => Qform (center ((withSeeds φ r.1).delTable r.2)) := by
  unfold Qform
  exact BM.div_const (BM.sum _ fun p _ => BM.sum _ fun q _ =>
    BM.ite _ (fun _ => (h.bm_centered p q).mul (h.bm_centered q p)) fun _ => BM.const 0) _

variable [IsProbabilityMeasure ν]

/-- The seed average of the centred deletion table is the table of the averaged learner. -/
theorem integral_centered (x : Pt K b → Z) (p q : Pt K b) :
    ∫ s, center ((φ s).delTable x) p q ∂ν = center ((A.kfold K b).delTable x) p q := by
  have e1 : ∀ u : Fin b, ∫ s, (φ s).delTable x (p.1, u) q ∂ν = (A.kfold K b).delTable x (p.1, u) q := fun u => by
    by_cases hpq : p.1 = q.1
    · simp [CVArray.delTable, hpq]
    · have e2 : ∀ s, (φ s).delTable x (p.1, u) q
          = (φ s).φ x p.1 ∅ (x (p.1, u)) - (φ s).φ x p.1 {q} (x (p.1, u)) := fun s => by
        unfold CVArray.delTable
        exact ite_eq_right hpq
      simp only [e2]
      rw [integral_sub (h.bm_seed x p.1 ∅ _).integrable (h.bm_seed x p.1 {q} _).integrable, h.mean, h.mean]
      unfold CVArray.delTable
      exact (ite_eq_right hpq).symm
  have bd : ∀ u : Fin b, BM fun s => (φ s).delTable x (p.1, u) q := fun u => by
    unfold CVArray.delTable
    exact BM.ite _ (fun _ => (h.bm_seed x p.1 ∅ _).sub (h.bm_seed x p.1 {q} _)) fun _ => BM.const 0
  simp only [center_eq_sum]
  rw [integral_finsetSum _ fun u _ => ((bd u).const_mul _).integrable]
  simp only [integral_const_mul, e1]

/-- The seed average of the centred loss is the centred loss of the averaged learner. -/
theorem integral_J (P : Measure Z) [IsProbabilityMeasure P] (x : Pt K b → Z) (p : Pt K b) :
    ∫ s, (φ s).J P x p ∅ ∂ν = (A.kfold K b).J P x p ∅ := by
  have h1 : BM fun r : 𝒲 × Z => (φ r.1).φ x p.1 ∅ r.2 :=
    (h.bm_phi p.1 ∅).comp (φ := fun r : 𝒲 × Z => (r.1, (x, r.2)))
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have e : ∀ s, (φ s).J P x p ∅ = (φ s).φ x p.1 ∅ (x p) - ∫ ζ, (φ s).φ x p.1 ∅ ζ ∂P := fun s => rfl
  simp only [e]
  rw [integral_sub (h.bm_seed x p.1 ∅ _).integrable (BM.integral_right h1 P).integrable, h.mean,
    integral_integral_swap (f := fun s ζ => (φ s).φ x p.1 ∅ ζ) h1.integrable]
  simp only [h.mean]
  rfl

/-- **The trace of the deletion table, for randomised training.** Averaged over the seeds and the sample, it is `L` times
the covariance of the averaged learner for training sets which have each lost one point, without a remainder. -/
theorem integral_trace_randomised (P : Measure Z) [IsProbabilityMeasure P] (hb : 2 ≤ b) {k l : Fin K} (hkl : k ≠ l)
    {i j i' j' : Fin b} (hi : i' ≠ i) (hj : j' ≠ j) :
    ∫ w, (∫ x, Qform (center ((withSeeds φ w).delTable x)) ∂sampleLaw K b P) ∂Measure.pi (fun _ : Fin K => ν)
      = ((K : ℝ) - 1) * b * A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j') := by
  have e : ∀ x, ∫ w, Qform (center ((withSeeds φ w).delTable x)) ∂Measure.pi (fun _ : Fin K => ν)
      = Qform (center ((A.kfold K b).delTable x)) := fun x => by
    have hbm : ∀ p q : Pt K b, BM fun w : Fin K → 𝒲 => if p.1 = q.1 then 0 else
        center ((withSeeds φ w).delTable x) p q * center ((withSeeds φ w).delTable x) q p := fun p q =>
      BM.ite _ (fun _ => ((h.bm_centered p q).mul (h.bm_centered q p)).comp (φ := fun w : Fin K → 𝒲 => (w, x))
        (measurable_id.prodMk measurable_const)) fun _ => BM.const 0
    unfold Qform
    rw [integral_div, integral_finsetSum _ fun p _ => (BM.sum _ fun q _ => hbm p q).integrable]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => (hbm p q).integrable]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p.1 = q.1
    · simp [hpq]
    · simp only [ite_eq_right hpq]
      rw [← h.integral_centered x p q, ← h.integral_centered x q p]
      exact integral_two_seeds ν hpq (fun s => center ((φ s).delTable x) p q) fun s => center ((φ s).delTable x) q p
  rw [integral_integral_swap (f := fun w x => Qform (center ((withSeeds φ w).delTable x))) h.bm_trace.integrable]
  simp only [e]
  exact A.integral_trace P hb hkl hi hj

/-- The seed average of `C` is the `C` of the averaged learner. -/
theorem integral_Cn (P : Measure Z) [IsProbabilityMeasure P] :
    (BM fun w : Fin K → 𝒲 => (withSeeds φ w).Cn P) ∧
      ∫ w, (withSeeds φ w).Cn P ∂Measure.pi (fun _ : Fin K => ν) = (A.kfold K b).Cn P := by
  obtain ⟨M, hM⟩ := h.bdd
  obtain ⟨M', hM'⟩ := A.kfold_bdd (K := K) (b := b)
  have c : ∀ w : Fin K → 𝒲, (withSeeds φ w).Cn P = (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else
      ∫ x, (withSeeds φ w).J P x p ∅ * (withSeeds φ w).J P x q ∅ ∂sampleLaw K b P) / ((K : ℝ) * b) := fun w =>
    (withSeeds φ w).Cn_eq_J P fun x k B ζ => hM _ _ _ _ _
  have hbm : ∀ p q : Pt K b, BM fun w : Fin K → 𝒲 => if p.1 = q.1 then 0 else
      ∫ x, (withSeeds φ w).J P x p ∅ * (withSeeds φ w).J P x q ∅ ∂sampleLaw K b P := fun p q =>
    BM.ite _ (fun _ => BM.integral_right ((h.bm_J P p).mul (h.bm_J P q)) (sampleLaw K b P)) fun _ => BM.const 0
  simp only [c]
  refine ⟨BM.div_const (BM.sum _ fun p _ => BM.sum _ fun q _ => hbm p q) _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun p _ => (BM.sum _ fun q _ => hbm p q).integrable,
    (A.kfold K b).Cn_eq_J P hM']
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => (hbm p q).integrable]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hpq : p.1 = q.1
  · simp [hpq]
  · simp only [ite_eq_right hpq]
    rw [integral_integral_swap (f := fun (w : Fin K → 𝒲) x => (withSeeds φ w).J P x p ∅ * (withSeeds φ w).J P x q ∅)
      ((h.bm_J P p).mul (h.bm_J P q)).integrable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show _ = (A.kfold K b).J P x p ∅ * (A.kfold K b).J P x q ∅
    rw [← h.integral_J P x p, ← h.integral_J P x q]
    exact integral_two_seeds ν hpq (fun s => (φ s).J P x p ∅) fun s => (φ s).J P x q ∅

/-- **The exact bias of the variance estimate, for randomised training.** For every seed, `s²` is the variance of the run
with this seed. On average over the seeds, `E V̂ - s²` is `L` times the change of the covariance of the averaged learner when
each of the two training sets loses one point. -/
theorem integral_Vhat_sub_s2_randomised (P : Measure Z) [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b) {k l : Fin K}
    (hkl : k ≠ l) {i j i' j' : Fin b} (hi : i' ≠ i) (hj : j' ≠ j) :
    ∫ w, (∫ x, (withSeeds φ w).Vhat x ∂sampleLaw K b P - (withSeeds φ w).s2 P) ∂Measure.pi (fun _ : Fin K => ν)
      = ((K : ℝ) - 1) * b *
        (A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j')
          - A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l ∅) (k, i') (l, j')) := by
  obtain ⟨M, hM⟩ := h.bdd
  have hM' : ∀ (w : Fin K → 𝒲) x k B ζ, |(withSeeds φ w).φ x k B ζ| ≤ M := fun w x k B ζ => hM _ _ _ _ _
  have e : ∀ w : Fin K → 𝒲, ∫ x, (withSeeds φ w).Vhat x ∂sampleLaw K b P - (withSeeds φ w).s2 P
      = ∫ x, Qform (center ((withSeeds φ w).delTable x)) ∂sampleLaw K b P - (withSeeds φ w).Cn P := fun w => by
    have b1 : BM fun x => Qform (center ((withSeeds φ w).delTable x)) :=
      h.bm_trace.comp (φ := fun x : Pt K b → Z => (w, x)) (measurable_const.prodMk measurable_id)
    unfold CVArray.Vhat
    rw [integral_add ((withSeeds φ w).bm_Dhat (hM' w)).integrable b1.integrable,
      (withSeeds φ w).integral_Dhat P (hM' w) hb, (s2_decomp hK (by omega) P _ (hM' w)).1]
    ring
  obtain ⟨c1, c2⟩ := h.integral_Cn P
  simp only [e]
  rw [integral_sub (BM.integral_right h.bm_trace (sampleLaw K b P)).integrable c1.integrable,
    h.integral_trace_randomised P hb hkl hi hj, c2, A.Cn_kfold P k l hkl i' j']
  ring

end SymmetricInMean
end Seeds

/-- **Training in a uniformly random order is symmetric on average.** `F s y z` is the loss at `z` of a model trained on the
points `y 0, …, y (s-1)` in this order, by any procedure. The average over all orders is the loss of a symmetric learner. -/
theorem Learner.exists_randomOrder {Z : Type u} [MeasurableSpace Z] (F : ∀ s : ℕ, (Fin s → Z) → Z → ℝ)
    (meas : ∀ s : ℕ, Measurable fun q : (Fin s → Z) × Z => F s q.1 q.2) (bdd : ∀ s : ℕ, ∃ M : ℝ, ∀ y z, |F s y z| ≤ M) :
    ∃ A : Learner Z, ∀ (s : ℕ) (y : Fin s → Z) (z : Z), A.loss (univ.val.map y) z
      = (∑ σ : Equiv.Perm (Fin s), F s (y ∘ σ) z) / Fintype.card (Equiv.Perm (Fin s)) := by
  obtain ⟨A, hA⟩ := Learner.exists_of_symmetric
    (fun s y z => (∑ σ : Equiv.Perm (Fin s), F s (y ∘ σ) z) / Fintype.card (Equiv.Perm (Fin s)))
    (fun s τ y => by
      funext z
      refine congrArg (· / (Fintype.card (Equiv.Perm (Fin s)) : ℝ)) ?_
      exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl)
    (fun s => by
      refine Measurable.div_const (Finset.measurable_fun_sum _ fun σ _ => ?_) _
      exact (meas s).comp (g := fun q : (Fin s → Z) × Z => F s q.1 q.2)
        (f := fun q : (Fin s → Z) × Z => (q.1 ∘ σ, q.2))
        ((Measurable.of_eval fun i => (measurable_pi_apply (σ i)).comp measurable_fst).prodMk measurable_snd))
    (fun s => by
      obtain ⟨M, hM⟩ := bdd s
      refine ⟨M, fun y z => ?_⟩
      rw [abs_div, Nat.abs_cast, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun σ _ => hM _ _).trans ?_)
      rw [nsmul_eq_mul, Finset.card_univ, mul_comm])
  exact ⟨A, fun s y z => congrFun (hA s y) z⟩

end CVNet
