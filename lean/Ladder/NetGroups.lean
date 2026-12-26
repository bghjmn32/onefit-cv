import Ladder.NetInterval
import Ladder.AnyGroups
/-! # Grouped retraining of a gradient-trained network

The library already knows how to train the model of fold `k` without a set `B` of observations (`CVArray.φ x k B`). Taking for `B` one
group of one fold turns a network into a `Retrain` procedure of the general theory.

* `s2_eq_groups`: `s² = D + n⁻¹ ∑ E (T - T⁻)(T' - T'⁻)` over ordered pairs of groups in different folds, exactly, for every network of
  the class and every grouping;
* `groupChat`: the version computed from held-out losses alone; `mean_groupChat`: its exact mean, for training that treats the
  observations alike: `n⁻¹ ∑ |g| |h|` times the covariance of two held-out losses when each model lacks the other's group. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Ladder
open CVNet
universe u

section array
variable {Z G : Type*} [MeasurableSpace Z] [DecidableEq G] {K b : ℕ} (A : CVArray Z K b) (grp : CVNet.Pt K b → G)

/-- The observations of group `h` of fold `l`. -/
def block (l : Fin K) (h : G) : Finset (CVNet.Pt K b) := univ.filter fun p => p.1 = l ∧ grp p = h

lemma mem_block {l : Fin K} {h : G} {p : CVNet.Pt K b} : p ∈ block grp l h ↔ p.1 = l ∧ grp p = h := by simp [block]

/-- A network with its grouped retrainings: the model of fold `k` trained again, by the same procedure, without group `h` of fold `l`. -/
def netRetrain : Retrain Z Unit G K b where
  toKFold := ofArray A
  grp := grp
  del k l h x _ z := A.φ x k (block grp l h) z
  meas_del k _ _ := (A.meas k _).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  blind_del k _ _ x x' _ hx := A.reads k _ _ x x' (fun _ _ => Iff.rfl) fun p hp hB => hx p hp fun hc => hB ((mem_block grp).2 hc)

variable (P : Measure Z)

/-- Centred held-out total of group `g` of fold `k`, for the model trained without the observations of `B`. -/
noncomputable def groupTotal (k : Fin K) (g : G) (B : Finset (CVNet.Pt K b)) (x : CVNet.Pt K b → Z) : ℝ :=
  ∑ i : Fin b, if grp (k, i) = g then A.J P x (k, i) B else 0

variable [Fintype G]

/-- `n⁻¹ ∑ E (T - T⁻)(T' - T'⁻)` over ordered pairs of groups in different folds: `T` is the centred held-out total of group `g` of
fold `k`, `T⁻` the same after retraining without group `h` of fold `l`; `T'`, `T'⁻` with the roles exchanged. -/
noncomputable def groupCov : ℝ :=
  (∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else ∑ g, ∑ h, ∫ x,
    (groupTotal A grp P k g ∅ x - groupTotal A grp P k g (block grp l h) x)
      * (groupTotal A grp P l h ∅ x - groupTotal A grp P l h (block grp k g) x) ∂sampleLaw K b P) / ((K : ℝ) * b)

/-- The version computed from held-out losses alone: `e_i - e_i⁻` summed over a group, minus the same average over the rest of the fold. -/
noncomputable def groupChat (x : CVNet.Pt K b → Z) : ℝ := (netRetrain A grp).Chat (x, ())

omit [Fintype G] in
/-- What `groupChat` is made of: held-out losses before and after retraining, nothing else. -/
lemma groupChat_uses (k l : Fin K) (g h : G) (x : CVNet.Pt K b → Z) : (netRetrain A grp).Uhat k g l h (x, ())
    = ∑ i : Fin b, (netRetrain A grp).wgt k g i * (A.loss x (k, i) ∅ - A.loss x (k, i) (block grp l h)) := rfl

variable [IsProbabilityMeasure P] {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

omit [Fintype G] in
lemma netRetrain_sqInt (l : Fin K) (h : G) : ((netRetrain A grp).without l h).SqInt P noise := fun k => by
  refine Integrable.of_bound ((((netRetrain A grp).without l h).meas k).pow_const 2).aestronglyMeasurable (M ^ 2)
    (Filter.Eventually.of_forall fun q => ?_)
  show ‖A.φ q.1 k (block grp l h) q.2.2 ^ 2‖ ≤ M ^ 2
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM _ _ _ _) 2

omit [DecidableEq G] [Fintype G] in
/-- The cross-fold part of the general theory is the one of the library. -/
lemma ofArray_C (hK : 2 ≤ K) (hb : 1 ≤ b) : (ofArray A).C P noise = A.Cn P := by
  have h1 := (ofArray A).s2_eq_D_add_C (P := P) (ν := noise) (ofArray_sqInt A P hM) (by omega) hb
  have h2 := (s2_decomp hK hb P A hM).1
  rw [ofArray_s2, ofArray_D A P hM] at h1
  linarith

lemma measurable_groupTotal (k : Fin K) (g : G) (B : Finset (CVNet.Pt K b)) : Measurable (groupTotal A grp P k g B) := by
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  by_cases h : grp (k, i) = g
  · simp only [h, ite_true]; exact A.measurable_J P (k, i) B
  · simp only [h, ite_false]; exact measurable_const

/-- **Grouped retraining recovers the cross-fold part exactly**, for every network of the library and every grouping. -/
theorem Cn_eq_groupCov (hK : 2 ≤ K) (hb : 1 ≤ b) : A.Cn P = groupCov A grp P := by
  rw [← ofArray_C A P hM hK hb]
  have h := (netRetrain A grp).group_reciprocity (P := P) (ν := noise) (ofArray_sqInt A P hM) (netRetrain_sqInt A grp P hM)
  refine h.trans ?_
  unfold groupCov
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp [hkl]
  · simp only [hkl, ite_false]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    exact integral_noise (dataLaw K b P) (((measurable_groupTotal A grp P hM k g ∅).sub (measurable_groupTotal A grp P hM k g _)).mul
      ((measurable_groupTotal A grp P hM l h ∅).sub (measurable_groupTotal A grp P hM l h _)))

theorem s2_eq_groups (hK : 2 ≤ K) (hb : 1 ≤ b) : A.s2 P = A.Dn P + groupCov A grp P := by
  rw [← Cn_eq_groupCov A grp P hM hK hb]; exact (s2_decomp hK hb P A hM).1
end array

/-! ## Training that treats the observations alike -/
section sym
variable {Z Θ E G : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K b : ℕ} (S : GDSpec Z Θ E K b)

lemma swap_mem_trainPts {p p' : CVNet.Pt K b} (hp : p.1 = p'.1) {B : Finset (CVNet.Pt K b)} (hB : p ∈ B ↔ p' ∈ B) (k : Fin K)
    (s : CVNet.Pt K b) : s ∈ GDSpec.trainPts k B ↔ Equiv.swap p p' s ∈ GDSpec.trainPts k B := by
  unfold GDSpec.trainPts
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; rw [hp, hB]
  · subst h2; rw [hp, hB]
  · rfl

/-- Exchanging two observations of one fold that are both kept or both deleted does not change the training. -/
lemma run_swap (hw : ∀ k t s, S.wt k t s = 1) {p p' : CVNet.Pt K b} (hp : p.1 = p'.1) {B : Finset (CVNet.Pt K b)}
    (hB : p ∈ B ↔ p' ∈ B) (x : CVNet.Pt K b → Z) (k : Fin K) (t : ℕ) : S.run (x ∘ Equiv.swap p p') k B t = S.run x k B t := by
  have hg : ∀ t θ, S.gsum (x ∘ Equiv.swap p p') k B t θ = S.gsum x k B t θ := fun t θ => by
    unfold GDSpec.gsum
    congr 1
    refine Finset.sum_equiv (Equiv.swap p p') (swap_mem_trainPts hp hB k) fun s _ => ?_
    rw [hw, hw]; rfl
  induction t with
  | zero => rfl
  | succ t ih => simp only [GDSpec.run, ih, hg]

lemma phi_swap (hw : ∀ k t s, S.wt k t s = 1) {p p' : CVNet.Pt K b} (hp : p.1 = p'.1) {B : Finset (CVNet.Pt K b)}
    (hB : p ∈ B ↔ p' ∈ B) (x : CVNet.Pt K b → Z) (k : Fin K) (T : ℕ) (ζ : Z) :
    S.phi T (x ∘ Equiv.swap p p') k B ζ = S.phi T x k B ζ := by
  unfold GDSpec.phi GDSpec.par
  rw [run_swap S hw hp hB]
end sym

section inst
variable {κ : Const} (I : Inst.{u} κ) {G : Type*} [DecidableEq G] (grp : CVNet.Pt κ.K I.b → G)

/-- Full-batch training does not distinguish the observations of a fold. -/
theorem netRetrain_exch (hw : ∀ k t s, I.S.wt k t s = 1) : (netRetrain I.cv grp).Exch noise := fun p p' hp => by
  refine ⟨id, MeasurePreserving.id _, fun k x ω => ?_, fun k l h x ω hin => ?_⟩
  · funext z
    exact phi_swap I.S hw hp (by simp) x k κ.T z
  · funext z
    refine phi_swap I.S hw hp ?_ x k κ.T z
    rw [mem_block, mem_block, ← hp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hin h1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hin h1).2 h2⟩

variable [Fintype G]

/-- Average, over the observations outside the two groups, of the covariance of two held-out losses when the model of fold `k` was
trained without group `h` of fold `l` and the model of fold `l` without group `g` of fold `k`. -/
noncomputable def lackAvg (k : Fin κ.K) (g : G) (l : Fin κ.K) (h : G) : ℝ :=
  (∑ i : Fin I.b, ∑ j : Fin I.b, if grp (k, i) = g then 0 else if grp (l, j) = h then 0 else
    ∫ x, I.cv.J I.P x (k, i) (block grp l h) * I.cv.J I.P x (l, j) (block grp k g) ∂I.law)
      / (((I.b : ℝ) - (block grp k g).card) * ((I.b : ℝ) - (block grp l h).card))

lemma size_eq_card (k : Fin κ.K) (g : G) : (netRetrain I.cv grp).size k g = (block grp k g).card := by
  unfold Retrain.size block
  refine Finset.card_bij (fun i _ => (k, i)) (fun i hi => ?_) (fun i _ j _ hij => (Prod.mk.inj hij).2) fun p hp => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨p.2, ?_, Prod.ext hp.1.symm rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hp.2, ← hp.1]; rfl

/-- **The exact mean of the computable version**: `n⁻¹ ∑ |g| |h| · lackAvg`, for full-batch training and every grouping that splits each
fold into at least two groups. -/
theorem mean_groupChat (hw : ∀ k t s, I.S.wt k t s = 1) (hs : ∀ k g, (block grp k g).card < I.b) :
    Integrable (groupChat I.cv grp) I.law ∧
    ∫ x, groupChat I.cv grp x ∂I.law = (∑ k, ∑ l, if k = l then 0 else ∑ g, ∑ h,
      ((block grp k g).card : ℝ) * (block grp l h).card * lackAvg I grp k g l h) / I.n := by
  have hM := cond_bdd κ I
  have hs' : ∀ k g, (netRetrain I.cv grp).size k g < I.b := fun k g => by rw [size_eq_card]; exact hs k g
  have hA := ofArray_sqInt I.cv I.P hM
  have hD := netRetrain_sqInt I.cv grp I.P hM
  have hi := ((netRetrain I.cv grp).integral_Chat (P := I.P) (ν := noise) hA hD hs').1
  have hmp : MeasurePreserving (fun x : I.Ω => (x, ())) I.law ((dataLaw κ.K I.b I.P).prod noise) := by
    refine ⟨measurable_id.prodMk measurable_const, ?_⟩
    exact (Measure.prod_dirac ()).symm
  have e0 : ∫ x, groupChat I.cv grp x ∂I.law = ∫ s, (netRetrain I.cv grp).Chat s ∂(dataLaw κ.K I.b I.P).prod noise :=
    mp_integral hmp hi.aestronglyMeasurable
  refine ⟨hmp.integrable_comp_of_integrable hi, ?_⟩
  rw [e0, (netRetrain I.cv grp).Chat_unbiased (P := I.P) (ν := noise) hA hD hs' (netRetrain_exch I grp hw)]
  unfold Inst.n
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp [hkl]
  · simp only [hkl, ite_false]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    rw [size_eq_card, size_eq_card]
    unfold lackAvg
    congr 2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : (netRetrain I.cv grp).lackCov I.P noise k g l h i j
        = ∫ x, I.cv.J I.P x (k, i) (block grp l h) * I.cv.J I.P x (l, j) (block grp k g) ∂I.law :=
      integral_noise (dataLaw κ.K I.b I.P) ((I.cv.measurable_J I.P (k, i) _).mul (I.cv.measurable_J I.P (l, j) _))
    rw [e]; rfl
end inst
end Ladder
