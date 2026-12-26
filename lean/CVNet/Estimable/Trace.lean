import CVNet.Estimable.KFold
/-! # The deletion reading sits exactly on the boundary

The deletion table stores, for every observation `p` and every training point `q` of its model, the change of
the held-out loss of `p` when `q` is deleted and the model is retrained. The reading `Q(P_b d)`, the
sum of the products of opposite entries after leave-one-out centring inside each fold, multiplies a
model that has lost one point with a model that has lost one point. These two training sets leave out
exactly two observations, the two deleted ones. So the reading is unbiased for their covariance, with no remainder
(`integral_trace`), and it uses as few deletions as possible: with one deletion fewer no unbiased
estimator exists (`deletions_needed`). -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u v w

/-! ## Points that no other factor depends on -/

namespace Learner
variable {Z : Type u} [MeasurableSpace Z] (A : Learner Z) (P : Measure Z) [IsProbabilityMeasure P]

/-- If the test point `i` of the first model is used by neither model, the covariance is zero. -/
theorem crossCov_eq_zero {ι : Type v} [Fintype ι] [DecidableEq ι] {S S' : Finset ι} {i j : ι}
    (h1 : i ∉ S) (h2 : i ∉ S') (hij : i ≠ j) : A.crossCov P S S' i j = 0 := by
  unfold crossCov
  rw [integral_resample P i ((A.bm_J P S i).mul (A.bm_J P S' j))]
  have h : ∀ x : ι → Z, ∫ z, A.J P (Function.update x i z) S (Function.update x i z i)
      * A.J P (Function.update x i z) S' (Function.update x i z j) ∂P = 0 := fun x => by
    simp only [A.J_update P h1, A.J_update P h2, Function.update_self, Function.update_of_ne hij.symm]
    rw [integral_mul_const]
    unfold J
    rw [integral_sub (A.bm_fit_right S x).integrable (BM.const _).integrable]
    simp [risk]
  simp only [h, integral_zero]

theorem crossCov_comm {ι : Type v} [Fintype ι] (S S' : Finset ι) (i j : ι) :
    A.crossCov P S S' i j = A.crossCov P S' S j i := by
  unfold crossCov
  simp only [mul_comm]

theorem crossCov_eq_zero' {ι : Type v} [Fintype ι] [DecidableEq ι] {S S' : Finset ι} {i j : ι}
    (h1 : j ∉ S) (h2 : j ∉ S') (hij : i ≠ j) : A.crossCov P S S' i j = 0 := by
  rw [crossCov_comm]; exact A.crossCov_eq_zero P h2 h1 hij.symm

end Learner

/-! ## Leave-one-out centring as a contrast -/

section Contrast
variable {b : ℕ}

/-- Weights of the leave-one-out centring: `1` at `i`, and `-1/(b-1)` elsewhere. -/
noncomputable def looWeight (i u : Fin b) : ℝ := if u = i then 1 else -((b : ℝ) - 1)⁻¹

theorem center_eq_sum {K : ℕ} (T : Pt K b → Pt K b → ℝ) (p q : Pt K b) :
    center T p q = ∑ u, looWeight p.2 u * T (p.1, u) q := by
  have h : univ.filter (fun u : Fin b => u ≠ p.2) = univ.erase p.2 := by ext u; simp
  unfold center
  rw [h, ← Finset.add_sum_erase univ _ (Finset.mem_univ p.2), sub_eq_add_neg, div_eq_mul_inv, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  congr 1
  · simp [looWeight]
  · refine Finset.sum_congr rfl fun u hu => ?_
    simp only [looWeight, ite_eq_right (Finset.ne_of_mem_erase hu)]
    ring

theorem sum_looWeight_ne (hb : 2 ≤ b) (i : Fin b) : ∑ u, looWeight i u * (if u = i then 0 else 1) = -1 := by
  have hb1 : (b : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun u hu => show looWeight i u * (if u = i then 0 else 1) = -((b : ℝ) - 1)⁻¹ by
    simp [looWeight, Finset.ne_of_mem_erase hu]]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ b)]
  simp [hb1]

theorem sum_looWeight (hb : 2 ≤ b) (i : Fin b) : ∑ u, looWeight i u = 0 := by
  have h : ∀ u, looWeight i u = looWeight i u * (if u = i then 0 else 1) + if u = i then 1 else 0 := fun u => by
    by_cases h : u = i <;> simp [looWeight, h]
  rw [Finset.sum_congr rfl fun u _ => h u, Finset.sum_add_distrib, sum_looWeight_ne hb]
  simp

end Contrast

/-- **The reading is the trace of a matrix square**, `Q(P_b d) = n⁻¹ tr((P_b d)²)`: the entries of `P_b d` inside a fold
are zero. This holds for every `K`-fold procedure. -/
theorem Qform_center_delTable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (x : Pt K b → Z) :
    Qform (center (A.delTable x)) = (Matrix.of (center (A.delTable x)) ^ 2).trace / ((K : ℝ) * b) := by
  have z : ∀ p q : Pt K b, p.1 = q.1 → center (A.delTable x) p q = 0 := fun p q h => by
    unfold center CVArray.delTable
    simp [h]
  unfold Qform
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.1 = q.1
  · rw [ite_eq_left h, z p q h, zero_mul]
  · rw [ite_eq_right h]

/-! ## The expectation of one product of opposite entries -/

namespace Learner
variable {Z : Type u} [MeasurableSpace Z] (A : Learner Z) (P : Measure Z) [IsProbabilityMeasure P] {K b : ℕ}

/-- In a centred column the risks cancel: the entry is a contrast of centred losses. -/
theorem center_delTable_eq (hb : 2 ≤ b) (x : Pt K b → Z) {p q : Pt K b} (h : p.1 ≠ q.1) :
    center ((A.kfold K b).delTable x) p q = ∑ u, looWeight p.2 u *
      (A.J P x (GDSpec.trainPts p.1 ∅) (x (p.1, u)) - A.J P x (GDSpec.trainPts p.1 {q}) (x (p.1, u))) := by
  rw [center_eq_sum]
  have e : ∀ u, looWeight p.2 u * (A.kfold K b).delTable x (p.1, u) q = looWeight p.2 u *
      (A.J P x (GDSpec.trainPts p.1 ∅) (x (p.1, u)) - A.J P x (GDSpec.trainPts p.1 {q}) (x (p.1, u)))
      + looWeight p.2 u * (A.risk P x (GDSpec.trainPts p.1 ∅) - A.risk P x (GDSpec.trainPts p.1 {q})) := fun u => by
    have : (A.kfold K b).delTable x (p.1, u) q
        = A.fit x (GDSpec.trainPts p.1 ∅) (x (p.1, u)) - A.fit x (GDSpec.trainPts p.1 {q}) (x (p.1, u)) := by
      unfold CVArray.delTable
      rw [ite_eq_right (show ¬ ((p.1, u) : Pt K b).1 = q.1 from h)]
      rfl
    rw [this]; unfold J; ring
  rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_add_distrib, ← Finset.sum_mul, sum_looWeight hb]
  simp

/-- The covariance table between two folds: constant where both test points are used by the other model, and
zero elsewhere. -/
theorem crossCov_table {k l : Fin K} (hkl : k ≠ l) {i j i' j' : Fin b} (hi : i' ≠ i) (hj : j' ≠ j) (u v : Fin b) :
    A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l ∅) (k, u) (l, v)
        = A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l ∅) (k, i') (l, j') ∧
      A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l {(k, i)}) (k, u) (l, v)
        = (if u = i then 0 else 1) * A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j') ∧
      A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l ∅) (k, u) (l, v)
        = (if v = j then 0 else 1) * A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l ∅) (k, i') (l, j') ∧
      A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, u) (l, v)
        = (if u = i then 0 else 1) * (if v = j then 0 else 1)
          * A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j') := by
  have ne : ∀ u v : Fin b, ((k, u) : Pt K b) ≠ (l, v) := fun u v h => hkl (congrArg Prod.fst h)
  have m1 : ∀ {u : Fin b}, u ≠ i → ((k, u) : Pt K b) ∉ ({(k, i)} : Finset (Pt K b)) := fun h => by simpa using h
  have m2 : ∀ {v : Fin b}, v ≠ j → ((l, v) : Pt K b) ∉ ({(l, j)} : Finset (Pt K b)) := fun h => by simpa using h
  have z1 : ∀ B : Finset (Pt K b), ((k, i) : Pt K b) ∉ GDSpec.trainPts k B := fun B h => (mem_trainPts.1 h).1 rfl
  have z2 : ((k, i) : Pt K b) ∉ GDSpec.trainPts l {(k, i)} := fun h => (mem_trainPts.1 h).2 (Finset.mem_singleton_self _)
  have z3 : ∀ B : Finset (Pt K b), ((l, j) : Pt K b) ∉ GDSpec.trainPts l B := fun B h => (mem_trainPts.1 h).1 rfl
  have z4 : ((l, j) : Pt K b) ∉ GDSpec.trainPts k {(l, j)} := fun h => (mem_trainPts.1 h).2 (Finset.mem_singleton_self _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact A.crossCov_eq_of_card P (testPoint_mem hkl (Finset.notMem_empty _)) (testPoint_mem hkl.symm (Finset.notMem_empty _))
      (testPoint_mem hkl (Finset.notMem_empty _)) (testPoint_mem hkl.symm (Finset.notMem_empty _)) rfl rfl rfl
  · by_cases h : u = i
    · subst h; rw [A.crossCov_eq_zero P (z1 _) z2 (ne _ _)]; simp
    · rw [ite_eq_right h, one_mul]
      exact A.crossCov_eq_of_card P (testPoint_mem hkl (m1 h)) (testPoint_mem hkl.symm (Finset.notMem_empty _))
        (testPoint_mem hkl (m1 hi)) (testPoint_mem hkl.symm (Finset.notMem_empty _)) rfl rfl rfl
  · by_cases h : v = j
    · subst h; rw [A.crossCov_eq_zero' P z4 (z3 _) (ne _ _)]; simp
    · rw [ite_eq_right h, one_mul]
      exact A.crossCov_eq_of_card P (testPoint_mem hkl (Finset.notMem_empty _)) (testPoint_mem hkl.symm (m2 h))
        (testPoint_mem hkl (Finset.notMem_empty _)) (testPoint_mem hkl.symm (m2 hj)) rfl rfl rfl
  · by_cases h : u = i
    · subst h; rw [A.crossCov_eq_zero P (z1 _) z2 (ne _ _)]; simp
    · by_cases h' : v = j
      · subst h'; rw [A.crossCov_eq_zero' P z4 (z3 _) (ne _ _)]; simp
      · rw [ite_eq_right h, ite_eq_right h', one_mul, one_mul]
        exact A.crossCov_eq_of_card P (testPoint_mem hkl (m1 h)) (testPoint_mem hkl.symm (m2 h'))
          (testPoint_mem hkl (m1 hi)) (testPoint_mem hkl.symm (m2 hj)) rfl rfl rfl

/-- **One pair of opposite entries.** For points `(k,i)` and `(l,j)` in different folds, the product of the two centred
entries has expectation exactly the covariance of the model of fold `k` without `(l,j)` and the model of fold `l` without
`(k,i)`, each tested at a training point of the other. -/
theorem integral_entry (hb : 2 ≤ b) {k l : Fin K} (hkl : k ≠ l) {i j i' j' : Fin b} (hi : i' ≠ i) (hj : j' ≠ j) :
    ∫ x, center ((A.kfold K b).delTable x) (k, i) (l, j) * center ((A.kfold K b).delTable x) (l, j) (k, i)
        ∂sampleLaw K b P
      = A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j') := by
  have e : ∀ x, center ((A.kfold K b).delTable x) (k, i) (l, j) * center ((A.kfold K b).delTable x) (l, j) (k, i)
      = ∑ u, ∑ v, looWeight i u * looWeight j v *
        ((A.J P x (GDSpec.trainPts k ∅) (x (k, u)) * A.J P x (GDSpec.trainPts l ∅) (x (l, v))
          - A.J P x (GDSpec.trainPts k ∅) (x (k, u)) * A.J P x (GDSpec.trainPts l {(k, i)}) (x (l, v)))
        - (A.J P x (GDSpec.trainPts k {(l, j)}) (x (k, u)) * A.J P x (GDSpec.trainPts l ∅) (x (l, v))
          - A.J P x (GDSpec.trainPts k {(l, j)}) (x (k, u)) * A.J P x (GDSpec.trainPts l {(k, i)}) (x (l, v)))) := fun x => by
    rw [A.center_delTable_eq P hb x (p := (k, i)) (q := (l, j)) hkl,
      A.center_delTable_eq P hb x (p := (l, j)) (q := (k, i)) hkl.symm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  have bJ : ∀ (S : Finset (Pt K b)) (p : Pt K b), BM fun x : Pt K b → Z => A.J P x S (x p) := fun S p => A.bm_J P S p
  have bJJ : ∀ (S S' : Finset (Pt K b)) (p q : Pt K b), BM fun x : Pt K b → Z => A.J P x S (x p) * A.J P x S' (x q) :=
    fun S S' p q => (bJ S p).mul (bJ S' q)
  simp only [e]
  rw [integral_finsetSum _ fun u _ => (BM.sum _ fun v _ => (((bJJ _ _ _ _).sub (bJJ _ _ _ _)).sub
    ((bJJ _ _ _ _).sub (bJJ _ _ _ _))).const_mul _).integrable]
  rw [Finset.sum_congr rfl fun u _ => integral_finsetSum _ fun v _ => ((((bJJ _ _ _ _).sub (bJJ _ _ _ _)).sub
    ((bJJ _ _ _ _).sub (bJJ _ _ _ _))).const_mul _).integrable]
  set g00 := A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l ∅) (k, i') (l, j') with h00
  set g01 := A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j') with h01
  set g10 := A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l ∅) (k, i') (l, j') with h10
  set g11 := A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j') with h11
  have t : ∀ u v : Fin b, ∫ x, looWeight i u * looWeight j v *
        ((A.J P x (GDSpec.trainPts k ∅) (x (k, u)) * A.J P x (GDSpec.trainPts l ∅) (x (l, v))
          - A.J P x (GDSpec.trainPts k ∅) (x (k, u)) * A.J P x (GDSpec.trainPts l {(k, i)}) (x (l, v)))
        - (A.J P x (GDSpec.trainPts k {(l, j)}) (x (k, u)) * A.J P x (GDSpec.trainPts l ∅) (x (l, v))
          - A.J P x (GDSpec.trainPts k {(l, j)}) (x (k, u)) * A.J P x (GDSpec.trainPts l {(k, i)}) (x (l, v))))
        ∂sampleLaw K b P
      = looWeight i u * looWeight j v * g00 - (looWeight i u * (if u = i then 0 else 1)) * looWeight j v * g01
        - looWeight i u * (looWeight j v * (if v = j then 0 else 1)) * g10
        + (looWeight i u * (if u = i then 0 else 1)) * (looWeight j v * (if v = j then 0 else 1)) * g11 := fun u v => by
    obtain ⟨c1, c2, c3, c4⟩ := A.crossCov_table P hkl hi hj u v
    rw [integral_const_mul, integral_sub ((bJJ _ _ _ _).sub (bJJ _ _ _ _)).integrable
      ((bJJ _ _ _ _).sub (bJJ _ _ _ _)).integrable, integral_sub (bJJ _ _ _ _).integrable (bJJ _ _ _ _).integrable,
      integral_sub (bJJ _ _ _ _).integrable (bJJ _ _ _ _).integrable]
    change _ * ((A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l ∅) (k, u) (l, v)
      - A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l {(k, i)}) (k, u) (l, v))
      - (A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l ∅) (k, u) (l, v)
      - A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, u) (l, v))) = _
    rw [c1, c2, c3, c4]
    ring
  simp only [t, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_looWeight hb,
    sum_looWeight_ne hb]
  ring

theorem bm_center (p q : Pt K b) : BM fun x => center ((A.kfold K b).delTable x) p q := by
  have h : ∀ x, center ((A.kfold K b).delTable x) p q
      = ∑ u, looWeight p.2 u * (A.kfold K b).delTable x (p.1, u) q := fun x => center_eq_sum _ _ _
  simp only [h]
  refine BM.sum _ fun u _ => BM.const_mul _ ?_
  unfold CVArray.delTable
  exact BM.ite _ (fun _ => (A.bm_fit _ _).sub (A.bm_fit _ _)) fun _ => BM.const 0

/-- The deletion reading is a bounded measurable function of the data. -/
theorem bm_trace : BM fun x => Qform (center ((A.kfold K b).delTable x)) := by
  unfold Qform
  exact (BM.sum _ fun p _ => BM.sum _ fun q _ => BM.ite _ (fun _ => (A.bm_center p q).mul (A.bm_center q p))
    fun _ => BM.const 0).div_const _

/-- **The deletion reading has no remainder.** For every symmetric learner with bounded loss, every population and
`b ≥ 2`, the expectation of `Q(P_b d)` is exactly `L · c(S_k \ (l,j), S_l \ (k,i))`, with `L = (K-1) b`: the cross-fold term
for training sets which have each given up one training point. The folds `k ≠ l` and the points are arbitrary. -/
theorem integral_trace (hb : 2 ≤ b) {k l : Fin K} (hkl : k ≠ l) {i j i' j' : Fin b} (hi : i' ≠ i) (hj : j' ≠ j) :
    ∫ x, Qform (center ((A.kfold K b).delTable x)) ∂sampleLaw K b P = ((K : ℝ) - 1) * b *
      A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j') := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := k.2; omega)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have other : ∀ u : Fin b, ∃ v : Fin b, v ≠ u := fun u => by
    have : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.2 hb
    exact exists_ne u
  set c := A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j') with hc
  have hbm : ∀ p q : Pt K b, BM fun x => if p.1 = q.1 then 0 else
      center ((A.kfold K b).delTable x) p q * center ((A.kfold K b).delTable x) q p := fun p q =>
    BM.ite _ (fun _ => (A.bm_center p q).mul (A.bm_center q p)) fun _ => BM.const 0
  have h : ∀ p q : Pt K b, ∫ x, (if p.1 = q.1 then 0 else
      center ((A.kfold K b).delTable x) p q * center ((A.kfold K b).delTable x) q p) ∂sampleLaw K b P
      = if p.1 = q.1 then 0 else c := fun p q => by
    by_cases h : p.1 = q.1
    · simp [h]
    · simp only [ite_eq_right h]
      obtain ⟨u, hu⟩ := other p.2
      obtain ⟨v, hv⟩ := other q.2
      refine (A.integral_entry P hb (k := p.1) (l := q.1) h (i := p.2) (j := q.2) hu hv).trans ?_
      have m1 : ∀ {k : Fin K} {i i' : Fin b}, i' ≠ i → ((k, i') : Pt K b) ∉ ({(k, i)} : Finset (Pt K b)) :=
        fun h => by simpa using h
      refine A.crossCov_eq_of_card P (testPoint_mem h (m1 hu)) (testPoint_mem (Ne.symm h) (m1 hv)) (testPoint_mem hkl (m1 hi))
        (testPoint_mem hkl.symm (m1 hj)) ?_ ?_ ?_
      · rw [card_trainPts_del (Ne.symm h), card_trainPts_del hkl.symm]
      · rw [card_trainPts_del h, card_trainPts_del hkl]
      · rw [card_inter_trainPts h (by simp) (by simp), card_inter_trainPts hkl (by simp) (by simp)]
  unfold Qform
  rw [integral_div, integral_finsetSum _ fun p _ => (BM.sum _ fun q _ => hbm p q).integrable]
  rw [Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun q _ => (hbm p q).integrable]
  simp only [h, sum_offFold, Finset.sum_const, card_points, nsmul_eq_mul, Nat.cast_mul]
  field_simp

end Learner

/-! ## How many deletions are needed -/

section Deletions
variable {K b : ℕ}

/-- One deletion in each training set, each time a test point of the other fold: two observations are left out,
and they are the deleted ones. -/
theorem union_del_both {k l : Fin K} (hkl : k ≠ l) (i j : Fin b) :
    GDSpec.trainPts k {(l, j)} ∪ GDSpec.trainPts l {(k, i)} = univ \ {(k, i), (l, j)} := by
  ext r
  simp only [Finset.mem_union, mem_trainPts, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_insert, not_or]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨fun h => h1 (by rw [h]), h2⟩
    · exact ⟨h2, fun h => h1 (by rw [h])⟩
  · rintro ⟨h1, h2⟩
    by_cases h : r.1 = k
    · exact Or.inr ⟨fun h' => hkl (h.symm.trans h'), h1⟩
    · exact Or.inl ⟨h, h2⟩

theorem card_union_del_both {k l : Fin K} (hkl : k ≠ l) (i j : Fin b) :
    (GDSpec.trainPts k {(l, j)} ∪ GDSpec.trainPts l {(k, i)}).card + 2 = K * b := by
  have h2 : ({(k, i), (l, j)} : Finset (Pt K b)).card = 2 :=
    Finset.card_pair fun h => hkl (congrArg Prod.fst h)
  have := Finset.card_sdiff_add_card_inter (univ : Finset (Pt K b)) {(k, i), (l, j)}
  rw [Finset.univ_inter, h2, card_points] at this
  rw [union_del_both hkl]; exact this

theorem card_union_del_one {k l : Fin K} (hkl : k ≠ l) (j : Fin b) :
    (GDSpec.trainPts k {(l, j)} ∪ GDSpec.trainPts l ∅).card + 1 = K * b := by
  have h : GDSpec.trainPts k {(l, j)} ∪ GDSpec.trainPts l ∅ = univ.erase ((l, j) : Pt K b) := by
    ext r
    simp only [Finset.mem_union, mem_trainPts, Finset.mem_singleton, Finset.notMem_empty, not_false_iff, and_true,
      Finset.mem_erase, Finset.mem_univ]
    constructor
    · rintro (⟨-, h⟩ | h)
      · exact h
      · exact fun h' => h (by rw [h'])
    · intro h
      by_cases h' : r.1 = k
      · exact Or.inr fun h'' => hkl (h'.symm.trans h'')
      · exact Or.inl ⟨h', h⟩
  rw [h, Finset.card_erase_add_one (Finset.mem_univ _), card_points]

theorem card_union_del_common {k l : Fin K} (hkl : k ≠ l) {r : Pt K b} :
    (GDSpec.trainPts k {r} ∪ GDSpec.trainPts l {r}).card + 1 = K * b := by
  have h : GDSpec.trainPts k {r} ∪ GDSpec.trainPts l {r} = univ.erase r := by
    ext s
    simp only [Finset.mem_union, mem_trainPts, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    · intro h
      by_cases h' : s.1 = k
      · exact Or.inr ⟨fun h'' => hkl (h'.symm.trans h''), h⟩
      · exact Or.inl ⟨h', h⟩
  rw [h, Finset.card_erase_add_one (Finset.mem_univ _), card_points]

/-- **Two deletions are necessary and sufficient.** Two folds `k ≠ l` of a run on `K b` observations, and `N`
observations to estimate from.
1. No deletion: the covariance of the two fold models can be estimated if and only if `N ≥ K b + 2`.
2. One point deleted from one training set: if and only if `N ≥ K b + 1`.
3. The same point deleted from both training sets (possible for `K ≥ 3`): if and only if `N ≥ K b + 1`.
4. One point deleted from each training set, as in the deletion reading: if and only if `N ≥ K b`.
So from the `K b` observations of the run, only the last covariance has an unbiased estimator. -/
theorem deletions_needed {k l : Fin K} (hkl : k ≠ l) {i j i' j' : Fin b} (hi : i' ≠ i) (hj : j' ≠ j) (N : ℕ) :
    ((∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P =>
        A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l ∅) (k, i') (l, j')) ↔ K * b + 2 ≤ N) ∧
    ((∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P =>
        A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l ∅) (k, i') (l, j')) ↔ K * b + 1 ≤ N) ∧
    (∀ r : Pt K b, r.1 ≠ k → r.1 ≠ l → ((∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P =>
        A.crossCov P (GDSpec.trainPts k {r}) (GDSpec.trainPts l {r}) (k, i') (l, j')) ↔ K * b + 1 ≤ N)) ∧
    ((∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P =>
        A.crossCov P (GDSpec.trainPts k {(l, j)}) (GDSpec.trainPts l {(k, i)}) (k, i') (l, j')) ↔ K * b ≤ N) := by
  have m1 : ∀ {k : Fin K} {i i' : Fin b}, i' ≠ i → ((k, i') : Pt K b) ∉ ({(k, i)} : Finset (Pt K b)) :=
    fun h => by simpa using h
  have m2 : ∀ {r : Pt K b} {k : Fin K} {i : Fin b}, r.1 ≠ k → ((k, i) : Pt K b) ∉ ({r} : Finset (Pt K b)) :=
    fun h h' => h (by rw [← Finset.mem_singleton.1 h'])
  refine ⟨?_, ?_, fun r hrk hrl => ?_, ?_⟩
  · have := crossCov_estimable_iff (testPoint_mem hkl (i := i') (B := ∅) (Finset.notMem_empty _))
      (testPoint_mem hkl.symm (i := j') (B := ∅) (Finset.notMem_empty _)) N
    rwa [union_trainPts hkl, card_points] at this
  · have := crossCov_estimable_iff (testPoint_mem hkl (i := i') (B := {(l, j)}) (Finset.notMem_empty _))
      (testPoint_mem hkl.symm (B := ∅) (m1 hj)) N
    have c := card_union_del_one hkl j
    exact this.trans ⟨fun h => by omega, fun h => by omega⟩
  · have := crossCov_estimable_iff (testPoint_mem hkl (i := i') (B := {r}) (B' := {r}) (m2 hrk))
      (testPoint_mem hkl.symm (i := j') (B := {r}) (B' := {r}) (m2 hrl)) N
    have c := card_union_del_common hkl (r := r)
    exact this.trans ⟨fun h => by omega, fun h => by omega⟩
  · have := crossCov_estimable_iff (testPoint_mem hkl (B := {(l, j)}) (m1 hi)) (testPoint_mem hkl.symm (B := {(k, i)}) (m1 hj)) N
    rwa [card_union_del_both hkl] at this

end Deletions

/-! ## Two partitions of the same sample -/

/-- **Splitting a second time.** One model holds out the observations in `I`, another one those in `M` (a fold of a first and a
fold of a second partition of the same sample); `i ∈ I \ M`, `j ∈ M \ I`. The covariance of the two models has an unbiased
estimator from the sample itself if and only if the two folds have at least two observations in common. -/
theorem two_partitions_iff {ι : Type v} [Fintype ι] [DecidableEq ι] {I M : Finset ι} {i j : ι}
    (hi : i ∈ I \ M) (hj : j ∈ M \ I) :
    (∀ (Z : Type) [MeasurableSpace Z], Estimable Z (Fintype.card ι) fun A P => A.crossCov P Iᶜ Mᶜ i j) ↔
      2 ≤ (I ∩ M).card := by
  have h := crossCov_estimable_iff (S := Iᶜ) (S' := Mᶜ) (i := i) (j := j)
    (by simpa [and_comm] using hi) (by simpa [and_comm] using hj) (Fintype.card ι)
  have hc : (Iᶜ ∪ Mᶜ).card + (I ∩ M).card = Fintype.card ι := by
    rw [← Finset.compl_inter, Finset.card_compl_add_card]
  exact h.trans ⟨fun h => by omega, fun h => by omega⟩

/-- In that case four stored held-out losses give one: `a ≠ b` are any two observations which both folds hold out. -/
theorem two_partitions_read {Z : Type u} [MeasurableSpace Z] (A : Learner Z) (P : Measure Z) [IsProbabilityMeasure P]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {I M : Finset ι} {i j a b : ι}
    (hi : i ∈ I \ M) (hj : j ∈ M \ I) (ha : a ∈ I ∩ M) (hb : b ∈ I ∩ M) (hab : a ≠ b) :
    ∫ x, (A.fit x Iᶜ (x i) - A.fit x Iᶜ (x a)) * (A.fit x Mᶜ (x j) - A.fit x Mᶜ (x b)) ∂Measure.pi (fun _ : ι => P)
      = A.crossCov P Iᶜ Mᶜ i j := by
  simp only [Finset.mem_sdiff, Finset.mem_inter] at hi hj ha hb
  exact A.integral_pairStat P (Finset.mem_compl.2 hi.2) (Finset.mem_compl.2 hj.2) (by simp [ha.1, ha.2])
    (by simp [hb.1, hb.2]) hab

end CVNet
