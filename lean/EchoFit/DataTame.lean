import EchoFit.Facts
/-! # From the learner to one pair of folds -/

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit
universe u

variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z} {A₀ c₀ Cω ℓ : ℝ} {m : ℕ}

/-- The point `j` of fold `q`. -/
def emb (q : Fin K) : Fin b ↪ CVNet.Pt K b := ⟨fun j => (q, j), fun _ _ h => (Prod.mk.inj h).2⟩

theorem cross_def (x : CVNet.Pt K b → Z) (k q : Fin K) (B : Finset (Fin b)) (r : Fin b) :
    cross A x k q B r = A.loss x (k, r) (B.map (emb q)) := rfl

theorem cross_insert (x : CVNet.Pt K b → Z) (k q : Fin K) (B : Finset (Fin b)) (j r : Fin b) :
    cross A x k q (insert j B) r = A.loss x (k, r) (insert (q, j) (B.map (emb q))) := by
  rw [cross_def, Finset.map_insert]; rfl

theorem cross_empty (x : CVNet.Pt K b → Z) (k q : Fin K) (r : Fin b) : cross A x k q ∅ r = A.loss x (k, r) ∅ := by
  rw [cross_def, Finset.map_empty]

/-- A sum over the points of the other folds of a vector supported on fold `q`. -/
theorem sum_fold {k q : Fin K} (hkq : k ≠ q) (c : Fin b → ℝ) (F : CVNet.Pt K b → ℝ) (R : CVNet.Pt K b → Prop) [DecidablePred R] :
    ∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k ∧ R r), (if r.1 = q then c r.2 else 0) * F r
      = ∑ j ∈ univ.filter (fun j : Fin b => R (q, j)), c j * F (q, j) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single q]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : R (q, j) <;> simp [h, Ne.symm hkq]
  · intro q' _ hq'
    exact Finset.sum_eq_zero fun j _ => by simp [hq']
  · intro h; exact absurd (Finset.mem_univ q) h

theorem sum_fold' {k q : Fin K} (hkq : k ≠ q) (c : Fin b → ℝ) (F : CVNet.Pt K b → ℝ) :
    ∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k), (if r.1 = q then c r.2 else 0) * F r = ∑ j, c j * F (q, j) := by
  have h := sum_fold hkq c F (fun _ => True)
  simpa using h

namespace DeletionTablesUpTo
variable (T : DeletionTablesUpTo A P A₀ c₀ Cω ℓ m)
include T

/-- Bounds after up to `m ≥ 1` deletions contain the interface of the library. -/
def toTables (hm : 1 ≤ m) : A.DeletionTables P A₀ c₀ Cω ℓ where
  good := T.good
  measurable_good := T.measurable_good
  bdd := T.bdd
  prob := T.prob
  entry := fun x hx p j B h hB => T.entry x hx p j B h (hB.trans hm)
  first := fun x hx k c => by simpa using T.first x hx k ∅ (by simp) c
  second := fun x hx k c => by simpa [CVNet.CVArray.del2] using T.second x hx k ∅ (by simp) c
  one_le := T.one_le
  log_le := T.log_le
  nondeg := T.nondeg

/-- **On the good event the losses of one fold after deletions in another fold form a tame set function.** -/
theorem tame (hb : 0 < b) {x : CVNet.Pt K b → Z} (hx : x ∈ T.good) {k q : Fin K} (hkq : k ≠ q) :
    Tame (cross A x k q) A₀ ℓ m := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact k.elim0)
  have hℓ := T.one_le
  have hc2 : ∀ c : Fin b → ℝ, ∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k), (if r.1 = q then c r.2 else 0) ^ 2
      = ∑ j, c j ^ 2 := by
    intro c
    have h := sum_fold' hkq (fun j => c j ^ 2) (fun _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ => by by_cases h : r.1 = q <;> simp [h]
  refine ⟨fun B i => T.bdd x k _ _, ?_, ?_, ?_⟩
  · intro B hB j i
    unfold d1
    rw [cross_insert, cross_def]
    refine (T.entry x hx (k, i) (q, j) (B.map (emb q)) hkq (by rwa [Finset.card_map])).trans ?_
    refine div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hb') (Real.sqrt_le_sqrt ?_)
    exact le_mul_of_one_le_left hb'.le hK
  · intro B hB c
    have h := T.first x hx k (B.map (emb q)) (by rwa [Finset.card_map]) (fun r => if r.1 = q then c r.2 else 0)
    rw [hc2] at h
    simp only [sum_fold' hkq] at h
    unfold d1
    simp only [cross_def, Finset.map_insert]
    exact h
  · intro B hB c
    have h := T.second x hx k (B.map (emb q)) (by rwa [Finset.card_map]) (fun r => if r.1 = q then c r.2 else 0)
    rw [hc2] at h
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h
    have hsub : univ.map (emb (b := b) q) ⊆ univ.filter (fun q' : CVNet.Pt K b => q'.1 ≠ k) := by
      intro p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hkq⟩
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 := sum_fold hkq c (fun r => A.loss x (k, i) (B.map (emb q)) - A.loss x (k, i) (insert (emb q j) (B.map (emb q)))
      - A.loss x (k, i) (insert r (B.map (emb q))) + A.loss x (k, i) (insert r (insert (emb q j) (B.map (emb q)))))
      (fun r => r ≠ emb q j)
    rw [h3]
    congr 1
    refine Finset.sum_congr ?_ fun r _ => ?_
    · ext r
      simp only [Finset.mem_univ, Finset.mem_filter, true_and]
      show r ≠ j ↔ (q, r) ≠ (q, j)
      simp
    · congr 1
      unfold d2 d1
      simp only [cross_def, Finset.map_insert]
      have e1 : insert ((emb q) r) (insert ((emb q) j) (Finset.map (emb q) B))
          = insert ((emb q) j) (insert ((emb q) r) (Finset.map (emb q) B)) := Finset.insert_comm _ _ _
      show _ = A.loss x (k, i) (B.map (emb q)) - A.loss x (k, i) (insert (emb q j) (B.map (emb q)))
        - A.loss x (k, i) (insert (emb q r) (B.map (emb q)))
        + A.loss x (k, i) (insert (emb q r) (insert (emb q j) (B.map (emb q))))
      rw [e1]
      ring

end DeletionTablesUpTo

end EchoFit
