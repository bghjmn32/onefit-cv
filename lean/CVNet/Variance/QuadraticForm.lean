import CVNet.Variance.EfronStein
/-! # Removing one point from the quadratic form of the deletion table -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

theorem dJ_sub_dJ (x : Pt K b → Z) (p q r : Pt K b) :
    A.dJ P x p q {r} = A.dJ P x p q ∅ - A.ddJ P x p r q ∅ := by
  unfold dJ ddJ
  rw [Finset.insert_comm r q ∅, insert_empty_eq r]
  ring

theorem ddJ_same (x : Pt K b → Z) {p r : Pt K b} (q : Pt K b) (h : r.1 = p.1) :
    A.ddJ P x p r q ∅ = 0 := by
  have hφ : ∀ B : Finset (Pt K b), A.φ x p.1 (insert r B) = A.φ x p.1 B := fun B => by
    refine A.reads p.1 _ _ _ _ (fun s hs => ?_) fun _ _ _ => rfl
    rw [Finset.mem_insert]
    constructor
    · rintro (rfl | hsB)
      · exact absurd h hs
      · exact hsB
    · exact Or.inr
  unfold ddJ J loss risk
  rw [hφ ∅, hφ (insert q ∅)]
  ring

/-- the cell containing `r` -/
noncomputable def qa (x : Pt K b → Z) (r : Pt K b) : ℝ :=
  ∑ q : Pt K b, if q.1 = r.1 then 0 else A.dJ P x r q ∅ * A.dJ P x q r ∅

/-- cross terms -/
noncomputable def qb (x : Pt K b → Z) (r : Pt K b) : ℝ :=
  ∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 ∨ p = r ∨ q = r then 0 else A.ddJ P x p r q ∅ * A.dJ P x q p ∅

/-- second-order terms -/
noncomputable def qc (x : Pt K b → Z) (r : Pt K b) : ℝ :=
  ∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 ∨ p = r ∨ q = r then 0 else A.ddJ P x p r q ∅ * A.ddJ P x q r p ∅

/-- `Q(Δ)` with `r` removed (not divided by `n`). -/
noncomputable def qdel (x : Pt K b → Z) (r : Pt K b) : ℝ :=
  ∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 ∨ p = r ∨ q = r then 0 else A.dJ P x p q {r} * A.dJ P x q p {r}

/-- the sum in `grpQ` -/
noncomputable def qs (x : Pt K b → Z) (k : Fin K) (r : Pt K b) : ℝ :=
  ∑ i : Fin b, ∑ j ∈ univ.filter (fun j : Pt K b => j.1 ≠ k ∧ j ≠ r),
      A.ddJ P x (k, i) r j ∅ * A.dJ P x j (k, i) ∅

theorem qdel_identity (x : Pt K b → Z) (r : Pt K b) :
    (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else A.dJ P x p q ∅ * A.dJ P x q p ∅) - A.qdel P x r
      = 2 * A.qa P x r + 2 * A.qb P x r - A.qc P x r := by
  have t : ∀ p q : Pt K b,
      (if p.1 = q.1 then 0 else A.dJ P x p q ∅ * A.dJ P x q p ∅)
        - (if p.1 = q.1 ∨ p = r ∨ q = r then 0 else A.dJ P x p q {r} * A.dJ P x q p {r})
      = (if p = r then (if q.1 = r.1 then 0 else A.dJ P x r q ∅ * A.dJ P x q r ∅) else 0)
        + (if q = r then (if p.1 = r.1 then 0 else A.dJ P x r p ∅ * A.dJ P x p r ∅) else 0)
        + (if p.1 = q.1 ∨ p = r ∨ q = r then 0 else A.ddJ P x p r q ∅ * A.dJ P x q p ∅)
        + (if q.1 = p.1 ∨ q = r ∨ p = r then 0 else A.ddJ P x q r p ∅ * A.dJ P x p q ∅)
        - (if p.1 = q.1 ∨ p = r ∨ q = r then 0 else A.ddJ P x p r q ∅ * A.ddJ P x q r p ∅) := by
    intro p q
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p = r
      · subst h2
        by_cases h3 : q = p
        · subst h3; simp
        · simp [h1, h3]
      · by_cases h3 : q = r
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
    · have h1' : ¬ q.1 = p.1 := fun h => h1 h.symm
      by_cases h2 : p = r
      · subst h2
        have h3 : ¬ q = p := fun h => h1 (by rw [h])
        simp [h1, h1', h3]
      · by_cases h3 : q = r
        · subst h3
          simp [h1, h2]
          ring
        · simp only [h1, h1', h2, h3, ite_false, or_self]
          rw [A.dJ_sub_dJ P x p q r, A.dJ_sub_dJ P x q p r]
          ring
  unfold qdel qa qb qc
  rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, t]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : (∑ p : Pt K b, ∑ q : Pt K b,
      if p = r then (if q.1 = r.1 then 0 else A.dJ P x r q ∅ * A.dJ P x q r ∅) else 0)
      = ∑ q : Pt K b, if q.1 = r.1 then 0 else A.dJ P x r q ∅ * A.dJ P x q r ∅ := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e2 : (∑ p : Pt K b, ∑ q : Pt K b,
      if q = r then (if p.1 = r.1 then 0 else A.dJ P x r p ∅ * A.dJ P x p r ∅) else 0)
      = ∑ q : Pt K b, if q.1 = r.1 then 0 else A.dJ P x r q ∅ * A.dJ P x q r ∅ := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e3 : (∑ p : Pt K b, ∑ q : Pt K b,
      if q.1 = p.1 ∨ q = r ∨ p = r then 0 else A.ddJ P x q r p ∅ * A.dJ P x p q ∅)
      = ∑ p : Pt K b, ∑ q : Pt K b,
        if p.1 = q.1 ∨ p = r ∨ q = r then 0 else A.ddJ P x p r q ∅ * A.dJ P x q p ∅ := Finset.sum_comm
  rw [e1, e2, e3]
  ring

theorem qb_eq (x : Pt K b → Z) (r : Pt K b) :
    A.qb P x r = ∑ k ∈ univ.filter (fun k : Fin K => r.1 ≠ k), A.qs P x k r := by
  unfold qb qs
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : r.1 = k
  · rw [ite_eq_right (not_not.mpr hk)]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun q _ => ?_
    rw [A.ddJ_same P x (p := (k, i)) q hk, zero_mul, ite_self]
  · rw [ite_eq_left hk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hkr : ¬ ((k, i) : Pt K b) = r := fun h => hk (by rw [← h])
    by_cases h1 : q.1 = k
    · have h1' : k = q.1 := h1.symm
      simp [h1]
    · have h1' : ¬ k = q.1 := fun h => h1 h.symm
      by_cases h2 : q = r
      · simp [h2]
      · simp [h1, h1', h2, hkr]

end CVArray

end CVNet
