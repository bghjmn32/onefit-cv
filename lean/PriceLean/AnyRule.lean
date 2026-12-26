import PriceLean.Two
import PriceLean.Gram
/-! # Rules without symmetry, for a fixed exogenous state -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

section CVAny
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- A sign. -/
def sgnB (c : Bool) : ℝ := if c then 1 else -1

/-- A family of centred losses: `J p` depends only on the test point and on the points outside
its fold, and has mean zero over the test point. The order of the training points may matter. -/
structure Cent (P : Measure Z) (J : Pt K b → (Pt K b → Z) → ℝ) : Prop where
  meas : ∀ p, Measurable (J p)
  sq : ∀ p, MemLp (J p) 2 (sampleLaw K b P)
  dep : ∀ p x x', (∀ q, q = p ∨ q.1 ≠ p.1 → x q = x' q) → J p x = J p x'
  cent : ∀ p x, ∫ z, J p (Function.update x p z) ∂P = 0

/-- `g_p(A) = E[(E[J_p | x_p, x_A])²]`. -/
noncomputable def gam (P : Measure Z) (J : Pt K b → (Pt K b → Z) → ℝ) (p : Pt K b) (A : Finset (Pt K b)) : ℝ :=
  two P (J p) (J p) (insert p A)

variable {P : Measure Z} [IsProbabilityMeasure P] {J : Pt K b → (Pt K b → Z) → ℝ}

omit [IsProbabilityMeasure P] in
lemma Cent.dep' (h : Cent P J) (p : Pt K b) (x x' : Pt K b → Z)
    (hx : ∀ i ∈ insert p (outFold K b p.1), x i = x' i) : J p x = J p x' :=
  h.dep p x x' fun q hq => hx q (by
    rcases hq with rfl | hq
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_outFold.2 hq))

lemma Cent.two_eq (h : Cent P J) (p q : Pt K b) :
    ∫ x, J p x * J q x ∂sampleLaw K b P
      = two P (J p) (J q) (insert q (outFold K b q.1) ∩ insert p (outFold K b p.1)) := by
  have h1 : ∫ x, J p x * J q x ∂sampleLaw K b P = two P (J p) (J q) Finset.univ :=
    (two_univ (h.meas p) (h.meas q)).symm
  rw [h1, two_dep_right (h.dep' q), two_dep_left (h.meas p) (h.meas q) (h.dep' p), Finset.univ_inter]

lemma Cent.self (h : Cent P J) (p : Pt K b) :
    ∫ x, J p x * J p x ∂sampleLaw K b P = gam P J p (outFold K b p.1) := by
  rw [h.two_eq, Finset.inter_self]; rfl

lemma Cent.zero_left (h : Cent P J) {p q : Pt K b} {S : Finset (Pt K b)} (hp : p ∉ S) :
    two P (J p) (J q) S = 0 := two_center_left (h.meas p) (h.meas q) (h.sq p) (h.sq q) (h.cent p) hp

lemma Cent.zero_right (h : Cent P J) {p q : Pt K b} {S : Finset (Pt K b)} (hq : q ∉ S) :
    two P (J p) (J q) S = 0 := two_center_right (h.meas p) (h.meas q) (h.sq p) (h.sq q) (h.cent q) hq

theorem Cent.same_fold (h : Cent P J) {p q : Pt K b} (hpq : p ≠ q) (hf : p.1 = q.1) :
    ∫ x, J p x * J q x ∂sampleLaw K b P = 0 := by
  rw [h.two_eq]
  refine h.zero_left fun hp => ?_
  rcases Finset.mem_insert.1 (Finset.mem_inter.1 hp).1 with hh | hh
  · exact hpq hh
  · exact mem_outFold.1 hh hf

theorem Cent.cross (h : Cent P J) {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    2 * ∫ x, J p x * J q x ∂sampleLaw K b P
      ≤ (gam P J p (insert q (outFold K b p.1 ∩ outFold K b q.1))
          - gam P J p (outFold K b p.1 ∩ outFold K b q.1))
        + (gam P J q (insert p (outFold K b p.1 ∩ outFold K b q.1))
          - gam P J q (outFold K b p.1 ∩ outFold K b q.1)) := by
  classical
  have hne : p ≠ q := fun hh => hpq (by rw [hh])
  set B := outFold K b p.1 ∩ outFold K b q.1 with hB
  have pB : p ∉ B := fun hh => notMem_outFold p (Finset.mem_inter.1 hh).1
  have qB : q ∉ B := fun hh => notMem_outFold q (Finset.mem_inter.1 hh).2
  have pB' : p ∉ insert q B := fun hh => (Finset.mem_insert.1 hh).elim hne pB
  have qB' : q ∉ insert p B := fun hh => (Finset.mem_insert.1 hh).elim hne.symm qB
  let S1 := insert p (insert q B)
  have hS : insert q (outFold K b q.1) ∩ insert p (outFold K b p.1) = S1 := by
    ext r
    simp only [S1, hB, Finset.mem_inter, Finset.mem_insert, mem_outFold]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact .inl h2
      · exact .inr (.inl h1)
      · exact .inl h2
      · exact .inr (.inr ⟨h2, h1⟩)
    · rintro (rfl | rfl | ⟨h1, h2⟩)
      · exact ⟨.inr hpq, .inl rfl⟩
      · exact ⟨.inl rfl, .inr hpq.symm⟩
      · exact ⟨.inr h2, .inr h1⟩
  have hγ : ∫ x, J p x * J q x ∂sampleLaw K b P = two P (J p) (J q) S1 := by rw [h.two_eq, hS]
  have hγ' : two P (J q) (J p) S1 = two P (J p) (J q) S1 := two_symm (h.meas q) (h.meas p) S1
  let r : Bool → Pt K b := fun c => if c then p else q
  let S : Bool × Bool → Finset (Pt K b) := fun u => if u.2 then S1 else insert (r u.1) B
  have h0 := two_comb (P := P) (Finset.univ : Finset (Bool × Bool)) (F := fun u => J (r u.1))
    (fun u => h.meas _) (fun u => h.sq _) (fun u => sgnB u.1 * sgnB u.2) S
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h0
  have r1 : r true = p := rfl
  have r2 : r false = q := rfl
  have s1 : S (true, true) = S1 := rfl
  have s2 : S (true, false) = insert p B := rfl
  have s3 : S (false, true) = S1 := rfl
  have s4 : S (false, false) = insert q B := rfl
  have i1 : S1 ∩ insert p B = insert p B :=
    Finset.inter_eq_right.2 (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  have i1' : insert p B ∩ S1 = insert p B := by rw [Finset.inter_comm, i1]
  have i2 : S1 ∩ insert q B = insert q B := Finset.inter_eq_right.2 (Finset.subset_insert _ _)
  have i2' : insert q B ∩ S1 = insert q B := by rw [Finset.inter_comm, i2]
  have i3 : insert p B ∩ insert q B = B := by
    rw [Finset.insert_inter_of_notMem pB', Finset.inter_insert_of_notMem qB, Finset.inter_self]
  have i3' : insert q B ∩ insert p B = B := by rw [Finset.inter_comm, i3]
  have w1 : two P (J q) (J q) S1 = gam P J q (insert p B) := by
    unfold gam; rw [Finset.insert_comm]
  have w2 : two P (J p) (J p) S1 = gam P J p (insert q B) := rfl
  have w3 : two P (J p) (J p) (insert p B) = gam P J p B := rfl
  have w4 : two P (J q) (J q) (insert q B) = gam P J q B := rfl
  simp only [r1, r2, s1, s2, s3, s4, i1, i1', i2, i2', i3, i3', Finset.inter_self,
    h.zero_left (q := q) pB', h.zero_right (p := p) qB', h.zero_left (p := q) (q := p) qB',
    h.zero_right (p := q) (q := p) pB', h.zero_left (p := p) (q := q) pB, h.zero_left (p := q) (q := p) qB,
    hγ', w1, w2, w3, w4] at h0
  simp only [sgnB, ite_true, Bool.false_eq_true, ite_false] at h0
  rw [hγ]
  linarith

theorem Cent.lower (h : Cent P J) :
    ∑ p, gam P J p ∅ ≤ ∑ p : Pt K b, ∑ q : Pt K b, ∫ x, J p x * J q x ∂sampleLaw K b P := by
  classical
  let S : Pt K b × Bool → Finset (Pt K b) := fun u => if u.2 then Finset.univ else {u.1}
  have h0 := two_comb (P := P) (Finset.univ : Finset (Pt K b × Bool)) (F := fun u => J u.1)
    (fun u => h.meas _) (fun u => h.sq _) (fun u => sgnB u.2) S
  have split : ∀ f : Pt K b × Bool → ℝ, ∑ u, f u = ∑ p, (f (p, true) + f (p, false)) := fun f => by
    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun p _ => Fintype.sum_bool _
  simp only [split] at h0
  have s1 : ∀ p, S (p, true) = Finset.univ := fun p => rfl
  have s2 : ∀ p, S (p, false) = {p} := fun p => rfl
  have t1 : ∀ p q : Pt K b, two P (J p) (J q) Finset.univ = ∫ x, J p x * J q x ∂sampleLaw K b P :=
    fun p q => two_univ (h.meas p) (h.meas q)
  have d : ∀ p, two P (J p) (J p) {p} = gam P J p ∅ := fun p => rfl
  have t2 : ∀ p q : Pt K b, two P (J p) (J q) {q} = if p = q then gam P J p ∅ else 0 := fun p q => by
    by_cases hpq : p = q
    · subst hpq; rw [ite_eq_left rfl, d]
    · rw [ite_eq_right hpq]; exact h.zero_left (by simpa using hpq)
  have t3 : ∀ p q : Pt K b, two P (J p) (J q) {p} = if p = q then gam P J p ∅ else 0 := fun p q => by
    by_cases hpq : p = q
    · subst hpq; rw [ite_eq_left rfl, d]
    · rw [ite_eq_right hpq]; exact h.zero_right (by simpa using Ne.symm hpq)
  have t4 : ∀ p q : Pt K b, two P (J p) (J q) ({p} ∩ {q}) = if p = q then gam P J p ∅ else 0 := fun p q => by
    by_cases hpq : p = q
    · subst hpq; rw [ite_eq_left rfl, Finset.inter_self, d]
    · rw [ite_eq_right hpq]
      exact h.zero_left fun hh => hpq (Finset.mem_singleton.1 (Finset.mem_inter.1 hh).2)
  simp only [s1, s2, Finset.univ_inter, Finset.inter_univ, t1, t2, t3, t4] at h0
  simp only [sgnB, ite_true, Bool.false_eq_true, ite_false, one_mul, mul_one, neg_mul, mul_neg, neg_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ] at h0
  linarith

end CVAny

end PriceOfTable
