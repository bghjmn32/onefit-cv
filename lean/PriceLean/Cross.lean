import PriceLean.Overlap
import PriceLean.Gram
/-! # The cross-fold covariance is at most one increment of the overlap curve -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {Z : Type*} [MeasurableSpace Z] {L : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]

theorem comb_nonneg₂ {ι₀ ι₁ U : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype U]
    {r : U → Rule Z} (h : ∀ u, SqInt (r u) P L) (σ : U → ℝ) (t : U → ι₀ ⊕ ι₁) (A : U → Finset (ι₀ ⊕ ι₁)) (ht : ∀ u, t u ∉ A u)
    (hA : ∀ u, (A u).card = L) :
    0 ≤ ∑ u, ∑ u', σ u * σ u' * ∫ x, jk (r u) P (cp1 ι₀ ι₁ (t u)) ((A u).map (cp1 ι₀ ι₁)) x
      * jk (r u') P (cp2 ι₀ ι₁ (t u')) ((A u').map (cp2 ι₀ ι₁)) x ∂(Measure.pi fun _ => P) := by
  let f : (ι₀ ⊕ ι₁ → Z) → ℝ := fun x => ∑ u, σ u * jk (r u) P (t u) (A u) x
  have mf : Measurable f := Finset.measurable_fun_sum _ fun u _ => ((h u).measurable (ht u) (hA u)).const_mul _
  have f2 : MemLp f 2 (Measure.pi fun _ => P) := memLp_finsetSum _ fun u _ =>
    ((h u).memLp (ht u) (hA u)).const_mul _
  have h0 := two_copy_nonneg mf f2
  have ex : ∀ x : ι₀ ⊕ (ι₁ ⊕ ι₁) → Z, f (x ∘ cp1 ι₀ ι₁) * f (x ∘ cp2 ι₀ ι₁)
      = ∑ u, ∑ u', σ u * σ u' * (jk (r u) P (cp1 ι₀ ι₁ (t u)) ((A u).map (cp1 ι₀ ι₁)) x
        * jk (r u') P (cp2 ι₀ ι₁ (t u')) ((A u').map (cp2 ι₀ ι₁)) x) := fun x => by
    simp only [f, jk_comp, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by ring
  have hint : ∀ u u', Integrable (fun x => jk (r u) P (cp1 ι₀ ι₁ (t u)) ((A u).map (cp1 ι₀ ι₁)) x
      * jk (r u') P (cp2 ι₀ ι₁ (t u')) ((A u').map (cp2 ι₀ ι₁)) x) (Measure.pi fun _ => P) := fun u u' =>
    (h u).integrable_mul₂ (h u') (fun hh => ht u ((Finset.mem_map' _).1 hh)) (by rw [Finset.card_map, hA])
      (fun hh => ht u' ((Finset.mem_map' _).1 hh)) (by rw [Finset.card_map, hA])
  simp only [ex] at h0
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun u' _ => (hint u u').const_mul _] at h0
  refine h0.trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_))
  rw [integral_finsetSum _ fun u' _ => (hint u u').const_mul _]
  exact Finset.sum_congr rfl fun u' _ => integral_const_mul _ _

theorem comb_nonneg (h : SqInt ℓ P L) {ι₀ ι₁ U : Type*} [Fintype ι₀] [Fintype ι₁] [Fintype U]
    (σ : U → ℝ) (t : U → ι₀ ⊕ ι₁) (A : U → Finset (ι₀ ⊕ ι₁)) (ht : ∀ u, t u ∉ A u)
    (hA : ∀ u, (A u).card = L) :
    0 ≤ ∑ u, ∑ u', σ u * σ u' * ∫ x, jk ℓ P (cp1 ι₀ ι₁ (t u)) ((A u).map (cp1 ι₀ ι₁)) x
      * jk ℓ P (cp2 ι₀ ι₁ (t u')) ((A u').map (cp2 ι₀ ι₁)) x ∂(Measure.pi fun _ => P) :=
  comb_nonneg₂ (fun _ => h) σ t A ht hA

/-- Two new points, `m` shared points and a separately drawn part: one stand-in (`none`) and
`b-1` points. -/
abbrev Q0 (m : ℕ) := Bool ⊕ Fin m
abbrev Q1 (b : ℕ) := Option (Fin (b - 1))

/-- `s` is the test point; for `r = true` the training set contains the other new point, for `r =
false` its stand-in. -/
def inE {m b : ℕ} (s r : Bool) : Q0 m ⊕ Q1 b → Bool
  | .inl (.inl c) => r && (c != s)
  | .inl (.inr _) => true
  | .inr none => !r
  | .inr (some _) => true

def eA (m b : ℕ) (s r : Bool) : Finset (Q0 m ⊕ Q1 b) := Finset.univ.filter fun j => inE s r j = true

/-- Its form in the first or the second copy. -/
def inE1 {m b : ℕ} (s r : Bool) : Q0 m ⊕ (Q1 b ⊕ Q1 b) → Bool
  | .inl (.inl c) => r && (c != s)
  | .inl (.inr _) => true
  | .inr (.inl none) => !r
  | .inr (.inl (some _)) => true
  | .inr (.inr _) => false

def inE2 {m b : ℕ} (s r : Bool) : Q0 m ⊕ (Q1 b ⊕ Q1 b) → Bool
  | .inl (.inl c) => r && (c != s)
  | .inl (.inr _) => true
  | .inr (.inl _) => false
  | .inr (.inr none) => !r
  | .inr (.inr (some _)) => true

variable {m b : ℕ}

lemma mem_eA {s r : Bool} {j} : j ∈ eA m b s r ↔ inE s r j = true := by simp [eA]

lemma mem_eA1 {s r : Bool} {j} : j ∈ (eA m b s r).map (cp1 _ _) ↔ inE1 s r j = true := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mem_eA] at hi
    rcases i with (c | w) | (_ | v) <;> exact hi
  · intro hj
    rcases j with (c | w) | ((_ | v) | v)
    · exact ⟨.inl (.inl c), mem_eA.2 hj, rfl⟩
    · exact ⟨.inl (.inr w), mem_eA.2 hj, rfl⟩
    · exact ⟨.inr none, mem_eA.2 hj, rfl⟩
    · exact ⟨.inr (some v), mem_eA.2 hj, rfl⟩
    · exact absurd hj Bool.false_ne_true

lemma mem_eA2 {s r : Bool} {j} : j ∈ (eA m b s r).map (cp2 _ _) ↔ inE2 s r j = true := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mem_eA] at hi
    rcases i with (c | w) | (_ | v) <;> exact hi
  · intro hj
    rcases j with (c | w) | (v | (_ | v))
    · exact ⟨.inl (.inl c), mem_eA.2 hj, rfl⟩
    · exact ⟨.inl (.inr w), mem_eA.2 hj, rfl⟩
    · exact absurd hj Bool.false_ne_true
    · exact ⟨.inr none, mem_eA.2 hj, rfl⟩
    · exact ⟨.inr (some v), mem_eA.2 hj, rfl⟩

lemma card_eA (hb : 1 ≤ b) (s r : Bool) : (eA m b s r).card = m + b := by
  unfold eA
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option]
  cases s <;> cases r <;> simp [inE] <;> omega

lemma self_eA (s r : Bool) : (.inl (.inl s) : Q0 m ⊕ Q1 b) ∉ eA m b s r := by
  rw [mem_eA]; cases s <;> cases r <;> simp [inE]

lemma sum_Q (f : Q0 m ⊕ (Q1 b ⊕ Q1 b) → ℕ) : ∑ j, f j
    = (f (.inl (.inl true)) + f (.inl (.inl false)) + ∑ w, f (.inl (.inr w)))
      + ((f (.inr (.inl none)) + ∑ v, f (.inr (.inl (some v))))
        + (f (.inr (.inr none)) + ∑ v, f (.inr (.inr (some v))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_option, Fintype.sum_bool]

lemma card_eA_inter (s r r' : Bool) :
    ((eA m b s r).map (cp1 _ _) ∩ (eA m b s r').map (cp2 _ _)).card = m + (r && r').toNat := by
  have e : (eA m b s r).map (cp1 _ _) ∩ (eA m b s r').map (cp2 _ _)
      = Finset.univ.filter fun j => (inE1 s r j && inE2 s r' j) = true := by
    ext j; rw [Finset.mem_inter, mem_eA1, mem_eA2]; simp
  rw [e, Finset.card_filter, sum_Q]
  cases s <;> cases r <;> cases r' <;> simp [inE1, inE2] <;> omega

variable {K : ℕ}

lemma m0_add (hK : 2 ≤ K) (b : ℕ) : (K - 2) * b + b = (K - 1) * b := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]; ring

lemma two_le_of_ne {p q : Fin K} (h : p ≠ q) : 2 ≤ K := by
  have := p.2; have := q.2
  by_contra hK
  exact h (Fin.ext (by omega))

lemma cross_eq {ℓ' : Rule Z} (hb : 1 ≤ b) (h : SqInt ℓ P ((K - 1) * b)) (h' : SqInt ℓ' P ((K - 1) * b))
    {p q : Pt K b} (hpq : p.1 ≠ q.1) (s : Bool) :
    ∫ x, jk ℓ P (.inl (.inl s)) ((eA ((K - 2) * b) b s true).map (cp1 _ _)) x
      * jk ℓ' P (.inl (.inl (!s))) ((eA ((K - 2) * b) b (!s) true).map (cp2 _ _)) x
        ∂(Measure.pi fun _ : Q0 ((K - 2) * b) ⊕ (Q1 b ⊕ Q1 b) => P)
      = ∫ x, jk ℓ P p (outFold K b p.1) x * jk ℓ' P q (outFold K b q.1) x
        ∂(Measure.pi fun _ : Pt K b => P) := by
  have hK := two_le_of_ne hpq
  set m := (K - 2) * b with hm
  have hL : m + b = (K - 1) * b := m0_add hK b
  have hne : p ≠ q := fun hh => hpq (by rw [hh])
  let lab : Pt K b → Bool × Bool × Bool × Bool := fun i =>
    (decide (i = p), decide (i = q), decide (i ∈ outFold K b p.1), decide (i ∈ outFold K b q.1))
  let lab' : Q0 m ⊕ (Q1 b ⊕ Q1 b) → Bool × Bool × Bool × Bool := fun j =>
    (decide (j = .inl (.inl s)), decide (j = .inl (.inl (!s))), inE1 s true j, inE2 (!s) true j)
  have five : ∀ i, lab i = (true, false, false, true) ∨ lab i = (false, true, true, false) ∨
      lab i = (false, false, true, true) ∨ lab i = (false, false, true, false) ∨
      lab i = (false, false, false, true) := fun i => by
    by_cases h1 : i = p
    · subst h1; left; simp [lab, hne, mem_outFold, hpq]
    · by_cases h2 : i = q
      · subst h2; right; left; simp [lab, h1, mem_outFold, hpq.symm]
      · by_cases h3 : i.1 = p.1
        · right; right; right; right; simp [lab, h1, h2, mem_outFold, h3, hpq]
        · by_cases h4 : i.1 = q.1
          · right; right; right; left; simp [lab, h1, h2, mem_outFold, h4, hpq.symm]
          · right; right; left; simp [lab, h1, h2, mem_outFold, h3, h4]
  have row : ∀ r : Pt K b, ((Finset.univ.erase r.2).map ⟨fun i => (r.1, i), Prod.mk_right_injective _⟩ :
      Finset (Pt K b)).card = b - 1 := fun r => by
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have hcard : ∀ a, Fintype.card {i // lab i = a} ≤ Fintype.card {j // lab' j = a} := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases a1 : a = (true, false, false, true)
    · subst a1
      have t : (Finset.univ.filter fun j => lab' j = (true, false, false, true)).card = 1 := by
        rw [Finset.card_filter, sum_Q]; cases s <;> simp [lab', inE1, inE2]
      rw [t]
      refine (Finset.card_le_card (t := {p}) fun i hi => ?_).trans (by simp)
      have := congrArg Prod.fst (Finset.mem_filter.1 hi).2
      simpa [lab] using this
    by_cases a2 : a = (false, true, true, false)
    · subst a2
      have t : (Finset.univ.filter fun j => lab' j = (false, true, true, false)).card = 1 := by
        rw [Finset.card_filter, sum_Q]; cases s <;> simp [lab', inE1, inE2]
      rw [t]
      refine (Finset.card_le_card (t := {q}) fun i hi => ?_).trans (by simp)
      have := congrArg (fun a => a.2.1) (Finset.mem_filter.1 hi).2
      simpa [lab] using this
    by_cases a3 : a = (false, false, true, true)
    · subst a3
      have t : (Finset.univ.filter fun j => lab' j = (false, false, true, true)).card = m := by
        rw [Finset.card_filter, sum_Q]; cases s <;> simp [lab', inE1, inE2]
      rw [t, hm, ← card_out_inter hpq]
      refine Finset.card_le_card fun i hi => ?_
      have := (Finset.mem_filter.1 hi).2
      simp only [lab, Prod.mk.injEq, decide_eq_true_eq] at this
      exact Finset.mem_inter.2 this.2.2
    by_cases a4 : a = (false, false, true, false)
    · subst a4
      have t : (Finset.univ.filter fun j => lab' j = (false, false, true, false)).card = b - 1 := by
        rw [Finset.card_filter, sum_Q]; cases s <;> simp [lab', inE1, inE2]
      rw [t, ← row q]
      refine Finset.card_le_card fun i hi => ?_
      have := (Finset.mem_filter.1 hi).2
      simp only [lab, Prod.mk.injEq, decide_eq_false_iff_not, mem_outFold, not_not] at this
      refine Finset.mem_map.2 ⟨i.2, Finset.mem_erase.2 ⟨fun hh => this.2.1 (Prod.ext this.2.2.2 hh),
        Finset.mem_univ _⟩, Prod.ext this.2.2.2.symm rfl⟩
    by_cases a5 : a = (false, false, false, true)
    · subst a5
      have t : (Finset.univ.filter fun j => lab' j = (false, false, false, true)).card = b - 1 := by
        rw [Finset.card_filter, sum_Q]; cases s <;> simp [lab', inE1, inE2]
      rw [t, ← row p]
      refine Finset.card_le_card fun i hi => ?_
      have := (Finset.mem_filter.1 hi).2
      simp only [lab, Prod.mk.injEq, decide_eq_false_iff_not, mem_outFold, not_not] at this
      refine Finset.mem_map.2 ⟨i.2, Finset.mem_erase.2 ⟨fun hh => this.1 (Prod.ext this.2.2.1 hh),
        Finset.mem_univ _⟩, Prod.ext this.2.2.1.symm rfl⟩
    · have : (Finset.univ.filter fun i => lab i = a) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i _ hi => ?_
        rcases five i with hh | hh | hh | hh | hh
        · exact a1 (hi.symm.trans hh)
        · exact a2 (hi.symm.trans hh)
        · exact a3 (hi.symm.trans hh)
        · exact a4 (hi.symm.trans hh)
        · exact a5 (hi.symm.trans hh)
      rw [this]; simp
  obtain ⟨e, he, hl⟩ := exists_label_inj lab lab' hcard
  let e' : Pt K b ↪ Q0 m ⊕ (Q1 b ⊕ Q1 b) := ⟨e, he⟩
  have l1 : e p = .inl (.inl s) := by
    have := congrArg Prod.fst (hl p)
    simpa [lab, lab'] using this
  have l2 : e q = .inl (.inl (!s)) := by
    have := congrArg (fun a => a.2.1) (hl q)
    simpa [lab, lab'] using this
  have A1 : (outFold K b p.1).map e' = (eA m b s true).map (cp1 _ _) := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_)
      (by rw [Finset.card_map, Finset.card_map, card_eA hb, card_outFold, hL])
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    rw [mem_eA1]
    have := congrArg (fun a => a.2.2.1) (hl i)
    exact this.trans (decide_eq_true hi)
  have A2 : (outFold K b q.1).map e' = (eA m b (!s) true).map (cp2 _ _) := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_)
      (by rw [Finset.card_map, Finset.card_map, card_eA hb, card_outFold, hL])
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    rw [mem_eA2]
    have := congrArg (fun a => a.2.2.2) (hl i)
    exact this.trans (decide_eq_true hi)
  have := h.transport₂ h' e' (notMem_outFold p) (card_outFold p.1) (notMem_outFold q) (card_outFold q.1)
  rw [A1, A2] at this
  change ∫ x, jk ℓ P (e p) _ x * jk ℓ' P (e q) _ x ∂_ = _ at this
  rwa [l1, l2] at this

/-- A sign. -/
def sgB (c : Bool) : ℝ := if c then 1 else -1

theorem cross_le₂ {ℓ' : Rule Z} (hb : 1 ≤ b) (h : SqInt ℓ P ((K - 1) * b)) (h' : SqInt ℓ' P ((K - 1) * b))
    {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    2 * ∫ x, jk ℓ P p (outFold K b p.1) x * jk ℓ' P q (outFold K b q.1) x ∂(Measure.pi fun _ : Pt K b => P)
      ≤ (Gam ℓ P ((K - 1) * b) ((K - 2) * b + 1) - Gam ℓ P ((K - 1) * b) ((K - 2) * b))
        + (Gam ℓ' P ((K - 1) * b) ((K - 2) * b + 1) - Gam ℓ' P ((K - 1) * b) ((K - 2) * b)) := by
  have hK := two_le_of_ne hpq
  have hγ1 := cross_eq hb h h' hpq true
  have hγ2 := cross_eq hb h' h (Ne.symm hpq) false
  rw [integral_congr_ae (ae_of_all _ fun x : Pt K b → Z => mul_comm (jk ℓ' P q (outFold K b q.1) x)
    (jk ℓ P p (outFold K b p.1) x))] at hγ2
  set γ := ∫ x, jk ℓ P p (outFold K b p.1) x * jk ℓ' P q (outFold K b q.1) x
    ∂(Measure.pi fun _ : Pt K b => P)
  set m := (K - 2) * b with hm
  have hL : m + b = (K - 1) * b := m0_add hK b
  let r : Bool → Rule Z := fun c => if c then ℓ else ℓ'
  have H : ∀ c, SqInt (r c) P ((K - 1) * b) := fun c => by cases c <;> assumption
  have cA : ∀ s r, (eA m b s r).card = (K - 1) * b := fun s r => by rw [card_eA hb, hL]
  have h0 := comb_nonneg₂ (U := Bool × Bool) (r := fun u => r u.1) (fun u => H u.1)
    (fun u => sgB u.1 * sgB u.2)
    (fun u => (.inl (.inl u.1) : Q0 m ⊕ Q1 b)) (fun u => eA m b u.1 u.2) (fun u => self_eA _ _)
    (fun u => cA _ _)
  have n1 : ∀ s r, (.inl (.inl s) : Q0 m ⊕ (Q1 b ⊕ Q1 b)) ∉ (eA m b s r).map (cp1 _ _) := fun s r => by
    rw [mem_eA1]; cases s <;> cases r <;> simp [inE1]
  have n2 : ∀ s r, (.inl (.inl s) : Q0 m ⊕ (Q1 b ⊕ Q1 b)) ∉ (eA m b s r).map (cp2 _ _) := fun s r => by
    rw [mem_eA2]; cases s <;> cases r <;> simp [inE2]
  have n1' : ∀ s c, (.inl (.inl c) : Q0 m ⊕ (Q1 b ⊕ Q1 b)) ∉ (eA m b s false).map (cp1 _ _) := fun s c => by
    rw [mem_eA1]; simp [inE1]
  have n2' : ∀ s c, (.inl (.inl c) : Q0 m ⊕ (Q1 b ⊕ Q1 b)) ∉ (eA m b s false).map (cp2 _ _) := fun s c => by
    rw [mem_eA2]; simp [inE2]
  have c1 : ∀ s r, ((eA m b s r).map (cp1 _ _)).card = (K - 1) * b := fun s r => by rw [Finset.card_map, cA]
  have c2 : ∀ s r, ((eA m b s r).map (cp2 _ _)).card = (K - 1) * b := fun s r => by rw [Finset.card_map, cA]
  let V : Bool → Bool → Bool → Bool → ℝ := fun s a s' a' =>
    ∫ x, jk (r s) P (.inl (.inl s)) ((eA m b s a).map (cp1 _ _)) x
      * jk (r s') P (.inl (.inl s')) ((eA m b s' a').map (cp2 _ _)) x
      ∂(Measure.pi fun _ : Q0 m ⊕ (Q1 b ⊕ Q1 b) => P)
  have Vsame : ∀ s a a', V s a s a' = Gam (r s) P ((K - 1) * b) (m + (a && a').toNat) := fun s a a' =>
    overlap_eq (H s) (n1 s a) (n2 s a') (c1 s a) (c2 s a') (card_eA_inter s a a')
  have Vl : ∀ s a', V s false (!s) a' = 0 := fun s a' => by
    have := (H (!s)).zero₂ (H s) (n2 (!s) a') (c2 (!s) a') (n1 s false) (c1 s false)
      (by cases s <;> simp) (n1' s (!s))
    simp only [V]
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have Vr : ∀ s a, V s a (!s) false = 0 := fun s a =>
    (H s).zero₂ (H (!s)) (n1 s a) (c1 s a) (n2 (!s) false) (c2 (!s) false) (by cases s <;> simp) (n2' (!s) s)
  have g1 : V true true false true = γ := hγ1
  have g2 : V false true true true = γ := hγ2
  have h1 : 0 ≤ ∑ u : Bool × Bool, ∑ u' : Bool × Bool,
      sgB u.1 * sgB u.2 * (sgB u'.1 * sgB u'.2) * V u.1 u.2 u'.1 u'.2 := h0
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h1
  have w1 := Vsame true true true
  have w2 := Vsame true true false
  have w3 := Vsame true false true
  have w4 := Vsame true false false
  have w5 := Vsame false true true
  have w6 := Vsame false true false
  have w7 := Vsame false false true
  have w8 := Vsame false false false
  have z1 := Vl true true
  have z2 := Vl true false
  have z3 := Vl false true
  have z4 := Vl false false
  have z5 := Vr true true
  have z6 := Vr false true
  have r1 : r true = ℓ := rfl
  have r2 : r false = ℓ' := rfl
  simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.toNat_true,
    Bool.toNat_false, add_zero, r1, r2] at w1 w2 w3 w4 w5 w6 w7 w8 z1 z2 z3 z4 z5 z6
  rw [w1, w2, w3, w4, w5, w6, w7, w8, z1, z2, z3, z4, z5, z6, g1, g2] at h1
  simp only [sgB, ite_true, Bool.false_eq_true, ite_false] at h1
  linarith

theorem cross_le (hb : 1 ≤ b) (h : SqInt ℓ P ((K - 1) * b)) {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    ∫ x, jk ℓ P p (outFold K b p.1) x * jk ℓ P q (outFold K b q.1) x ∂(Measure.pi fun _ : Pt K b => P)
      ≤ Gam ℓ P ((K - 1) * b) ((K - 2) * b + 1) - Gam ℓ P ((K - 1) * b) ((K - 2) * b) := by
  have := cross_le₂ hb h h hpq
  linarith

end PriceOfTable
