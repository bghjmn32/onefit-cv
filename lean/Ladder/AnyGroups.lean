import Ladder.AnyEnvelope
/-! # Grouped retraining, for every learner

Every fold is split into groups. For a group `h` of fold `l`, `del k l h` is the loss of the model of fold `k` after some retraining
that does not use this group. Nothing links the retrained model to the original one: any retraining procedure is allowed.

* `group_reciprocity`: the cross-fold covariance `C` equals the mean product of the mutual effects of two groups, exactly;
* `Chat`: what can be computed from the held-out losses alone; `integral_Chat` gives its exact mean for every learner;
* `Chat_unbiased`: if exchanging two observations of a fold does not matter to the learner, `Chat` is an unbiased estimator of the
  covariance between two models that each lack one group of the other fold. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false

namespace Ladder

/-- A `K`-fold procedure with grouped retraining. `grp p` is the group of observation `p` inside its fold. -/
structure Retrain (Z Ω G : Type*) [MeasurableSpace Z] [MeasurableSpace Ω] (K b : ℕ) extends KFold Z Ω K b where
  grp : Pt K b → G
  /-- `del k l h x ω z`: loss at `z` of the model of fold `k` retrained without group `h` of fold `l`. -/
  del : Fin K → Fin K → G → (Pt K b → Z) → Ω → Z → ℝ
  meas_del : ∀ k l h, Measurable fun q : (Pt K b → Z) × (Ω × Z) => del k l h q.1 q.2.1 q.2.2
  /-- The retrained model sees neither fold `k` nor group `h` of fold `l`. -/
  blind_del : ∀ k l h x x' ω, (∀ p : Pt K b, p.1 ≠ k → ¬(p.1 = l ∧ grp p = h) → x p = x' p) → del k l h x ω = del k l h x' ω

namespace Retrain
variable {Z Ω G : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b : ℕ} (A : Retrain Z Ω G K b)

/-- All fold models, retrained without group `h` of fold `l`. -/
def without (l : Fin K) (h : G) : KFold Z Ω K b where
  loss k := A.del k l h
  meas k := A.meas_del k l h
  blind k x x' ω hx := A.blind_del k l h x x' ω fun p hp _ => hx p hp

variable (P : Measure Z) (ν : Measure Ω) [DecidableEq G]

/-- Centred held-out total of group `g` of fold `k`. -/
noncomputable def total (k : Fin K) (g : G) (s : (Pt K b → Z) × Ω) : ℝ :=
  ∑ i : Fin b, if A.grp (k, i) = g then A.J P s.1 s.2 (k, i) else 0

/-- The same total after retraining without group `h` of fold `l`. -/
noncomputable def totalWithout (k : Fin K) (g : G) (l : Fin K) (h : G) (s : (Pt K b → Z) × Ω) : ℝ :=
  ∑ i : Fin b, if A.grp (k, i) = g then (A.without l h).J P s.1 s.2 (k, i) else 0

/-- The effect of group `h` of fold `l` on the centred held-out loss at observation `p`. -/
noncomputable def eff (l : Fin K) (h : G) (p : Pt K b) (s : (Pt K b → Z) × Ω) : ℝ :=
  A.J P s.1 s.2 p - (A.without l h).J P s.1 s.2 p

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
variable {P ν} (hA : A.toKFold.SqInt P ν) (hD : ∀ l h, (A.without l h).SqInt P ν)

omit [DecidableEq G] [IsProbabilityMeasure P] in
/-- The retrained centred loss ignores the deleted group (and its own fold). -/
lemma without_F_free {k l : Fin K} {h : G} {q : Pt K b} (hq : q.1 = k ∨ (q.1 = l ∧ A.grp q = h)) :
    Free q ((A.without l h).F P k) := fun x z r z' => by
  have e : A.del k l h (Function.update x q z) r = A.del k l h x r := A.blind_del k l h _ _ _ fun p hp hp' =>
    Function.update_of_ne (fun e => by subst e; exact hq.elim hp hp') _ _
  show (A.without l h).cent P k (Function.update x q z) r z' = (A.without l h).cent P k x r z'
  unfold KFold.cent KFold.risk
  have e' : (A.without l h).loss k (Function.update x q z) r = (A.without l h).loss k x r := e
  rw [e']

omit [DecidableEq G] [IsProbabilityMeasure P] in
lemma without_J_update {l : Fin K} {h : G} {p q : Pt K b} (hpq : p ≠ q) (hq : q.1 = l ∧ A.grp q = h) (x : Pt K b → Z) (z : Z) (r : Ω) :
    (A.without l h).J P (Function.update x q z) r p = (A.without l h).J P x r p := by
  show (A.without l h).F P p.1 (Function.update x q z, (r, Function.update x q z p)) = (A.without l h).F P p.1 (x, (r, x p))
  rw [Function.update_of_ne hpq]
  exact A.without_F_free (Or.inr hq) x z r _

section pairs
include hA hD

omit [DecidableEq G] in
/-- Retrained loss at `p` (without the group of `q`) against the original loss at `q`: mean zero. -/
lemma cross_left {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    ∫ s, (A.without q.1 (A.grp q)).J P s.1 s.2 p * A.J P s.1 s.2 q ∂(dataLaw K b P).prod ν = 0 := by
  have hne : p ≠ q := fun e => hpq (congrArg Prod.fst e)
  have h := orth_diag P ν (p := q) (φ := A.F P q.1) (H := fun s => (A.without q.1 (A.grp q)).J P s.1 s.2 p) (A.F_free rfl)
    (int_mul (A.memLp_J hA q) ((A.without q.1 (A.grp q)).memLp_J (hD _ _) p))
    (Filter.Eventually.of_forall fun s => A.cent_mean P q.1 _ _) fun x z r => A.without_J_update hne ⟨rfl, rfl⟩ x z r
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => mul_comm _ _)

omit [DecidableEq G] in
/-- Two retrained losses, one of them without the group of the other's observation: mean zero. -/
lemma cross_both {p q : Pt K b} (hpq : p.1 ≠ q.1) (l : Fin K) (h : G) :
    ∫ s, (A.without q.1 (A.grp q)).J P s.1 s.2 p * (A.without l h).J P s.1 s.2 q ∂(dataLaw K b P).prod ν = 0 := by
  have hne : p ≠ q := fun e => hpq (congrArg Prod.fst e)
  have h := orth_diag P ν (p := q) (φ := (A.without l h).F P q.1) (H := fun s => (A.without q.1 (A.grp q)).J P s.1 s.2 p)
    ((A.without l h).F_free rfl)
    (int_mul ((A.without l h).memLp_J (hD _ _) q) ((A.without q.1 (A.grp q)).memLp_J (hD _ _) p))
    (Filter.Eventually.of_forall fun s => (A.without l h).cent_mean P q.1 _ _) fun x z r => A.without_J_update hne ⟨rfl, rfl⟩ x z r
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => mul_comm _ _)

omit [DecidableEq G] in
lemma memLp_eff (l : Fin K) (h : G) (p : Pt K b) : MemLp (A.eff P l h p) 2 ((dataLaw K b P).prod ν) :=
  (A.memLp_J hA p).sub ((A.without l h).memLp_J (hD l h) p)

omit [DecidableEq G] in
/-- Mean product of two effects, before anything is known about the positions of `p` and `q`. -/
lemma eff_expand (p q : Pt K b) (l l' : Fin K) (h h' : G) :
    ∫ s, A.eff P l h p s * A.eff P l' h' q s ∂(dataLaw K b P).prod ν
      = ∫ s, A.J P s.1 s.2 p * A.J P s.1 s.2 q ∂(dataLaw K b P).prod ν
        - ∫ s, (A.without l h).J P s.1 s.2 p * A.J P s.1 s.2 q ∂(dataLaw K b P).prod ν
        - ∫ s, A.J P s.1 s.2 p * (A.without l' h').J P s.1 s.2 q ∂(dataLaw K b P).prod ν
        + ∫ s, (A.without l h).J P s.1 s.2 p * (A.without l' h').J P s.1 s.2 q ∂(dataLaw K b P).prod ν := by
  have m1 := A.memLp_J hA p
  have m2 := A.memLp_J hA q
  have m3 := (A.without l h).memLp_J (hD l h) p
  have m4 := (A.without l' h').memLp_J (hD l' h') q
  rw [← integral_comb4 (int_mul m1 m2) (int_mul m3 m2) (int_mul m1 m4) (int_mul m3 m4)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  show (A.J P s.1 s.2 p - (A.without l h).J P s.1 s.2 p) * (A.J P s.1 s.2 q - (A.without l' h').J P s.1 s.2 q) = _
  ring

omit [DecidableEq G] in
/-- **Two observations**: the covariance of two held-out losses is the mean product of the effects of their groups on each other. -/
lemma pair_reciprocity {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    ∫ s, A.eff P q.1 (A.grp q) p s * A.eff P p.1 (A.grp p) q s ∂(dataLaw K b P).prod ν
      = ∫ s, A.J P s.1 s.2 p * A.J P s.1 s.2 q ∂(dataLaw K b P).prod ν := by
  have h3 : ∫ s, A.J P s.1 s.2 p * (A.without p.1 (A.grp p)).J P s.1 s.2 q ∂(dataLaw K b P).prod ν = 0 := by
    rw [← A.cross_left hA hD hpq.symm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => mul_comm _ _)
  rw [A.eff_expand hA hD, A.cross_left hA hD hpq, h3, A.cross_both hA hD hpq]
  ring

variable [Fintype G]

/-- **Grouped retraining recovers `C` exactly, for every learner and every retraining procedure.**
`C = n⁻¹ ∑ over ordered pairs of groups in different folds of E (T - T⁻)(T' - T'⁻)`, where `T` is the centred held-out total of one
group and `T⁻` the same total after retraining without the other group. -/
theorem group_reciprocity : A.toKFold.C P ν = (∑ k, ∑ l, if k = l then 0 else ∑ g, ∑ h,
      ∫ s, (A.total P k g s - A.totalWithout P k g l h s) * (A.total P l h s - A.totalWithout P l h k g s)
        ∂(dataLaw K b P).prod ν) / ((K : ℝ) * b) := by
  rw [A.toKFold.C_eq_folds]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp [hkl]
  simp only [hkl, ite_false]
  set c : Fin b → Fin b → ℝ := fun i j => ∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν with hc
  have e1 : ∀ g h, ∫ s, (A.total P k g s - A.totalWithout P k g l h s) * (A.total P l h s - A.totalWithout P l h k g s)
        ∂(dataLaw K b P).prod ν
      = ∑ i, ∑ j, if A.grp (k, i) = g then (if A.grp (l, j) = h then c i j else 0) else 0 := by
    intro g h
    have t1 : ∀ s, A.total P k g s - A.totalWithout P k g l h s
        = ∑ i : Fin b, if A.grp (k, i) = g then A.eff P l h (k, i) s else 0 := fun s => by
      unfold total totalWithout eff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have t2 : ∀ s, A.total P l h s - A.totalWithout P l h k g s
        = ∑ j : Fin b, if A.grp (l, j) = h then A.eff P k g (l, j) s else 0 := fun s => by
      unfold total totalWithout eff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    simp only [t1, t2]
    have m1 : ∀ i ∈ (univ : Finset (Fin b)), MemLp (fun s => if A.grp (k, i) = g then A.eff P l h (k, i) s else 0) 2
        ((dataLaw K b P).prod ν) := fun i _ => by
      by_cases hi : A.grp (k, i) = g
      · simp only [hi, ite_true]; exact A.memLp_eff hA hD l h (k, i)
      · simp only [hi, ite_false]; exact MemLp.zero
    have m2 : ∀ j ∈ (univ : Finset (Fin b)), MemLp (fun s => if A.grp (l, j) = h then A.eff P k g (l, j) s else 0) 2
        ((dataLaw K b P).prod ν) := fun i _ => by
      by_cases hi : A.grp (l, i) = h
      · simp only [hi, ite_true]; exact A.memLp_eff hA hD k g (l, i)
      · simp only [hi, ite_false]; exact MemLp.zero
    rw [integral_sum_mul_sum univ univ m1 m2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : A.grp (k, i) = g
    · by_cases hj : A.grp (l, j) = h
      · simp only [hi, hj, ite_true]
        have := A.pair_reciprocity hA hD (p := (k, i)) (q := (l, j)) hkl
        simp only [hi, hj] at this
        exact this
      · simp [hj]
    · simp [hi]
  simp only [e1]
  symm
  calc ∑ g, ∑ h, ∑ i, ∑ j, (if A.grp (k, i) = g then (if A.grp (l, j) = h then c i j else 0) else 0)
      = ∑ i, ∑ j, ∑ g, ∑ h, (if A.grp (k, i) = g then (if A.grp (l, j) = h then c i j else 0) else 0) := by
        rw [Finset.sum_congr rfl fun g _ => Finset.sum_comm (s := (univ : Finset G)), Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_congr rfl fun g _ => Finset.sum_comm (s := (univ : Finset G)), Finset.sum_comm]
    _ = ∑ i, ∑ j, c i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have : ∀ g : G, ∑ h : G, (if A.grp (k, i) = g then (if A.grp (l, j) = h then c i j else 0) else 0)
            = if A.grp (k, i) = g then c i j else 0 := fun g => by
          by_cases hg : A.grp (k, i) = g
          · simp [hg]
          · simp [hg]
        simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
end pairs

/-! ## The version computed from held-out losses alone -/

/-- Number of observations of fold `k` in group `g`. -/
def size (k : Fin K) (g : G) : ℕ := (univ.filter fun i : Fin b => A.grp (k, i) = g).card

/-- Weight of observation `i` of fold `k` in the comparison of group `g` with the rest of the fold. -/
noncomputable def wgt (k : Fin K) (g : G) (i : Fin b) : ℝ :=
  if A.grp (k, i) = g then 1 else -((A.size k g : ℝ) / ((b : ℝ) - A.size k g))

/-- Effect of group `h` of fold `l` on the held-out losses of group `g` of fold `k`, compared with its effect on the rest of fold `k`:
`∑_{i in g} (e_i - e_i⁻) - |g|/(b-|g|) ∑_{i not in g} (e_i - e_i⁻)`. Only held-out losses enter. -/
noncomputable def Uhat (k : Fin K) (g : G) (l : Fin K) (h : G) (s : (Pt K b → Z) × Ω) : ℝ :=
  ∑ i : Fin b, A.wgt k g i * (A.loss k s.1 s.2 (s.1 (k, i)) - A.del k l h s.1 s.2 (s.1 (k, i)))

/-- The computable cross-fold term. -/
noncomputable def Chat [Fintype G] (s : (Pt K b → Z) × Ω) : ℝ :=
  (∑ k, ∑ l, if k = l then 0 else ∑ g, ∑ h, A.Uhat k g l h s * A.Uhat l h k g s) / ((K : ℝ) * b)

omit [IsProbabilityMeasure P] in
lemma sum_wgt_mul (k : Fin K) (g : G) (f : Fin b → ℝ) : ∑ i, A.wgt k g i * f i
    = (∑ i, if A.grp (k, i) = g then f i else 0)
      - (A.size k g : ℝ) / ((b : ℝ) - A.size k g) * ∑ i, if A.grp (k, i) = g then 0 else f i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wgt; split_ifs <;> ring

lemma sum_out (k : Fin K) (g : G) (c : ℝ) : (∑ i : Fin b, if A.grp (k, i) = g then 0 else c) = ((b : ℝ) - A.size k g) * c := by
  have h1 : ∀ i : Fin b, (if A.grp (k, i) = g then 0 else c) = c - if A.grp (k, i) = g then c else 0 := fun i => by
    split_ifs <;> ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_filter]
  unfold size; ring

lemma sum_in (k : Fin K) (g : G) (c : ℝ) : (∑ i : Fin b, if A.grp (k, i) = g then c else 0) = (A.size k g : ℝ) * c := by
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

lemma sum_wgt {k : Fin K} {g : G} (h : A.size k g < b) : ∑ i, A.wgt k g i = 0 := by
  have h1 := A.sum_wgt_mul k g fun _ => 1
  have h2 : (b : ℝ) - A.size k g ≠ 0 := by have : (A.size k g : ℝ) < b := by exact_mod_cast h
                                           linarith
  simp only [mul_one] at h1
  rw [h1, A.sum_in, A.sum_out]
  field_simp
  ring

/-- The unknown risks cancel: `Uhat` is a weighted sum of the effects on the centred losses. -/
lemma Uhat_eq {k : Fin K} {g : G} (hg : A.size k g < b) (l : Fin K) (h : G) (s : (Pt K b → Z) × Ω) :
    A.Uhat k g l h s = ∑ i, A.wgt k g i * A.eff P l h (k, i) s := by
  have e : ∀ i : Fin b, A.wgt k g i * A.eff P l h (k, i) s
      = A.wgt k g i * (A.loss k s.1 s.2 (s.1 (k, i)) - A.del k l h s.1 s.2 (s.1 (k, i)))
        - A.wgt k g i * (A.risk P k s.1 s.2 - (A.without l h).risk P k s.1 s.2) := fun i => by
    show A.wgt k g i * ((A.loss k s.1 s.2 (s.1 (k, i)) - A.risk P k s.1 s.2)
      - (A.del k l h s.1 s.2 (s.1 (k, i)) - (A.without l h).risk P k s.1 s.2)) = _
    ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, A.sum_wgt hg, zero_mul, sub_zero]
  rfl

section mean
include hA hD

/-- Mean product of the losses after both retrainings; `p` ranges over fold `k` outside group `g`, `q` over fold `l` outside group `h`. -/
noncomputable def lackCov (P : Measure Z) (ν : Measure Ω) (k : Fin K) (g : G) (l : Fin K) (h : G) (i j : Fin b) : ℝ :=
  ∫ s, (A.without l h).J P s.1 s.2 (k, i) * (A.without k g).J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν

/-- The four cases of the mean product of two effects in one formula. -/
lemma eff_cases {k l : Fin K} (hkl : k ≠ l) (g h : G) (i j : Fin b) :
    ∫ s, A.eff P l h (k, i) s * A.eff P k g (l, j) s ∂(dataLaw K b P).prod ν
      = ∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν
        - (if A.grp (l, j) = h then 0 else ∫ s, (A.without l h).J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν)
        - (if A.grp (k, i) = g then 0 else ∫ s, A.J P s.1 s.2 (k, i) * (A.without k g).J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν)
        + (if A.grp (k, i) = g then 0 else if A.grp (l, j) = h then 0 else A.lackCov P ν k g l h i j) := by
  rw [A.eff_expand hA hD]
  have hlk : l ≠ k := hkl.symm
  have z2 : A.grp (l, j) = h →
      ∫ s, (A.without l h).J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν = 0 := fun e => by
    have := A.cross_left hA hD (p := (k, i)) (q := (l, j)) hkl
    simp only [e] at this; exact this
  have z3 : A.grp (k, i) = g →
      ∫ s, A.J P s.1 s.2 (k, i) * (A.without k g).J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν = 0 := fun e => by
    have := A.cross_left hA hD (p := (l, j)) (q := (k, i)) hlk
    simp only [e] at this
    rw [← this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => mul_comm _ _)
  have z4 : A.grp (l, j) = h → A.lackCov P ν k g l h i j = 0 := fun e => by
    have := A.cross_both hA hD (p := (k, i)) (q := (l, j)) hkl k g
    simp only [e] at this; exact this
  have z5 : A.grp (k, i) = g → A.lackCov P ν k g l h i j = 0 := fun e => by
    have := A.cross_both hA hD (p := (l, j)) (q := (k, i)) hlk l h
    simp only [e] at this
    rw [← this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => mul_comm _ _)
  change _ - _ - _ + A.lackCov P ν k g l h i j = _
  by_cases h1 : A.grp (k, i) = g
  · by_cases h2 : A.grp (l, j) = h
    · simp only [h1, h2, ite_true, z2 h2, z3 h1, z4 h2]
    · simp only [h1, h2, ite_true, ite_false, z3 h1, z5 h1]
  · by_cases h2 : A.grp (l, j) = h
    · simp only [h1, h2, ite_true, ite_false, z2 h2, z4 h2]
    · simp only [h1, h2, ite_false]

lemma memLp_wEff (k : Fin K) (g : G) (l : Fin K) (h : G) :
    ∀ i ∈ (univ : Finset (Fin b)), MemLp (fun s => A.wgt k g i * A.eff P l h (k, i) s) 2 ((dataLaw K b P).prod ν) :=
  fun i _ => (A.memLp_eff hA hD l h (k, i)).const_mul _

/-- **Exact mean of one product of the computable effects, for every learner.** -/
theorem integral_Uhat_mul (hs : ∀ k g, A.size k g < b) {k l : Fin K} (hkl : k ≠ l) (g h : G) :
    ∫ s, A.Uhat k g l h s * A.Uhat l h k g s ∂(dataLaw K b P).prod ν
      = ∑ i, ∑ j, A.wgt k g i * A.wgt l h j *
        (∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν
          - (if A.grp (l, j) = h then 0 else ∫ s, (A.without l h).J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν)
          - (if A.grp (k, i) = g then 0 else ∫ s, A.J P s.1 s.2 (k, i) * (A.without k g).J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν)
          + (if A.grp (k, i) = g then 0 else if A.grp (l, j) = h then 0 else A.lackCov P ν k g l h i j)) := by
  simp only [A.Uhat_eq (P := P) (hs _ _)]
  rw [integral_sum_mul_sum univ univ (A.memLp_wEff hA hD k g l h) (A.memLp_wEff hA hD l h k g)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← A.eff_cases hA hD hkl g h i j, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  show _ = _
  ring

lemma integrable_Uhat_mul (hs : ∀ k g, A.size k g < b) (k l : Fin K) (g h : G) :
    Integrable (fun s => A.Uhat k g l h s * A.Uhat l h k g s) ((dataLaw K b P).prod ν) := by
  simp only [A.Uhat_eq (P := P) (hs _ _)]
  exact int_mul (memLp_finsetSum _ (A.memLp_wEff hA hD k g l h)) (memLp_finsetSum _ (A.memLp_wEff hA hD l h k g))

/-- The mean of the computable cross-fold term is the sum of the means of its products. -/
theorem integral_Chat [Fintype G] (hs : ∀ k g, A.size k g < b) :
    Integrable A.Chat ((dataLaw K b P).prod ν) ∧
    ∫ s, A.Chat s ∂(dataLaw K b P).prod ν = (∑ k, ∑ l, if k = l then 0 else ∑ g, ∑ h,
      ∫ s, A.Uhat k g l h s * A.Uhat l h k g s ∂(dataLaw K b P).prod ν) / ((K : ℝ) * b) := by
  have i1 : ∀ k l : Fin K, Integrable (fun s => if k = l then 0 else ∑ g, ∑ h, A.Uhat k g l h s * A.Uhat l h k g s)
      ((dataLaw K b P).prod ν) := fun k l => by
    by_cases hkl : k = l
    · simp only [hkl, ite_true]; exact integrable_zero _ _ _
    · simp only [hkl, ite_false]
      exact integrable_finsetSum _ fun g _ => integrable_finsetSum _ fun h _ => A.integrable_Uhat_mul hA hD hs k l g h
  constructor
  · exact (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i1 k l).div_const _
  unfold Chat
  rw [integral_div, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i1 k l]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => i1 k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp [hkl]
  · simp only [hkl, ite_false]
    rw [integral_finsetSum _ fun g _ => integrable_finsetSum _ fun h _ => A.integrable_Uhat_mul hA hD hs k l g h]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [integral_finsetSum _ fun h _ => A.integrable_Uhat_mul hA hD hs k l g h]
end mean

/-! ## Learners that do not distinguish the observations of a fold -/

/-- Exchanging two observations of one fold, both inside or both outside the deleted group, changes no model, possibly after a
measure-preserving change of the external randomness (for a random forest: exchange the two resampling counts as well). -/
def Exch (ν : Measure Ω) : Prop := ∀ p p' : Pt K b, p.1 = p'.1 → ∃ τ : Ω → Ω, MeasurePreserving τ ν ν ∧
  (∀ k x ω, A.loss k (x ∘ Equiv.swap p p') (τ ω) = A.loss k x ω) ∧
  ∀ k l h x ω, (p.1 = l → (A.grp p = h ↔ A.grp p' = h)) → A.del k l h (x ∘ Equiv.swap p p') (τ ω) = A.del k l h x ω

/-- Relabelling the observations preserves the law of the data. -/
lemma mp_relabel (P : Measure Z) [IsProbabilityMeasure P] (σ : Equiv.Perm (Pt K b)) :
    MeasurePreserving (fun x : Pt K b → Z => x ∘ σ) (dataLaw K b P) (dataLaw K b P) := by
  have hm : Measurable (fun x : Pt K b → Z => x ∘ σ) := Measurable.of_eval fun p => measurable_pi_apply (σ p)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : (fun x : Pt K b → Z => x ∘ σ) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun p => s (σ.symm p) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Function.comp]
    constructor
    · intro hx p; have := hx (σ.symm p); rwa [Equiv.apply_symm_apply] at this
    · intro hx p; have := hx (σ p); rwa [Equiv.symm_apply_apply] at this
  rw [h, dataLaw, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm fun p => P (s p)

omit [IsProbabilityMeasure P] in
lemma swap_fst {p p' : Pt K b} (h : p.1 = p'.1) (q : Pt K b) : (Equiv.swap p p' q).1 = q.1 := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; exact h.symm
  · rw [h2]; exact h
  · rfl

/-- A `K`-fold procedure unchanged by an exchange moves its held-out losses along. -/
lemma J_swap (B : KFold Z Ω K b) {p p' : Pt K b} (hp : p.1 = p'.1) {τ : Ω → Ω} (q : Pt K b)
    (h : ∀ x ω, B.loss q.1 (x ∘ Equiv.swap p p') (τ ω) = B.loss q.1 x ω) (x : Pt K b → Z) (ω : Ω) :
    B.J P (x ∘ Equiv.swap p p') (τ ω) q = B.J P x ω (Equiv.swap p p' q) := by
  show B.loss q.1 (x ∘ Equiv.swap p p') (τ ω) (x (Equiv.swap p p' q)) - ∫ z, B.loss q.1 (x ∘ Equiv.swap p p') (τ ω) z ∂P
    = B.loss (Equiv.swap p p' q).1 x ω (x (Equiv.swap p p' q)) - ∫ z, B.loss (Equiv.swap p p' q).1 x ω z ∂P
  rw [h, swap_fst hp]

/-- Mean products are unchanged when two observations of a fold are exchanged. -/
lemma cov_swap (B B' : KFold Z Ω K b) (hB : B.SqInt P ν) (hB' : B'.SqInt P ν) {p p' : Pt K b} (hp : p.1 = p'.1) {τ : Ω → Ω}
    (hτ : MeasurePreserving τ ν ν) (q r : Pt K b)
    (h : ∀ x ω, B.loss q.1 (x ∘ Equiv.swap p p') (τ ω) = B.loss q.1 x ω)
    (h' : ∀ x ω, B'.loss r.1 (x ∘ Equiv.swap p p') (τ ω) = B'.loss r.1 x ω) :
    ∫ s, B.J P s.1 s.2 q * B'.J P s.1 s.2 r ∂(dataLaw K b P).prod ν
      = ∫ s, B.J P s.1 s.2 (Equiv.swap p p' q) * B'.J P s.1 s.2 (Equiv.swap p p' r) ∂(dataLaw K b P).prod ν := by
  have hm := (mp_relabel P (Equiv.swap p p')).prod hτ
  rw [← mp_integral hm (int_mul (B.memLp_J hB q) (B'.memLp_J hB' r)).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  show B.J P (s.1 ∘ Equiv.swap p p') (τ s.2) q * B'.J P (s.1 ∘ Equiv.swap p p') (τ s.2) r = _
  rw [J_swap B hp q h, J_swap B' hp r h']

section unbiased
include hA hD

/-- Moving both observations: first inside fold `k`, then inside fold `l`. -/
lemma cov_const (B B' : KFold Z Ω K b) (hB : B.SqInt P ν) (hB' : B'.SqInt P ν) {k l : Fin K} (hkl : k ≠ l) {i i' j j' : Fin b}
    (h1 : ∃ τ : Ω → Ω, MeasurePreserving τ ν ν ∧ (∀ x ω, B.loss k (x ∘ Equiv.swap (k, i) (k, i')) (τ ω) = B.loss k x ω) ∧
      ∀ x ω, B'.loss l (x ∘ Equiv.swap (k, i) (k, i')) (τ ω) = B'.loss l x ω)
    (h2 : ∃ τ : Ω → Ω, MeasurePreserving τ ν ν ∧ (∀ x ω, B.loss k (x ∘ Equiv.swap (l, j) (l, j')) (τ ω) = B.loss k x ω) ∧
      ∀ x ω, B'.loss l (x ∘ Equiv.swap (l, j) (l, j')) (τ ω) = B'.loss l x ω) :
    ∫ s, B.J P s.1 s.2 (k, i) * B'.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν
      = ∫ s, B.J P s.1 s.2 (k, i') * B'.J P s.1 s.2 (l, j') ∂(dataLaw K b P).prod ν := by
  obtain ⟨τ, hτ, a1, a2⟩ := h1
  obtain ⟨τ', hτ', b1, b2⟩ := h2
  have n1 : ∀ m : Fin b, ((l, j) : Pt K b) ≠ (k, m) := fun m e => hkl (congrArg Prod.fst e).symm
  have n2 : ∀ m : Fin b, ((k, i') : Pt K b) ≠ (l, m) := fun m e => hkl (congrArg Prod.fst e)
  rw [cov_swap B B' hB hB' (p := (k, i)) (p' := (k, i')) rfl hτ (k, i) (l, j) a1 a2, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (n1 _) (n1 _),
    cov_swap B B' hB hB' (p := (l, j)) (p' := (l, j')) rfl hτ' (k, i') (l, j) b1 b2, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (n2 _) (n2 _)]

/-- **What the computable version estimates, one pair of groups**: `|g| |h|` times the covariance of two held-out losses when each of
the two models lacks the other's group. -/
theorem integral_Uhat_exch (hs : ∀ k g, A.size k g < b) (hE : A.Exch ν) {k l : Fin K} (hkl : k ≠ l) (g h : G) :
    ∫ s, A.Uhat k g l h s * A.Uhat l h k g s ∂(dataLaw K b P).prod ν
      = (A.size k g : ℝ) * A.size l h * ((∑ i, ∑ j, if A.grp (k, i) = g then 0 else if A.grp (l, j) = h then 0
          else A.lackCov P ν k g l h i j) / (((b : ℝ) - A.size k g) * ((b : ℝ) - A.size l h))) := by
  have ex : ∀ (k : Fin K) (g : G), ∃ i, A.grp (k, i) ≠ g := fun k g => by
    by_contra hc
    push Not at hc
    have : A.size k g = b := by unfold size; rw [Finset.filter_true_of_mem fun i _ => hc i]; simp
    exact absurd (hs k g) (by omega)
  obtain ⟨i₀, hi₀⟩ := ex k g
  obtain ⟨j₀, hj₀⟩ := ex l h
  have p1 : (b : ℝ) - A.size k g ≠ 0 := by have : (A.size k g : ℝ) < b := by exact_mod_cast hs k g
                                           linarith
  have p2 : (b : ℝ) - A.size l h ≠ 0 := by have : (A.size l h : ℝ) < b := by exact_mod_cast hs l h
                                           linarith
  -- the four covariances do not depend on the observations
  have sk : ∀ i i' : Fin b, ∃ τ : Ω → Ω, MeasurePreserving τ ν ν ∧
      (∀ k' x ω, A.loss k' (x ∘ Equiv.swap (k, i) (k, i')) (τ ω) = A.loss k' x ω) ∧
      (∀ k' x ω, A.del k' l h (x ∘ Equiv.swap (k, i) (k, i')) (τ ω) = A.del k' l h x ω) ∧
      ((A.grp (k, i) = g ↔ A.grp (k, i') = g) → ∀ k' x ω, A.del k' k g (x ∘ Equiv.swap (k, i) (k, i')) (τ ω) = A.del k' k g x ω) :=
    fun i i' => by
      obtain ⟨τ, h1, h2, h3⟩ := hE (k, i) (k, i') rfl
      exact ⟨τ, h1, h2, fun k' x ω => h3 k' l h x ω fun e => absurd e hkl, fun e k' x ω => h3 k' k g x ω fun _ => e⟩
  have sl : ∀ j j' : Fin b, ∃ τ : Ω → Ω, MeasurePreserving τ ν ν ∧
      (∀ k' x ω, A.loss k' (x ∘ Equiv.swap (l, j) (l, j')) (τ ω) = A.loss k' x ω) ∧
      (∀ k' x ω, A.del k' k g (x ∘ Equiv.swap (l, j) (l, j')) (τ ω) = A.del k' k g x ω) ∧
      ((A.grp (l, j) = h ↔ A.grp (l, j') = h) → ∀ k' x ω, A.del k' l h (x ∘ Equiv.swap (l, j) (l, j')) (τ ω) = A.del k' l h x ω) :=
    fun j j' => by
      obtain ⟨τ, h1, h2, h3⟩ := hE (l, j) (l, j') rfl
      exact ⟨τ, h1, h2, fun k' x ω => h3 k' k g x ω fun e => absurd e hkl.symm, fun e k' x ω => h3 k' l h x ω fun _ => e⟩
  have c0 : ∀ i j, ∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν
      = ∫ s, A.J P s.1 s.2 (k, i₀) * A.J P s.1 s.2 (l, j₀) ∂(dataLaw K b P).prod ν := fun i j => by
    refine A.cov_const hA hD A.toKFold A.toKFold hA hA hkl ?_ ?_
    · obtain ⟨τ, h1, h2, -, -⟩ := sk i i₀; exact ⟨τ, h1, h2 k, h2 l⟩
    · obtain ⟨τ, h1, h2, -, -⟩ := sl j j₀; exact ⟨τ, h1, h2 k, h2 l⟩
  have c1 : ∀ i j, A.grp (l, j) ≠ h → ∫ s, (A.without l h).J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν
      = ∫ s, (A.without l h).J P s.1 s.2 (k, i₀) * A.J P s.1 s.2 (l, j₀) ∂(dataLaw K b P).prod ν := fun i j hj => by
    refine A.cov_const hA hD (A.without l h) A.toKFold (hD _ _) hA hkl ?_ ?_
    · obtain ⟨τ, h1, h2, h3, -⟩ := sk i i₀; exact ⟨τ, h1, h3 k, h2 l⟩
    · obtain ⟨τ, h1, h2, -, h4⟩ := sl j j₀; exact ⟨τ, h1, h4 (iff_of_false hj hj₀) k, h2 l⟩
  have c2 : ∀ i j, A.grp (k, i) ≠ g → ∫ s, A.J P s.1 s.2 (k, i) * (A.without k g).J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν
      = ∫ s, A.J P s.1 s.2 (k, i₀) * (A.without k g).J P s.1 s.2 (l, j₀) ∂(dataLaw K b P).prod ν := fun i j hi => by
    refine A.cov_const hA hD A.toKFold (A.without k g) hA (hD _ _) hkl ?_ ?_
    · obtain ⟨τ, h1, h2, -, h4⟩ := sk i i₀; exact ⟨τ, h1, h2 k, h4 (iff_of_false hi hi₀) l⟩
    · obtain ⟨τ, h1, h2, h3, -⟩ := sl j j₀; exact ⟨τ, h1, h2 k, h3 l⟩
  have c3 : ∀ i j, A.grp (k, i) ≠ g → A.grp (l, j) ≠ h → A.lackCov P ν k g l h i j = A.lackCov P ν k g l h i₀ j₀ := fun i j hi hj => by
    refine A.cov_const hA hD (A.without l h) (A.without k g) (hD _ _) (hD _ _) hkl ?_ ?_
    · obtain ⟨τ, h1, -, h3, h4⟩ := sk i i₀; exact ⟨τ, h1, h3 k, h4 (iff_of_false hi hi₀) l⟩
    · obtain ⟨τ, h1, -, h3, h4⟩ := sl j j₀; exact ⟨τ, h1, h4 (iff_of_false hj hj₀) k, h3 l⟩
  set C0 := ∫ s, A.J P s.1 s.2 (k, i₀) * A.J P s.1 s.2 (l, j₀) ∂(dataLaw K b P).prod ν
  set C1 := ∫ s, (A.without l h).J P s.1 s.2 (k, i₀) * A.J P s.1 s.2 (l, j₀) ∂(dataLaw K b P).prod ν
  set C2 := ∫ s, A.J P s.1 s.2 (k, i₀) * (A.without k g).J P s.1 s.2 (l, j₀) ∂(dataLaw K b P).prod ν
  set C3 := A.lackCov P ν k g l h i₀ j₀
  rw [A.integral_Uhat_mul hA hD hs hkl]
  have e1 : ∀ i j, A.wgt k g i * A.wgt l h j *
        (∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν
          - (if A.grp (l, j) = h then 0 else ∫ s, (A.without l h).J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν)
          - (if A.grp (k, i) = g then 0 else ∫ s, A.J P s.1 s.2 (k, i) * (A.without k g).J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν)
          + (if A.grp (k, i) = g then 0 else if A.grp (l, j) = h then 0 else A.lackCov P ν k g l h i j))
      = A.wgt k g i * A.wgt l h j * C0 - A.wgt k g i * (A.wgt l h j * if A.grp (l, j) = h then 0 else C1)
        - (A.wgt k g i * if A.grp (k, i) = g then 0 else C2) * A.wgt l h j
        + (A.wgt k g i * if A.grp (k, i) = g then 0 else 1) * (A.wgt l h j * if A.grp (l, j) = h then 0 else C3) := fun i j => by
    rw [c0 i j]
    by_cases hi : A.grp (k, i) = g
    · by_cases hj : A.grp (l, j) = h
      · simp only [hi, hj, ite_true]; ring
      · simp only [hi, hj, ite_true, ite_false, c1 i j hj]; ring
    · by_cases hj : A.grp (l, j) = h
      · simp only [hi, hj, ite_true, ite_false, c2 i j hi]; ring
      · simp only [hi, hj, ite_false, c1 i j hj, c2 i j hi, c3 i j hi hj]; ring
  have w : ∀ (k : Fin K) (g : G) (c : ℝ), (b : ℝ) - A.size k g ≠ 0 →
      ∑ i, A.wgt k g i * (if A.grp (k, i) = g then 0 else c) = -(A.size k g : ℝ) * c := fun k g c hne => by
    rw [A.sum_wgt_mul]
    have q1 : ∀ i : Fin b, (if A.grp (k, i) = g then (if A.grp (k, i) = g then 0 else c) else 0) = 0 := fun i => by split_ifs <;> rfl
    have q2 : ∀ i : Fin b, (if A.grp (k, i) = g then 0 else (if A.grp (k, i) = g then 0 else c))
        = if A.grp (k, i) = g then 0 else c := fun i => by split_ifs <;> rfl
    simp only [q1, q2, Finset.sum_const_zero, A.sum_out]
    field_simp
    ring
  have e2 : ∑ i, ∑ j, (if A.grp (k, i) = g then 0 else if A.grp (l, j) = h then 0 else A.lackCov P ν k g l h i j)
      = ((b : ℝ) - A.size k g) * (((b : ℝ) - A.size l h) * C3) := by
    rw [← A.sum_out l h, ← A.sum_out k g]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : A.grp (k, i) = g
    · simp [hi]
    · simp only [hi, ite_false]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : A.grp (l, j) = h
      · simp [hj]
      · simp only [hj, ite_false]; exact c3 i j hi hj
  rw [e2]
  simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, A.sum_wgt (hs _ _), w _ _ _ p1,
    w _ _ _ p2]
  field_simp
  ring

/-- **The computable version is exactly unbiased for the covariance with one group fewer.** If the learner does not distinguish the
observations of a fold and every fold has at least two groups, the mean of `Chat` is `n⁻¹ ∑ |g| |h| c(g, h)`, where `c(g, h)` is the
covariance of two held-out losses when the model of fold `k` was trained without group `h` of fold `l` and the model of fold `l`
without group `g` of fold `k`. It is this covariance, not `C` itself, that `Chat` estimates. -/
theorem Chat_unbiased [Fintype G] (hs : ∀ k g, A.size k g < b) (hE : A.Exch ν) :
    ∫ s, A.Chat s ∂(dataLaw K b P).prod ν = (∑ k, ∑ l, if k = l then 0 else ∑ g, ∑ h,
      (A.size k g : ℝ) * A.size l h * ((∑ i, ∑ j, if A.grp (k, i) = g then 0 else if A.grp (l, j) = h then 0
          else A.lackCov P ν k g l h i j) / (((b : ℝ) - A.size k g) * ((b : ℝ) - A.size l h)))) / ((K : ℝ) * b) := by
  rw [(A.integral_Chat hA hD hs).2]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp [hkl]
  · simp only [hkl, ite_false]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => A.integral_Uhat_exch hA hD hs hE hkl g h
end unbiased
end Retrain
end Ladder
