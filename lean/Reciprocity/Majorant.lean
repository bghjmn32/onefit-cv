import Mathlib
/-! # The least concave majorant of finitely many points

For points `(x r, a r)` with abscissas in `[0,1]` that include `0` and `1`, the least concave majorant on `[0,1]` exists, and its value
at `u` is attained by a probability vector `p` with `∑ p r x r = u` and `∑ p r a r = A u`. -/

open Finset

namespace Reciprocity

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {x a : κ → ℝ}

/-- Concave on `[0,1]` and above all points. -/
def IsMajorant (x a : κ → ℝ) (A : ℝ → ℝ) : Prop := ConcaveOn ℝ (Set.Icc 0 1) A ∧ ∀ r, a r ≤ A (x r)

omit [DecidableEq κ] in
/-- Jensen's inequality for a majorant. -/
lemma IsMajorant.le {A : ℝ → ℝ} (hA : IsMajorant x a A) (hx : ∀ r, x r ∈ Set.Icc (0 : ℝ) 1) {p : κ → ℝ} (p0 : ∀ r, 0 ≤ p r)
    (p1 : ∑ r, p r = 1) : ∑ r, p r * a r ≤ A (∑ r, p r * x r) := by
  have J := hA.1.le_map_sum (t := univ) (w := p) (p := x) (fun r _ => p0 r) p1 fun r _ => hx r
  simp only [smul_eq_mul] at J
  exact (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hA.2 r) (p0 r)).trans J

lemma sum_single_mul (r : κ) (f : κ → ℝ) : ∑ s, (Pi.single r (1 : ℝ) : κ → ℝ) s * f s = f r := by
  rw [Finset.sum_eq_single r (fun s _ hs => by rw [Pi.single_eq_of_ne hs, zero_mul]) fun h => absurd (Finset.mem_univ r) h,
    Pi.single_eq_same, one_mul]

omit [DecidableEq κ] in
lemma sum_comb (s t : ℝ) (p q f : κ → ℝ) : ∑ r, (s • p + t • q) r * f r = s * ∑ r, p r * f r + t * ∑ r, q r * f r := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The probability vectors on a finite set. -/
def weights (κ : Type*) [Fintype κ] : Set (κ → ℝ) := {p | (∀ r, 0 ≤ p r) ∧ ∑ r, p r = 1}

omit [DecidableEq κ] in
lemma isCompact_weights : IsCompact (weights κ) := by
  have e : weights κ = (⋂ r, {p : κ → ℝ | 0 ≤ p r}) ∩ {p | ∑ r, p r = 1} := by
    ext p; simp only [weights, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  refine (isCompact_univ_pi fun _ : κ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ fun p hp r _ =>
    ⟨hp.1 r, hp.2 ▸ Finset.single_le_sum (fun s _ => hp.1 s) (Finset.mem_univ r)⟩
  rw [e]
  exact (isClosed_iInter fun r => isClosed_le continuous_const (continuous_apply r)).inter
    (isClosed_eq (continuous_finsetSum _ fun r _ => continuous_apply r) continuous_const)

omit [DecidableEq κ] in
lemma weights_comb {p q : κ → ℝ} (hp : p ∈ weights κ) (hq : q ∈ weights κ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s • p + t • q ∈ weights κ := by
  refine ⟨fun r => add_nonneg (mul_nonneg hs (hp.1 r)) (mul_nonneg ht (hq.1 r)), ?_⟩
  have := sum_comb s t p q fun _ => 1
  simp only [mul_one] at this
  rw [this, hp.2, hq.2, mul_one, mul_one, hst]

lemma single_weights (r : κ) : (Pi.single r 1 : κ → ℝ) ∈ weights κ := by
  refine ⟨fun s => ?_, by have := sum_single_mul r fun _ => 1; simpa only [mul_one] using this⟩
  by_cases h : s = r
  · subst h; rw [Pi.single_eq_same]; exact zero_le_one
  · rw [Pi.single_eq_of_ne h]

/-- The least concave majorant exists, and each of its values is attained by a probability vector. -/
theorem exists_least_majorant (hx : ∀ r, x r ∈ Set.Icc (0 : ℝ) 1) {r₁ r₀ : κ} (h1 : x r₁ = 1) (h0 : x r₀ = 0) :
    ∃ A : ℝ → ℝ, IsMajorant x a A ∧ (∀ A', IsMajorant x a A' → ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ p : κ → ℝ, (∀ r, 0 ≤ p r) ∧ ∑ r, p r = 1 ∧ ∑ r, p r * x r = u ∧ ∑ r, p r * a r = A u := by
  have cf : ∀ f : κ → ℝ, Continuous fun p : κ → ℝ => ∑ r, p r * f r := fun f => by fun_prop
  have ex : ∀ u : Set.Icc (0 : ℝ) 1, ∃ p ∈ weights κ ∩ {p | ∑ r, p r * x r = u},
      ∀ q ∈ weights κ ∩ {p | ∑ r, p r * x r = u}, ∑ r, q r * a r ≤ ∑ r, p r * a r := fun ⟨u, hu0, hu1⟩ => by
    have cpt : IsCompact (weights κ ∩ {p | ∑ r, p r * x r = u}) :=
      isCompact_weights.inter_right (isClosed_eq (cf x) continuous_const)
    obtain ⟨p, hp, hm⟩ := cpt.exists_isMaxOn ⟨u • Pi.single r₁ 1 + (1 - u) • Pi.single r₀ 1,
      weights_comb (single_weights r₁) (single_weights r₀) hu0 (by linarith) (by ring), by
        show ∑ r, _ = u
        rw [sum_comb, sum_single_mul, sum_single_mul, h1, h0]; ring⟩ (cf a).continuousOn
    exact ⟨p, hp, fun q hq => hm hq⟩
  choose p hp hm using ex
  have val : ∀ (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1), (if h : u ∈ Set.Icc (0 : ℝ) 1 then ∑ r, p ⟨u, h⟩ r * a r else 0)
      = ∑ r, p ⟨u, hu⟩ r * a r := fun u hu => dite_eq_left hu
  refine ⟨fun u => if h : u ∈ Set.Icc (0 : ℝ) 1 then ∑ r, p ⟨u, h⟩ r * a r else 0,
    ⟨⟨convex_Icc 0 1, fun u hu v hv s t hs ht hst => ?_⟩, fun r => ?_⟩, fun A' hA' u hu => ?_, fun u hu => ?_⟩
  · have hw : s • u + t • v ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hu hv hs ht hst
    dsimp only
    rw [val u hu, val v hv, val _ hw, smul_eq_mul, smul_eq_mul, ← sum_comb]
    refine hm ⟨_, hw⟩ _ ⟨weights_comb (hp ⟨u, hu⟩).1 (hp ⟨v, hv⟩).1 hs ht hst, ?_⟩
    show ∑ r, _ = _
    rw [sum_comb, (hp ⟨u, hu⟩).2, (hp ⟨v, hv⟩).2]; rfl
  · dsimp only
    rw [val _ (hx r), ← sum_single_mul r a]
    exact hm ⟨_, hx r⟩ _ ⟨single_weights r, sum_single_mul r x⟩
  · dsimp only
    rw [val u hu]
    have := hA'.le hx (p := p ⟨u, hu⟩) (hp ⟨u, hu⟩).1.1 (hp ⟨u, hu⟩).1.2
    rwa [show ∑ r, p ⟨u, hu⟩ r * x r = u from (hp ⟨u, hu⟩).2] at this
  · exact ⟨p ⟨u, hu⟩, (hp ⟨u, hu⟩).1.1, (hp ⟨u, hu⟩).1.2, (hp ⟨u, hu⟩).2, (val u hu).symm⟩

/-- The value of the least concave majorant is attained by a probability vector. -/
theorem least_majorant_attained (hx : ∀ r, x r ∈ Set.Icc (0 : ℝ) 1) {r₁ r₀ : κ} (h1 : x r₁ = 1) (h0 : x r₀ = 0) {A : ℝ → ℝ}
    (hA : IsMajorant x a A) (hmin : ∀ A', IsMajorant x a A' → ∀ u ∈ Set.Icc (0 : ℝ) 1, A u ≤ A' u) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : κ → ℝ, (∀ r, 0 ≤ p r) ∧ ∑ r, p r = 1 ∧ ∑ r, p r * x r = u ∧ ∑ r, p r * a r = A u := by
  obtain ⟨A₀, h2, h3, h4⟩ := exists_least_majorant (a := a) hx h1 h0
  obtain ⟨p, p0, p1, p2, p3⟩ := h4 u hu
  exact ⟨p, p0, p1, p2, p3.trans (le_antisymm (h3 A hA u hu) (hmin A₀ h2 u hu))⟩

end Reciprocity
