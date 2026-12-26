import DoubleDifference.Assemble
import DoubleDifference.Noise
/-! # Headline: the quadratic form with the two weights is the least noisy one of its class

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace DoubleDifference

section Pairs
variable {R n : ℕ}

/-- Sums over ordered pairs of coordinates in different rows. -/
lemma sum_pairs (F : Fin n → Fin n → Fin R → Fin R → ℝ) :
    ∑ p : Fin R × Fin n, ∑ q : Fin R × Fin n, (if q.2 ≠ p.2 then F p.2 q.2 p.1 q.1 else 0) = ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, F i j r s := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type_right]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · simp only [Finset.sum_const_zero]

/-- The coefficients of a form as one matrix on all pairs of a round and a row. -/
def coef (Q : Fin n → Fin n → Fin R → Fin R → ℝ) (p q : Fin R × Fin n) : ℝ := if q.2 ≠ p.2 then Q p.2 q.2 p.1 q.1 else 0

/-- A form whose rows and columns sum to zero does not see a number added to all entries of one row. -/
lemma form_eq {Q : Fin n → Fin n → Fin R → Fin R → ℝ} (hrow : ∀ i j r, ∑ s, Q i j r s = 0) (hcol : ∀ i j s, ∑ r, Q i j r s = 0)
    (h : Fin n → ℝ) (x : Fin R → Fin n → ℝ) :
    ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * ((h i + x r i) * (h j + x s j))
      = ∑ p : Fin R × Fin n, ∑ q : Fin R × Fin n, coef Q p q * (x p.1 p.2 * x q.1 q.2) := by
  have e : ∀ p q : Fin R × Fin n, coef Q p q * (x p.1 p.2 * x q.1 q.2)
      = if q.2 ≠ p.2 then (fun i j r s => Q i j r s * (x r i * x s j)) p.2 q.2 p.1 q.1 else 0 := fun p q => by unfold coef; rw [ite_mul, zero_mul]
  simp only [e]
  rw [sum_pairs fun i j r s => Q i j r s * (x r i * x s j)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have r0 : ∀ r s, Q i j r s * ((h i + x r i) * (h j + x s j))
      = Q i j r s * (x r i * x s j) + (h i + x r i) * h j * Q i j r s + h i * x s j * Q i j r s := fun r s => by ring
  have z1 : ∑ r, ∑ s, (h i + x r i) * h j * Q i j r s = 0 := Finset.sum_eq_zero fun r _ => by rw [← Finset.mul_sum, hrow, mul_zero]
  have z2 : ∑ r, ∑ s, h i * x s j * Q i j r s = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun s _ => by rw [← Finset.mul_sum, hcol, mul_zero]
  simp only [r0, Finset.sum_add_distrib]
  rw [z1, z2, add_zero, add_zero]

end Pairs

/-- **The least noise.** The plan has `R ≥ 2` rounds of `K` folds; `f r i` is the fold of the row `i` in round `r`, and each two folds of two
different rounds have exactly `a ≥ 2` rows in common. The loss at the row `i` in round `r` is `e ω r i = h ω i + ε ω r i`, where `h` is any
difficulty of the row and the numbers `ε` are independent, centred and of variance `v`. `δ`, `q`, `x₁`, `x₂`, `N` and `ghat` are those of
`repeated_folds_read_their_variance`. Then `ghat` has mean zero and variance `2 v² / N`, and no quadratic form of the class of
`quadratic_forms_unbiased` has a smaller variance. In the library: `noise_var`, `least`, `quad_inner`, `form_eq`. -/
theorem least_noise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K R a n : ℕ) (hK : 2 ≤ K) (hR : 2 ≤ R) (ha : 2 ≤ a) (f : Fin R → Fin n → Fin K)
    (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (ε : Ω → Fin R → Fin n → ℝ) (v : ℝ) (hi : iIndepFun (fun (p : Fin R × Fin n) ω => ε ω p.1 p.2) μ)
    (hε : ∀ r i, MemLp (fun ω => ε ω r i) 2 μ) (hε0 : ∀ r i, ∫ ω, ε ω r i ∂μ = 0) (hεv : ∀ r i, ∫ ω, ε ω r i ^ 2 ∂μ = v)
    (h : Ω → Fin n → ℝ) (e u : Ω → Fin R → Fin n → ℝ) (he : ∀ ω r i, e ω r i = h ω i + ε ω r i)
    (hu : ∀ ω r i, u ω r i = e ω r i - (∑ s, e ω s i) / R)
    (δ : Fin R → Fin n → Fin n → ℝ) (hδ : ∀ r i j, δ r i j = if f r i = f r j then 0 else 1)
    (q : Fin n → Fin n → ℝ) (hq : ∀ i j, q i j = ∑ r, δ r i j) (x₁ x₂ N : ℝ)
    (h1 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) = ∑ i, ∑ j with j ≠ i, (x₁ * (R - 1) + x₂ * ((1 - 1 / R) * q i j)))
    (h2 : ∑ i, ∑ j with j ≠ i, q i j * (1 - q i j / R) ^ 2
      = ∑ i, ∑ j with j ≠ i, (x₁ * ((1 - 1 / R) * q i j) + x₂ * (q i j * (1 - 2 / R + q i j / R ^ 2))))
    (hN : N = ∑ i, ∑ j with j ≠ i, (q i j ^ 2 * (1 - q i j / R) ^ 2 - x₁ * (q i j * (1 - q i j / R)) - x₂ * (q i j * (1 - q i j / R) ^ 2)))
    (ghat : Ω → ℝ)
    (hghat : ∀ ω, ghat ω = (∑ i, ∑ j with j ≠ i, ((∑ r, δ r i j * u ω r i) * (∑ s, δ s i j * u ω s j)
        - x₁ * ∑ r, u ω r i * u ω r j - x₂ * ∑ r, δ r i j * (u ω r i * u ω r j))) / N) :
    ∫ ω, ghat ω ∂μ = 0 ∧ Var[ghat; μ] = 2 * v ^ 2 / N ∧
    ∀ Q : Fin n → Fin n → Fin R → Fin R → ℝ, (∀ i j r, ∑ s, Q i j r s = 0) → (∀ i j s, ∑ r, Q i j r s = 0) →
      ∑ i, ∑ j with j ≠ i, ∑ r, Q i j r r = 0 → ∑ i, ∑ j with j ≠ i, ∑ r, δ r i j * Q i j r r = 0 →
      ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (δ r i j * δ s i j) = 1 →
      Var[ghat; μ] ≤ Var[fun ω => ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (e ω r i * e ω s j); μ] := by
  have hB : Balanced f a := hf
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have ed : ∀ r i j, δ r i j = apart f i j r := fun r i j => hδ r i j
  have eq' : ∀ i j, q i j = sep f i j := fun i j => by rw [hq, ← apart_sum]; exact Finset.sum_congr rfl fun r _ => ed r i j
  simp only [eq'] at h1 h2 hN
  have h1' : ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) - x₁ * (R - 1) - x₂ * ((1 - 1 / R) * sep f i j)) = 0 := by
    simp only [sub_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.2 h1
  have h2' : ∑ i, ∑ j with j ≠ i, ((sep f i j : ℝ) * (1 - sep f i j / R) ^ 2 - x₁ * ((1 - 1 / R) * sep f i j)
      - x₂ * (sep f i j * (1 - 2 / R + sep f i j / R ^ 2))) = 0 := by
    simp only [sub_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.2 h2
  have Npos : 0 < N := by rw [hN]; exact hB.norm_pos hK hR ha h1' h2'
  -- the form with the two weights belongs to the class
  obtain ⟨W, hW⟩ : ∃ W : Fin n → Fin n → Fin R → Fin R → ℝ, W = fun i j r s => quad (apart f i j) x₁ x₂ r s / N := ⟨_, rfl⟩
  have Wrow : ∀ i j r, ∑ s, W i j r s = 0 := fun i j r => by rw [hW]; simp only; rw [← Finset.sum_div, quad_row _ _ _ hR0, zero_div]
  have Wsymm : ∀ i j r s, W i j r s = W j i s r := fun i j r s => by
    have : apart f i j = apart f j i := by funext t; unfold apart; simp only [eq_comm]
    rw [hW]; simp only; rw [quad_symm, this]
  have Wcol : ∀ i j s, ∑ r, W i j r s = 0 := fun i j s => by simp only [Wsymm i j]; exact Wrow j i s
  have tr := fun i j => quad_traces (δ := apart f i j) x₁ x₂ hR0 (apart_sq f i j)
  simp only [apart_sum] at tr
  have W1 : ∑ i, ∑ j with j ≠ i, ∑ r, W i j r r = 0 := by
    simp only [hW, ← Finset.sum_div, (tr _ _).2.1]; rw [h1', zero_div]
  have W2 : ∑ i, ∑ j with j ≠ i, ∑ r, apart f i j r * W i j r r = 0 := by
    have r0 : ∀ i j r, apart f i j r * (quad (apart f i j) x₁ x₂ r r / N) = quad (apart f i j) x₁ x₂ r r * apart f i j r / N := fun i j r => by ring
    simp only [hW, r0, ← Finset.sum_div, (tr _ _).2.2]; rw [h2', zero_div]
  have W3 : ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, W i j r s * (apart f i j r * apart f i j s) = 1 := by
    simp only [hW, div_mul_eq_mul_div, ← Finset.sum_div, (tr _ _).1]; rw [← hN]; exact div_self Npos.ne'
  -- the product of any member of the class with this form
  have inner : ∀ Q : Fin n → Fin n → Fin R → Fin R → ℝ, (∀ i j r, ∑ s, Q i j r s = 0) → (∀ i j s, ∑ r, Q i j r s = 0) →
      ∑ i, ∑ j with j ≠ i, ∑ r, Q i j r r = 0 → ∑ i, ∑ j with j ≠ i, ∑ r, apart f i j r * Q i j r r = 0 →
      ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (apart f i j r * apart f i j s) = 1 → ∑ p, ∑ q, coef Q p q * coef W p q = 1 / N := by
    intro Q q1 q2 q3 q4 q5
    have e0 : ∀ p q : Fin R × Fin n, coef Q p q * coef W p q
        = if q.2 ≠ p.2 then (fun i j r s => Q i j r s * W i j r s) p.2 q.2 p.1 q.1 else 0 := fun p q => by
      unfold coef; split_ifs
      · rfl
      · rw [zero_mul]
    simp only [e0]
    rw [sum_pairs fun i j r s => Q i j r s * W i j r s]
    simp only [hW, mul_div_assoc', ← Finset.sum_div, quad_inner (q1 _ _) (q2 _ _), Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [q3, q4, q5]; ring
  have cs : ∀ p q, coef W p q = coef W q p := fun p q => by
    unfold coef; simp only [ne_comm (a := q.2), Wsymm p.2 q.2]
  have c0 : ∀ (Q : Fin n → Fin n → Fin R → Fin R → ℝ) p, coef Q p p = 0 := fun Q p => by unfold coef; simp
  have nv := fun (Q : Fin n → Fin n → Fin R → Fin R → ℝ) => noise_var hi (fun p => hε p.1 p.2) (fun p => hε0 p.1 p.2) (fun p => hεv p.1 p.2) (c0 Q)
  have dd := inner W Wrow Wcol W1 W2 W3
  -- the reading is this form
  have eg : ghat = fun ω => ∑ p, ∑ q, coef W p q * (ε ω p.1 p.2 * ε ω q.1 q.2) := by
    funext ω
    rw [← form_eq Wrow Wcol (h ω) (ε ω), hghat, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ed, hu, ← he]
    rw [quad_form (apart f i j) x₁ x₂ hR0 (fun r => e ω r i) fun s => e ω s j, hW]
    simp only [Finset.sum_div, div_mul_eq_mul_div]
  have V := (least cs dd dd).1
  have vg : Var[ghat; μ] = 2 * v ^ 2 / N := by rw [eg, (nv W).2.2, V]; ring
  refine ⟨by rw [eg]; exact (nv W).2.1, vg, fun Q q1 q2 q3 q4 q5 => ?_⟩
  simp only [ed] at q4 q5
  simp only [he, form_eq q1 q2]
  rw [vg, (nv Q).2.2]
  have := mul_le_mul_of_nonneg_left (least cs (inner Q q1 q2 q3 q4 q5) dd).2 (sq_nonneg v)
  calc 2 * v ^ 2 / N = v ^ 2 * (2 * (1 / N)) := by ring
    _ ≤ _ := this

end DoubleDifference
