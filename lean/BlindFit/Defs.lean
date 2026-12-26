import EchoFit.Defs
import PriceLean.Gauss
import PriceLean.TV
/-! # Refits that are fixed in advance: definitions

The data space is a finite set with the uniform law. A learner contains a table: one number for every ordered pair of
points. The model trained on a collection of points is the vector of scaled sums of the columns of the table that belong to
these points. The analyst knows the data, the rule for the choice of the further training sets, and every trained model.
The analyst does not know the table. -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit
variable {N K b : ℕ}

/-- A table: one number for every ordered pair of points. -/
abbrev Tab (N : ℕ) := Fin N → Fin N → ℝ

/-- The uniform law on the `N` points. -/
noncomputable def unifPt (N : ℕ) : Measure (Fin N) := (N : ENNReal)⁻¹ • Measure.count

instance [NeZero N] : IsProbabilityMeasure (unifPt N) := ⟨by
  rw [unifPt, smul_apply, Measure.count_univ, smul_eq_mul]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by simpa using NeZero.ne N) (by simp)⟩

/-- An integral over the uniform law is an average. -/
theorem integral_unifPt (f : Fin N → ℝ) : ∫ a, f a ∂unifPt N = (∑ a, f a) / N := by
  rw [unifPt, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  ring

/-- The model trained on points with multiplicities `w`: the vector with the entries `n^(-1/2) ∑ c, w c * G a c`. The
sample size `n` is a constant of the rule. -/
noncomputable def fit (n : ℝ) (G : Tab N) (w : Fin N → ℝ) (a : Fin N) : ℝ := (∑ c, w c * G a c) / √n

/-- How often each point occurs in the training set of fold `k` after the rows `B` have been removed. -/
def rows (x : CVNet.Pt K b → Fin N) (k : Fin K) (B : Finset (CVNet.Pt K b)) (c : Fin N) : ℝ :=
  ∑ p ∈ univ.filter (fun p : CVNet.Pt K b => p.1 ≠ k ∧ p ∉ B), if x p = c then 1 else 0

/-- The model of fold `k` in terms of its training rows. -/
theorem fit_rows (n : ℝ) (G : Tab N) (x : CVNet.Pt K b → Fin N) (k : Fin K) (B : Finset (CVNet.Pt K b)) (a : Fin N) :
    fit n G (rows x k B) a
      = (∑ p ∈ univ.filter (fun p : CVNet.Pt K b => p.1 ≠ k ∧ p ∉ B), G a (x p)) / √n := by
  unfold fit rows
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

/-- The learner with the table `G`: its loss at the point `a` is the sine of the entry `a` of the trained model. -/
noncomputable def look (K b : ℕ) (G : Tab N) : CVNet.CVArray (Fin N) K b where
  φ x k B a := Real.sin (fit ((K : ℝ) * b) G (rows x k B) a)
  reads k B B' x x' hB hx := by
    funext a
    have hf : univ.filter (fun p : CVNet.Pt K b => p.1 ≠ k ∧ p ∉ B)
        = univ.filter (fun p : CVNet.Pt K b => p.1 ≠ k ∧ p ∉ B') := by
      ext p
      simp only [mem_filter, mem_univ, true_and]
      exact and_congr_right fun h => not_congr (hB p h)
    simp only [fit_rows]
    rw [← hf]
    congr 2
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    rw [hx p h1 h2]
  meas k B := measurable_of_countable _

/-- Everything the analyst sees: the data and the coins, the `K` fold models, and the `M` further models. The training sets
of the further models, given by multiplicities, are chosen by the rule `plan` from the data and the coins. -/
noncomputable def seen {𝒰 : Type*} {M : ℕ} (G : Tab N) (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ)
    (q : (CVNet.Pt K b → Fin N) × 𝒰) :
    ((CVNet.Pt K b → Fin N) × 𝒰) × (Fin K → Fin N → ℝ) × (Fin M → Fin N → ℝ) :=
  (q, fun k => fit ((K : ℝ) * b) G (rows q.1 k ∅), fun s => fit ((K : ℝ) * b) G (plan q s))

/-! ### A random table -/

/-- The table built from independent standard normal numbers: the entries `(a, c)` and `(c, a)` have correlation `ρ`. -/
noncomputable def tab (ρ : ℝ) (γ : Fin N → (Fin N ⊕ Fin N) → ℝ) : Tab N := fun a c =>
  √(1 - ρ) * γ a (.inl c) + √(ρ / 2) * (γ a (.inr c) + γ c (.inr a))

theorem measurable_tab (ρ : ℝ) : Measurable (tab (N := N) ρ) := by unfold tab; fun_prop

/-- The law of the table. -/
noncomputable def tabLaw (N : ℕ) (ρ : ℝ) : Measure (Tab N) := (gaussCoord (Fin N) (Fin N ⊕ Fin N)).map (tab ρ)

instance (ρ : ℝ) : IsProbabilityMeasure (tabLaw N ρ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_tab ρ).aemeasurable).2 inferInstance

/-- The coefficients of the entry `(a, c)`. -/
noncomputable def coef (ρ : ℝ) (a c : Fin N) : Fin N → (Fin N ⊕ Fin N) → ℝ :=
  √(1 - ρ) • unitVec a (.inl c) + √(ρ / 2) • (unitVec a (.inr c) + unitVec c (.inr a))

theorem tab_eq_lin (ρ : ℝ) (γ : Fin N → (Fin N ⊕ Fin N) → ℝ) (a c : Fin N) : tab ρ γ a c = lin (coef ρ a c) γ := by
  simp only [tab, coef, lin_add, lin_smul, lin_unitVec]

/-- The covariance of two entries of the table. -/
theorem ip_coef {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (a c a' c' : Fin N) :
    ip (coef ρ a c) (coef ρ a' c')
      = (if a = a' ∧ c = c' then 1 else 0) + ρ * (if a = c' ∧ c = a' then 1 else 0) := by
  have e1 : √(1 - ρ) * √(1 - ρ) = 1 - ρ := Real.mul_self_sqrt (by linarith)
  have e2 : √(ρ / 2) * √(ρ / 2) = ρ / 2 := Real.mul_self_sqrt (by linarith)
  have u : ∀ (i j : Fin N) (s t : Fin N ⊕ Fin N), ip (unitVec i s) (unitVec j t) = if i = j ∧ s = t then 1 else 0 := by
    intro i j s t
    rw [ip_unitVec_left]; rfl
  simp only [coef, ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, u]
  simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, ite_false, mul_zero, add_zero, zero_add]
  have c1 : (c = c' ∧ a = a') ↔ (a = a' ∧ c = c') := and_comm
  have c2 : (c = a' ∧ a = c') ↔ (a = c' ∧ c = a') := and_comm
  simp only [c1, c2]
  generalize (if a = a' ∧ c = c' then (1 : ℝ) else 0) = p
  generalize (if a = c' ∧ c = a' then (1 : ℝ) else 0) = q
  linear_combination p * e1 + (2 * p + 2 * q) * e2

/-! ### Values of the two parts of the variance for the random table -/

/-- The share of the sample used for training, `(K - 1) / K`. -/
noncomputable def share (K : ℕ) : ℝ := ((K : ℝ) - 1) / K

/-- The variance of the loss of one model. -/
noncomputable def dBar (K : ℕ) : ℝ := (1 - Real.exp (-(2 * share K))) / 2

/-- The covariance part of the variance at correlation `ρ`. -/
noncomputable def cBar (K b : ℕ) (ρ : ℝ) : ℝ :=
  ((K : ℝ) - 1) * b * (Real.exp (-share K) * Real.sinh (ρ / ((K : ℝ) * b)))

/-! ### Bounds on the deletion differences -/

/-- The bounds on the deletion differences at the sample `x`, for every set `B` of removed rows. -/
structure Tidy (G : Tab N) (ℓ : ℝ) (x : CVNet.Pt K b → Fin N) : Prop where
  entry : ∀ (p j : CVNet.Pt K b) (B : Finset (CVNet.Pt K b)), p.1 ≠ j.1 →
    |(look K b G).loss x p B - (look K b G).loss x p (insert j B)| ≤ ℓ / √((K : ℝ) * b)
  first : ∀ (k : Fin K) (B : Finset (CVNet.Pt K b)) (c : CVNet.Pt K b → ℝ),
    ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k),
        c r * ((look K b G).loss x (k, i) B - (look K b G).loss x (k, i) (insert r B))) ^ 2
      ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k), c r ^ 2
  second : ∀ (k : Fin K) (B : Finset (CVNet.Pt K b)) (c : CVNet.Pt K b → ℝ),
    ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : CVNet.Pt K b => q.1 ≠ k),
        (∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k ∧ r ≠ q), c r *
          ((look K b G).loss x (k, i) B - (look K b G).loss x (k, i) (insert q B)
            - (look K b G).loss x (k, i) (insert r B) + (look K b G).loss x (k, i) (insert r (insert q B)))) ^ 2
      ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : CVNet.Pt K b => r.1 ≠ k), c r ^ 2

end BlindFit
