import OneFit.Base
/-! # The product of the two first-order tables against the form of a pair of folds

The averages over the random group produce the product of the first-order table of fold `k` with the first-order table of the
centred losses of fold `q`. This file compares the product with the form of the pair used by the variance estimate. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb pairForm)

namespace OneFit
namespace BlkA

universe u

/-- The bounds of a tame set function may be increased. -/
theorem tame_mono {b m : ℕ} {Φ : Finset (Fin b) → Fin b → ℝ} {A₀ ℓ ℓ' : ℝ} (T : Tame Φ A₀ ℓ m) (h0 : 0 ≤ ℓ) (h : ℓ ≤ ℓ') :
    Tame Φ A₀ ℓ' m where
  bdd := T.bdd
  entry := fun B hB j i => (T.entry B hB j i).trans (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _))
  first := fun B hB c => (T.first B hB c).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  second := fun B hB c => (T.second B hB c).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The product of the two first-order tables. -/
noncomputable def tilt {b : ℕ} (φ Ψ : Finset (Fin b) → Fin b → ℝ) : ℝ := ∑ j, ∑ i, d1 φ ∅ j i * d1 Ψ ∅ i j

/-- If the rows of the table of `Ψ` differ from those of `χ` by constants, these constants have a small sum of squares. -/
theorem sum_shift_sq_le {b h : ℕ} {A₀ A₂ ℓ : ℝ} {χ Ψ : Finset (Fin b) → Fin b → ℝ} (hb : 0 < b)
    (Tχ : Tame χ A₀ ℓ (2 * h)) (TΨ : Tame Ψ A₂ (3 * ℓ) (2 * h)) {ν : Fin b → ℝ}
    (hν : ∀ i j, d1 Ψ ∅ i j = d1 χ ∅ i j - ν i) : ∑ i, ν i ^ 2 ≤ 20 * ℓ ^ 2 / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set N : ℝ := ∑ i, ν i ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := Tχ.first ∅ (by simp) ν
  have h2 := TΨ.first ∅ (by simp) ν
  have e : ∀ j : Fin b, N = (∑ r, ν r * d1 χ ∅ r j) - ∑ r, ν r * d1 Ψ ∅ r j := fun j => by
    rw [← Finset.sum_sub_distrib, hN]
    exact Finset.sum_congr rfl fun r _ => by rw [hν r j]; ring
  have h3 : ∀ j : Fin b, N ^ 2 ≤ 2 * (∑ r, ν r * d1 χ ∅ r j) ^ 2 + 2 * (∑ r, ν r * d1 Ψ ∅ r j) ^ 2 := fun j => by
    rw [e j]; nlinarith [sq_nonneg ((∑ r, ν r * d1 χ ∅ r j) + ∑ r, ν r * d1 Ψ ∅ r j)]
  have h4 : (b : ℝ) * N ^ 2 ≤ 20 * ℓ ^ 2 * N := by
    have h5 := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin b))) => h3 j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at h5
    nlinarith
  rw [le_div_iff₀ hb']
  rcases hN0.eq_or_lt with h5 | h5
  · rw [← h5, zero_mul]; positivity
  · refine le_of_mul_le_mul_right ?_ h5
    calc N * b * N = b * N ^ 2 := by ring
      _ ≤ _ := h4

/-- **The product of the two tables is the form of the pair**, up to an error of order `ℓ² / b`. -/
theorem tilt_sub_pairForm_le {K b h : ℕ} {A₀ A₂ ℓ : ℝ} {φ χ Ψ : Finset (Fin b) → Fin b → ℝ} (hK : 1 ≤ K) (hb : 0 < b)
    (Tφ : Tame φ A₀ ℓ (2 * h)) (Tχ : Tame χ A₀ ℓ (2 * h)) (TΨ : Tame Ψ A₂ (3 * ℓ) (2 * h)) {ν : Fin b → ℝ}
    (hν : ∀ i j, d1 Ψ ∅ i j = d1 χ ∅ i j - ν i) :
    |((K : ℝ) - 1) / b * tilt φ Ψ - pairForm K φ χ| ≤ 6 * ((K : ℝ) - 1) * ℓ ^ 2 / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  set X : Fin b → ℝ := fun j => (∑ s, d1 φ ∅ j s) / b with hX
  set R : Fin b → ℝ := fun j => ∑ r, d1 χ ∅ r j with hR
  set O : Fin b → ℝ := fun i => ∑ j, d1 φ ∅ j i with hO
  set S : ℝ := ∑ r, ∑ j, d1 χ ∅ r j * d1 φ ∅ j r with hS
  have e1 : tilt φ Ψ = S - ∑ i, ν i * O i := by
    unfold tilt
    simp only [hν, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hO, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have e2 : pairForm K φ χ = ((K : ℝ) - 1) / b * (S - ∑ j, X j * R j) := by
    unfold pairForm
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hX2 : ∑ j, X j ^ 2 ≤ ℓ ^ 2 / b := by
    have h := EchoFit.transpose_le (M := fun i r => d1 φ ∅ r i) (L := ℓ) (fun c => Tφ.first ∅ (by simp) c) (fun _ => 1 / (b : ℝ))
    have e : ∀ r, ∑ s, 1 / (b : ℝ) * d1 φ ∅ r s = X r := fun r => by
      rw [← Finset.mul_sum, hX]; ring
    simp only [e] at h
    refine h.trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hR2 : ∑ j, R j ^ 2 ≤ ℓ ^ 2 * b := by simpa [hR] using Tχ.first ∅ (by simp) (fun _ => 1)
  have hO2 : ∑ i, O i ^ 2 ≤ ℓ ^ 2 * b := by simpa [hO] using Tφ.first ∅ (by simp) (fun _ => 1)
  have hν2 := sum_shift_sq_le hb Tχ TΨ hν
  have a1 : |∑ j, X j * R j| ≤ ℓ ^ 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    calc (∑ j, X j ^ 2) * ∑ j, R j ^ 2 ≤ ℓ ^ 2 / b * (ℓ ^ 2 * b) :=
          mul_le_mul hX2 hR2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  have a2 : |∑ i, ν i * O i| ≤ 5 * ℓ ^ 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    calc (∑ j, ν j ^ 2) * ∑ j, O j ^ 2 ≤ 20 * ℓ ^ 2 / b * (ℓ ^ 2 * b) :=
          mul_le_mul hν2 hO2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 20 * (ℓ ^ 2) ^ 2 := by field_simp
      _ ≤ _ := by nlinarith [sq_nonneg (ℓ ^ 2)]
  have e3 : ((K : ℝ) - 1) / b * tilt φ Ψ - pairForm K φ χ
      = ((K : ℝ) - 1) / b * ((∑ j, X j * R j) - ∑ i, ν i * O i) := by rw [e1, e2]; ring
  rw [e3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((K : ℝ) - 1) / b)]
  calc ((K : ℝ) - 1) / b * |(∑ j, X j * R j) - ∑ i, ν i * O i| ≤ ((K : ℝ) - 1) / b * (6 * ℓ ^ 2) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (by positivity)
    _ = _ := by ring

section Learner
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b)

/-- The centred losses are the losses minus the risk of the same model. -/
theorem crossJ_eq (P : Measure Z) (x : CVNet.Pt K b → Z) (q k : Fin K) (D : Finset (Fin b)) (j : Fin b) :
    crossJ A P x q k D j = cross A x q k D j - A.risk P x q (D.map (emb k)) := rfl

/-- The tables of the losses and of the centred losses differ by the change of the risk. -/
theorem d1_crossJ (P : Measure Z) (x : CVNet.Pt K b → Z) (q k : Fin K) (i j : Fin b) :
    d1 (crossJ A P x q k) ∅ i j = d1 (cross A x q k) ∅ i j
      - (A.risk P x q ((∅ : Finset (Fin b)).map (emb k)) - A.risk P x q ((insert i (∅ : Finset (Fin b))).map (emb k))) := by
  unfold d1
  rw [crossJ_eq, crossJ_eq]
  ring

/-- The selection probabilities in terms of the losses of fold `k`. -/
theorem incls_eq (s M : ℝ) (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) :
    incls A s M h k x = fun i => base s b h + slope s M b h * cross A x k q ∅ i := by
  funext i
  rw [EchoFit.cross_empty]; rfl

/-- The same for the probabilities that do not depend on the held-out point `j`. -/
theorem inclsOff_eq (s M : ℝ) (h : ℕ) (k q : Fin K) (x : CVNet.Pt K b → Z) (j : Fin b) :
    inclsOff A s M h k q x j = fun i => base s b h + slope s M b h * cross A x k q {j} i := rfl

end Learner

/-- The error of the reading for one group, split into six parts. -/
theorem split_le {Γ W EW M₁ Q₁ pf c ct : ℝ} (hΓ : 0 ≤ Γ) :
    |-Γ * (W - ct) - c| ≤ Γ * |W - EW| + Γ * |M₁| + |-Γ * (EW - M₁) - Q₁| + |Q₁ - pf| + |pf - c| + Γ * |ct| := by
  have e : -Γ * (W - ct) - c = -(Γ * (W - EW)) + -(Γ * M₁) + (-Γ * (EW - M₁) - Q₁) + (Q₁ - pf) + (pf - c) + Γ * ct := by ring
  have a1 : |-(Γ * (W - EW))| = Γ * |W - EW| := by rw [abs_neg, abs_mul, abs_of_nonneg hΓ]
  have a2 : |-(Γ * M₁)| = Γ * |M₁| := by rw [abs_neg, abs_mul, abs_of_nonneg hΓ]
  have a3 : |Γ * ct| = Γ * |ct| := by rw [abs_mul, abs_of_nonneg hΓ]
  rw [e, ← a1, ← a2, ← a3]
  exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans
    (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)) _)) _)

end BlkA
end OneFit
