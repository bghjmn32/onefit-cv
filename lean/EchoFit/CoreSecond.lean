import EchoFit.Core
/-! # Average over the second group, for every first group -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

section
variable {b h K : ℕ} {ℓ A₀ : ℝ}

/-- Average over the second group, for every first group. -/
theorem second_avg_le (hK : 1 ≤ K) (hT : BlockTail A₁) (hV : BlockMove) (S : Scale A₁ b h ℓ)
    {φ χ : Finset (Fin b) → Fin b → ℝ} (Tφ : Tame φ A₀ ℓ (2 * h)) (Tχ : Tame χ A₀ ℓ (2 * h)) {τ hi CS : ℝ} (hCS : 0 ≤ CS)
    (hτ0 : 0 < τ) (hτ : τ ≤ hi * √((h : ℝ) / b)) {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (G : Finset (Fin b))
    (hvar : G.card ≤ 2 * h → (∀ r, |lin h φ G r| ≤ 16 * ℓ ^ 2 * √((h : ℝ) / b)) →
      Ex (prob h (wgt τ ω (resp φ G))) (fun H => ((∑ j, dev ((h : ℝ) / b) G j * (χ ∅ j - χ H j)) / cap h (wgt τ ω (resp φ G))
          - Ex (prob h (wgt τ ω (resp φ G))) (fun H' => ∑ j, dev ((h : ℝ) / b) G j * (χ ∅ j - χ H' j))
            / cap h (wgt τ ω (resp φ G))) ^ 2) ≤ CS * ℓ ^ 8 * (h + h * √(∑ r, zeta h φ G r ^ 2))) :
    Ex (prob h (wgt τ ω (resp φ G))) (fun H => |reading K h φ χ τ ω G H - pairForm K φ χ|)
      ≤ ((K : ℝ) - 1) * (bnd h φ χ ℓ τ (√CS) (32 + 96 * (A₁ * (5 + |hi|)) * (3 + 2 * A₀)) ω G
          + bad h ℓ φ G * (48 * A₀ * (4 * A₀ + |hi|) * b + 2 * ℓ ^ 2)) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := S.sqrt_facts
  have hh := S.h_pos; have hb := S.b_pos; have hℓ := S.one_le
  have hA := Tχ.A₀_nonneg S.pos
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hQ := abs_trace_le S.pos Tφ Tχ
  set w := wgt τ ω (resp φ G) with hw
  have hw0 : ∀ r, 0 < w r := fun r => wgt_pos hω hτ0 r
  have p0 : ∀ r, 0 ≤ prob h w r := prob_nonneg fun r => (hw0 r).le
  have p1 : ∀ r, prob h w r ≤ 1 := prob_le_one fun r => (hw0 r).le
  have hbnd := bnd_nonneg (h := h) (ℓ := ℓ) φ χ (τ := τ) (Real.sqrt_nonneg CS)
    (by positivity : (0 : ℝ) ≤ 32 + 96 * (A₁ * (5 + |hi|)) * (3 + 2 * A₀)) ω G
  rcases good_or_bad (h := h) (ℓ := ℓ) φ G with ⟨g1, g2, g3⟩ | hbad
  swap
  · have h1 : ∀ H, |reading K h φ χ τ ω G H - pairForm K φ χ|
        ≤ ((K : ℝ) - 1) * (48 * A₀ * (4 * A₀ + |hi|) * b + 2 * ℓ ^ 2) := by
      intro H
      have h2 := abs_reading_le S hK hω Tφ Tχ G H hτ0 hτ
      have h3 : |pairForm K φ χ| ≤ ((K : ℝ) - 1) * (2 * ℓ ^ 2) := by
        rw [pairForm_eq, abs_mul, abs_of_nonneg hK']; exact mul_le_mul_of_nonneg_left hQ hK'
      exact (abs_sub _ _).trans ((add_le_add h2 h3).trans (le_of_eq (by ring)))
    refine (Ex_mono p0 p1 h1).trans ?_
    rw [Ex_const]
    refine mul_le_mul_of_nonneg_left ?_ hK'
    have h4 : 0 ≤ 48 * A₀ * (4 * A₀ + |hi|) * b + 2 * ℓ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hbad h4
    linarith
  have hN1 : (h : ℝ) ≤ 4 * G.card := by exact_mod_cast g2
  have hN2 : (G.card : ℝ) ≤ 2 * h := by exact_mod_cast g1
  have hv := hvar g1 g3
  set c := cap h w with hc
  have hc0 : 0 < c := cap_pos S.pos S.h_pos' hw0
  have hcinv : 1 / c ≤ 3 * (A₁ * (5 + |hi|)) * ℓ * (√(b : ℝ) / √(h : ℝ)) :=
    inv_cap_good S hω (sum_resp_sq_le S.pos S.ℓ_pos.le hV Tφ g1) hτ0 hτ
  set a := dev ((h : ℝ) / b) G with ha
  set EA := Ex (prob h w) (fun H' => ∑ j, a j * (χ ∅ j - χ H' j)) / c with hEA
  set Q := (∑ r, ∑ j, d1 χ ∅ r j * XT φ r j) / b with hQd
  set z := √(∑ r, zeta h φ G r ^ 2) with hz
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  set E1 := |(∑ r, resp φ G r * ∑ j, a j * d1 χ ∅ r j) / ((h : ℝ) * (1 - (h : ℝ) / b)) - Q|
  set E2 := |(∑ r, psi τ (resp φ G r) * ∑ j, a j * d1 χ ∅ r j) / ((h : ℝ) * (1 - (h : ℝ) / b))|
  set d := |(G.card : ℝ) - h| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  -- pointwise bound
  have hpt : ∀ H, |reading K h φ χ τ ω G H - pairForm K φ χ| ≤ ((K : ℝ) - 1) * (
      (64 / h * |(∑ j, a j * (χ ∅ j - χ H j)) / c - EA|
        + 32 / h * (1 / c) * (d / b) * |∑ j, (χ ∅ j - χ H j)|)
      + (64 / h * |meanErr h φ χ τ ω G| + 16 * E1 + 16 * E2 + (16 * d / h + 2 / b) * (2 * ℓ ^ 2))) := by
    intro H
    refine (reading_sub_le S hK hω hN1 hN2 H hc hc0).trans (mul_le_mul_of_nonneg_left ?_ hK')
    have h1 := centred_sub_le (χ := χ) S hω G H (Q := Q) hc rfl
    have h2 : (16 * d / h + 2 / b) * |Q| ≤ (16 * d / h + 2 / b) * (2 * ℓ ^ 2) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    have h3 : (64 : ℝ) / h = 16 * (4 / h) := by ring
    rw [h3]
    linarith
  -- the two averages
  have n1 : Ex (prob h w) (fun H => |(∑ j, a j * (χ ∅ j - χ H j)) / c - EA|) ≤ √CS * ℓ ^ 4 * √(h : ℝ) * (1 + z) := by
    refine (Ex_abs_le_sqrt p0 p1 _).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    refine hv.trans ?_
    have e : (√CS * ℓ ^ 4 * √(h : ℝ) * (1 + z)) ^ 2 = CS * ℓ ^ 8 * h * (1 + z) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCS, s3]; ring
    rw [e]
    have h1 : 0 ≤ CS * ℓ ^ 8 * h := by positivity
    calc CS * ℓ ^ 8 * (h + h * z) = CS * ℓ ^ 8 * h * (1 + z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) h1
  have n2 := Ex_total_le hT hV S Tχ p0 p1 (sum_prob_le fun r => (hw0 r).le)
  refine (Ex_mono p0 p1 hpt).trans ?_
  rw [Ex_const_mul, Ex_add, Ex_const, Ex_add, Ex_const_mul, Ex_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hK'
  have m1 : 64 / h * Ex (prob h w) (fun H => |(∑ j, a j * (χ ∅ j - χ H j)) / c - EA|)
      ≤ 64 / h * (√CS * ℓ ^ 4 * √(h : ℝ) * (1 + z)) := mul_le_mul_of_nonneg_left n1 (by positivity)
  have m2 : 32 / h * (1 / c) * (d / b) * Ex (prob h w) (fun H => |∑ j, (χ ∅ j - χ H j)|)
      ≤ 96 * (A₁ * (5 + |hi|)) * (3 + 2 * A₀) * ℓ ^ 2 / h * d := by
    have hci : 0 ≤ 1 / c := by positivity
    have hE0 : 0 ≤ Ex (prob h w) (fun H => |∑ j, (χ ∅ j - χ H j)|) := Ex_nonneg p0 p1 fun H => abs_nonneg _
    calc _ ≤ 32 / h * (3 * (A₁ * (5 + |hi|)) * ℓ * (√(b : ℝ) / √(h : ℝ))) * (d / b) * ((3 + 2 * A₀) * ℓ * (√(b : ℝ) * √(h : ℝ))) := by
          gcongr
      _ = 96 * (A₁ * (5 + |hi|)) * (3 + 2 * A₀) * ℓ ^ 2 / h * d * (√(b : ℝ) ^ 2 / b) * (√(h : ℝ) / √(h : ℝ)) := by ring
      _ = _ := by rw [s4, div_self hb.ne', div_self (by positivity : √(h : ℝ) ≠ 0), mul_one, mul_one]
  have hb0 : 0 ≤ bad h ℓ φ G * (48 * A₀ * (4 * A₀ + |hi|) * b + 2 * ℓ ^ 2) := mul_nonneg (bad_nonneg φ G) (by positivity)
  have e5 : bnd h φ χ ℓ τ (√CS) (32 + 96 * (A₁ * (5 + |hi|)) * (3 + 2 * A₀)) ω G
      = 64 / h * (√CS * ℓ ^ 4 * √(h : ℝ) * (1 + z)) + 64 / h * |meanErr h φ χ τ ω G| + 16 * E1 + 16 * E2
        + ((32 + 96 * (A₁ * (5 + |hi|)) * (3 + 2 * A₀)) * ℓ ^ 2 / h * d + 4 * ℓ ^ 2 / b) := by
    unfold bnd; simp only [g1, ite_true, E1, E2, ha, hz, hd, hQd]
  rw [e5]
  have e6 : (16 * d / h + 2 / b) * (2 * ℓ ^ 2) = 32 * ℓ ^ 2 / h * d + 4 * ℓ ^ 2 / b := by ring
  have e7 : (32 + 96 * (A₁ * (5 + |hi|)) * (3 + 2 * A₀)) * ℓ ^ 2 / h * d
      = 32 * ℓ ^ 2 / h * d + 96 * (A₁ * (5 + |hi|)) * (3 + 2 * A₀) * ℓ ^ 2 / h * d := by ring
  rw [e6, e7]
  linarith

end

end EchoFit
