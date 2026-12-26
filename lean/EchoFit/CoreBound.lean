import EchoFit.CoreAlg
/-! # Average over the second group, for a fixed first group -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

variable {b h K : ℕ} {ℓ A₀ τ ω : ℝ} {φ χ : Finset (Fin b) → Fin b → ℝ}

theorem Scale.sqrt_facts (S : Scale A₁ b h ℓ) :
    1 ≤ √(h : ℝ) ∧ 1 ≤ √(b : ℝ) ∧ √(h : ℝ) ^ 2 = h ∧ √(b : ℝ) ^ 2 = b ∧ (h : ℝ) ≤ A₁ * √(b : ℝ) :=
  ⟨Real.one_le_sqrt.mpr (by linarith [S.h_ge]), Real.one_le_sqrt.mpr (by linarith [S.b_ge]),
    Real.sq_sqrt S.h_pos.le, Real.sq_sqrt S.b_pos.le, by
      have h1 := S.one_le_range; have h2 := S.b_pos
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt h2.le]
      refine S.small.trans (mul_le_mul_of_nonneg_right ?_ h2.le)
      nlinarith⟩

/-- The group size is at most `theta A₁ √b`. -/
theorem Scale.h_le_theta (S : Scale A₁ b h ℓ) : (h : ℝ) ≤ theta * (A₁ * √(b : ℝ)) := by
  have h1 := S.one_le_range; have h2 := S.b_pos
  refine le_of_sq_le_sq ?_ (mul_nonneg theta_pos.le (by positivity))
  rw [mul_pow, mul_pow, Real.sq_sqrt h2.le]
  calc (h : ℝ) ^ 2 ≤ A₁ * (theta ^ 2 * b) := S.small_theta
    _ ≤ (A₁ : ℝ) ^ 2 * (theta ^ 2 * b) := mul_le_mul_of_nonneg_right (le_self_pow₀ h1 two_ne_zero) (by positivity)
    _ = _ := by ring

omit [Tuning] in
theorem Tame.A₀_nonneg (hb : 0 < b) {m : ℕ} (T : Tame χ A₀ ℓ m) : 0 ≤ A₀ := (abs_nonneg _).trans (T.bdd ∅ ⟨0, hb⟩)

/-- Upper bound for the reciprocal scale factor when the response has the typical size. -/
theorem inv_cap_good (S : Scale A₁ b h ℓ) (hω : ω = 1 ∨ ω = -1) {u : Fin b → ℝ} (hu : ∑ r, u r ^ 2 ≤ 8 * ℓ ^ 2 * h) {hi : ℝ}
    (hτ0 : 0 < τ) (hτ : τ ≤ hi * √((h : ℝ) / b)) :
    1 / cap h (wgt τ ω u) ≤ 3 * (A₁ * (5 + |hi|)) * ℓ * (√(b : ℝ) / √(h : ℝ)) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := S.sqrt_facts
  have hℓ := S.one_le; have hh := S.h_pos; have hb := S.b_pos
  set w := wgt τ ω u with hw
  have hw0 : ∀ r, 0 < w r := fun r => wgt_pos hω hτ0 r
  set W : ℝ := (5 + |hi|) * ℓ * √(h : ℝ) with hWd
  have hW0 : 0 ≤ W := by positivity
  have ht2 : b * τ ^ 2 ≤ hi ^ 2 * h := by
    have h1 := pow_le_pow_left₀ hτ0.le hτ 2
    rw [mul_pow, Real.sq_sqrt S.ratio_nonneg] at h1
    calc b * τ ^ 2 ≤ b * (hi ^ 2 * ((h : ℝ) / b)) := mul_le_mul_of_nonneg_left h1 hb.le
      _ = _ := by field_simp
  have hsum : ∑ r, w r ^ 2 ≤ W ^ 2 := by
    have h1 : ∀ r, w r ^ 2 ≤ 2 * u r ^ 2 + τ ^ 2 / 2 := fun r => by
      have h2 := pow_le_pow_left₀ (hw0 r).le (wgt_le (u := u) hω hτ0.le r) 2
      nlinarith [sq_abs (u r), sq_nonneg (|u r| - τ / 2)]
    refine (Finset.sum_le_sum fun r _ => h1 r).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : W ^ 2 = (5 + |hi|) ^ 2 * ℓ ^ 2 * h := by rw [hWd, mul_pow, mul_pow, s3]
    rw [h3]
    have h4 : hi ^ 2 * h ≤ hi ^ 2 * (ℓ ^ 2 * h) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [one_le_pow₀ (n := 2) hℓ]
    have h5 : 0 ≤ ℓ ^ 2 * h := by positivity
    have h6 : 0 ≤ |hi| * (ℓ ^ 2 * h) := by positivity
    calc 2 * ∑ r, u r ^ 2 + b * (τ ^ 2 / 2) ≤ 2 * (8 * ℓ ^ 2 * h) + hi ^ 2 * h / 2 := by linarith
      _ ≤ 16 * (ℓ ^ 2 * h) + hi ^ 2 * (ℓ ^ 2 * h) := by linarith [mul_nonneg (sq_nonneg hi) h5, mul_nonneg (sq_nonneg hi) hh.le]
      _ ≤ (25 + 10 * |hi| + |hi| ^ 2) * (ℓ ^ 2 * h) := by rw [sq_abs]; linarith
      _ = _ := by ring
  have h1 : ∑ r, w r ≤ √(b : ℝ) * W := by
    have h2 := sq_sum_le_card_mul_sum_sq (s := univ) (f := w)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, s4]
    exact h2.trans (mul_le_mul_of_nonneg_left hsum hb.le)
  have h2 : (⨆ r, w r) ≤ W := by
    have : Nonempty (Fin b) := ⟨⟨0, S.pos⟩⟩
    refine ciSup_le fun r => le_of_sq_le_sq ?_ hW0
    exact (Finset.single_le_sum (f := fun r => w r ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ r)).trans hsum
  refine (inv_cap_le S.pos S.h_pos' hw0).trans ?_
  have h3 : (∑ r, w r) / h ≤ (5 + |hi|) * ℓ * (√(b : ℝ) / √(h : ℝ)) := by
    rw [div_le_iff₀ hh]
    refine h1.trans (le_of_eq ?_)
    have e : (h : ℝ) / √(h : ℝ) = √(h : ℝ) := Real.div_sqrt
    rw [hWd]
    calc _ = (5 + |hi|) * ℓ * √(b : ℝ) * √(h : ℝ) := by ring
      _ = (5 + |hi|) * ℓ * √(b : ℝ) * ((h : ℝ) / √(h : ℝ)) := by rw [e]
      _ = _ := by ring
  have h4 : W / theta ≤ A₁ * ((5 + |hi|) * ℓ * (√(b : ℝ) / √(h : ℝ))) := by
    have e : (A₁ : ℝ) * ((5 + |hi|) * ℓ * (√(b : ℝ) / √(h : ℝ))) * theta
        = (5 + |hi|) * ℓ * (theta * (A₁ * √(b : ℝ)) / √(h : ℝ)) := by ring
    rw [div_le_iff₀ theta_pos, hWd, e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (by positivity), ← sq, s3]; exact S.h_le_theta
  have h5 : (5 + |hi|) * ℓ * (√(b : ℝ) / √(h : ℝ)) ≤ A₁ * ((5 + |hi|) * ℓ * (√(b : ℝ) / √(h : ℝ))) :=
    le_mul_of_one_le_left (by positivity) S.one_le_range
  have e : 3 * (A₁ * (5 + |hi|)) * ℓ * (√(b : ℝ) / √(h : ℝ)) = 3 * (A₁ * ((5 + |hi|) * ℓ * (√(b : ℝ) / √(h : ℝ)))) := by ring
  rw [e]
  have h6 : 0 ≤ (5 + |hi|) * ℓ * (√(b : ℝ) / √(h : ℝ)) := by positivity
  have h7 := div_le_div_of_nonneg_right h2 theta_pos.le
  linarith

/-- Upper bound for the reciprocal scale factor without conditions on the first group. -/
theorem inv_cap_crude (S : Scale A₁ b h ℓ) (hω : ω = 1 ∨ ω = -1) (T : Tame φ A₀ ℓ (2 * h)) (G : Finset (Fin b)) {hi : ℝ}
    (hτ0 : 0 < τ) (hτ : τ ≤ hi * √((h : ℝ) / b)) :
    1 / cap h (wgt τ ω (resp φ G)) ≤ 3 * (4 * A₀ + |hi|) * b := by
  have hh := S.h_ge; have hb := S.b_ge
  set w := wgt τ ω (resp φ G) with hw
  set M := 4 * A₀ + |hi| with hM
  have hA := T.A₀_nonneg S.pos
  have hM0 : 0 ≤ M := by positivity
  have hw0 : ∀ r, 0 < w r := fun r => wgt_pos hω hτ0 r
  have ht : τ ≤ |hi| := by
    have h1 : √((h : ℝ) / b) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using S.ratio_le_one⟩
    refine hτ.trans ((mul_le_mul_of_nonneg_right (le_abs_self hi) (Real.sqrt_nonneg _)).trans ?_)
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have h1 : ∀ r, w r ≤ M := fun r => by
    have h2 := wgt_le (u := resp φ G) hω hτ0.le r
    have h3 := abs_resp_le S.pos T G r
    simp only [hM]; rw [hw]; linarith
  have : Nonempty (Fin b) := ⟨⟨0, S.pos⟩⟩
  have h2 : (⨆ r, w r) ≤ M := ciSup_le h1
  have h3 : ∑ r, w r ≤ b * M := by
    refine (Finset.sum_le_sum fun r _ => h1 r).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (inv_cap_le S.pos S.h_pos' hw0).trans ?_
  have h4 : (∑ r, w r) / h ≤ b * M := by
    rw [div_le_iff₀ S.h_pos]
    refine h3.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have h5 : M / theta ≤ b * M := by
    rw [div_le_iff₀ theta_pos]
    calc M ≤ theta * b * M := le_mul_of_one_le_left hM0 (by linarith [S.few_theta])
      _ = _ := by ring
  have h6 := div_le_div_of_nonneg_right h2 theta_pos.le
  have h7 : 0 ≤ (b : ℝ) * M := by positivity
  linarith

/-- The total change of the losses of the second fold after the second group has been removed. -/
theorem Ex_total_le (hT : BlockTail A₁) (hV : BlockMove) (S : Scale A₁ b h ℓ) (Tχ : Tame χ A₀ ℓ (2 * h)) {p : Fin b → ℝ}
    (h0 : ∀ r, 0 ≤ p r) (h1 : ∀ r, p r ≤ 1) (hs : ∑ r, p r ≤ h) :
    Ex p (fun H => |∑ j, (χ ∅ j - χ H j)|) ≤ (3 + 2 * A₀) * ℓ * (√(b : ℝ) * √(h : ℝ)) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := S.sqrt_facts
  have hℓ := S.one_le; have hb := S.b_ge
  have hA := Tχ.A₀_nonneg S.pos
  have hpt : ∀ H : Finset (Fin b), |∑ j, (χ ∅ j - χ H j)|
      ≤ 3 * ℓ * (√(b : ℝ) * √(h : ℝ)) + 2 * A₀ * b * (if 2 * h < H.card then 1 else 0) := by
    intro H
    by_cases hH : 2 * h < H.card
    · simp only [hH, ite_true, mul_one]
      have h2 : |∑ j, (χ ∅ j - χ H j)| ≤ 2 * A₀ * b := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
          (abs_sub _ _).trans (add_le_add (Tχ.bdd ∅ j) (Tχ.bdd H j))).trans (le_of_eq ?_))
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have : 0 ≤ 3 * ℓ * (√(b : ℝ) * √(h : ℝ)) := by positivity
      linarith
    · simp only [hH, ite_false, mul_zero, add_zero]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h2 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => χ ∅ j - χ H j)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      have h3 := hV b (2 * h) A₀ ℓ (by linarith) χ Tχ H (not_lt.mp hH)
      have h4 : (H.card : ℝ) ≤ 2 * h := by exact_mod_cast not_lt.mp hH
      have h5 : ∑ j, (χ ∅ j - χ H j) ^ 2 ≤ 8 * ℓ ^ 2 * h := by
        refine h3.trans ?_
        nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 * ℓ ^ 2)]
      have h6 := h2.trans (mul_le_mul_of_nonneg_left h5 S.b_pos.le)
      refine h6.trans ?_
      have : (3 * ℓ * (√(b : ℝ) * √(h : ℝ))) ^ 2 = 9 * ℓ ^ 2 * (√(b : ℝ) ^ 2 * √(h : ℝ) ^ 2) := by ring
      rw [this, s3, s4]
      have : 0 ≤ ℓ ^ 2 * (b * h) := by have := S.h_pos; positivity
      nlinarith
  refine (Ex_mono h0 h1 hpt).trans ?_
  rw [Ex_add, Ex_const, Ex_const_mul]
  have h2 := ((hT b h ℓ S).1 p h0 h1 hs)
  have h3 : 2 * A₀ * b * Ex p (fun H => if 2 * h < H.card then 1 else 0) ≤ 2 * A₀ * (ℓ * (√(b : ℝ) * √(h : ℝ))) := by
    have h4 : (b : ℝ) * (1 / (b : ℝ) ^ 9) ≤ 1 := by
      rw [mul_one_div, div_le_one (by have := S.b_pos; positivity)]
      exact le_self_pow₀ (by linarith) (by norm_num)
    have h5 : (1 : ℝ) ≤ ℓ * (√(b : ℝ) * √(h : ℝ)) := one_le_mul_of_one_le_of_one_le hℓ (one_le_mul_of_one_le_of_one_le s2 s1)
    calc _ ≤ 2 * A₀ * b * (1 / (b : ℝ) ^ 9) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * A₀ * (b * (1 / (b : ℝ) ^ 9)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
  calc _ ≤ 3 * ℓ * (√(b : ℝ) * √(h : ℝ)) + 2 * A₀ * (ℓ * (√(b : ℝ) * √(h : ℝ))) := by linarith
    _ = _ := by ring

/-- Sizes of the centred indicators of a group of at most `2h` points. -/
theorem dev_sizes (S : Scale A₁ b h ℓ) {G : Finset (Fin b)} (hG : (G.card : ℝ) ≤ 2 * h) :
    ∑ j, dev ((h : ℝ) / b) G j ^ 2 ≤ 3 * h ∧ ∑ j, |dev ((h : ℝ) / b) G j| ≤ 3 * h := by
  have hr0 := S.ratio_nonneg; have hr1 := S.ratio_le_one; have hb := S.b_pos; have hh := S.h_pos
  have e : (b : ℝ) * ((h : ℝ) / b) = h := by field_simp
  constructor
  · rw [sum_dev_sq, Fintype.card_fin]
    have hN : (0 : ℝ) ≤ G.card := Nat.cast_nonneg _
    have h1 : (G.card : ℝ) * (1 - (h : ℝ) / b) ^ 2 ≤ G.card := mul_le_of_le_one_right hN (pow_le_one₀ (by linarith) (by linarith))
    have h2 : ((b : ℝ) - G.card) * ((h : ℝ) / b) ^ 2 ≤ h := by
      calc ((b : ℝ) - G.card) * ((h : ℝ) / b) ^ 2 ≤ b * ((h : ℝ) / b) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = h * ((h : ℝ) / b) := by field_simp
        _ ≤ h := mul_le_of_le_one_right hh.le hr1
    linarith
  · have h1 := sum_abs_dev_le hr0 hr1 G
    rw [Fintype.card_fin, e] at h1
    linarith

/-- Any reading is at most of order `b`. -/
theorem abs_reading_le (S : Scale A₁ b h ℓ) (hK : 1 ≤ K) (hω : ω = 1 ∨ ω = -1) (Tφ : Tame φ A₀ ℓ (2 * h))
    (Tχ : Tame χ A₀ ℓ (2 * h)) (G H : Finset (Fin b)) {hi : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ hi * √((h : ℝ) / b)) :
    |reading K h φ χ τ ω G H| ≤ ((K : ℝ) - 1) * (48 * A₀ * (4 * A₀ + |hi|) * b) := by
  have hb := S.b_ge
  have hA := Tχ.A₀_nonneg S.pos
  have hK' : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hc := cap_pos S.pos S.h_pos' fun r => wgt_pos (u := resp φ G) hω hτ0 r
  have h1 := inv_cap_crude S hω Tφ G hτ0 hτ
  have avg : ∀ G' : Finset (Fin b), |(∑ j ∈ G', (χ ∅ j - χ H j)) / (G'.card : ℝ)| ≤ 2 * A₀ := by
    intro G'
    rcases G'.eq_empty_or_nonempty with h2 | h2
    · subst h2; simp; exact hA
    · have h3 : (0 : ℝ) < G'.card := by exact_mod_cast Finset.card_pos.mpr h2
      rw [abs_div, abs_of_pos h3, div_le_iff₀ h3]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
        (abs_sub _ _).trans (add_le_add (Tχ.bdd ∅ j) (Tχ.bdd H j))).trans (le_of_eq ?_))
      rw [Finset.sum_const, nsmul_eq_mul]; ring
  unfold reading
  by_cases hG : G = ∅ ∨ G = univ
  · simp only [hG, ite_true, abs_zero]; positivity
  · simp only [hG, ite_false]
    have h4 : |(b : ℝ) / ((b : ℝ) - 1)| ≤ 2 := by
      rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_iff₀ (by linarith)]; linarith
    have h5 : |(∑ j ∈ G, (χ ∅ j - χ H j)) / (G.card : ℝ) - (∑ j ∈ Gᶜ, (χ ∅ j - χ H j)) / (Gᶜ.card : ℝ)| ≤ 4 * A₀ :=
      (abs_sub _ _).trans (by linarith [avg G, avg Gᶜ])
    have h6 : |2 * ((K : ℝ) - 1) / cap h (wgt τ ω (resp φ G))| ≤ 2 * ((K : ℝ) - 1) * (3 * (4 * A₀ + |hi|) * b) := by
      rw [abs_of_nonneg (div_nonneg (by linarith) hc.le), div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    rw [abs_mul, abs_mul, abs_sign_mul hω]
    have h7 := mul_le_mul (mul_le_mul h6 h4 (abs_nonneg _) (by positivity)) h5 (abs_nonneg _) (by positivity)
    refine h7.trans (le_of_eq (by ring))

end EchoFit
