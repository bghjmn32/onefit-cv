import EchoFit.CoreBound
/-! # The finite-dimensional core: its statement and the rare events -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

/-- The mean error of the first-order prediction of the second fit is at most `ℓ⁵ h r`. -/
def MeanRate (A₁ : ℕ) (A₀ lo hi : ℝ) (r : ℕ → ℕ → ℝ) : Prop := 0 < lo → ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
  ∀ φ χ : Finset (Fin b) → Fin b → ℝ, Tame φ A₀ ℓ (2 * h) → Tame χ A₀ ℓ (2 * h) →
  ∀ τ : ℝ, lo * √((h : ℝ) / b) ≤ τ → τ ≤ hi * √((h : ℝ) / b) → ∀ ω : ℝ, (ω = 1 ∨ ω = -1) →
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => if G.card ≤ 2 * h then |meanErr h φ χ τ ω G| else 0)
      ≤ C * ℓ ^ 5 * (h * r b h)

/-- The finite core with an arbitrary second rate `r`. -/
def CoreRate (A₁ : ℕ) (K : ℕ) (A₀ lo hi : ℝ) (r : ℕ → ℕ → ℝ) : Prop := 0 < lo → ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
  ∀ φ χ : Finset (Fin b) → Fin b → ℝ, Tame φ A₀ ℓ (2 * h) → Tame χ A₀ ℓ (2 * h) →
  ∀ τ : ℝ, lo * √((h : ℝ) / b) ≤ τ → τ ≤ hi * √((h : ℝ) / b) →
    ExAlg h φ τ (fun ω G H => |reading K h φ χ τ ω G H - pairForm K φ χ|)
      ≤ C * (ℓ ^ 5 * (1 / √(h : ℝ) + r b h))

section
variable {b h K : ℕ} {ℓ A₀ : ℝ}

/-- The event that the first group has an unusual size or an unusually large linear part. -/
noncomputable def bad (h : ℕ) (ℓ : ℝ) (φ : Finset (Fin b) → Fin b → ℝ) (G : Finset (Fin b)) : ℝ :=
  (if 2 * h < G.card then 1 else 0) + (if 4 * G.card < h then 1 else 0)
    + ∑ r, if 16 * ℓ ^ 2 * √((h : ℝ) / b) < |∑ j, XT φ r j * dev ((h : ℝ) / b) G j| then 1 else 0

omit [Tuning] in
theorem bad_nonneg (φ : Finset (Fin b) → Fin b → ℝ) (G : Finset (Fin b)) : 0 ≤ bad h ℓ φ G := by
  unfold bad
  refine add_nonneg (add_nonneg ?_ ?_) (Finset.sum_nonneg fun r _ => ?_) <;> split_ifs <;> norm_num

omit [Tuning] in
theorem good_or_bad (φ : Finset (Fin b) → Fin b → ℝ) (G : Finset (Fin b)) :
    (G.card ≤ 2 * h ∧ h ≤ 4 * G.card ∧ ∀ r, |lin h φ G r| ≤ 16 * ℓ ^ 2 * √((h : ℝ) / b)) ∨ 1 ≤ bad h ℓ φ G := by
  by_cases h1 : 2 * h < G.card
  · right
    unfold bad
    have h2 : (0 : ℝ) ≤ if 4 * G.card < h then 1 else 0 := by split_ifs <;> norm_num
    have h3 : (0 : ℝ) ≤ ∑ r, if 16 * ℓ ^ 2 * √((h : ℝ) / b) < |∑ j, XT φ r j * dev ((h : ℝ) / b) G j| then 1 else 0 :=
      Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num
    simp only [h1, ite_true]; linarith
  by_cases h2 : 4 * G.card < h
  · right
    unfold bad
    have h1' : (0 : ℝ) ≤ if 2 * h < G.card then 1 else 0 := by split_ifs; norm_num
    have h3 : (0 : ℝ) ≤ ∑ r, if 16 * ℓ ^ 2 * √((h : ℝ) / b) < |∑ j, XT φ r j * dev ((h : ℝ) / b) G j| then 1 else 0 :=
      Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num
    simp only [h2, ite_true]; linarith
  by_cases h3 : ∀ r, |lin h φ G r| ≤ 16 * ℓ ^ 2 * √((h : ℝ) / b)
  · exact Or.inl ⟨not_lt.mp h1, not_lt.mp h2, h3⟩
  · right
    push Not at h3
    obtain ⟨r, hr⟩ := h3
    unfold bad
    have h1' : (0 : ℝ) ≤ if 2 * h < G.card then 1 else 0 := by split_ifs; norm_num
    have h2' : (0 : ℝ) ≤ if 4 * G.card < h then 1 else 0 := by split_ifs; norm_num
    have h4 := Finset.single_le_sum (f := fun r => if 16 * ℓ ^ 2 * √((h : ℝ) / b)
      < |∑ j, XT φ r j * dev ((h : ℝ) / b) G j| then (1 : ℝ) else 0) (fun r _ => by split_ifs <;> norm_num) (Finset.mem_univ r)
    have h5 : 16 * ℓ ^ 2 * √((h : ℝ) / b) < |∑ j, XT φ r j * dev ((h : ℝ) / b) G j| := hr
    simp only [h5, ite_true] at h4
    linarith

theorem Ex_bad_le (hT : BlockTail A₁) (S : Scale A₁ b h ℓ) {φ : Finset (Fin b) → Fin b → ℝ} (T : Tame φ A₀ ℓ (2 * h)) :
    Ex (fun _ : Fin b => (h : ℝ) / b) (bad h ℓ φ) ≤ 3 / (b : ℝ) ^ 8 := by
  obtain ⟨t1, t2, t3⟩ := hT b h ℓ S
  have hb := S.b_ge; have hb0 := S.b_pos
  have e1 := t1 (fun _ => (h : ℝ) / b) (fun _ => S.ratio_nonneg) (fun _ => S.ratio_le_one) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp))
  have e2 : ∀ r, Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => if 16 * ℓ ^ 2 * √((h : ℝ) / b)
      < |∑ j, XT φ r j * dev ((h : ℝ) / b) G j| then (1 : ℝ) else 0) ≤ 1 / (b : ℝ) ^ 9 :=
    fun r => t3 (XT φ r) fun j => T.abs_XT_le S.pos r j
  unfold bad
  rw [Ex_add, Ex_add, Ex_sum]
  have e3 := Finset.sum_le_sum fun r (_ : r ∈ univ) => e2 r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
  refine (add_le_add (add_le_add e1 t2) e3).trans ?_
  have e4 : 1 / (b : ℝ) ^ 9 ≤ 1 / (b : ℝ) ^ 8 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have e5 : (b : ℝ) * (1 / (b : ℝ) ^ 9) = 1 / (b : ℝ) ^ 8 := by field_simp
  rw [e5]
  calc _ ≤ 1 / (b : ℝ) ^ 8 + 1 / (b : ℝ) ^ 8 + 1 / (b : ℝ) ^ 8 := by linarith
    _ = _ := by ring

/-- Mean absolute deviation of the group size. -/
theorem Ex_size_le (S : Scale A₁ b h ℓ) :
    Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => |(G.card : ℝ) - h|) ≤ √(h : ℝ) := by
  have e : ∀ G : Finset (Fin b), (G.card : ℝ) - h = ∑ j, 1 * dev ((h : ℝ) / b) G j := by
    intro G
    have hb := S.b_pos
    simp only [dev, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  simp only [e]
  refine (Ex_abs_le_sqrt (fun _ => S.ratio_nonneg) (fun _ => S.ratio_le_one) _).trans (Real.sqrt_le_sqrt ?_)
  rw [Ex_sum_dev_sq]
  have hb := S.b_pos; have h1 := S.ratio_nonneg; have h2 := S.ratio_le_one
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  calc (h : ℝ) / b * (1 - (h : ℝ) / b) * b = h * (1 - (h : ℝ) / b) := by field_simp
    _ ≤ h * 1 := mul_le_mul_of_nonneg_left (by linarith) S.h_pos.le
    _ = h := mul_one _

/-- Bound for the average over the second group. -/
noncomputable def bnd (h : ℕ) (φ χ : Finset (Fin b) → Fin b → ℝ) (ℓ τ c1 c2 ω : ℝ) (G : Finset (Fin b)) : ℝ :=
  64 / h * (c1 * ℓ ^ 4 * √(h : ℝ) * (1 + √(∑ r, zeta h φ G r ^ 2)))
    + 64 / h * (if G.card ≤ 2 * h then |meanErr h φ χ τ ω G| else 0)
    + 16 * |(∑ r, resp φ G r * ∑ j, dev ((h : ℝ) / b) G j * d1 χ ∅ r j) / ((h : ℝ) * (1 - (h : ℝ) / b))
        - (∑ r, ∑ j, d1 χ ∅ r j * XT φ r j) / b|
    + 16 * |(∑ r, psi τ (resp φ G r) * ∑ j, dev ((h : ℝ) / b) G j * d1 χ ∅ r j) / ((h : ℝ) * (1 - (h : ℝ) / b))|
    + (c2 * ℓ ^ 2 / h * |(G.card : ℝ) - h| + 4 * ℓ ^ 2 / b)

theorem bnd_nonneg (φ χ : Finset (Fin b) → Fin b → ℝ) {τ c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (ω : ℝ)
    (G : Finset (Fin b)) : 0 ≤ bnd h φ χ ℓ τ c1 c2 ω G := by
  have h1 : (0 : ℝ) ≤ if G.card ≤ 2 * h then |meanErr h φ χ τ ω G| else 0 := by split_ifs; exacts [abs_nonneg _, le_rfl]
  unfold bnd; positivity

end

end EchoFit
