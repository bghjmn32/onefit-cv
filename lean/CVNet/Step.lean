import CVNet.Dom
import CVNet.Group.Taylor
import CVNet.Group.ResidualsTwo
/-! # Deterministic inequalities for one training step -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section Taylor
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem taylor_one (f : E → F) (hf : ContDiff ℝ 3 f) {ρ Q : ℝ}
    (hQ : ∀ e, ‖e‖ ≤ 3 * ρ → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f e‖ ≤ Q) {p q : E} (hp : ‖p‖ ≤ ρ) (hq : ‖q‖ ≤ ρ) :
    ‖f p - f q‖ ≤ Q * ‖p - q‖ ∧ ‖f p - f q - fderiv ℝ f p (p - q)‖ ≤ Q * ‖p - q‖ ^ 2 :=
  grp_taylor_one f hf hQ hp hq

theorem taylor_two (f : E → F) (hf : ContDiff ℝ 3 f) {ρ Q : ℝ}
    (hQ : ∀ e, ‖e‖ ≤ 3 * ρ → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f e‖ ≤ Q) {p pa pb pab : E}
    (hp : ‖p‖ ≤ ρ) (hpa : ‖pa‖ ≤ ρ) (hpb : ‖pb‖ ≤ ρ) (hpab : ‖pab‖ ≤ ρ) :
    ‖f p - f pa - f pb + f pab‖ ≤ Q * (‖p - pa‖ * ‖p - pb‖ + ‖p - pa - pb + pab‖) ∧
    ‖f p - f pa - f pb + f pab - fderiv ℝ f p (p - pa - pb + pab)
        - fderiv ℝ (fderiv ℝ f) p (p - pa) (p - pb)‖
      ≤ Q * (‖p - pa‖ + ‖p - pb‖ + ‖p - pa - pb + pab‖)
          * (‖p - pa - pb + pab‖ + ‖p - pa‖ * ‖p - pb‖) :=
  grp_taylor_two f hf hQ hp hpa hpb hpab

theorem taylor_norms (f : E → F) (_hf : ContDiff ℝ 3 f) {ρ Q : ℝ}
    (hQ : ∀ e, ‖e‖ ≤ 3 * ρ → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f e‖ ≤ Q) {p : E} (hp : ‖p‖ ≤ ρ) :
    ‖f p‖ ≤ Q ∧ ‖fderiv ℝ f p‖ ≤ Q ∧ ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ Q :=
  grp_norms f (hQ p (by linarith [(norm_nonneg p).trans hp]))
end Taylor

/-- One training step. -/
structure StepD (α Θ E : Type*) [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  S : Finset α
  R : α → Θ →L[ℝ] E
  F : α → E → E
  θ : Finset α → Θ

namespace StepD
variable {α Θ E : Type*} [Fintype α] [DecidableEq α]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The readout. -/
def p (D : StepD α Θ E) (B : Finset α) (s : α) : E := D.R s (D.θ B)
/-- Residual vector, zero outside the training set `S ∖ B`. -/
def h (D : StepD α Θ E) (B : Finset α) (s : α) : E := if s ∈ D.S ∧ s ∉ B then D.F s (D.p B s) else 0
/-- Gradient sum (without the factor `L⁻¹`). -/
noncomputable def g (D : StepD α Θ E) (B : Finset α) : Θ :=
  ∑ s, (ContinuousLinearMap.adjoint (D.R s)) (D.h B s)

/-- Local constants at the base set `B`: operator norm `X`, readout radius `ρ`, derivative bound
`Q`. -/
structure Loc (D : StepD α Θ E) (B : Finset α) (X ρ Q : ℝ) : Prop where
  X_nonneg : 0 ≤ X
  Q_nonneg : 0 ≤ Q
  op : ∀ ϑ, √(∑ s, ‖D.R s ϑ‖ ^ 2) ≤ X * ‖ϑ‖
  rad₀ : ∀ s, ‖D.p B s‖ ≤ ρ
  rad₂ : ∀ s r j, ‖D.p (insert r (insert j B)) s‖ ≤ ρ
  smooth : ∀ s, ContDiff ℝ 3 (D.F s)
  der : ∀ s e, ‖e‖ ≤ 3 * ρ → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (D.F s) e‖ ≤ Q

variable (D : StepD α Θ E) {B : Finset α} {X ρ Q : ℝ}

/-- Residual function truncated at the base set `B`: `F s` for `s ∈ S ∖ B`, identically zero
otherwise. -/
def grpG (B : Finset α) (s : α) : E → E := if s ∈ D.S ∧ s ∉ B then D.F s else fun _ => 0

omit [Fintype α] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ E] in
theorem grp_h_eq (B : Finset α) (s : α) : D.h B s = D.grpG B s (D.p B s) := by
  unfold h grpG; split_ifs <;> rfl

omit [Fintype α] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ E] in
theorem grp_h_insert_ne {r s : α} (hrs : r ≠ s) (B : Finset α) :
    D.h (insert r B) s = D.grpG B s (D.p (insert r B) s) := by
  unfold h grpG
  have : s ∉ insert r B ↔ s ∉ B := by simp [Ne.symm hrs]
  simp only [this]
  split_ifs <;> rfl

omit [Fintype α] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ E] in
theorem grp_h_insert_self (s : α) (B : Finset α) : D.h (insert s B) s = 0 := by
  unfold h; simp

omit [Fintype α] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ E] in
theorem grp_h_insert2_ne {r j s : α} (hrs : r ≠ s) (hjs : j ≠ s) (B : Finset α) :
    D.h (insert r (insert j B)) s = D.grpG B s (D.p (insert r (insert j B)) s) := by
  unfold h grpG
  have : s ∉ insert r (insert j B) ↔ s ∉ B := by simp [Ne.symm hrs, Ne.symm hjs]
  simp only [this]
  split_ifs <;> rfl

omit [Fintype α] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ E] in
theorem grp_h_insert2_left (r j : α) (B : Finset α) : D.h (insert r (insert j B)) r = 0 := by
  unfold h; simp

omit [Fintype α] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ E] in
theorem grp_h_insert2_right (r j : α) (B : Finset α) : D.h (insert r (insert j B)) j = 0 := by
  unfold h; simp

/-- First difference of the residual (formula for `r ≠ s`). -/
def grpD1 (B : Finset α) (r s : α) : E := D.grpG B s (D.p B s) - D.grpG B s (D.p (insert r B) s)

/-- Four-point difference of the residual (formula for distinct `r j s`). -/
def grpD2 (B : Finset α) (r j s : α) : E :=
  D.grpG B s (D.p B s) - D.grpG B s (D.p (insert r B) s) - D.grpG B s (D.p (insert j B) s)
    + D.grpG B s (D.p (insert r (insert j B)) s)

omit [Fintype α] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ E] in
theorem grp_dh_eq (B : Finset α) (r s : α) :
    del r (fun B => D.h B s) B = if r = s then D.grpG B s (D.p B s) else D.grpD1 B r s := by
  unfold del grpD1
  split_ifs with hrs
  · subst hrs; simp only [grp_h_insert_self, sub_zero]; exact D.grp_h_eq B r
  · simp only [D.grp_h_insert_ne hrs]; rw [D.grp_h_eq B s]

omit [Fintype α] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ E] in
theorem grp_ddh_eq (B : Finset α) {r j : α} (hrj : r ≠ j) (s : α) :
    del r (del j fun B => D.h B s) B =
      if s = r then D.grpD1 B j r else if s = j then D.grpD1 B r j else D.grpD2 B r j s := by
  have e : insert j (insert r B) = insert r (insert j B) := insert_comm j r B
  unfold del
  simp only [e]
  by_cases h1 : s = r
  · subst h1
    simp only [ite_true, grp_h_insert_self, sub_zero, D.grp_h_insert_ne hrj.symm B, grpD1]
    rw [D.grp_h_eq B s]
  · by_cases h2 : s = j
    · subst h2
      simp only [h1, ite_false, ite_true, grp_h_insert2_right, grp_h_insert_self, sub_zero,
        D.grp_h_insert_ne hrj B, grpD1]
      rw [D.grp_h_eq B s]
    · simp only [h1, h2, ite_false, D.grp_h_insert2_ne (Ne.symm h1) (Ne.symm h2),
        D.grp_h_insert_ne (Ne.symm h1), D.grp_h_insert_ne (Ne.symm h2), grpD2]
      rw [D.grp_h_eq B s]
      abel

theorem grp_del_g (r : α) (B : Finset α) :
    del r D.g B = ∑ s, (ContinuousLinearMap.adjoint (D.R s)) (del r (fun B => D.h B s) B) := by
  unfold del g
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun s _ => (map_sub _ _ _).symm

theorem grp_ddel_g (r j : α) (B : Finset α) :
    del r (del j D.g) B =
      ∑ s, (ContinuousLinearMap.adjoint (D.R s)) (del r (del j fun B => D.h B s) B) := by
  have e : del j D.g = fun B => ∑ s, (ContinuousLinearMap.adjoint (D.R s)) (del j (fun B => D.h B s) B) :=
    funext fun B => D.grp_del_g j B
  rw [e]
  unfold del
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun s _ => (map_sub _ _ _).symm

theorem grp_sum_adj (A : Finset α) (c : α → ℝ) (v : α → α → E) :
    ∑ r ∈ A, c r • ∑ s, (ContinuousLinearMap.adjoint (D.R s)) (v r s) =
      ∑ s, (ContinuousLinearMap.adjoint (D.R s)) (∑ r ∈ A, c r • v r s) := by
  simp only [smul_sum, map_sum, map_smul]
  rw [sum_comm]

omit [Fintype α] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ E] in
theorem grp_p_sub (r s : α) (B : Finset α) : D.p B s - D.p (insert r B) s = D.R s (del r D.θ B) := by
  unfold p del; rw [map_sub]

omit [Fintype α] [FiniteDimensional ℝ Θ] [FiniteDimensional ℝ E] in
theorem grp_p_sub2 (r j s : α) (B : Finset α) :
    D.p B s - D.p (insert r B) s - D.p (insert j B) s + D.p (insert r (insert j B)) s =
      D.R s (del r (del j D.θ) B) := by
  have e : insert j (insert r B) = insert r (insert j B) := insert_comm j r B
  unfold p del; simp only [e, map_sub]; abel

section Loc
variable {D} (hL : D.Loc B X ρ Q)
include hL

theorem Loc.grp_G_smooth (s : α) : ContDiff ℝ 3 (D.grpG B s) := by
  unfold grpG; split_ifs
  · exact hL.smooth s
  · exact contDiff_const

theorem Loc.grp_G_der (s : α) : ∀ e, ‖e‖ ≤ 3 * ρ → ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (D.grpG B s) e‖ ≤ Q := by
  intro e he i hi
  unfold grpG; split_ifs
  · exact hL.der s e he i hi
  · rw [show (fun _ : E => (0 : E)) = 0 from rfl, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact hL.Q_nonneg

theorem Loc.grp_rad₁ (s r : α) : ‖D.p (insert r B) s‖ ≤ ρ := by
  have := hL.rad₂ s r r
  rwa [insert_idem] at this

theorem Loc.grp_G_norms (s : α) : ‖D.grpG B s (D.p B s)‖ ≤ Q ∧ ‖fderiv ℝ (D.grpG B s) (D.p B s)‖ ≤ Q ∧
    ‖fderiv ℝ (fderiv ℝ (D.grpG B s)) (D.p B s)‖ ≤ Q :=
  taylor_norms (D.grpG B s) (hL.grp_G_smooth s) (hL.grp_G_der s) (hL.rad₀ s)

theorem Loc.grp_d1_le (r s : α) : ‖D.grpD1 B r s‖ ≤ Q * ‖D.R s (del r D.θ B)‖ ∧
    ‖D.grpD1 B r s - fderiv ℝ (D.grpG B s) (D.p B s) (D.R s (del r D.θ B))‖ ≤
      Q * ‖D.R s (del r D.θ B)‖ ^ 2 := by
  have := taylor_one (D.grpG B s) (hL.grp_G_smooth s) (hL.grp_G_der s) (hL.rad₀ s) (hL.grp_rad₁ s r)
  rwa [D.grp_p_sub r s B] at this

theorem Loc.grp_d2_le (r j s : α) :
    ‖D.grpD2 B r j s‖ ≤ Q * (‖D.R s (del r D.θ B)‖ * ‖D.R s (del j D.θ B)‖
        + ‖D.R s (del r (del j D.θ) B)‖) ∧
    ‖D.grpD2 B r j s - fderiv ℝ (D.grpG B s) (D.p B s) (D.R s (del r (del j D.θ) B))
        - fderiv ℝ (fderiv ℝ (D.grpG B s)) (D.p B s) (D.R s (del r D.θ B)) (D.R s (del j D.θ B))‖ ≤
      Q * (‖D.R s (del r D.θ B)‖ + ‖D.R s (del j D.θ B)‖ + ‖D.R s (del r (del j D.θ) B)‖)
        * (‖D.R s (del r (del j D.θ) B)‖ + ‖D.R s (del r D.θ B)‖ * ‖D.R s (del j D.θ B)‖) := by
  have := taylor_two (D.grpG B s) (hL.grp_G_smooth s) (hL.grp_G_der s) (hL.rad₀ s) (hL.grp_rad₁ s r) (hL.grp_rad₁ s j)
    (hL.rad₂ s r j)
  rwa [D.grp_p_sub2 r j s B, D.grp_p_sub r s B, D.grp_p_sub j s B] at this

theorem Loc.grp_op' (ϑ : Θ) : l2N (fun s => ‖D.R s ϑ‖) ≤ X * ‖ϑ‖ := hL.op ϑ

theorem Loc.grp_adjLe (β : α → E) :
    ‖∑ s, (ContinuousLinearMap.adjoint (D.R s)) (β s)‖ ≤ X * l2N (fun s => ‖β s‖) :=
  grp_adj D.R hL.X_nonneg hL.op β

end Loc

theorem step_zero (hL : D.Loc B X ρ Q) : ‖D.g B‖ ≤ X * Q * √(Fintype.card α) := by
  have h1 : ‖D.g B‖ ≤ X * l2N (fun s => ‖D.h B s‖) := hL.grp_adjLe (D.h B)
  have h2 : l2N (fun s => ‖D.h B s‖) ≤ √(Fintype.card α) * Q := by
    refine (l2N_mono (fun s => norm_nonneg _) (fun s => ?_)).trans (l2N_const hL.Q_nonneg).le
    rw [grp_h_eq]; exact (hL.grp_G_norms s).1
  calc _ ≤ X * (√(Fintype.card α) * Q) := h1.trans (mul_le_mul_of_nonneg_left h2 hL.X_nonneg)
    _ = _ := by ring

theorem step_one (hL : D.Loc B X ρ Q) (r : α) :
    ‖del r D.g B‖ ≤ X * Q * (1 + X * ‖del r D.θ B‖) := by
  have hQ := hL.Q_nonneg
  rw [grp_del_g]
  refine (hL.grp_adjLe _).trans ?_
  have pt : ∀ s, ‖del r (fun B => D.h B s) B‖ ≤
      (if s = r then Q else 0) + Q * ‖D.R s (del r D.θ B)‖ := by
    intro s
    rw [grp_dh_eq]
    by_cases h1 : r = s
    · subst h1
      simp only [ite_true]
      exact (hL.grp_G_norms r).1.trans (le_add_of_nonneg_right (by positivity))
    · simp only [h1, Ne.symm h1, ite_false, zero_add]
      exact (hL.grp_d1_le r s).1
  have hN : l2N (fun s => ‖del r (fun B => D.h B s) B‖) ≤ Q + Q * (X * ‖del r D.θ B‖) := by
    refine (l2N_mono (fun s => norm_nonneg _) pt).trans ((l2N_add_le _ _).trans
      (add_le_add (l2N_single r hQ).le ?_))
    rw [l2N_mul_left hQ]
    exact mul_le_mul_of_nonneg_left (hL.grp_op' _) hQ
  calc _ ≤ X * (Q + Q * (X * ‖del r D.θ B‖)) := mul_le_mul_of_nonneg_left hN hL.X_nonneg
    _ = _ := by ring

theorem step_two (hL : D.Loc B X ρ Q) {μ₁ : ℝ} (hμ₁ : ∀ r s, r ≠ s → ‖D.R s (del r D.θ B)‖ ≤ μ₁)
    {r j : α} (hrj : r ≠ j) :
    ‖del r (del j D.g) B‖ ≤
      X * Q * (2 * μ₁ + √(Fintype.card α) * μ₁ ^ 2 + X * ‖del r (del j D.θ) B‖) := by
  have hQ := hL.Q_nonneg
  have hμ : 0 ≤ μ₁ := (norm_nonneg _).trans (hμ₁ r j hrj)
  rw [grp_ddel_g]
  refine (hL.grp_adjLe _).trans ?_
  have pt : ∀ s, ‖del r (del j fun B => D.h B s) B‖ ≤
      (if s = r then Q * μ₁ else 0) + (if s = j then Q * μ₁ else 0) + Q * μ₁ ^ 2
        + Q * ‖D.R s (del r (del j D.θ) B)‖ := by
    intro s
    rw [D.grp_ddh_eq B hrj]
    have n1 : 0 ≤ Q * μ₁ ^ 2 := by positivity
    have n2 : 0 ≤ Q * ‖D.R s (del r (del j D.θ) B)‖ := by positivity
    have n3 : 0 ≤ Q * μ₁ := by positivity
    by_cases h1 : s = r
    · have h2 : s ≠ j := fun h => hrj (h1.symm.trans h)
      simp only [h1, hrj, ite_true, ite_false]
      have := (hL.grp_d1_le j r).1.trans (mul_le_mul_of_nonneg_left (hμ₁ j r hrj.symm) hQ)
      rw [h1] at n2
      linarith
    · by_cases h2 : s = j
      · simp only [h2, hrj.symm, ite_true, ite_false]
        have := (hL.grp_d1_le r j).1.trans (mul_le_mul_of_nonneg_left (hμ₁ r j hrj) hQ)
        rw [h2] at n2
        linarith
      · simp only [h1, h2, ite_false]
        have a1 := hμ₁ r s (Ne.symm h1)
        have a2 := hμ₁ j s (Ne.symm h2)
        have a3 : ‖D.R s (del r D.θ B)‖ * ‖D.R s (del j D.θ B)‖ ≤ μ₁ ^ 2 := by
          rw [sq]; exact mul_le_mul a1 a2 (norm_nonneg _) hμ
        have := (hL.grp_d2_le r j s).1.trans (mul_le_mul_of_nonneg_left (add_le_add a3 le_rfl) hQ)
        linarith
  have hN : l2N (fun s => ‖del r (del j fun B => D.h B s) B‖) ≤
      Q * μ₁ + Q * μ₁ + √(Fintype.card α) * (Q * μ₁ ^ 2) + Q * (X * ‖del r (del j D.θ) B‖) := by
    refine (l2N_mono (fun s => norm_nonneg _) pt).trans ((l2N_add_le _ _).trans (add_le_add
      ((l2N_add_le _ _).trans (add_le_add ((l2N_add_le _ _).trans (add_le_add
        (l2N_single r (by positivity)).le (l2N_single j (by positivity)).le))
        (l2N_const (by positivity)).le)) ?_))
    rw [l2N_mul_left hQ]
    exact mul_le_mul_of_nonneg_left (hL.grp_op' _) hQ
  refine (mul_le_mul_of_nonneg_left hN hL.X_nonneg).trans (le_of_eq ?_)
  ring

theorem step_grp1 (hL : D.Loc B X ρ Q) {μ₀ μ₁ D₁ : ℝ}
    (hμ₀ : ∀ s, ‖D.R s (del s D.θ B)‖ ≤ μ₀) (hμ₁ : ∀ r s, r ≠ s → ‖D.R s (del r D.θ B)‖ ≤ μ₁)
    (hD : ∀ c : α → ℝ, ‖∑ r, c r • del r D.θ B‖ ≤ D₁ * √(∑ r, c r ^ 2)) (c : α → ℝ) :
    ‖∑ r, c r • del r D.g B‖ ≤
      X * Q * (1 + μ₀ + Fintype.card α * μ₁ ^ 2 + X * D₁) * √(∑ r, c r ^ 2) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩
  · simp
  have hμ₀' : 0 ≤ μ₀ := (norm_nonneg _).trans (hμ₀ a)
  have hQ := hL.Q_nonneg
  have hX := hL.X_nonneg
  have e : ∑ r, c r • del r D.g B =
      ∑ s, (ContinuousLinearMap.adjoint (D.R s)) (∑ r, c r • del r (fun B => D.h B s) B) := by
    simp only [grp_del_g]; exact D.grp_sum_adj univ c _
  rw [e]
  refine (hL.grp_adjLe _).trans ?_
  have e2 : ∀ s, ∑ r, c r • del r (fun B => D.h B s) B =
      c s • D.grpG B s (D.p B s) + ∑ r ∈ univ.erase s, c r • D.grpD1 B r s := by
    intro s
    rw [← add_sum_erase univ _ (mem_univ s)]
    congr 1
    · rw [grp_dh_eq, ite_eq_left rfl]
    · exact sum_congr rfl fun r hr => by rw [grp_dh_eq, ite_eq_right (ne_of_mem_erase hr)]
  simp only [e2]
  have hW : l2N (fun s => ‖∑ r, c r • D.R s (del r D.θ B)‖) ≤ X * (D₁ * l2N c) := by
    have : ∀ s, ∑ r, c r • D.R s (del r D.θ B) = D.R s (∑ r, c r • del r D.θ B) := fun s => by
      simp only [map_sum, map_smul]
    simp only [this]
    exact (hL.grp_op' _).trans (mul_le_mul_of_nonneg_left (hD c) hX)
  have key := grp_grp1 c (fun s => D.grpG B s (D.p B s)) (fun s => fderiv ℝ (D.grpG B s) (D.p B s))
    (fun r s => D.R s (del r D.θ B)) (D.grpD1 B) hQ hμ₀' (fun s => (hL.grp_G_norms s).1)
    (fun s => (hL.grp_G_norms s).2.1) hμ₀ hμ₁ (fun r s _ => (hL.grp_d1_le r s).2) hW
  refine (mul_le_mul_of_nonneg_left key hX).trans (le_of_eq ?_)
  change _ = _ * l2N c
  ring

/-- Growth factor of one step for the grouped second-order bound. -/
noncomputable def grpK (N X Q μ₀ μ₁ μ₂ ν₂ D₁ M₂ : ℝ) : ℝ :=
  X * Q * (1 + μ₀ + √N * μ₁ + √N * μ₂ + N * μ₁ ^ 2 + X * D₁ + √N * μ₁ * (X * D₁) + √N * μ₁ * μ₀
    + √N * μ₁ ^ 2 + (2 * μ₁ + μ₂) * (N * X * ν₂ + N * √N * μ₁ ^ 2) + X * M₂)

theorem step_grp2 (hL : D.Loc B X ρ Q) {μ₀ μ₁ μ₂ ν₂ D₁ M₂ : ℝ}
    (hμ₀ : ∀ s, ‖D.R s (del s D.θ B)‖ ≤ μ₀) (hμ₁ : ∀ r s, r ≠ s → ‖D.R s (del r D.θ B)‖ ≤ μ₁)
    (hμ₂ : ∀ r j s, r ≠ j → ‖D.R s (del r (del j D.θ) B)‖ ≤ μ₂)
    (hν₂ : ∀ r j, r ≠ j → ‖del r (del j D.θ) B‖ ≤ ν₂)
    (hμ₀' : 0 ≤ μ₀) (hμ₁' : 0 ≤ μ₁) (hμ₂' : 0 ≤ μ₂) (hν₂' : 0 ≤ ν₂) (hD₁' : 0 ≤ D₁) (hM₂' : 0 ≤ M₂)
    (hD : ∀ c : α → ℝ, ‖∑ r, c r • del r D.θ B‖ ≤ D₁ * √(∑ r, c r ^ 2))
    (hM : ∀ c : α → ℝ, √(∑ j, ‖∑ r ∈ univ.erase j, c r • del r (del j D.θ) B‖ ^ 2) ≤ M₂ * √(∑ r, c r ^ 2))
    (c : α → ℝ) :
    √(∑ j, ‖∑ r ∈ univ.erase j, c r • del r (del j D.g) B‖ ^ 2) ≤
      10 * grpK (Fintype.card α) X Q μ₀ μ₁ μ₂ ν₂ D₁ M₂ * √(∑ r, c r ^ 2) := by
  have hQ := hL.Q_nonneg
  have hX := hL.X_nonneg
  obtain ⟨β, hβ⟩ : ∃ β : α × α → E, β = fun x => if x.2 = x.1 then
      ∑ r ∈ univ.erase x.1, c r • D.grpD1 B r x.1 else c x.2 • D.grpD1 B x.1 x.2 +
        ∑ r ∈ (univ.erase x.1).erase x.2, c r • D.grpD2 B r x.1 x.2 := ⟨_, rfl⟩
  have eβ : ∀ j s, ∑ r ∈ univ.erase j, c r • del r (del j fun B => D.h B s) B = β (j, s) := by
    intro j s
    rw [hβ]
    by_cases hs : s = j
    · subst hs
      simp only [ite_true]
      refine sum_congr rfl fun r hr => ?_
      have hr' := ne_of_mem_erase hr
      rw [D.grp_ddh_eq B hr', ite_eq_right hr'.symm, ite_eq_left rfl]
    · simp only [hs, ite_false]
      rw [← add_sum_erase _ _ (mem_erase.2 ⟨hs, mem_univ s⟩ : s ∈ univ.erase j)]
      congr 1
      · rw [D.grp_ddh_eq B hs, ite_eq_left rfl]
      · refine sum_congr rfl fun r hr => ?_
        have h1 : r ≠ s := ne_of_mem_erase hr
        have h2 : r ≠ j := ne_of_mem_erase (mem_of_mem_erase hr)
        rw [D.grp_ddh_eq B h2, ite_eq_right h1.symm, ite_eq_right hs]
  have e : ∀ j, ∑ r ∈ univ.erase j, c r • del r (del j D.g) B =
      ∑ s, (ContinuousLinearMap.adjoint (D.R s)) (β (j, s)) := by
    intro j
    simp only [grp_ddel_g, D.grp_sum_adj, eβ]
  have h1 : √(∑ j, ‖∑ r ∈ univ.erase j, c r • del r (del j D.g) B‖ ^ 2) ≤
      X * l2N (fun x => ‖β x‖) := by
    have : l2N (fun j => ‖∑ r ∈ univ.erase j, c r • del r (del j D.g) B‖) ≤
        l2N (fun j => X * l2N (fun s => ‖β (j, s)‖)) :=
      l2N_mono (fun j => norm_nonneg _) fun j => by rw [e j]; exact hL.grp_adjLe _
    refine this.trans (le_of_eq ?_)
    rw [l2N_mul_left hX, ← l2N_prod (fun j s => ‖β (j, s)‖)]
  have hW : l2N (fun s => ‖∑ r, c r • D.R s (del r D.θ B)‖) ≤ X * (D₁ * l2N c) := by
    have : ∀ s, ∑ r, c r • D.R s (del r D.θ B) = D.R s (∑ r, c r • del r D.θ B) := fun s => by
      simp only [map_sum, map_smul]
    simp only [this]
    exact (hL.grp_op' _).trans (mul_le_mul_of_nonneg_left (hD c) hX)
  have hW2 : l2N (fun x : α × α => ‖∑ r ∈ univ.erase x.1, c r • D.R x.2 (del r (del x.1 D.θ) B)‖) ≤
      X * (M₂ * l2N c) := by
    have : ∀ j s, ∑ r ∈ univ.erase j, c r • D.R s (del r (del j D.θ) B) =
        D.R s (∑ r ∈ univ.erase j, c r • del r (del j D.θ) B) := fun j s => by
      simp only [map_sum, map_smul]
    simp only [this]
    rw [l2N_prod (fun j s => ‖D.R s (∑ r ∈ univ.erase j, c r • del r (del j D.θ) B)‖)]
    refine (l2N_mono (fun j => l2N_nonneg _) (fun j => hL.grp_op' _)).trans ?_
    rw [l2N_mul_left hX]
    exact mul_le_mul_of_nonneg_left (hM c) hX
  have hW3 : l2N (fun x : (α × α) × α => if x.2 = x.1.1 then 0 else
      ‖D.R x.1.2 (del x.2 (del x.1.1 D.θ) B)‖) ≤ Fintype.card α * (X * ν₂) := by
    refine l2N_triple_le (fun j s r => if r = j then 0 else ‖D.R s (del r (del j D.θ) B)‖)
      (by positivity) (fun j r => ?_)
    by_cases hrj : r = j
    · simp only [hrj, ite_true]
      rw [l2N_const le_rfl, mul_zero]; positivity
    · simp only [hrj, ite_false]
      exact (hL.grp_op' _).trans (mul_le_mul_of_nonneg_left (hν₂ r j hrj) hX)
  have key := grp_grp2 c (fun s => fderiv ℝ (D.grpG B s) (D.p B s))
    (fun s => fderiv ℝ (fderiv ℝ (D.grpG B s)) (D.p B s)) (fun r s => D.R s (del r D.θ B)) (D.grpD1 B)
    (fun r j s => D.R s (del r (del j D.θ) B)) (D.grpD2 B) hQ hμ₀' hμ₁' hμ₂'
    (fun s => (hL.grp_G_norms s).2.1) (fun s => (hL.grp_G_norms s).2.2) hμ₀ hμ₁ hμ₂
    (fun r s _ => (hL.grp_d1_le r s).1) (fun r s _ => (hL.grp_d1_le r s).2)
    (fun r j s _ _ _ => (hL.grp_d2_le r j s).2) hW hW2 hW3
  rw [hβ] at h1
  refine (h1.trans (mul_le_mul_of_nonneg_left key hX)).trans ?_
  have hK : 0 ≤ grpK (Fintype.card α) X Q μ₀ μ₁ μ₂ ν₂ D₁ M₂ := by unfold grpK; positivity
  have hXQ : 0 ≤ X * Q := mul_nonneg hX hQ
  have hC : 0 ≤ l2N c := l2N_nonneg c
  change _ ≤ _ * l2N c
  calc _ = (grpK (Fintype.card α) X Q μ₀ μ₁ μ₂ ν₂ D₁ M₂ - X * Q) * l2N c := by unfold grpK; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hC

end StepD

variable {κ : Const}

/-- Step `t` of an instance on the sample `x` in fold `k`. -/
noncomputable def Inst.step (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (t : ℕ) :
    StepD (Pt κ.K I.b) I.Θ I.E where
  S := univ.filter fun p => p.1 ≠ k
  R := fun s => I.S.read (x s)
  F := fun s e => I.S.wt k t s • I.S.grad (x s) e
  θ := I.θ x k t

theorem Inst.run_succ (I : Inst.{u} κ) (k : Fin κ.K) (t : ℕ) (ht : t < κ.T) :
    ∃ (𝓐 : I.Θ × I.Θ →L[ℝ] I.Θ × I.Θ) (𝓑 : I.Θ →L[ℝ] I.Θ × I.Θ), ‖𝓐‖ ≤ 2 * κ.A ^ 2 ∧ ‖𝓑‖ ≤ 2 * κ.A ∧
      ∀ (x : I.Ω) (B : Finset (Pt κ.K I.b)),
        I.run x k (t + 1) B = 𝓐 (I.run x k t B) + (I.L)⁻¹ • 𝓑 ((I.step x k t).g B) := by
  have hA := κ.one_le_A
  have hA0 : 0 ≤ κ.A := by linarith
  have hk := I.hyp.keep_le t ht
  have hm := I.hyp.mom_le t ht
  have hl := I.hyp.lr_le t ht
  have he := I.hyp.ext_le t ht
  refine ⟨((I.S.keep t • ContinuousLinearMap.fst ℝ I.Θ I.Θ)
      - (I.S.lr t * I.S.mom t) • ContinuousLinearMap.snd ℝ I.Θ I.Θ).prod
        (I.S.mom t • ContinuousLinearMap.snd ℝ I.Θ I.Θ),
    ((-(I.S.lr t + I.S.ext t)) • ContinuousLinearMap.id ℝ I.Θ).prod (ContinuousLinearMap.id ℝ I.Θ),
    ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have h2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    have hv := norm_nonneg v
    have hAA : κ.A ≤ κ.A ^ 2 := by nlinarith
    change max ‖I.S.keep t • v.1 - (I.S.lr t * I.S.mom t) • v.2‖ ‖I.S.mom t • v.2‖ ≤ _
    refine max_le ?_ ?_
    · have a1 : ‖I.S.keep t • v.1‖ ≤ κ.A * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hk h1 (norm_nonneg _) hA0
      have a2 : ‖(I.S.lr t * I.S.mom t) • v.2‖ ≤ κ.A ^ 2 * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (mul_le_mul hl hm (abs_nonneg _) hA0) h2 (norm_nonneg _) (by positivity)
      have a3 := norm_sub_le (I.S.keep t • v.1) ((I.S.lr t * I.S.mom t) • v.2)
      have a4 : κ.A * ‖v‖ ≤ κ.A ^ 2 * ‖v‖ := mul_le_mul_of_nonneg_right hAA hv
      linarith
    · have a1 : ‖I.S.mom t • v.2‖ ≤ κ.A * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hm h2 (norm_nonneg _) hA0
      have a4 : κ.A * ‖v‖ ≤ κ.A ^ 2 * ‖v‖ := mul_le_mul_of_nonneg_right hAA hv
      have a5 : 0 ≤ κ.A ^ 2 * ‖v‖ := by positivity
      linarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv := norm_nonneg v
    change max ‖(-(I.S.lr t + I.S.ext t)) • v‖ ‖v‖ ≤ _
    refine max_le ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_neg]
      refine mul_le_mul_of_nonneg_right ?_ hv
      exact (abs_add_le _ _).trans (by linarith)
    · nlinarith
  · intro x B
    have hg : I.S.gsum x k B t (I.S.run x k B t).1 = (I.L)⁻¹ • (I.step x k t).g B := by
      unfold GDSpec.gsum GDSpec.trainPts StepD.g Inst.L
      congr 1
      rw [sum_filter]
      refine sum_congr rfl fun s _ => ?_
      unfold StepD.h StepD.p Inst.step Inst.θ Inst.run
      simp only [mem_filter, mem_univ, true_and]
      split_ifs
      · rw [map_smul]
      · rw [map_zero]
    unfold Inst.run
    rw [GDSpec.run]
    simp only [hg]
    obtain ⟨u, hu⟩ : ∃ u, u = (I.step x k t).g B := ⟨_, rfl⟩
    rw [← hu]
    refine Prod.ext ?_ ?_
    · change I.S.keep t • (I.S.run x k B t).1
          - I.S.lr t • (I.S.mom t • (I.S.run x k B t).2 + (I.L)⁻¹ • u) - I.S.ext t • (I.L)⁻¹ • u =
        (I.S.keep t • (I.S.run x k B t).1 - (I.S.lr t * I.S.mom t) • (I.S.run x k B t).2)
          + (I.L)⁻¹ • (-(I.S.lr t + I.S.ext t)) • u
      module
    · rfl

end CVNet
