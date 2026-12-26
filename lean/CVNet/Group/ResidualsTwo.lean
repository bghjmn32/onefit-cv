import CVNet.Group.Residuals
/-! # Grouped residual vectors of second order: `ℓ²` bounds over two indices -/

open Finset

namespace CVNet
section
variable {α E : Type*} [Fintype α] [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem l2N_single (r : α) {a : ℝ} (ha : 0 ≤ a) : l2N (fun s => if s = r then a else 0) = a := by
  unfold l2N
  simp [ite_pow, Real.sqrt_sq ha]

omit [DecidableEq α] in
theorem l2N_triple_le (u : α → α → α → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j r, l2N (fun s => u j s r) ≤ a) :
    l2N (fun x : (α × α) × α => u x.1.1 x.1.2 x.2) ≤ Fintype.card α * a := by
  have hN : √(Fintype.card α : ℝ) * √(Fintype.card α : ℝ) = Fintype.card α :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [l2N_prod (fun (y : α × α) (r : α) => u y.1 y.2 r)]
  rw [l2N_prod (fun (j s : α) => l2N (fun r => u j s r))]
  have h1 : ∀ j, l2N (fun s => l2N (fun r => u j s r)) ≤ √(Fintype.card α : ℝ) * a := by
    intro j
    rw [← l2N_prod (fun s r => u j s r), l2N_swap (fun s r => u j s r)]
    exact (l2N_mono (fun r => l2N_nonneg _) (h j)).trans (l2N_const ha).le
  refine (l2N_mono (fun j => l2N_nonneg _) h1).trans ?_
  rw [l2N_const (by positivity), ← mul_assoc, hN]

theorem grp_grp2 (c : α → ℝ) (A : α → E →L[ℝ] E) (A2 : α → E →L[ℝ] E →L[ℝ] E)
    (q d1 : α → α → E) (w d2 : α → α → α → E) {Q μ₀ μ₁ μ₂ W W2 W3 : ℝ}
    (hQ : 0 ≤ Q) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hA : ∀ s, ‖A s‖ ≤ Q) (hA2 : ∀ s, ‖A2 s‖ ≤ Q)
    (h0 : ∀ s, ‖q s s‖ ≤ μ₀) (h1 : ∀ r s, r ≠ s → ‖q r s‖ ≤ μ₁)
    (hw : ∀ r j s, r ≠ j → ‖w r j s‖ ≤ μ₂)
    (hd1 : ∀ r s, r ≠ s → ‖d1 r s‖ ≤ Q * ‖q r s‖)
    (hd1' : ∀ r s, r ≠ s → ‖d1 r s - A s (q r s)‖ ≤ Q * ‖q r s‖ ^ 2)
    (hd2 : ∀ r j s, r ≠ s → r ≠ j → s ≠ j →
      ‖d2 r j s - A s (w r j s) - A2 s (q r s) (q j s)‖ ≤
        Q * (‖q r s‖ + ‖q j s‖ + ‖w r j s‖) * (‖w r j s‖ + ‖q r s‖ * ‖q j s‖))
    (hW : l2N (fun s => ‖∑ r, c r • q r s‖) ≤ W)
    (hW2 : l2N (fun x : α × α => ‖∑ r ∈ univ.erase x.1, c r • w r x.1 x.2‖) ≤ W2)
    (hW3 : l2N (fun x : (α × α) × α => if x.2 = x.1.1 then 0 else ‖w x.2 x.1.1 x.1.2‖) ≤ W3) :
    l2N (fun x : α × α => ‖if x.2 = x.1 then ∑ r ∈ univ.erase x.1, c r • d1 r x.1
        else c x.2 • d1 x.1 x.2 + ∑ r ∈ (univ.erase x.1).erase x.2, c r • d2 r x.1 x.2‖) ≤
      Q * ((W + μ₀ * l2N c + Fintype.card α * μ₁ ^ 2 * l2N c)
        + (√(Fintype.card α) * (μ₁ + μ₂ + μ₁ * μ₀) * l2N c + W2 + √(Fintype.card α) * μ₁ * W
          + √(Fintype.card α) * μ₁ ^ 2 * l2N c
          + (2 * μ₁ + μ₂) * (l2N c * (W3 + Fintype.card α * √(Fintype.card α) * μ₁ ^ 2)))) := by
  have pt : ∀ x : α × α, ‖if x.2 = x.1 then ∑ r ∈ univ.erase x.1, c r • d1 r x.1
        else c x.2 • d1 x.1 x.2 + ∑ r ∈ (univ.erase x.1).erase x.2, c r • d2 r x.1 x.2‖ ≤
      Q * ((if x.2 = x.1 then ‖∑ r, c r • q r x.1‖ + μ₀ * |c x.1| + μ₁ ^ 2 * ∑ r, |c r| else 0)
        + ((μ₁ + μ₂ + μ₁ * μ₀) * |c x.2| + ‖∑ r ∈ univ.erase x.1, c r • w r x.1 x.2‖
          + μ₁ * ‖∑ r, c r • q r x.2‖ + μ₁ ^ 2 * |c x.1|
          + (2 * μ₁ + μ₂) * ∑ r, |c r| * (if r = x.1 then 0 else ‖w r x.1 x.2‖ + μ₁ ^ 2))) := by
    rintro ⟨j, s⟩
    have nn : 0 ≤ (μ₁ + μ₂ + μ₁ * μ₀) * |c s| + ‖∑ r ∈ univ.erase j, c r • w r j s‖
          + μ₁ * ‖∑ r, c r • q r s‖ + μ₁ ^ 2 * |c j|
          + (2 * μ₁ + μ₂) * ∑ r, |c r| * (if r = j then 0 else ‖w r j s‖ + μ₁ ^ 2) := by
      have : 0 ≤ ∑ r, |c r| * (if r = j then 0 else ‖w r j s‖ + μ₁ ^ 2) :=
        sum_nonneg fun r _ => by split_ifs <;> positivity
      positivity
    by_cases hjs : s = j
    · subst hjs
      simp only [ite_true]
      have b := grp_pt1 c s (A s) (fun r => q r s) (fun r => d1 r s) hQ (hA s) (h0 s)
        (fun r hr => h1 r s hr) (fun r hr => hd1' r s hr)
      exact b.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right nn) hQ)
    · simp only [hjs, ite_false, zero_add]
      exact grp_pt2 c hjs (A s) (A2 s) (fun r => q r s) (fun r => w r j s) (fun r => d2 r j s)
        (d1 j s) hQ hμ₁ hμ₂ (hA s) (hA2 s) (h0 s) (fun r hr => h1 r s hr) (fun r hr => hw r j s hr)
        ((hd1 j s (Ne.symm hjs)).trans (mul_le_mul_of_nonneg_left (h1 j s (Ne.symm hjs)) hQ))
        (fun r hrs hrj => hd2 r j s hrs hrj hjs)
  refine (l2N_mono (fun x => norm_nonneg _) pt).trans ?_
  rw [l2N_mul_left hQ]
  refine mul_le_mul_of_nonneg_left ?_ hQ
  refine (l2N_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [l2N_diag (fun j => ‖∑ r, c r • q r j‖ + μ₀ * |c j| + μ₁ ^ 2 * ∑ r, |c r|)]
    exact grp_diag3 c _ hμ₀ hW
  refine (l2N_add_le _ _).trans (add_le_add ((l2N_add_le _ _).trans (add_le_add
    ((l2N_add_le _ _).trans (add_le_add ((l2N_add_le _ _).trans (add_le_add ?_ hW2)) ?_)) ?_)) ?_)
  · rw [l2N_snd (by positivity) (fun s => |c s|), l2N_abs]
  · rw [l2N_snd hμ₁ (fun s => ‖∑ r, c r • q r s‖)]
    exact mul_le_mul_of_nonneg_left hW (by positivity)
  · rw [l2N_fst (by positivity) (fun j => |c j|), l2N_abs]
  · rw [l2N_mul_left (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (l2N_sum_mul_le (fun r => |c r|)
      (fun (x : α × α) r => if r = x.1 then 0 else ‖w r x.1 x.2‖ + μ₁ ^ 2)).trans ?_
    rw [l2N_abs]
    refine mul_le_mul_of_nonneg_left ?_ (l2N_nonneg _)
    have hsplit : ∀ x : (α × α) × α, (if x.2 = x.1.1 then (0 : ℝ) else ‖w x.2 x.1.1 x.1.2‖ + μ₁ ^ 2) ≤
        (if x.2 = x.1.1 then 0 else ‖w x.2 x.1.1 x.1.2‖) + μ₁ ^ 2 := by
      intro x; split_ifs
      · simp only [zero_add]; positivity
      · exact le_rfl
    refine (l2N_mono (fun x => by split_ifs <;> positivity) hsplit).trans ?_
    refine (l2N_add_le _ _).trans (add_le_add hW3 ?_)
    refine (l2N_triple_le (fun _ _ _ => μ₁ ^ 2) (a := √(Fintype.card α : ℝ) * μ₁ ^ 2)
      (by positivity) (fun j r => (l2N_const (by positivity)).le)).trans (le_of_eq ?_)
    ring

end
end CVNet
