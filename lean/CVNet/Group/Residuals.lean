import CVNet.Group.L2Norm
/-! # Grouped residual vectors: `ℓ²` estimates of first and second order -/

open Finset

namespace CVNet

theorem l2N_sum_mul_le {ι κ : Type*} [Fintype ι] [Fintype κ] (c : κ → ℝ) (t : ι → κ → ℝ) :
    l2N (fun i => ∑ k, c k * t i k) ≤ l2N c * l2N (fun x : ι × κ => t x.1 x.2) := by
  rw [l2N_prod, ← l2N_mul_left (l2N_nonneg c), ← l2N_abs]
  refine l2N_mono (fun i => abs_nonneg _) fun i => ?_
  rw [abs_le]
  constructor
  · have := grp_sum_mul_le (fun k => -c k) (t i)
    have e : l2N (fun k => -c k) = l2N c := by unfold l2N; simp only [neg_sq]
    rw [e] at this
    simp only [neg_mul, sum_neg_distrib] at this
    linarith
  · exact grp_sum_mul_le c (t i)

theorem grp_diag3 {α : Type*} [Fintype α] (c u : α → ℝ) {μ₀ μ₁ W : ℝ} (hμ₀ : 0 ≤ μ₀) (hW : l2N u ≤ W) :
    l2N (fun s => u s + μ₀ * |c s| + μ₁ ^ 2 * ∑ r, |c r|) ≤
      W + μ₀ * l2N c + Fintype.card α * μ₁ ^ 2 * l2N c := by
  refine (l2N_add_le _ _).trans (add_le_add ((l2N_add_le _ _).trans (add_le_add hW ?_)) ?_)
  · rw [l2N_mul_left hμ₀, l2N_abs]
  · have h0 : 0 ≤ ∑ r, |c r| := sum_nonneg fun r _ => abs_nonneg _
    rw [l2N_const (by positivity)]
    have hN : √(Fintype.card α : ℝ) * √(Fintype.card α : ℝ) = Fintype.card α :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc √(Fintype.card α : ℝ) * (μ₁ ^ 2 * ∑ r, |c r|)
        ≤ √(Fintype.card α : ℝ) * (μ₁ ^ 2 * (√(Fintype.card α : ℝ) * l2N c)) := by
          have := grp_sum_abs_le c
          gcongr
      _ = (√(Fintype.card α : ℝ) * √(Fintype.card α : ℝ)) * μ₁ ^ 2 * l2N c := by ring
      _ = _ := by rw [hN]

section Grp
variable {α E : Type*} [Fintype α] [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem grp_pt1 (c : α → ℝ) (s : α) (A : E →L[ℝ] E) (q d : α → E) {Q μ₀ μ₁ : ℝ} (hQ : 0 ≤ Q)
    (hA : ‖A‖ ≤ Q) (h0 : ‖q s‖ ≤ μ₀) (h1 : ∀ r, r ≠ s → ‖q r‖ ≤ μ₁)
    (hd : ∀ r, r ≠ s → ‖d r - A (q r)‖ ≤ Q * ‖q r‖ ^ 2) :
    ‖∑ r ∈ univ.erase s, c r • d r‖ ≤
      Q * (‖∑ r, c r • q r‖ + μ₀ * |c s| + μ₁ ^ 2 * ∑ r, |c r|) := by
  have e1 : ∑ r ∈ univ.erase s, c r • d r =
      (A (∑ r, c r • q r) - c s • A (q s)) + ∑ r ∈ univ.erase s, c r • (d r - A (q r)) := by
    have : ∑ r, c r • q r = c s • q s + ∑ r ∈ univ.erase s, c r • q r :=
      (add_sum_erase univ (fun r => c r • q r) (mem_univ s)).symm
    rw [this, map_add, map_smul, add_sub_cancel_left, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [map_smul, ← smul_add, add_sub_cancel]
  have e2 : ‖∑ r ∈ univ.erase s, c r • (d r - A (q r))‖ ≤ Q * (μ₁ ^ 2 * ∑ r, |c r|) := by
    calc _ ≤ ∑ r ∈ univ.erase s, ‖c r • (d r - A (q r))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ univ.erase s, Q * μ₁ ^ 2 * |c r| := by
          refine sum_le_sum fun r hr => ?_
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          refine mul_le_mul_of_nonneg_right ((hd r (ne_of_mem_erase hr)).trans ?_) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (h1 r (ne_of_mem_erase hr)) 2) hQ
      _ ≤ ∑ r, Q * μ₁ ^ 2 * |c r| :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun r _ _ => by positivity)
      _ = Q * (μ₁ ^ 2 * ∑ r, |c r|) := by rw [← mul_sum]; ring
  have e3 : ‖A (∑ r, c r • q r)‖ ≤ Q * ‖∑ r, c r • q r‖ :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have e4 : ‖c s • A (q s)‖ ≤ Q * (μ₀ * |c s|) := by
    rw [norm_smul, Real.norm_eq_abs]
    have : ‖A (q s)‖ ≤ Q * μ₀ := (A.le_opNorm _).trans (mul_le_mul hA h0 (norm_nonneg _) hQ)
    calc _ ≤ |c s| * (Q * μ₀) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring
  rw [e1]
  calc _ ≤ ‖A (∑ r, c r • q r) - c s • A (q s)‖ + ‖∑ r ∈ univ.erase s, c r • (d r - A (q r))‖ :=
        norm_add_le _ _
    _ ≤ (Q * ‖∑ r, c r • q r‖ + Q * (μ₀ * |c s|)) + Q * (μ₁ ^ 2 * ∑ r, |c r|) :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add e3 e4)) e2
    _ = _ := by ring

theorem grp_pt2 (c : α → ℝ) {j s : α} (hjs : s ≠ j) (A : E →L[ℝ] E) (A2 : E →L[ℝ] E →L[ℝ] E)
    (q w d : α → E) (dj : E) {Q μ₀ μ₁ μ₂ : ℝ} (hQ : 0 ≤ Q) (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hA : ‖A‖ ≤ Q) (hA2 : ‖A2‖ ≤ Q) (h0 : ‖q s‖ ≤ μ₀) (h1 : ∀ r, r ≠ s → ‖q r‖ ≤ μ₁)
    (hw : ∀ r, r ≠ j → ‖w r‖ ≤ μ₂) (hdj : ‖dj‖ ≤ Q * μ₁)
    (hd : ∀ r, r ≠ s → r ≠ j → ‖d r - A (w r) - A2 (q r) (q j)‖ ≤
      Q * (‖q r‖ + ‖q j‖ + ‖w r‖) * (‖w r‖ + ‖q r‖ * ‖q j‖)) :
    ‖c s • dj + ∑ r ∈ (univ.erase j).erase s, c r • d r‖ ≤
      Q * ((μ₁ + μ₂ + μ₁ * μ₀) * |c s| + ‖∑ r ∈ univ.erase j, c r • w r‖
        + μ₁ * ‖∑ r, c r • q r‖ + μ₁ ^ 2 * |c j|
        + (2 * μ₁ + μ₂) * ∑ r, |c r| * (if r = j then 0 else ‖w r‖ + μ₁ ^ 2)) := by
  have hqj : ‖q j‖ ≤ μ₁ := h1 j hjs.symm
  have hsj : s ∈ univ.erase j := mem_erase.2 ⟨hjs, mem_univ s⟩
  have mem : ∀ r ∈ (univ.erase j).erase s, r ≠ s ∧ r ≠ j := fun r hr =>
    ⟨ne_of_mem_erase hr, ne_of_mem_erase (mem_of_mem_erase hr)⟩
  have w1 : ∑ r ∈ (univ.erase j).erase s, c r • w r = (∑ r ∈ univ.erase j, c r • w r) - c s • w s := by
    rw [← add_sum_erase _ (fun r => c r • w r) hsj, add_sub_cancel_left]
  have q1 : ∑ r ∈ (univ.erase j).erase s, c r • q r = (∑ r, c r • q r) - c j • q j - c s • q s := by
    rw [← add_sum_erase _ (fun r => c r • q r) (mem_univ j), add_sub_cancel_left,
      ← add_sum_erase _ (fun r => c r • q r) hsj, add_sub_cancel_left]
  have e1 : ∑ r ∈ (univ.erase j).erase s, c r • d r =
      A (∑ r ∈ (univ.erase j).erase s, c r • w r) + A2 (∑ r ∈ (univ.erase j).erase s, c r • q r) (q j)
        + ∑ r ∈ (univ.erase j).erase s, c r • (d r - A (w r) - A2 (q r) (q j)) := by
    rw [← A2.flip_apply, map_sum, map_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [map_smul, map_smul, A2.flip_apply, ← smul_add, ← smul_add]
    congr 1; abel
  have b1 : ‖A (∑ r ∈ (univ.erase j).erase s, c r • w r)‖ ≤
      Q * (‖∑ r ∈ univ.erase j, c r • w r‖ + μ₂ * |c s|) := by
    refine (A.le_opNorm _).trans (mul_le_mul hA ?_ (norm_nonneg _) hQ)
    rw [w1]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hw s hjs) (abs_nonneg _)
  have b2 : ‖A2 (∑ r ∈ (univ.erase j).erase s, c r • q r) (q j)‖ ≤
      Q * (‖∑ r, c r • q r‖ + μ₁ * |c j| + μ₀ * |c s|) * μ₁ := by
    refine (A2.le_opNorm₂ _ _).trans ?_
    refine mul_le_mul (mul_le_mul hA2 ?_ (norm_nonneg _) hQ) hqj (norm_nonneg _) ?_
    · rw [q1]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_)
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hqj (abs_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
    · have : 0 ≤ μ₀ := (norm_nonneg _).trans h0
      positivity
  have b3 : ‖∑ r ∈ (univ.erase j).erase s, c r • (d r - A (w r) - A2 (q r) (q j))‖ ≤
      Q * ((2 * μ₁ + μ₂) * ∑ r, |c r| * (if r = j then 0 else ‖w r‖ + μ₁ ^ 2)) := by
    calc _ ≤ ∑ r ∈ (univ.erase j).erase s, ‖c r • (d r - A (w r) - A2 (q r) (q j))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ (univ.erase j).erase s,
            Q * (2 * μ₁ + μ₂) * (|c r| * (if r = j then 0 else ‖w r‖ + μ₁ ^ 2)) := by
          refine sum_le_sum fun r hr => ?_
          obtain ⟨hrs, hrj⟩ := mem r hr
          rw [norm_smul, Real.norm_eq_abs, ite_eq_right hrj]
          have hqr := h1 r hrs
          have hwr := hw r hrj
          have t1 : ‖q r‖ + ‖q j‖ + ‖w r‖ ≤ 2 * μ₁ + μ₂ := by linarith
          have t2 : ‖q r‖ * ‖q j‖ ≤ μ₁ ^ 2 := by
            rw [sq]; exact mul_le_mul hqr hqj (norm_nonneg _) hμ₁
          have t3 := (hd r hrs hrj).trans (mul_le_mul (mul_le_mul_of_nonneg_left t1 hQ)
            (add_le_add (le_refl ‖w r‖) t2) (by positivity) (by positivity))
          calc _ ≤ |c r| * (Q * (2 * μ₁ + μ₂) * (‖w r‖ + μ₁ ^ 2)) :=
                mul_le_mul_of_nonneg_left t3 (abs_nonneg _)
            _ = _ := by ring
      _ ≤ ∑ r, Q * (2 * μ₁ + μ₂) * (|c r| * (if r = j then 0 else ‖w r‖ + μ₁ ^ 2)) := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => ?_)
          split_ifs <;> positivity
      _ = _ := by rw [← mul_sum]; ring
  have b0 : ‖c s • dj‖ ≤ Q * (μ₁ * |c s|) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |c s| * (Q * μ₁) := mul_le_mul_of_nonneg_left hdj (abs_nonneg _)
      _ = _ := by ring
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add b0 ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3))).trans (le_of_eq ?_))
  ring

theorem grp_grp1 (c : α → ℝ) (H : α → E) (A : α → E →L[ℝ] E) (q d1 : α → α → E)
    {Q μ₀ μ₁ W : ℝ} (hQ : 0 ≤ Q) (hμ₀ : 0 ≤ μ₀) (hH : ∀ s, ‖H s‖ ≤ Q) (hA : ∀ s, ‖A s‖ ≤ Q)
    (h0 : ∀ s, ‖q s s‖ ≤ μ₀) (h1 : ∀ r s, r ≠ s → ‖q r s‖ ≤ μ₁)
    (hd : ∀ r s, r ≠ s → ‖d1 r s - A s (q r s)‖ ≤ Q * ‖q r s‖ ^ 2)
    (hW : l2N (fun s => ‖∑ r, c r • q r s‖) ≤ W) :
    l2N (fun s => ‖c s • H s + ∑ r ∈ univ.erase s, c r • d1 r s‖) ≤
      Q * (l2N c + (W + μ₀ * l2N c + Fintype.card α * μ₁ ^ 2 * l2N c)) := by
  have pt : ∀ s, ‖c s • H s + ∑ r ∈ univ.erase s, c r • d1 r s‖ ≤
      Q * (|c s| + (‖∑ r, c r • q r s‖ + μ₀ * |c s| + μ₁ ^ 2 * ∑ r, |c r|)) := by
    intro s
    have b0 : ‖c s • H s‖ ≤ Q * |c s| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hH s) (abs_nonneg _)
    have b1 := grp_pt1 c s (A s) (fun r => q r s) (fun r => d1 r s) hQ (hA s) (h0 s)
      (fun r hr => h1 r s hr) (fun r hr => hd r s hr)
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add b0 b1)
  refine (l2N_mono (fun s => norm_nonneg _) pt).trans ?_
  rw [l2N_mul_left hQ]
  refine mul_le_mul_of_nonneg_left ?_ hQ
  refine (l2N_add_le _ _).trans (add_le_add (l2N_abs c).le ?_)
  exact grp_diag3 c _ hμ₀ hW

end Grp
end CVNet
