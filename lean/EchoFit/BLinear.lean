import EchoFit.BMean
/-! # The response to a random group is linear in mean square -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit

variable [Tuning] {A₁ : ℕ}

namespace BlkB

omit [Tuning] in
theorem Ex_sum_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (p a : ι → ℝ) :
    Ex p (fun G => ∑ j ∈ G, a j) = ∑ j, p j * a j := by
  have h1 : ∀ G : Finset ι, ∑ j ∈ G, a j = ∑ j, if j ∈ G then a j else 0 := fun G => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Ex_congr h1, Ex_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 := Ex_ite_mem p j (a j) 0 (fun _ => 1)
  simpa [Ex_const] using h2

omit [Tuning] in
/-- Taking one point out of the group at most doubles the average of a nonnegative function. -/
theorem Ex_erase_le {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℝ} (h0 : ∀ j, 0 ≤ q j) (h1 : ∀ j, q j ≤ 1 / 2)
    (j : ι) {F : Finset ι → ℝ} (hF : ∀ G, 0 ≤ F G) : Ex q (fun G => F (G.erase j)) ≤ 2 * Ex q F := by
  have h2 := Ex_erase q j F
  have h1' : ∀ j, q j ≤ 1 := fun j => (h1 j).trans (by norm_num)
  have h3 : Ex q (fun G => if j ∈ G then 0 else F G) ≤ Ex q F := Ex_mono h0 h1' fun G => by
    split
    · exact hF G
    · exact le_refl _
  have h4 : 0 ≤ Ex q (fun G => F (G.erase j)) := Ex_nonneg h0 h1' fun G => hF _
  nlinarith [h1 j]

section
variable {b h : ℕ} {ℓ A₀ : ℝ} {Φ : Finset (Fin b) → Fin b → ℝ}

/-- Fluctuation of the first-order table over a random group. -/
theorem sum_var_d1_le (S : Scale A₁ b h ℓ) (T : Tame Φ A₀ ℓ (2 * h)) :
    ∑ i, ∑ j, Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => (d1 Φ (G.erase j) j i
        - Ex (fun _ : Fin b => (h : ℝ) / b) (fun G => d1 Φ (G.erase j) j i)) ^ 2)
      ≤ 2 * (1 + 16 * A₀ ^ 2) * ℓ ^ 2 * h := by
  have ht0 := S.ratio_nonneg
  have ht1 := S.ratio_le_one
  have ht2 : (h : ℝ) / b ≤ 1 / 2 := S.ratio_le.trans (by norm_num)
  have hbt : (b : ℝ) * (h / b) = h := mul_div_cancel₀ _ S.b_pos.ne'
  have hsum : ∑ _j : Fin b, (h : ℝ) / b ≤ h := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hbt]
  generalize (h : ℝ) / b = t at *
  have h1 : ∀ i j l : Fin b, Ex (fun _ : Fin b => t) (fun G => (d1 Φ (G.erase j) j i - d1 Φ ((insert l G).erase j) j i) ^ 2)
      ≤ 2 * Ex (fun _ : Fin b => t) (fun G =>
        (∑ r ∈ univ.filter (fun r => r ≠ j), (if r = l then 1 else 0) * d2 Φ G j r i) ^ 2) := by
    intro i j l
    by_cases hl : l = j
    · subst hl
      simp only [Finset.erase_insert_eq_erase, sub_self]
      rw [Ex_congr fun G => show (0 : ℝ) ^ 2 = 0 by norm_num, Ex_const]
      exact mul_nonneg (by norm_num) (Ex_nonneg (fun _ => ht0) (fun _ => ht1) fun G => sq_nonneg _)
    · have h2 : ∀ G : Finset (Fin b), ∑ r ∈ univ.filter (fun r => r ≠ j), (if r = l then 1 else 0) * d2 Φ G j r i
          = d2 Φ G j l i := fun G => by
        simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq' (univ.filter (fun r => r ≠ j)) l (fun r => d2 Φ G j r i)]
        simp [hl]
      simp only [h2]
      have h3 : ∀ G : Finset (Fin b), (d1 Φ (G.erase j) j i - d1 Φ ((insert l G).erase j) j i) ^ 2
          = (d2 Φ (G.erase j) j l i) ^ 2 := fun G => by
        rw [Finset.erase_insert_of_ne hl]; rfl
      rw [Ex_congr h3]
      exact Ex_erase_le (fun _ => ht0) (fun _ => ht2) j (F := fun G => (d2 Φ G j l i) ^ 2) fun G => sq_nonneg _
  have h4 : ∀ i j : Fin b, Ex (fun _ : Fin b => t) (fun G => (d1 Φ (G.erase j) j i
      - Ex (fun _ : Fin b => t) (fun G => d1 Φ (G.erase j) j i)) ^ 2)
      ≤ ∑ l, t * (2 * Ex (fun _ : Fin b => t) (fun G =>
        (∑ r ∈ univ.filter (fun r => r ≠ j), (if r = l then 1 else 0) * d2 Φ G j r i) ^ 2)) := fun i j =>
    (Ex_var_le (fun _ => ht0) (fun _ => ht1) (fun G => d1 Φ (G.erase j) j i)).trans
      (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h1 i j l) ht0)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h4 i j).trans ?_
  have h5 : ∑ i : Fin b, ∑ j : Fin b, ∑ l : Fin b, t * (2 * Ex (fun _ : Fin b => t) (fun G =>
        (∑ r ∈ univ.filter (fun r => r ≠ j), (if r = l then 1 else 0) * d2 Φ G j r i) ^ 2))
      = ∑ l : Fin b, 2 * t * Ex (fun _ : Fin b => t) (fun G => ∑ i, ∑ j,
        (∑ r ∈ univ.filter (fun r => r ≠ j), (if r = l then 1 else 0) * d2 Φ G j r i) ^ 2) := by
    simp only [Ex_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h5]
  have h6 : ∀ l ∈ (univ : Finset (Fin b)), 2 * t * Ex (fun _ : Fin b => t) (fun G => ∑ i, ∑ j,
        (∑ r ∈ univ.filter (fun r => r ≠ j), (if r = l then 1 else 0) * d2 Φ G j r i) ^ 2)
      ≤ 2 * t * ((1 + 16 * A₀ ^ 2) * ℓ ^ 2) := fun l _ => by
    have h7 := Ex_second S T (fun _ => ht0) (fun _ => ht1) hsum (fun r => if r = l then 1 else 0)
    have h8 : ∑ r, (if r = l then (1 : ℝ) else 0) ^ 2 = 1 := by simp
    rw [h8, mul_one] at h7
    exact mul_le_mul_of_nonneg_left h7 (by positivity)
  refine (Finset.sum_le_sum h6).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination 2 * ((1 + 16 * A₀ ^ 2) * ℓ ^ 2) * hbt

end

end BlkB

open BlkB in
/-- The response to a random group is linear up to `ℓ h / √b` in mean square. -/
theorem blockLinear (A₁ : ℕ) (A₀ : ℝ) : BlockLinear A₁ A₀ := by
  obtain ⟨C₁, hC₁, K⟩ := kappa_lip A₁ A₀
  obtain ⟨C₂, hC₂, M⟩ := blockMean A₁ A₀
  refine ⟨C₂ * A₁ + (C₁ + 2 * (1 + 16 * A₀ ^ 2)), by positivity, ?_⟩
  intro b h ℓ S Φ T
  have hV := sum_var_d1_le S T
  have ht0 := S.ratio_nonneg
  have ht1 := S.ratio_le_one
  have ht2 : (h : ℝ) / b ≤ theta := by
    rw [div_le_iff₀ S.b_pos]; linarith [S.few_theta, S.h_pos]
  have hbt : (b : ℝ) * (h / b) = h := mul_div_cancel₀ _ S.b_pos.ne'
  have hsum : ∑ _j : Fin b, (h : ℝ) / b ≤ h := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hbt]
  have hht : (h : ℝ) * (h / b) ≤ A₁ := S.mul_ratio_le
  have hh := S.h_ge
  have hgoal : (C₂ * A₁ + (C₁ + 2 * (1 + 16 * A₀ ^ 2))) * ℓ ^ 2 * (h : ℝ) ^ 2 / b
      = (C₂ * A₁ + (C₁ + 2 * (1 + 16 * A₀ ^ 2))) * ℓ ^ 2 * (h * (h / b)) := by ring
  rw [hgoal]
  have hK := K b h ℓ S Φ T (fun _ => (h : ℝ) / b) (fun _ => 0) (fun _ => ht0) (fun _ => ht2) hsum
    (fun _ => le_refl _) (fun _ => theta_pos.le) (by simp)
  have hM := M b h ℓ S Φ T (fun _ => (h : ℝ) / b) (fun _ => ht0) (fun _ => ht2) hsum
  simp only [Ex_zero, Finset.erase_empty, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hK hM
  generalize (h : ℝ) / b = t at *
  have hbt2 : (b : ℝ) * t ^ 2 = h * t := by rw [sq, ← mul_assoc, hbt]
  rw [hbt2] at hK hM
  obtain ⟨ν, hν⟩ : ∃ ν : Fin b → Finset (Fin b) → ℝ, ∀ i G, ν i G = Φ ∅ i - Φ G i - ∑ j ∈ G, d1 Φ ∅ j i :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hν]
  have hE : ∀ i, Ex (fun _ : Fin b => t) (ν i) = -(Ex (fun _ : Fin b => t) (fun G => Φ G i) - Φ ∅ i + ∑ j, t * d1 Φ ∅ j i) := by
    intro i
    rw [Ex_congr (hν i), Ex_sub, Ex_sub, Ex_const, Ex_sum_mem]; ring
  have h1 : ∀ i, Ex (fun _ : Fin b => t) (fun G => ν i G ^ 2)
      = Ex (fun _ : Fin b => t) (fun G => (ν i G - Ex (fun _ : Fin b => t) (ν i)) ^ 2)
        + (Ex (fun _ : Fin b => t) (fun G => Φ G i) - Φ ∅ i + ∑ j, t * d1 Φ ∅ j i) ^ 2 := by
    intro i
    have h2 := Ex_sq_eq (fun _ : Fin b => t) (ν i) 0
    simp only [sub_zero] at h2
    rw [h2]
    congr 1
    rw [hE, neg_sq]
  have h3 : ∀ i j (G : Finset (Fin b)), (ν i G - ν i (insert j G)) ^ 2 ≤ (d1 Φ (G.erase j) j i - d1 Φ ∅ j i) ^ 2 := by
    intro i j G
    by_cases hj : j ∈ G
    · rw [Finset.insert_eq_self.mpr hj, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [Finset.erase_eq_of_notMem hj, hν, hν, Finset.sum_insert hj]
      refine le_of_eq ?_
      unfold d1; ring
  have h4 : ∀ i, Ex (fun _ : Fin b => t) (fun G => (ν i G - Ex (fun _ : Fin b => t) (ν i)) ^ 2)
      ≤ ∑ j, t * (Ex (fun _ : Fin b => t) (fun G => (d1 Φ (G.erase j) j i
          - Ex (fun _ : Fin b => t) (fun G => d1 Φ (G.erase j) j i)) ^ 2)
        + (Ex (fun _ : Fin b => t) (fun G => d1 Φ (G.erase j) j i) - d1 Φ ∅ j i) ^ 2) := by
    intro i
    refine (Ex_var_le (fun _ => ht0) (fun _ => ht1) (ν i)).trans (Finset.sum_le_sum fun j _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ ht0
    rw [← Ex_sq_eq]
    exact Ex_mono (fun _ => ht0) (fun _ => ht1) (h3 i j)
  rw [Ex_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin b))) => h4 i
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h5
  have hℓ : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  have hht0 : 0 ≤ (h : ℝ) * t := mul_nonneg (by linarith) ht0
  have h6 : C₂ * ℓ ^ 2 * (h * t) ^ 2 ≤ C₂ * ℓ ^ 2 * (A₁ * (h * t)) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₂ hℓ)
    rw [sq]; exact mul_le_mul_of_nonneg_right hht hht0
  have h7 : C₁ * ℓ ^ 2 * (h * t) ≤ C₁ * ℓ ^ 2 * h :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) ht1) (mul_nonneg hC₁ hℓ)
  have h8 := mul_le_mul_of_nonneg_left (add_le_add hV (hK.trans h7)) ht0
  have h9 := add_le_add (h5.trans h8) (hM.trans h6)
  refine h9.trans (le_of_eq ?_)
  ring

end EchoFit
