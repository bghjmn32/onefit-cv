import EchoFit.BTail
/-! # The average first-order table is Lipschitz in the selection probabilities -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace EchoFit.BlkB

variable [Tuning] {A₁ : ℕ}

section Alg
variable {ι κ : Type*} [DecidableEq ι] (Φ : Finset ι → κ → ℝ)

omit [Tuning] in
theorem d1_mem {B : Finset ι} {j : ι} (h : j ∈ B) (i : κ) : d1 Φ B j i = 0 := by
  unfold d1; rw [Finset.insert_eq_self.mpr h, sub_self]

omit [Tuning] in
theorem d2_mem_left {B : Finset ι} {j : ι} (h : j ∈ B) (r : ι) (i : κ) : d2 Φ B j r i = 0 := by
  unfold d2; rw [d1_mem Φ h, d1_mem Φ (Finset.mem_insert_of_mem h), sub_self]

omit [Tuning] in
theorem d2_mem_right {B : Finset ι} {r : ι} (h : r ∈ B) (j : ι) (i : κ) : d2 Φ B j r i = 0 := by
  unfold d2; rw [Finset.insert_eq_self.mpr h, sub_self]

omit [Tuning] in
theorem d1_erase_step (G : Finset ι) {l r : ι} (h : l ≠ r) (i : κ) :
    d1 Φ ((insert l G).erase r) r i - d1 Φ ((G.erase l).erase r) r i = -d2 Φ ((G.erase l).erase r) r l i := by
  have h1 : (insert l G).erase r = insert l ((G.erase l).erase r) := by
    rw [Finset.erase_insert_of_ne h, Finset.erase_right_comm, Finset.insert_erase_eq_insert]
  rw [h1]; unfold d2; ring

variable [Fintype ι]

omit [Tuning] in
/-- Second-order differences after taking `l` and `r` out of the group, from those of the whole group. -/
theorem Ex_d2_erase (q : ι → ℝ) {l r : ι} (h : l ≠ r) (i : κ) :
    (1 - q r) * ((1 - q l) * Ex q (fun G => d2 Φ ((G.erase l).erase r) r l i)) = Ex q (fun G => d2 Φ G r l i) := by
  have h1 : (1 - q l) * Ex q (fun G => d2 Φ ((G.erase l).erase r) r l i)
      = Ex q (fun G => if l ∈ G then 0 else d2 Φ (G.erase r) r l i) := Ex_erase q l (fun G => d2 Φ (G.erase r) r l i)
  have h2 : (1 - q r) * Ex q (fun G => d2 Φ (G.erase r) r l i)
      = Ex q (fun G => if r ∈ G then 0 else d2 Φ G r l i) := Ex_erase q r (fun G => d2 Φ G r l i)
  have h3 : Ex q (fun G => if l ∈ G then 0 else d2 Φ (G.erase r) r l i) = Ex q (fun G => d2 Φ (G.erase r) r l i) :=
    Ex_congr fun G => by
      by_cases hl : l ∈ G
      · simp only [hl, ite_true]; rw [d2_mem_right Φ (Finset.mem_erase.mpr ⟨h, hl⟩)]
      · simp only [hl, ite_false]
  have h4 : Ex q (fun G => if r ∈ G then 0 else d2 Φ G r l i) = Ex q (fun G => d2 Φ G r l i) :=
    Ex_congr fun G => by
      by_cases hr : r ∈ G
      · simp only [hr, ite_true]; rw [d2_mem_left Φ hr]
      · simp only [hr, ite_false]
  rw [h1, h3, h2, h4]

end Alg

omit [Tuning] in
/-- Mean value inequality for a finite family, in squares. -/
theorem sum_sq_sub_le {κ : Type*} [Fintype κ] (f f' : κ → ℝ → ℝ) {M : ℝ}
    (hf : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f k) (f' k s) s)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ k, f' k s ^ 2 ≤ M) : ∑ k, (f k 1 - f k 0) ^ 2 ≤ M := by
  obtain ⟨e, he⟩ : ∃ e : κ → ℝ, ∀ k, e k = f k 1 - f k 0 := ⟨_, fun _ => rfl⟩
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => ∑ k, e k * f k s) (∑ k, e k * f' k s) s := fun s hs =>
    HasDerivAt.fun_sum fun k _ => (hf k s hs).const_mul (e k)
  obtain ⟨c, hc, h1⟩ := exists_hasDerivAt_eq_slope (fun s => ∑ k, e k * f k s) (fun s => ∑ k, e k * f' k s) zero_lt_one
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt) (fun s hs => hg s (Set.Ioo_subset_Icc_self hs))
  have h2 : ∑ k, e k * f k 1 - ∑ k, e k * f k 0 = ∑ k, e k ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [he]; ring
  rw [h2, sub_zero, div_one] at h1
  have h3 : ∑ k, e k * f' k c ≤ ∑ k, (e k ^ 2 / 2 + f' k c ^ 2 / 2) :=
    Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (e k - f' k c)]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, h1] at h3
  have h4 := hM c (Set.Ioo_subset_Icc_self hc)
  simp only [← he]
  linarith

section Tame
variable {b h m : ℕ} {ℓ A₀ : ℝ} {Φ : Finset (Fin b) → Fin b → ℝ}

omit [Tuning] in
theorem abs_d2_le (T : Tame Φ A₀ ℓ m) (B : Finset (Fin b)) (j r i : Fin b) : |d2 Φ B j r i| ≤ 4 * A₀ := by
  unfold d2 d1
  have h1 := abs_le.mp (T.bdd B i)
  have h2 := abs_le.mp (T.bdd (insert j B) i)
  have h3 := abs_le.mp (T.bdd (insert r B) i)
  have h4 := abs_le.mp (T.bdd (insert j (insert r B)) i)
  rw [abs_le]; constructor <;> linarith

omit [Tuning] in
/-- Crude bound on the second-order table, valid after any set of points has been removed. -/
theorem second_crude (T : Tame Φ A₀ ℓ m) (B : Finset (Fin b)) (c : Fin b → ℝ) :
    ∑ i, ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 Φ B j r i) ^ 2 ≤ 16 * A₀ ^ 2 * b ^ 3 * ∑ j, c j ^ 2 := by
  have h4 : 0 ≤ ∑ r, c r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ i j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 Φ B j r i) ^ 2 ≤ 16 * A₀ ^ 2 * b * ∑ j, c j ^ 2 := by
    intro i j
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h2 : ∑ r ∈ univ.filter (fun r => r ≠ j), c r ^ 2 ≤ ∑ r, c r ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have h3 : ∑ r ∈ univ.filter (fun r => r ≠ j), d2 Φ B j r i ^ 2 ≤ b * (16 * A₀ ^ 2) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _).trans ?_
      have h5 : ∀ r ∈ (univ : Finset (Fin b)), d2 Φ B j r i ^ 2 ≤ 16 * A₀ ^ 2 := fun r _ => by
        have h6 := pow_le_pow_left₀ (abs_nonneg _) (abs_d2_le T B j r i) 2
        rw [sq_abs] at h6; linarith
      refine (Finset.sum_le_sum h5).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ ≤ (∑ r, c r ^ 2) * (b * (16 * A₀ ^ 2)) :=
          mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) h4
      _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Second-order table in mean square**, for a random group: the rare large groups cost only a constant. -/
theorem Ex_second (S : Scale A₁ b h ℓ) (T : Tame Φ A₀ ℓ (2 * h)) {q : Fin b → ℝ} (h0 : ∀ j, 0 ≤ q j) (h1 : ∀ j, q j ≤ 1)
    (hs : ∑ j, q j ≤ h) (c : Fin b → ℝ) :
    Ex q (fun G => ∑ i, ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 Φ G j r i) ^ 2)
      ≤ (1 + 16 * A₀ ^ 2) * ℓ ^ 2 * ∑ j, c j ^ 2 := by
  have h4 : 0 ≤ ∑ r, c r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∀ G : Finset (Fin b), ∑ i, ∑ j, (∑ r ∈ univ.filter (fun r => r ≠ j), c r * d2 Φ G j r i) ^ 2
      ≤ ℓ ^ 2 * ∑ j, c j ^ 2 + (if 2 * h < G.card then 1 else 0) * (16 * A₀ ^ 2 * b ^ 3 * ∑ j, c j ^ 2) := by
    intro G
    by_cases hG : 2 * h < G.card
    · simp only [hG, ite_true, one_mul]
      have h5 := second_crude T G c
      have h6 : 0 ≤ ℓ ^ 2 * ∑ j, c j ^ 2 := by positivity
      linarith
    · simp only [hG, ite_false, zero_mul, add_zero]
      exact T.second G (not_lt.mp hG) c
  refine (Ex_mono h0 h1 h2).trans ?_
  rw [Ex_add, Ex_const, Ex_mul_const]
  have h3 := tail_upper S h0 h1 hs
  have hb : (1 : ℝ) ≤ b := by linarith [S.b_ge]
  have hb9 : (0 : ℝ) < (b : ℝ) ^ 9 := by have := S.b_pos; positivity
  have h5 : 1 / (b : ℝ) ^ 9 * (b : ℝ) ^ 3 ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hb9, mul_one]
    exact pow_le_pow_right₀ hb (by norm_num)
  have h6 : (1 : ℝ) ≤ ℓ ^ 2 := one_le_pow₀ S.one_le
  have h7 : Ex q (fun G => if 2 * h < G.card then 1 else 0) * (16 * A₀ ^ 2 * b ^ 3 * ∑ j, c j ^ 2)
      ≤ 16 * A₀ ^ 2 * ∑ j, c j ^ 2 := by
    calc _ ≤ 1 / (b : ℝ) ^ 9 * (16 * A₀ ^ 2 * b ^ 3 * ∑ j, c j ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 1 / (b : ℝ) ^ 9 * (b : ℝ) ^ 3 * (16 * A₀ ^ 2 * ∑ j, c j ^ 2) := by ring
      _ ≤ 1 * (16 * A₀ ^ 2 * ∑ j, c j ^ 2) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := one_mul _
  have h8 : 16 * A₀ ^ 2 * ∑ j, c j ^ 2 ≤ ℓ ^ 2 * (16 * A₀ ^ 2 * ∑ j, c j ^ 2) := le_mul_of_one_le_left (by positivity) h6
  calc _ ≤ ℓ ^ 2 * ∑ j, c j ^ 2 + ℓ ^ 2 * (16 * A₀ ^ 2 * ∑ j, c j ^ 2) := by linarith
    _ = _ := by ring

omit [Tuning] in
/-- Derivative of the average first-order table along a segment of selection probabilities. -/
theorem hasDerivAt_avg (Φ : Finset (Fin b) → Fin b → ℝ) (p δ : Fin b → ℝ) (s : ℝ) (hq : ∀ j, 0 < 1 - (p j + s * δ j))
    (r i : Fin b) :
    HasDerivAt (fun s => Ex (fun j => p j + s * δ j) (fun H => d1 Φ (H.erase r) r i))
      (-(1 / (1 - (p r + s * δ r)) * Ex (fun j => p j + s * δ j)
        (fun G => ∑ l ∈ univ.filter (fun l => l ≠ r), δ l / (1 - (p l + s * δ l)) * d2 Φ G r l i))) s := by
  refine (hasDerivAt_Ex p δ (fun H => d1 Φ (H.erase r) r i) s).congr_deriv ?_
  rw [Ex_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = r
  · subst hl
    simp only [Finset.erase_insert_eq_erase, Finset.erase_idem, sub_self, Ex_const, mul_zero, ne_eq, not_true_eq_false,
      ite_false]
  · simp only [ne_eq, hl, not_false_eq_true, ite_true]
    rw [Ex_congr fun G => d1_erase_step Φ G hl i, Ex_neg, Ex_const_mul,
      ← Ex_d2_erase Φ (fun j => p j + s * δ j) hl i]
    have h1 := (hq l).ne'
    have h2 := (hq r).ne'
    generalize Ex (fun j => p j + s * δ j) (fun G => d2 Φ ((G.erase l).erase r) r l i) = X
    generalize 1 - (p l + s * δ l) = u at *
    generalize 1 - (p r + s * δ r) = v at *
    field_simp

end Tame

/-- **The average first-order table is Lipschitz in the selection probabilities.** -/
theorem kappa_lip (A₁ : ℕ) (A₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b h : ℕ) (ℓ : ℝ), Scale A₁ b h ℓ →
    ∀ Φ : Finset (Fin b) → Fin b → ℝ, Tame Φ A₀ ℓ (2 * h) →
    ∀ p p' : Fin b → ℝ, (∀ j, 0 ≤ p j) → (∀ j, p j ≤ theta) → ∑ j, p j ≤ h →
      (∀ j, 0 ≤ p' j) → (∀ j, p' j ≤ theta) → ∑ j, p' j ≤ h →
    ∑ i, ∑ r, (Ex p (fun H => d1 Φ (H.erase r) r i) - Ex p' (fun H => d1 Φ (H.erase r) r i)) ^ 2
      ≤ C * ℓ ^ 2 * ∑ r, (p r - p' r) ^ 2 := by
  have hθ : (0 : ℝ) < 1 - theta := sub_pos.mpr theta_lt_one
  refine ⟨(1 / (1 - theta)) ^ 4 * (1 + 16 * A₀ ^ 2), by positivity, ?_⟩
  intro b h ℓ S Φ T p p' hp0 hp1 hps hp'0 hp'1 hp's
  have hθ1 : (theta : ℝ) < 1 := theta_lt_one
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin b → ℝ, ∀ j, δ j = p j - p' j := ⟨_, fun _ => rfl⟩
  have hq : ∀ s j, p' j + s * δ j = (1 - s) * p' j + s * p j := fun s j => by rw [hδ]; ring
  have hq0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, 0 ≤ p' j + s * δ j := fun s hs j => by
    rw [hq]; exact add_nonneg (mul_nonneg (by linarith [hs.2]) (hp'0 j)) (mul_nonneg hs.1 (hp0 j))
  have hq1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, p' j + s * δ j ≤ theta := fun s hs j => by
    rw [hq]
    have h1 := mul_le_mul_of_nonneg_left (hp'1 j) (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)
    have h2 := mul_le_mul_of_nonneg_left (hp1 j) hs.1
    linarith
  have hqs : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ j, (p' j + s * δ j) ≤ h := fun s hs => by
    simp only [hq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hp's (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s)
    have h2 := mul_le_mul_of_nonneg_left hps hs.1
    linarith
  have key := sum_sq_sub_le (κ := Fin b × Fin b)
    (fun k s => Ex (fun j => p' j + s * δ j) (fun H => d1 Φ (H.erase k.2) k.2 k.1))
    (fun k s => -(1 / (1 - (p' k.2 + s * δ k.2)) * Ex (fun j => p' j + s * δ j)
        (fun G => ∑ l ∈ univ.filter (fun l => l ≠ k.2), δ l / (1 - (p' l + s * δ l)) * d2 Φ G k.2 l k.1)))
    (M := (1 / (1 - theta)) ^ 4 * (1 + 16 * A₀ ^ 2) * ℓ ^ 2 * ∑ r, δ r ^ 2)
    (fun k s hs => hasDerivAt_avg Φ p' δ s (fun j => by linarith [hq1 s hs j]) k.2 k.1) ?_
  · have e1 : (fun j => p' j + 1 * δ j) = p := funext fun j => by rw [hδ]; ring
    have e0 : (fun j => p' j + 0 * δ j) = p' := funext fun j => by ring
    rw [Fintype.sum_prod_type] at key
    simp only [e1, e0] at key
    simp only [hδ] at key
    exact key
  · intro s hs
    rw [Fintype.sum_prod_type]
    have hκ : ∀ j, (1 / (1 - (p' j + s * δ j))) ^ 2 ≤ (1 / (1 - theta)) ^ 2 := fun j => by
      have h1 : (0 : ℝ) < 1 - (p' j + s * δ j) := by linarith [hq1 s hs j]
      exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hθ (by linarith [hq1 s hs j])) 2
    have hq1' : ∀ j, p' j + s * δ j ≤ 1 := fun j => by linarith [hq1 s hs j]
    have h1 : ∀ i r : Fin b, (-(1 / (1 - (p' r + s * δ r)) * Ex (fun j => p' j + s * δ j)
        (fun G => ∑ l ∈ univ.filter (fun l => l ≠ r), δ l / (1 - (p' l + s * δ l)) * d2 Φ G r l i))) ^ 2
        ≤ (1 / (1 - theta)) ^ 2 * Ex (fun j => p' j + s * δ j)
          (fun G => (∑ l ∈ univ.filter (fun l => l ≠ r), δ l / (1 - (p' l + s * δ l)) * d2 Φ G r l i) ^ 2) := by
      intro i r
      rw [neg_sq, mul_pow]
      exact mul_le_mul (hκ r) (sq_Ex_le (hq0 s hs) hq1' _) (sq_nonneg _) (sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => h1 i r).trans ?_
    simp only [← Finset.mul_sum, ← Ex_sum]
    have h2 := Ex_second S T (hq0 s hs) hq1' (hqs s hs) (fun l => δ l / (1 - (p' l + s * δ l)))
    have h3 : ∑ l, (δ l / (1 - (p' l + s * δ l))) ^ 2 ≤ (1 / (1 - theta)) ^ 2 * ∑ l, δ l ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [div_eq_mul_one_div, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (hκ l) (sq_nonneg _)
    have h4 : 0 ≤ (1 + 16 * A₀ ^ 2) * ℓ ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    calc _ ≤ (1 / (1 - theta)) ^ 2 * ((1 + 16 * A₀ ^ 2) * ℓ ^ 2 * ((1 / (1 - theta)) ^ 2 * ∑ l, δ l ^ 2)) :=
          mul_le_mul_of_nonneg_left (h2.trans h5) (sq_nonneg _)
      _ = _ := by ring

end EchoFit.BlkB
