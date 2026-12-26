import Freeze.TunedLearner
/-! # The second-order deletion table of a learner with a tuned quantity

Every term is moved to the full-data value of the tuned quantity. What remains is the second-order table at a fixed
value, the gradient applied to the second-order reaction of the quantity, and a remainder whose entries are square
summable. -/

open MeasureTheory ProbabilityTheory Finset CVNet
open scoped RealInnerProductSpace

namespace Freeze
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

namespace SmoothTuning
variable {S : Tuned Z H K b} {x : Pt K b → Z} {H₀ : Set H} {g : Pt K b → Finset (Pt K b) → H → H} {ℓ lam lam₂ : ℝ}

/-- Moving the tuned quantity from its value after deletions to the full-data value: first-order term plus remainder. -/
theorem abs_move_le (T : SmoothTuning S x H₀ g ℓ lam lam₂) (hℓ : 0 ≤ ℓ) (p : Pt K b) (B : Finset (Pt K b))
    (hB : B.card ≤ 2) {m : ℝ} (hg : ‖g p B (S.tune x p.1 ∅) - g p ∅ (S.tune x p.1 ∅)‖ ≤ m) :
    |S.e x p.1 B (S.tune x p.1 ∅) (x p) - S.e x p.1 B (S.tune x p.1 B) (x p)
        - ⟪g p ∅ (S.tune x p.1 ∅), S.tune x p.1 ∅ - S.tune x p.1 B⟫|
      ≤ ℓ * ‖S.tune x p.1 ∅ - S.tune x p.1 B‖ ^ 2 + m * ‖S.tune x p.1 ∅ - S.tune x p.1 B‖ := by
  have h1 := abs_sub_inner_le_of_gradient T.conv (T.grad p B hB) hℓ (T.grad_lip p B hB) (T.mem p.1 ∅ (by simp))
    (T.mem p.1 B hB)
  have h2 : |⟪g p B (S.tune x p.1 ∅) - g p ∅ (S.tune x p.1 ∅), S.tune x p.1 ∅ - S.tune x p.1 B⟫|
      ≤ m * ‖S.tune x p.1 ∅ - S.tune x p.1 B‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have e1 : S.e x p.1 B (S.tune x p.1 ∅) (x p) - S.e x p.1 B (S.tune x p.1 B) (x p)
        - ⟪g p ∅ (S.tune x p.1 ∅), S.tune x p.1 ∅ - S.tune x p.1 B⟫
      = (S.e x p.1 B (S.tune x p.1 ∅) (x p) - S.e x p.1 B (S.tune x p.1 B) (x p)
          - ⟪g p B (S.tune x p.1 ∅), S.tune x p.1 ∅ - S.tune x p.1 B⟫)
        + ⟪g p B (S.tune x p.1 ∅) - g p ∅ (S.tune x p.1 ∅), S.tune x p.1 ∅ - S.tune x p.1 B⟫ := by
    rw [inner_sub_left]; ring
  rw [e1]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Entries of the remainder of the second-order table. -/
theorem abs_remainder_le (T : SmoothTuning S x H₀ g ℓ lam lam₂) (hn : 0 < (K : ℝ) * b) (hℓ : 0 ≤ ℓ) (hl : 1 ≤ lam)
    (p q r : Pt K b) (hq : q.1 ≠ p.1) (hr : r.1 ≠ p.1) :
    |S.toCV.del2 x p q r
        - (S.e x p.1 ∅ (S.tune x p.1 ∅) (x p) - S.e x p.1 {q} (S.tune x p.1 ∅) (x p)
            - S.e x p.1 {r} (S.tune x p.1 ∅) (x p) + S.e x p.1 {r, q} (S.tune x p.1 ∅) (x p))
        - ⟪g p ∅ (S.tune x p.1 ∅), S.tune x p.1 ∅ - S.tune x p.1 {q} - S.tune x p.1 {r} + S.tune x p.1 {r, q}⟫|
      ≤ ℓ * lam / √((K : ℝ) * b) * (6 * ‖S.tune x p.1 ∅ - S.tune x p.1 {q}‖ + 2 * ‖S.tune x p.1 ∅ - S.tune x p.1 {r}‖
          + 4 * ‖S.tune x p.1 {q} - S.tune x p.1 {r, q}‖) := by
  have hs := Real.sqrt_pos.mpr hn
  have hl0 : 0 ≤ lam := zero_le_one.trans hl
  set s := √((K : ℝ) * b) with hsd
  set h0 := S.tune x p.1 ∅ with hh0
  have m0 : h0 ∈ H₀ := T.mem p.1 ∅ (by simp)
  -- the gradients after one or two deletions
  have gq : ∀ j : Pt K b, j.1 ≠ p.1 → ‖g p {j} h0 - g p ∅ h0‖ ≤ ℓ / s := by
    intro j hj
    have := T.grad_del p j ∅ (Ne.symm hj) (by simp) h0 m0
    rwa [insert_empty_eq, norm_sub_rev] at this
  have gqr : ‖g p {r, q} h0 - g p ∅ h0‖ ≤ 2 * (ℓ / s) := by
    have h1 := T.grad_del p r {q} (Ne.symm hr) (by simp) h0 m0
    rw [norm_sub_rev] at h1
    calc ‖g p {r, q} h0 - g p ∅ h0‖ ≤ ‖g p {r, q} h0 - g p {q} h0‖ + ‖g p {q} h0 - g p ∅ h0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ℓ / s + ℓ / s := add_le_add h1 (gq q hq)
      _ = _ := by ring
  -- sizes of the moves of the tuned quantity
  have a1 : ∀ j : Pt K b, j.1 ≠ p.1 → ‖h0 - S.tune x p.1 {j}‖ ≤ lam / s := by
    intro j hj
    have := T.norm_tune_sub_le hn hl0 p.1 (B := ∅) (by simp) hj
    rwa [insert_empty_eq] at this
  have a2 : ‖S.tune x p.1 {q} - S.tune x p.1 {r, q}‖ ≤ lam / s := T.norm_tune_sub_le hn hl0 p.1 (B := {q}) (by simp) hr
  have a3 : ‖h0 - S.tune x p.1 {r, q}‖ ≤ ‖h0 - S.tune x p.1 {q}‖ + ‖S.tune x p.1 {q} - S.tune x p.1 {r, q}‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have r1 := T.abs_move_le hℓ p {q} (by simp) (gq q hq)
  have r2 := T.abs_move_le hℓ p {r} (by simp) (gq r hr)
  have r3 := T.abs_move_le hℓ p {r, q} Finset.card_le_two gqr
  rw [← hh0] at r1 r2 r3
  set A := ‖h0 - S.tune x p.1 {q}‖ with hA
  set B := ‖h0 - S.tune x p.1 {r}‖ with hB
  set C := ‖S.tune x p.1 {q} - S.tune x p.1 {r, q}‖ with hC
  set D := ‖h0 - S.tune x p.1 {r, q}‖ with hD
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hC0 : 0 ≤ C := norm_nonneg _
  have hD0 : 0 ≤ D := norm_nonneg _
  have hls : ℓ / s ≤ ℓ * lam / s := div_le_div_of_nonneg_right (le_mul_of_one_le_right hℓ hl) hs.le
  have hκ : 0 ≤ ℓ * lam / s := by positivity
  have b1 : ∀ u : ℝ, 0 ≤ u → u ≤ lam / s → ℓ * u ^ 2 + ℓ / s * u ≤ ℓ * lam / s * (2 * u) := by
    intro u hu hu'
    have h1 : ℓ * u ^ 2 ≤ ℓ * lam / s * u := by
      calc ℓ * u ^ 2 = ℓ * u * u := by ring
        _ ≤ ℓ * (lam / s) * u := by gcongr
        _ = _ := by ring
    have h2 : ℓ / s * u ≤ ℓ * lam / s * u := mul_le_mul_of_nonneg_right hls hu
    linarith
  have b2 : ℓ * D ^ 2 + 2 * (ℓ / s) * D ≤ ℓ * lam / s * (4 * D) := by
    have h0' : D ≤ 2 * (lam / s) := by linarith [a1 q hq]
    have h1 : ℓ * D ^ 2 ≤ ℓ * lam / s * (2 * D) := by
      calc ℓ * D ^ 2 = ℓ * D * D := by ring
        _ ≤ ℓ * (2 * (lam / s)) * D := by gcongr
        _ = _ := by ring
    have h2 : ℓ / s * D ≤ ℓ * lam / s * D := mul_le_mul_of_nonneg_right hls hD0
    linarith
  have c1 := r1.trans (b1 A hA0 (a1 q hq))
  have c2 := r2.trans (b1 B hB0 (a1 r hr))
  have c3 := r3.trans b2
  have c4 : ℓ * lam / s * (4 * D) ≤ ℓ * lam / s * (4 * A + 4 * C) := mul_le_mul_of_nonneg_left (by linarith) hκ
  have e1 : S.toCV.del2 x p q r
        - (S.e x p.1 ∅ h0 (x p) - S.e x p.1 {q} h0 (x p) - S.e x p.1 {r} h0 (x p) + S.e x p.1 {r, q} h0 (x p))
        - ⟪g p ∅ h0, h0 - S.tune x p.1 {q} - S.tune x p.1 {r} + S.tune x p.1 {r, q}⟫
      = (S.e x p.1 {q} h0 (x p) - S.e x p.1 {q} (S.tune x p.1 {q}) (x p) - ⟪g p ∅ h0, h0 - S.tune x p.1 {q}⟫)
        + (S.e x p.1 {r} h0 (x p) - S.e x p.1 {r} (S.tune x p.1 {r}) (x p) - ⟪g p ∅ h0, h0 - S.tune x p.1 {r}⟫)
        - (S.e x p.1 {r, q} h0 (x p) - S.e x p.1 {r, q} (S.tune x p.1 {r, q}) (x p)
          - ⟪g p ∅ h0, h0 - S.tune x p.1 {r, q}⟫) := by
    show (S.e x p.1 ∅ h0 (x p) - S.e x p.1 {q} (S.tune x p.1 {q}) (x p) - S.e x p.1 {r} (S.tune x p.1 {r}) (x p)
      + S.e x p.1 {r, q} (S.tune x p.1 {r, q}) (x p)) - _ - _ = _
    simp only [inner_sub_right, inner_add_right]
    ring
  rw [e1]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add c1 c2) (c3.trans c4)).trans (le_of_eq ?_)
  ring

/-- The operator norm of the second-order table of the whole learner. -/
theorem second_le (T : SmoothTuning S x H₀ g ℓ lam lam₂) (hn : 0 < (K : ℝ) * b) (hbn : (b : ℝ) ≤ (K : ℝ) * b)
    (hℓ : 0 ≤ ℓ) (hl : 1 ≤ lam) (hl2 : 1 ≤ lam₂) (k : Fin K) (c : Pt K b → ℝ) :
    ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Pt K b => q.1 ≠ k),
        (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k ∧ r ≠ q), c r * S.toCV.del2 x (k, i) q r) ^ 2
      ≤ (23 * ℓ * (lam ^ 2 + lam₂)) ^ 2 * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2 := by
  have hs := Real.sqrt_pos.mpr hn
  have hs2 := Real.sq_sqrt hn.le
  set n := (K : ℝ) * b with hnd
  set U := univ.filter (fun r : Pt K b => r.1 ≠ k) with hU
  set V : Pt K b → Finset (Pt K b) := fun q => univ.filter (fun r : Pt K b => r.1 ≠ k ∧ r ≠ q) with hV
  have hVU : ∀ q, V q ⊆ U := fun q r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.1⟩
  have hUc : ((U.card : ℕ) : ℝ) ≤ n := by
    have h1 : U.card ≤ K * b := (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
    rw [hnd]; exact_mod_cast h1
  have hVc : ∀ q, (((V q).card : ℕ) : ℝ) ≤ n := fun q =>
    le_trans (by exact_mod_cast Finset.card_le_card (hVU q)) hUc
  set N := ∑ r ∈ U, c r ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set h0 := S.tune x k ∅ with hh0
  set ζ : Pt K b → Pt K b → H := fun q r => h0 - S.tune x k {q} - S.tune x k {r} + S.tune x k {r, q} with hζ
  set D1 : Fin b → Pt K b → Pt K b → ℝ := fun i q r => S.e x k ∅ h0 (x (k, i)) - S.e x k {q} h0 (x (k, i))
    - S.e x k {r} h0 (x (k, i)) + S.e x k {r, q} h0 (x (k, i)) with hD1
  set D2 : Fin b → Pt K b → Pt K b → ℝ := fun i q r => ⟪g (k, i) ∅ h0, ζ q r⟫ with hD2
  set D3 : Fin b → Pt K b → Pt K b → ℝ := fun i q r => S.toCV.del2 x (k, i) q r - D1 i q r - D2 i q r with hD3
  -- the table at the fixed value
  have t1 : ∑ i : Fin b, ∑ q ∈ U, (∑ r ∈ V q, c r * D1 i q r) ^ 2 ≤ ℓ ^ 2 * N := T.second k h0 (T.mem k ∅ (by simp)) c
  -- the gradient applied to the second-order reaction of the tuned quantity
  have t2 : ∑ i : Fin b, ∑ q ∈ U, (∑ r ∈ V q, c r * D2 i q r) ^ 2 ≤ ℓ ^ 2 * lam₂ ^ 2 * N := by
    have h1 : ∀ i : Fin b, ∑ q ∈ U, (∑ r ∈ V q, c r * D2 i q r) ^ 2 ≤ ℓ ^ 2 * (lam₂ ^ 2 / n * N) := by
      intro i
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.tune_two k c) (sq_nonneg ℓ))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      have e1 : ∑ r ∈ V q, c r * D2 i q r = ⟪g (k, i) ∅ h0, ∑ r ∈ V q, c r • ζ q r⟫ := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun r _ => (real_inner_smul_right _ _ _).symm
      rw [e1, ← sq_abs, ← mul_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) 2
      exact mul_le_mul_of_nonneg_right (T.grad_le (k, i) ∅ (by simp) h0 (T.mem k ∅ (by simp))) (norm_nonneg _)
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (b : ℝ) * (ℓ ^ 2 * (lam₂ ^ 2 / n * N)) = (b : ℝ) / n * (ℓ ^ 2 * lam₂ ^ 2 * N) := by ring
      _ ≤ 1 * (ℓ ^ 2 * lam₂ ^ 2 * N) := by gcongr; exact (div_le_one hn).mpr hbn
      _ = _ := one_mul _
  -- the remainder
  set a : Pt K b → ℝ := fun q => ‖h0 - S.tune x k {q}‖ with ha
  set w : Pt K b → Pt K b → ℝ := fun q r => ‖S.tune x k {q} - S.tune x k {r, q}‖ with hw
  have sa : ∑ q ∈ U, a q ^ 2 ≤ lam ^ 2 / n := by
    have := T.tune_one k ∅ (by simp)
    simpa only [insert_empty_eq] using this
  have sw : ∀ q, ∑ r ∈ U, w q r ^ 2 ≤ lam ^ 2 / n := fun q => T.tune_one k {q} (by simp)
  have t3 : ∀ i : Fin b, ∑ q ∈ U, (∑ r ∈ V q, c r * D3 i q r) ^ 2 ≤ N * (168 * (ℓ * lam) ^ 2 * lam ^ 2 / n) := by
    intro i
    refine (sum_sq_le_of_entry U V U (fun q _ => hVU q) c (D3 i)
      (fun q r => ℓ * lam / √n * (6 * a q + 2 * a r + 4 * w q r)) ?_).trans ?_
    · intro q hq r hr
      exact T.abs_remainder_le hn hℓ hl (k, i) q r (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp (hVU q hr)).2
    refine mul_le_mul_of_nonneg_left ?_ hN0
    have h1 : ∀ q, ∑ r ∈ V q, (ℓ * lam / √n * (6 * a q + 2 * a r + 4 * w q r)) ^ 2
        ≤ (ℓ * lam) ^ 2 / n * (3 * (36 * (n * a q ^ 2) + 4 * (lam ^ 2 / n) + 16 * (lam ^ 2 / n))) := by
      intro q
      calc _ ≤ ∑ r ∈ V q, (ℓ * lam) ^ 2 / n * (3 * (36 * a q ^ 2 + 4 * a r ^ 2 + 16 * w q r ^ 2)) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [mul_pow, div_pow, hs2]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [sq_nonneg (6 * a q - 2 * a r), sq_nonneg (6 * a q - 4 * w q r), sq_nonneg (2 * a r - 4 * w q r)]
        _ = (ℓ * lam) ^ 2 / n * (3 * (36 * ((V q).card * a q ^ 2) + 4 * ∑ r ∈ V q, a r ^ 2 + 16 * ∑ r ∈ V q, w q r ^ 2)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have g1 : (V q).card * a q ^ 2 ≤ n * a q ^ 2 := mul_le_mul_of_nonneg_right (hVc q) (sq_nonneg _)
            have g2 : ∑ r ∈ V q, a r ^ 2 ≤ lam ^ 2 / n :=
              (Finset.sum_le_sum_of_subset_of_nonneg (hVU q) fun _ _ _ => sq_nonneg _).trans sa
            have g3 : ∑ r ∈ V q, w q r ^ 2 ≤ lam ^ 2 / n :=
              (Finset.sum_le_sum_of_subset_of_nonneg (hVU q) fun _ _ _ => sq_nonneg _).trans (sw q)
            gcongr
    refine (Finset.sum_le_sum fun q _ => h1 q).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have g1 : n * ∑ q ∈ U, a q ^ 2 ≤ lam ^ 2 := by
      calc _ ≤ n * (lam ^ 2 / n) := mul_le_mul_of_nonneg_left sa hn.le
        _ = _ := mul_div_cancel₀ _ hn.ne'
    have g2 : (U.card : ℝ) * (lam ^ 2 / n) ≤ lam ^ 2 := by
      calc _ ≤ n * (lam ^ 2 / n) := mul_le_mul_of_nonneg_right hUc (by positivity)
        _ = _ := mul_div_cancel₀ _ hn.ne'
    have g3 : (0 : ℝ) ≤ (ℓ * lam) ^ 2 / n := by positivity
    calc _ ≤ (ℓ * lam) ^ 2 / n * (3 * (36 * lam ^ 2 + 4 * lam ^ 2 + 16 * lam ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ g3
          nlinarith
      _ = _ := by ring
  have t3' : ∑ i : Fin b, ∑ q ∈ U, (∑ r ∈ V q, c r * D3 i q r) ^ 2 ≤ 168 * (ℓ * lam) ^ 2 * lam ^ 2 * N := by
    refine (Finset.sum_le_sum fun i _ => t3 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (b : ℝ) * (N * (168 * (ℓ * lam) ^ 2 * lam ^ 2 / n)) = (b : ℝ) / n * (168 * (ℓ * lam) ^ 2 * lam ^ 2 * N) := by ring
      _ ≤ 1 * (168 * (ℓ * lam) ^ 2 * lam ^ 2 * N) := by gcongr; exact (div_le_one hn).mpr hbn
      _ = _ := one_mul _
  calc _ ≤ ∑ i : Fin b, ∑ q ∈ U, (3 * (∑ r ∈ V q, c r * D1 i q r) ^ 2 + 3 * (∑ r ∈ V q, c r * D2 i q r) ^ 2
          + 3 * (∑ r ∈ V q, c r * D3 i q r) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q _ => ?_
        have e1 : ∑ r ∈ V q, c r * S.toCV.del2 x (k, i) q r = ∑ r ∈ V q, c r * D1 i q r + ∑ r ∈ V q, c r * D2 i q r
            + ∑ r ∈ V q, c r * D3 i q r := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [hD3]; ring
        rw [e1]
        nlinarith [sq_nonneg (∑ r ∈ V q, c r * D1 i q r - ∑ r ∈ V q, c r * D2 i q r),
          sq_nonneg (∑ r ∈ V q, c r * D1 i q r - ∑ r ∈ V q, c r * D3 i q r),
          sq_nonneg (∑ r ∈ V q, c r * D2 i q r - ∑ r ∈ V q, c r * D3 i q r)]
    _ = 3 * (∑ i : Fin b, ∑ q ∈ U, (∑ r ∈ V q, c r * D1 i q r) ^ 2) + 3 * (∑ i : Fin b, ∑ q ∈ U, (∑ r ∈ V q, c r * D2 i q r) ^ 2)
          + 3 * (∑ i : Fin b, ∑ q ∈ U, (∑ r ∈ V q, c r * D3 i q r) ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 3 * (ℓ ^ 2 * N) + 3 * (ℓ ^ 2 * lam₂ ^ 2 * N) + 3 * (168 * (ℓ * lam) ^ 2 * lam ^ 2 * N) := by linarith
    _ = 3 * (1 + lam₂ ^ 2 + 168 * lam ^ 4) * (ℓ ^ 2 * N) := by ring
    _ ≤ (23 * (lam ^ 2 + lam₂)) ^ 2 * (ℓ ^ 2 * N) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h4 : 1 ≤ lam ^ 2 := one_le_pow₀ hl
        nlinarith [mul_nonneg (sq_nonneg lam) (zero_le_one.trans hl2), sq_nonneg lam₂, sq_nonneg (lam ^ 2)]
    _ = _ := by ring

end SmoothTuning

end Freeze
