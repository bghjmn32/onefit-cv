import LengthBound.EvenEntries
/-! # The numbers of the two pairs of three by three matrices: traces

The entry bounds of `EvenEntries` become bounds on the traces of the second, third and fourth power, and `even_numbers` adds up the three parts:
190 pairs of directions, nine copies of the standard block and one trivial block. -/

open Matrix

namespace LengthBound

/-- Traces of the second, third and fourth power of a three by three matrix, from its square. -/
lemma trace_pows_of_sq {M P : Matrix (Fin 3) (Fin 3) ℝ} (h : M * M = P) : (M ^ 2).trace = P.trace ∧ (M ^ 3).trace = (P * M).trace ∧
    (M ^ 4).trace = (P * P).trace := by
  subst h
  refine ⟨by rw [pow_two], by rw [pow_succ, pow_two], ?_⟩
  rw [show 4 = 2 + 2 from rfl, pow_add, pow_two]

/-! ### Seven explicit matrices

`trivial` bounds the entries of the trivial block. For each half of the range of `r₀`, `centre` is the decimal centre of the standard block, `abs`
its absolute values and `wide` the absolute values plus the distances. -/

lemma traces_trivial {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M = !![0.000014, 0.000005, 0.094443; 0.000005, 0.000002, 0.283313; 0.000006, 0.000001, 0.000001]) :
    (M ^ 2).trace = 1700193 / 1000000000000 ∧ (M ^ 3).trace = 10993639 / 200000000000000000 ∧
    (M ^ 4).trace = 1446082722521 / 1000000000000000000000000 := by
  obtain ⟨h1, h2, h3⟩ := trace_pows_of_sq (M := M) (P := !![566879 / 1000000000000, 94523 / 1000000000000, 283321 / 100000000000;
      849979 / 500000000000, 141671 / 500000000000, 661077 / 500000000000;
      19 / 200000000000, 33 / 1000000000000, 212493 / 250000000000])
    (by subst hM; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three])
  rw [h1, h2, h3, hM]
  norm_num [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]

lemma traces_centre_low {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M = !![-0.02579, -0.00103, -0.01303; 0.07737, 0.0031, 0.03909; -0.14808, -0.00593, -0.02269]) :
    (M ^ 2).trace = 22127727 / 5000000000 ∧ (M ^ 3).trace = -(254560680161 / 1000000000000000) ∧
    (M ^ 4).trace = 839421934393581 / 50000000000000000000 := by
  obtain ⟨h1, h2, h3⟩ := trace_pows_of_sq (M := M) (P := !![12574577 / 5000000000, 503193 / 5000000000, 5914317 / 10000000000;
      -(3017589 / 400000000), -(94339 / 312500000), -(8869521 / 5000000000);
      67201143 / 10000000000, 2686911 / 10000000000, 5531287 / 2500000000])
    (by subst hM; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three])
  rw [h1, h2, h3, hM]
  norm_num [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]

lemma traces_abs_low {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M = !![0.02579, 0.00103, 0.01303; 0.07737, 0.0031, 0.03909; 0.14808, 0.00593, 0.02269]) :
    (M ^ 2).trace = 28357623 / 5000000000 ∧ (M ^ 3).trace = 370151326927 / 1000000000000000 ∧
    (M ^ 4).trace = 1381513615149309 / 50000000000000000000 := by
  obtain ⟨h1, h2, h3⟩ := trace_pows_of_sq (M := M) (P := !![417859 / 156250000, 535123 / 5000000000, 6719571 / 10000000000;
      16047333 / 2000000000, 401381 / 1250000000, 10081311 / 5000000000;
      3055089 / 400000000, 3054571 / 10000000000, 13380611 / 5000000000])
    (by subst hM; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three])
  rw [h1, h2, h3, hM]
  norm_num [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]

lemma traces_wide_low {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M = !![0.02583, 0.0011, 0.01316; 0.07748, 0.0033, 0.03948; 0.14828, 0.0063, 0.02292]) :
    (M ^ 2).trace = 57740389 / 10000000000 ∧ (M ^ 3).trace = 15211974447 / 40000000000000 ∧
    (M ^ 4).trace = 2864279401625873 / 100000000000000000000 := by
  obtain ⟨h1, h2, h3⟩ := trace_pows_of_sq (M := M) (P := !![27037817 / 10000000000, 114951 / 1000000000, 342489 / 500000000;
      20277717 / 2500000000, 172421 / 500000000, 2568503 / 1250000000;
      3858387 / 500000000, 164147 / 500000000, 3406769 / 1250000000])
    (by subst hM; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three])
  rw [h1, h2, h3, hM]
  norm_num [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]

lemma traces_centre_high {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M = !![-0.02579, -0.00116, -0.01282; 0.07737, 0.00347, 0.03845; -0.14808, -0.00664, -0.02232]) :
    (M ^ 2).trace = 21410021 / 5000000000 ∧ (M ^ 3).trace = -(3784462653 / 15625000000000) ∧
    (M ^ 4).trace = 157128099056837 / 10000000000000000000 := by
  obtain ⟨h1, h2, h3⟩ := trace_pows_of_sq (M := M) (P := !![4947521 / 2000000000, 13877 / 125000000, 2860841 / 5000000000;
      -(4637859 / 625000000), -(3330163 / 10000000000), -(17166659 / 10000000000);
      826299 / 125000000, 371171 / 1250000000, 107063 / 50000000])
    (by subst hM; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three])
  rw [h1, h2, h3, hM]
  norm_num [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]

lemma traces_abs_high {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M = !![0.02579, 0.00116, 0.01282; 0.07737, 0.00347, 0.03845; 0.14808, 0.00664, 0.02232]) :
    (M ^ 2).trace = 5662233 / 1000000000 ∧ (M ^ 3).trace = 184756215911 / 500000000000000 ∧
    (M ^ 4).trace = 1377919962712857 / 50000000000000000000 := by
  obtain ⟨h1, h2, h3⟩ := trace_pows_of_sq (M := M) (P := !![26532589 / 10000000000, 148833 / 1250000000, 3306861 / 5000000000;
      39787611 / 5000000000, 3570981 / 10000000000, 19835089 / 10000000000;
      2386833 / 312500000, 428773 / 1250000000, 662969 / 250000000])
    (by subst hM; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three])
  rw [h1, h2, h3, hM]
  norm_num [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]

lemma traces_wide_high {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M = !![0.02583, 0.00123, 0.01296; 0.07748, 0.00366, 0.03884; 0.14828, 0.00701, 0.02255]) :
    (M ^ 2).trace = 28838211 / 5000000000 ∧ (M ^ 3).trace = 189937132891 / 500000000000000 ∧
    (M ^ 4).trace = 285937067420437 / 10000000000000000000 := by
  obtain ⟨h1, h2, h3⟩ := trace_pows_of_sq (M := M) (P := !![26841981 / 10000000000, 1271223 / 10000000000, 337389 / 500000000;
      20110201 / 2500000000, 952411 / 2500000000, 5055343 / 2500000000;
      19292303 / 2500000000, 732233 / 2000000000, 27024797 / 10000000000])
    (by subst hM; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three])
  rw [h1, h2, h3, hM]
  norm_num [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]

section
variable {r₁ d₀ d₁ r₀ c₀ c₁ : ℝ} (hr₁ : r₁ = 1510250681607822 / 2788498659448375) (hd₀ : d₀ = 35773084797801 / 19519490616138625)
  (hd₁ : d₁ = 434149168609233 / 223079892755870000) (hc₀ : |1800 * c₀ - 0.388163| ≤ 0.00388163) (hc₁ : |1800 * c₁ - 0.408019| ≤ 0.00408019)
  {u : Matrix (Fin 3) (Fin 3) ℝ} (hu : u = 1 - (foldBlock r₁ - crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ - crossBlock c₀ c₁))
include hr₁ hd₀ hd₁ hc₀ hc₁ hu

/-- The bounds on the traces for the lower half of the range of `r₀`. -/
lemma traces_low (h₁ : 0.545478 ≤ r₀) (h₂ : r₀ ≤ 0.545978) :
    |(u ^ 2).trace - 0.004426| ≤ 0.000103 ∧ |(u ^ 3).trace - (-0.0002546)| ≤ 0.0000102 ∧ |(u ^ 4).trace - 0.00001679| ≤ 0.00000102 := by
  have hC : ∀ i j, |(!![-0.02579, -0.00103, -0.01303; 0.07737, 0.0031, 0.03909; -0.14808, -0.00593, -0.02269] : Matrix (Fin 3) (Fin 3) ℝ) i j|
      ≤ (!![0.02579, 0.00103, 0.01303; 0.07737, 0.0031, 0.03909; 0.14808, 0.00593, 0.02269] : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [abs_le]
  have h := abs_trace_pow_sub_le hC (hu ▸ standard_block_entries_low hr₁ hd₀ hd₁ hc₀ hc₁ h₁ h₂)
  obtain ⟨c2, c3, c4⟩ := traces_centre_low rfl
  obtain ⟨b2, b3, b4⟩ := traces_abs_low rfl
  obtain ⟨w2, w3, w4⟩ := traces_wide_low (M := !![0.02579, 0.00103, 0.01303; 0.07737, 0.0031, 0.03909; 0.14808, 0.00593, 0.02269]
      + !![0.00004, 0.00007, 0.00013; 0.00011, 0.0002, 0.00039; 0.0002, 0.00037, 0.00023])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have g2 := h 2; have g3 := h 3; have g4 := h 4
  rw [c2, b2, w2, abs_le] at g2; rw [c3, b3, w3, abs_le] at g3; rw [c4, b4, w4, abs_le] at g4
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> norm_num at g2 g3 g4 ⊢ <;> linarith

/-- The bounds on the traces for the upper half of the range of `r₀`. -/
lemma traces_high (h₁ : 0.545978 ≤ r₀) (h₂ : r₀ ≤ 0.546478) :
    |(u ^ 2).trace - 0.004282| ≤ 0.000106 ∧ |(u ^ 3).trace - (-0.0002422)| ≤ 0.0000104 ∧ |(u ^ 4).trace - 0.00001571| ≤ 0.00000104 := by
  have hC : ∀ i j, |(!![-0.02579, -0.00116, -0.01282; 0.07737, 0.00347, 0.03845; -0.14808, -0.00664, -0.02232] : Matrix (Fin 3) (Fin 3) ℝ) i j|
      ≤ (!![0.02579, 0.00116, 0.01282; 0.07737, 0.00347, 0.03845; 0.14808, 0.00664, 0.02232] : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [abs_le]
  have h := abs_trace_pow_sub_le hC (hu ▸ standard_block_entries_high hr₁ hd₀ hd₁ hc₀ hc₁ h₁ h₂)
  obtain ⟨c2, c3, c4⟩ := traces_centre_high rfl
  obtain ⟨b2, b3, b4⟩ := traces_abs_high rfl
  obtain ⟨w2, w3, w4⟩ := traces_wide_high (M := !![0.02579, 0.00116, 0.01282; 0.07737, 0.00347, 0.03845; 0.14808, 0.00664, 0.02232]
      + !![0.00004, 0.00007, 0.00014; 0.00011, 0.00019, 0.00039; 0.0002, 0.00037, 0.00023])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have g2 := h 2; have g3 := h 3; have g4 := h 4
  rw [c2, b2, w2, abs_le] at g2; rw [c3, b3, w3, abs_le] at g3; rw [c4, b4, w4, abs_le] at g4
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> norm_num at g2 g3 g4 ⊢ <;> linarith

end

/-- **The numbers of the two pairs of three by three matrices.** `r₁`, `d₀`, `d₁` come from the curve `0.18 f₅ + 0.82 f₆` of the second learner,
`r₀`, `c₀`, `c₁` lie in the intervals that `even_curve` gives for the first one. `q n` is the sum of the `n`-th powers of the eigenvalues of
`1 - S₁⁻¹ S₀` with their multiplicities (`evenCov_trace_pow`), and the first bound on `q` controls the relative entropy
(`entropy_le_of_traces`). -/
theorem even_numbers (r₀ c₀ c₁ r₁ d₀ d₁ : ℝ) (ϱ₁ : ℕ → ℝ)
    (hϱ₁ : ∀ c : ℕ, ϱ₁ c = 0.18 * ((c.choose 5 : ℝ) / (Nat.choose 1800 5 : ℝ)) + 0.82 * ((c.choose 6 : ℝ) / (Nat.choose 1800 6 : ℝ)))
    (hr₁ : r₁ = ϱ₁ 1620) (hd₀ : d₀ = ϱ₁ 1601 - ϱ₁ 1600) (hd₁ : d₁ = ϱ₁ 1621 - ϱ₁ 1620)
    (hr₀ : |r₀ - 0.545978| ≤ 0.0005) (hc₀ : |1800 * c₀ - 0.388163| ≤ 0.00388163) (hc₁ : |1800 * c₁ - 0.408019| ≤ 0.00408019)
    (t u : Matrix (Fin 3) (Fin 3) ℝ) (ht : t = 1 - (foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ + (9 : ℝ) • crossBlock c₀ c₁))
    (hu : u = 1 - (foldBlock r₁ - crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ - crossBlock c₀ c₁))
    (q : ℕ → ℝ) (hq : ∀ n, q n = 190 * ((1 - (1 + r₀) / (1 + r₁)) ^ n + (1 - (1 - r₀) / (1 - r₁)) ^ n) + 9 * (u ^ n).trace + (t ^ n).trace)
    (w : Fin 3 → ℝ) (hw : w = ![3 * (1 + 1800 * d₀), 1 + 1800 * d₀, r₁ + 1620 * d₁]) :
    4.29 ≤ 1 + 1800 * d₀ - w ⬝ᵥ (foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁)⁻¹ *ᵥ w / 10 ∧
    q 2 / 4 + q 3 / 6 + q 4 ≤ 0.016 ∧ q 2 / 2 ≤ 0.032 ∧ |q 3| ≤ 0.003 ∧ 3 * q 4 ≤ 0.001 := by
  obtain ⟨e1, e2, e3⟩ := opponent_numbers ϱ₁ hϱ₁
  rw [e1] at hr₁; rw [e2] at hd₀; rw [e3] at hd₁
  -- the trivial part is negligible
  have t0 : ∀ n, n ≠ 0 → |(t ^ n).trace|
      ≤ ((!![0.000014, 0.000005, 0.094443; 0.000005, 0.000002, 0.283313; 0.000006, 0.000001, 0.000001] : Matrix (Fin 3) (Fin 3) ℝ)
        ^ n).trace := fun n hn => by
    have h := abs_trace_pow_sub_le (B := 0) (fun i j => by simp) (ht ▸ trivial_block_entries hr₁ hd₀ hd₁ hc₀ hc₁ hr₀) n
    simpa [zero_pow hn] using h
  obtain ⟨m2, m3, m4⟩ := traces_trivial rfl
  have t2 := t0 2 (by norm_num); have t3 := t0 3 (by norm_num); have t4 := t0 4 (by norm_num)
  rw [m2, abs_le] at t2; rw [m3, abs_le] at t3; rw [m4, abs_le] at t4
  -- the paired directions
  obtain ⟨x, hx⟩ : ∃ x, x = r₁ - r₀ := ⟨_, rfl⟩
  have p1 : 1 - (1 + r₀) / (1 + r₁) = (2788498659448375 / 4298749341056197) * x := by rw [hx, hr₁]; ring
  have p2 : 1 - (1 - r₀) / (1 - r₁) = -((2788498659448375 / 1278247977840553) * x) := by rw [hx, hr₁]; ring
  refine ⟨by rw [hw]; exact conditional_variance_ge hr₁ hd₀ hd₁, ?_⟩
  have h5 := abs_le.1 hr₀
  simp only [hq, p1, p2]
  rcases le_total r₀ 0.545978 with h | h
  · obtain ⟨u2, u3, u4⟩ := traces_low hr₁ hd₀ hd₁ hc₀ hc₁ hu (by linarith) h
    rw [abs_le] at u2 u3 u4
    have x1 : 0 ≤ -x := by rw [hx, hr₁]; linarith
    have x2 : -x ≤ 0.004379 := by rw [hx, hr₁]; linarith
    have s2 := pow_le_pow_left₀ x1 x2 2
    have s3 := pow_le_pow_left₀ x1 x2 3
    have s4 := pow_le_pow_left₀ x1 x2 4
    have z2 := pow_nonneg x1 2
    have z3 := pow_nonneg x1 3
    have z4 := pow_nonneg x1 4
    refine ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith
  · obtain ⟨u2, u3, u4⟩ := traces_high hr₁ hd₀ hd₁ hc₀ hc₁ hu h (by linarith)
    rw [abs_le] at u2 u3 u4
    have x1 : 0 ≤ -x := by rw [hx, hr₁]; linarith
    have x2 : -x ≤ 0.004879 := by rw [hx, hr₁]; linarith
    have s2 := pow_le_pow_left₀ x1 x2 2
    have s3 := pow_le_pow_left₀ x1 x2 3
    have s4 := pow_le_pow_left₀ x1 x2 4
    have z2 := pow_nonneg x1 2
    have z3 := pow_nonneg x1 3
    have z4 := pow_nonneg x1 4
    refine ⟨?_, ?_, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith

end LengthBound
