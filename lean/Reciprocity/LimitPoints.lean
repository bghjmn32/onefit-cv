import Reciprocity.LimitCurve
/-! # The points of the envelope for large folds

`gPt K b r` is the abscissa and `aPt K b r` the ordinate of the `r`-th point. For fixed `r` they converge to `q ^ r` and `r q ^ (r-1)`;
for large `r` the ordinates are small, uniformly in `b`. -/

open Finset Filter Topology

namespace Reciprocity

/-- `C(m, r) / C(L, r)` with `m = (K-2) b` and `L = (K-1) b`. -/
noncomputable def gPt (K b r : ℕ) : ℝ := (((K - 2) * b).choose r : ℝ) / (((K - 1) * b).choose r : ℝ)

/-- `r (m)_{r-1} / (L-1)_{r-1}` with `m = (K-2) b` and `L = (K-1) b`. -/
noncomputable def aPt (K b r : ℕ) : ℝ :=
  r * (((K - 2) * b).descFactorial (r - 1) : ℝ) / (((K - 1) * b - 1).descFactorial (r - 1) : ℝ)

/-- A ratio of falling factorials is a product. -/
lemma desc_ratio (m L : ℕ) (r : ℕ) :
    (m.descFactorial r : ℝ) / (L.descFactorial r : ℝ) = ∏ i ∈ range r, ((m - i : ℕ) : ℝ) / ((L - i : ℕ) : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.descFactorial_succ, Nat.descFactorial_succ]
    push_cast
    rw [mul_div_mul_comm, mul_comm]

lemma tendsto_factor {K : ℕ} (hK : 3 ≤ K) (d i : ℕ) :
    Tendsto (fun b : ℕ => (((K - 2) * b - i : ℕ) : ℝ) / (((K - 1) * b - d - i : ℕ) : ℝ)) atTop
      (𝓝 (((K - 2 : ℕ) : ℝ) / ((K - 1 : ℕ) : ℝ))) := by
  have h2 : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - 1 by omega)
  have inv : Tendsto (fun b : ℕ => ((b : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have num : Tendsto (fun b : ℕ => ((K - 2 : ℕ) : ℝ) - i * (b : ℝ)⁻¹) atTop (𝓝 (((K - 2 : ℕ) : ℝ) - i * 0)) :=
    tendsto_const_nhds.sub (inv.const_mul _)
  have den : Tendsto (fun b : ℕ => ((K - 1 : ℕ) : ℝ) - (d + i : ℕ) * (b : ℝ)⁻¹) atTop (𝓝 (((K - 1 : ℕ) : ℝ) - (d + i : ℕ) * 0)) :=
    tendsto_const_nhds.sub (inv.const_mul _)
  have q := num.div den (by rw [mul_zero, sub_zero]; exact h2.ne')
  rw [mul_zero, mul_zero, sub_zero, sub_zero] at q
  refine q.congr' ?_
  filter_upwards [eventually_ge_atTop (d + i + 1)] with b hb
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have k1 : i ≤ (K - 2) * b := le_trans (by omega) (Nat.le_mul_of_pos_left b (show 0 < K - 2 by omega))
  have k2 : d + i ≤ (K - 1) * b := le_trans (by omega) (Nat.le_mul_of_pos_left b (show 0 < K - 1 by omega))
  rw [Nat.sub_sub, Nat.cast_sub k1, Nat.cast_sub k2]
  rw [Nat.cast_mul, Nat.cast_mul]
  show (((K - 2 : ℕ) : ℝ) - i * (b : ℝ)⁻¹) / (((K - 1 : ℕ) : ℝ) - ((d + i : ℕ) : ℝ) * (b : ℝ)⁻¹) = _
  rw [← mul_div_mul_right _ _ hb0, sub_mul, sub_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hb0, mul_one, mul_one]

lemma tendsto_gPt {K : ℕ} (hK : 3 ≤ K) (r : ℕ) :
    Tendsto (fun b => gPt K b r) atTop (𝓝 ((((K - 2 : ℕ) : ℝ) / ((K - 1 : ℕ) : ℝ)) ^ r)) := by
  have e : ∀ b, gPt K b r = ∏ i ∈ range r, (((K - 2) * b - i : ℕ) : ℝ) / (((K - 1) * b - 0 - i : ℕ) : ℝ) := fun b => by
    rw [Nat.sub_zero, ← desc_ratio]
    unfold gPt
    have f : ((r.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [mul_div_mul_left _ _ f]
  simp only [e]
  have := tendsto_finsetProd (range r) fun i _ => tendsto_factor hK 0 i
  rwa [Finset.prod_const, Finset.card_range] at this

lemma tendsto_aPt {K : ℕ} (hK : 3 ≤ K) (r : ℕ) :
    Tendsto (fun b => aPt K b r) atTop (𝓝 (r * (((K - 2 : ℕ) : ℝ) / ((K - 1 : ℕ) : ℝ)) ^ (r - 1))) := by
  have e : ∀ b, aPt K b r = r * ∏ i ∈ range (r - 1), (((K - 2) * b - i : ℕ) : ℝ) / (((K - 1) * b - 1 - i : ℕ) : ℝ) := fun b => by
    rw [← desc_ratio]; unfold aPt; rw [mul_div_assoc]
  simp only [e]
  have := tendsto_finsetProd (range (r - 1)) fun i _ => tendsto_factor hK 1 i
  rw [Finset.prod_const, Finset.card_range] at this
  exact this.const_mul _

/-- The ordinates decay geometrically in `r`, uniformly in `b ≥ 2`. -/
lemma aPt_le {K b : ℕ} (hK : 3 ≤ K) (hb : 2 ≤ b) (r : ℕ) :
    aPt K b r ≤ r * (((2 * K - 4 : ℕ) : ℝ) / ((2 * K - 3 : ℕ) : ℝ)) ^ (r - 1) := by
  have e : aPt K b r = r * ∏ i ∈ range (r - 1), (((K - 2) * b - i : ℕ) : ℝ) / (((K - 1) * b - 1 - i : ℕ) : ℝ) := by
    rw [← desc_ratio]; unfold aPt; rw [mul_div_assoc]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have c : ∀ i ∈ range (r - 1), (((K - 2) * b - i : ℕ) : ℝ) / (((K - 1) * b - 1 - i : ℕ) : ℝ)
      ≤ ((2 * K - 4 : ℕ) : ℝ) / ((2 * K - 3 : ℕ) : ℝ) := fun i _ => by
    have p1 : (0 : ℝ) < ((2 * K - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * K - 3 by omega)
    rcases Nat.eq_zero_or_pos ((K - 2) * b - i) with h | h
    · rw [h, Nat.cast_zero, zero_div]; exact div_nonneg (Nat.cast_nonneg _) p1.le
    · obtain ⟨k, rfl⟩ : ∃ k, K = k + 3 := ⟨K - 3, by omega⟩
      have s1 : k + 3 - 2 = k + 1 := by omega
      have s2 : k + 3 - 1 = k + 2 := by omega
      have s3 : 2 * (k + 3) - 4 = 2 * k + 2 := by omega
      have s4 : 2 * (k + 3) - 3 = 2 * k + 3 := by omega
      rw [s1] at h ⊢
      rw [s2, s3, s4]
      have hm : (k + 2) * b = (k + 1) * b + b := by ring
      have hpos : 0 < (k + 2) * b - 1 - i := by omega
      rw [div_le_div_iff₀ (by exact_mod_cast hpos) (by positivity)]
      have : ((k + 1) * b - i) * (2 * k + 3) ≤ (2 * k + 2) * ((k + 2) * b - 1 - i) := by
        obtain ⟨t, ht⟩ : ∃ t, (k + 1) * b = i + t := ⟨(k + 1) * b - i, by omega⟩
        have h1 : (k + 1) * b - i = t := by omega
        have h2 : (k + 2) * b - 1 - i = t + b - 1 := by omega
        rw [h1, h2]
        have h3 : t ≤ (k + 1) * b := by omega
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
        have h4 : t + (c + 2) - 1 = t + c + 1 := by omega
        rw [h4]
        nlinarith
      exact_mod_cast this
  calc ∏ i ∈ range (r - 1), (((K - 2) * b - i : ℕ) : ℝ) / (((K - 1) * b - 1 - i : ℕ) : ℝ)
      ≤ ∏ _i ∈ range (r - 1), ((2 * K - 4 : ℕ) : ℝ) / ((2 * K - 3 : ℕ) : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) c
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

end Reciprocity
