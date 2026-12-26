import Reciprocity.Curve
/-! # The curve in terms of the shares of the orders, and concave majorants

The share `p r` is the part of the second moment that is carried jointly by exactly `r` training rows. The correlation of two models that
share `c` rows and the slope are both linear in the shares, so the slope is at most the value, at the correlation, of every concave
function that lies above the points `(c.choose r / L.choose r, ordWt L m r)`. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

/-- The weight of the order `r` in the slope at `m`, for training size `L`: `r (m)_{r-1} / (L-1)_{r-1}`. -/
noncomputable def ordWt (L m r : ℕ) : ℝ := r * (m.descFactorial (r - 1) : ℝ) / ((L - 1).descFactorial (r - 1) : ℝ)

lemma ordWt_eq {L m r : ℕ} (hL : 1 ≤ L) (hr : r ≤ L) :
    (L : ℝ) * (((m + 1).choose r : ℝ) - m.choose r) / L.choose r = ordWt L m r := by
  unfold ordWt
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  have h1 : ((m + 1).choose (j + 1) : ℝ) - m.choose (j + 1) = m.choose j := by
    rw [Nat.choose_succ_succ]; push_cast; ring
  have h2 : ((M : ℝ) + 1) * M.choose j = (M + 1).choose (j + 1) * ((j : ℝ) + 1) := by exact_mod_cast Nat.add_one_mul_choose_eq M j
  have p1 : (0 : ℝ) < M.choose j := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < (M + 1).choose (j + 1) := by exact_mod_cast Nat.choose_pos hr
  have p3 : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [h1, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [div_eq_div_iff p2.ne' (mul_pos p3 p1).ne']
  linear_combination ((m.choose j : ℝ) * j.factorial) * h2

section Sequence
variable {L m c : ℕ}

/-- The order shares of a curve that is a combination of binomial coefficients with nonnegative weights. -/
theorem seq_shares {R d : ℕ → ℝ} (hR : ∀ c ≤ L, R c = ∑ k ∈ range (L + 1), (c.choose k : ℝ) * d k) (hd : ∀ k ≤ L, 0 ≤ d k)
    (hm : m + 1 ≤ L) :
    ∃ p : ℕ → ℝ, (∀ r, 0 ≤ p r) ∧ ∑ r ∈ range (L + 1), p r = 1 ∧
      (∀ c ≤ L, R c = R L * ∑ r ∈ range (L + 1), p r * ((c.choose r : ℝ) / L.choose r)) ∧
      L * (R (m + 1) - R m) = R L * ∑ r ∈ range (L + 1), p r * ordWt L m r := by
  have cp : ∀ r ∈ range (L + 1), (0 : ℝ) < L.choose r := fun r hr => by
    exact_mod_cast Nat.choose_pos (by have := Finset.mem_range.1 hr; omega)
  have c0 : ∀ r ∈ range (L + 1), 0 ≤ d r := fun r hr => hd r (by have := Finset.mem_range.1 hr; omega)
  have d0 : ∀ r ∈ range (L + 1), 0 ≤ (L.choose r : ℝ) * d r := fun r hr => mul_nonneg (cp r hr).le (c0 r hr)
  have eD := hR L le_rfl
  have key : ∃ p : ℕ → ℝ, (∀ r, 0 ≤ p r) ∧ ∑ r ∈ range (L + 1), p r = 1 ∧
      ∀ r ∈ range (L + 1), (L.choose r : ℝ) * d r = R L * p r := by
    rcases (Finset.sum_nonneg d0).eq_or_lt with h0 | h0
    · refine ⟨fun r => if r = 0 then 1 else 0, fun r => by dsimp only; split_ifs <;> norm_num, ?_, fun r hr => ?_⟩
      · rw [Finset.sum_ite_eq' (range (L + 1)) 0 fun _ => (1 : ℝ), ite_eq_left (Finset.mem_range.2 (by omega))]
      · rw [(Finset.sum_eq_zero_iff_of_nonneg d0).1 h0.symm r hr, eD, ← h0, zero_mul]
    · rw [← eD] at h0
      refine ⟨fun r => if r ≤ L then (L.choose r : ℝ) * d r / R L else 0, fun r => ?_, ?_, fun r hr => ?_⟩
      · dsimp only
        split_ifs with hr
        · exact div_nonneg (d0 r (Finset.mem_range.2 (by omega))) h0.le
        · exact le_rfl
      · rw [Finset.sum_congr rfl fun r hr => ite_eq_left (show r ≤ L by have := Finset.mem_range.1 hr; omega), ← Finset.sum_div, ← eD,
          div_self h0.ne']
      · dsimp only
        rw [ite_eq_left (show r ≤ L by have := Finset.mem_range.1 hr; omega)]; field_simp
  obtain ⟨p, p0, p1, p2⟩ := key
  refine ⟨p, p0, p1, fun c hc => ?_, ?_⟩
  · rw [hR c hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have := (cp r hr).ne'
    rw [← mul_assoc, ← p2 r hr]; field_simp
  · rw [hR _ hm, hR _ (show m ≤ L by omega), ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have := (cp r hr).ne'
    rw [← ordWt_eq (by omega) (show r ≤ L by have := Finset.mem_range.1 hr; omega), ← mul_assoc, ← p2 r hr]; field_simp

lemma ratio_mem (hc : c ≤ L) {r : ℕ} (hr : r ≤ L) : (c.choose r : ℝ) / L.choose r ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) < L.choose r := by exact_mod_cast Nat.choose_pos hr
  refine ⟨by positivity, (div_le_one h1).2 ?_⟩
  exact_mod_cast Nat.choose_le_choose r hc

/-- Every concave function above the points bounds the slope of such a curve. -/
theorem seq_envelope {R d : ℕ → ℝ} (hR : ∀ c ≤ L, R c = ∑ k ∈ range (L + 1), (c.choose k : ℝ) * d k) (hd : ∀ k ≤ L, 0 ≤ d k)
    (hc : c ≤ L) (hm : m + 1 ≤ L) {A : ℝ → ℝ} (hA : ConcaveOn ℝ (Set.Icc 0 1) A)
    (hA1 : ∀ r ≤ L, ordWt L m r ≤ A ((c.choose r : ℝ) / L.choose r)) :
    L * (R (m + 1) - R m) ≤ A (R c / R L) * R L := by
  obtain ⟨p, p0, p1, p2, p3⟩ := seq_shares hR hd hm
  have hD : 0 ≤ R L := by
    rw [hR L le_rfl]
    exact Finset.sum_nonneg fun r hr => mul_nonneg (Nat.cast_nonneg _) (hd r (by have := Finset.mem_range.1 hr; omega))
  rw [p3, mul_comm]
  rcases hD.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, mul_zero]
  · refine mul_le_mul_of_nonneg_right ?_ hD
    have e : R c / R L = ∑ r ∈ range (L + 1), p r * ((c.choose r : ℝ) / L.choose r) := by
      rw [p2 c hc]; field_simp
    have hr : ∀ r ∈ range (L + 1), r ≤ L := fun r hr => by have := Finset.mem_range.1 hr; omega
    have J := hA.le_map_sum (t := range (L + 1)) (w := p) (p := fun r => (c.choose r : ℝ) / L.choose r) (fun r _ => p0 r) p1
      fun r hr' => ratio_mem hc (hr r hr')
    simp only [smul_eq_mul] at J
    rw [e]
    exact (Finset.sum_le_sum fun r hr' => mul_le_mul_of_nonneg_left (hA1 r (hr r hr')) (p0 r)).trans J

end Sequence

section Shares
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {L m c : ℕ}

/-- The order shares: the correlation curve and the slope are averages over the orders. -/
theorem order_shares (h : SqAt T P ν L) (hm : m + 1 ≤ L) :
    ∃ p : ℕ → ℝ, (∀ r, 0 ≤ p r) ∧ ∑ r ∈ range (L + 1), p r = 1 ∧
      (∀ c ≤ L, ov T P ν L c = ov T P ν L L * ∑ r ∈ range (L + 1), p r * ((c.choose r : ℝ) / L.choose r)) ∧
      L * (ov T P ν L (m + 1) - ov T P ν L m) = ov T P ν L L * ∑ r ∈ range (L + 1), p r * ordWt L m r :=
  seq_shares (fun _ hc => ov_eq_sum h hc) (fun _ hk => coef_nonneg h hk) hm

/-- Every concave function above the points bounds the slope at the correlation of two models that share `c` rows. -/
theorem envelope_le (h : SqAt T P ν L) (hc : c ≤ L) (hm : m + 1 ≤ L) {A : ℝ → ℝ} (hA : ConcaveOn ℝ (Set.Icc 0 1) A)
    (hA1 : ∀ r ≤ L, ordWt L m r ≤ A ((c.choose r : ℝ) / L.choose r)) :
    L * (ov T P ν L (m + 1) - ov T P ν L m) ≤ A (ov T P ν L c / ov T P ν L L) * ov T P ν L L :=
  seq_envelope (fun _ hc => ov_eq_sum h hc) (fun _ hk => coef_nonneg h hk) hc hm hA hA1

end Shares

end Reciprocity
