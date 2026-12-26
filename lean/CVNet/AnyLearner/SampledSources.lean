import CVNet.Comb
import CVNet.Design.Unbiased
import CVNet.AnyLearner.QuadraticStability
/-! # The quadratic form read from sampled sources, with or without random signs

In each fold `h` of the `b` points are drawn uniformly without replacement, independently across folds; optionally every point
carries an independent uniform sign. `sampledForm` is the inverse-probability-weighted reading of
`Qform M` from the sampled points. It is unbiased. The second moment of the error, and of the error
for the difference of two tables, is bounded by sums over the full tables; no operator norm of
a sampled sub-table is needed. -/

open Finset

namespace CVNet
variable {K b : ℕ}

theorem pair_ratio_le {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) :
    0 ≤ ((h : ℝ) * ((h : ℝ) - 1)) / ((b : ℝ) * ((b : ℝ) - 1)) ∧
      ((h : ℝ) * ((h : ℝ) - 1)) / ((b : ℝ) * ((b : ℝ) - 1)) ≤ ((h : ℝ) / b) ^ 2 := by
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h2 : (h : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith)), ?_⟩
  rcases (by linarith : (1 : ℝ) ≤ b).eq_or_lt with h3 | h3
  · rw [← h3, sub_self, mul_zero, div_zero]; positivity
  · rw [div_pow, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
    have h4 : 0 ≤ (h : ℝ) * b * (b - h) := by
      have : 0 ≤ (b : ℝ) - h := by linarith
      positivity
    nlinarith

/-- Second moment of a sum over the sampled points of one fold. -/
theorem foldMean_sum_sq_le {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (w : Fin b → ℝ) :
    dsg_foldMean h (fun s => (∑ i ∈ s, w i) ^ 2)
      ≤ ((h : ℝ) / b) ^ 2 * (∑ i, w i) ^ 2 + (h : ℝ) / b * ∑ i, w i ^ 2 := by
  obtain ⟨h1, h2⟩ := pair_ratio_le hh hb
  rw [dsg_fold_sq hh hb]
  have h3 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine add_le_add (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) (mul_le_mul_of_nonneg_right ?_ h3)
  linarith

/-- Two given distinct points are both sampled with probability at most `(h/b)²`. -/
theorem srcMean_pair_le {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) {p q : Pt K b} (hpq : p ≠ q) :
    srcMean h (fun a : Fin K → Finset (Fin b) => if p.2 ∈ a p.1 ∧ q.2 ∈ a q.1 then (1 : ℝ) else 0) ≤ ((h : ℝ) / b) ^ 2 := by
  obtain ⟨k, i⟩ := p
  obtain ⟨l, j⟩ := q
  by_cases hkl : k = l
  · subst hkl
    have hij : i ≠ j := fun e => hpq (by rw [e])
    show srcMean h (fun a : Fin K → Finset (Fin b) => if i ∈ a k ∧ j ∈ a k then (1 : ℝ) else 0) ≤ _
    rw [dsg_srcMean_one hb k fun s => if i ∈ s ∧ j ∈ s then (1 : ℝ) else 0, dsg_fold_incl2 hh hb hij]
    exact (pair_ratio_le hh hb).2
  · show srcMean h (fun a : Fin K → Finset (Fin b) => if i ∈ a k ∧ j ∈ a l then (1 : ℝ) else 0) ≤ _
    rw [dsg_srcMean_two hb hkl fun s t => if i ∈ s ∧ j ∈ t then (1 : ℝ) else 0]
    have e : ∀ s : Finset (Fin b), dsg_foldMean h (fun t => if i ∈ s ∧ j ∈ t then (1 : ℝ) else 0)
        = (if i ∈ s then 1 else 0) * ((h : ℝ) / b) := by
      intro s
      rw [← dsg_fold_incl hh hb j]
      by_cases hs : i ∈ s
      · simp [hs]
      · simp [hs, dsg_foldMean_const hb]
    simp only [e]
    unfold dsg_foldMean
    rw [dsg_avg_mul_const]
    have := dsg_fold_incl hh hb i
    unfold dsg_foldMean at this
    rw [this, sq]

/-- Expected sum over sampled pairs `(j, j')` of the squared sum over sampled points of other folds. The
points summed over lie in folds other than those of `j` and `j'`, so the draws are independent. -/
theorem srcMean_offDiag_le {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (Y : Pt K b → Pt K b → Pt K b → ℝ)
    (hY : ∀ i j j', i.1 = j.1 ∨ i.1 = j'.1 → Y i j j' = 0) :
    srcMean h (fun a => ∑ p ∈ (srcPts a).offDiag, (∑ i ∈ srcPts a, Y i p.1 p.2) ^ 2)
      ≤ K * ((h : ℝ) / b) ^ 2 * (((h : ℝ) / b) ^ 2 * (∑ j, ∑ j', ∑ k : Fin K, (∑ v : Fin b, Y (k, v) j j') ^ 2)
          + (h : ℝ) / b * ∑ j, ∑ j', ∑ k : Fin K, ∑ v : Fin b, Y (k, v) j j' ^ 2) := by
  set ρ : ℝ := (h : ℝ) / b with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  -- one fold `k`, one pair
  have h1 : ∀ (j j' : Pt K b) (k : Fin K), j ≠ j' →
      srcMean h (fun a : Fin K → Finset (Fin b) =>
          (if j.2 ∈ a j.1 ∧ j'.2 ∈ a j'.1 then (1 : ℝ) else 0) * (∑ v ∈ a k, Y (k, v) j j') ^ 2)
        ≤ ρ ^ 2 * (ρ ^ 2 * (∑ v : Fin b, Y (k, v) j j') ^ 2 + ρ * ∑ v : Fin b, Y (k, v) j j' ^ 2) := by
    intro j j' k hjj
    by_cases hk : k = j.1 ∨ k = j'.1
    · have h0 : ∀ v, Y (k, v) j j' = 0 := fun v => hY _ _ _ hk
      simp only [h0, Finset.sum_const_zero]
      norm_num
      exact (dsg_srcMean_const hb 0).le
    · push Not at hk
      rw [← dsg_srcMean_resample hb k]
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hk.1), Function.update_of_ne (Ne.symm hk.2)]
      have e : ∀ a : Fin K → Finset (Fin b), dsg_foldMean h (fun s =>
          (if j.2 ∈ a j.1 ∧ j'.2 ∈ a j'.1 then (1 : ℝ) else 0) * (∑ v ∈ s, Y (k, v) j j') ^ 2)
          = (if j.2 ∈ a j.1 ∧ j'.2 ∈ a j'.1 then (1 : ℝ) else 0)
            * dsg_foldMean h (fun s => (∑ v ∈ s, Y (k, v) j j') ^ 2) := by
        intro a; unfold dsg_foldMean; exact dsg_avg_const_mul _ _ _
      simp only [e]
      rw [dsg_srcMean_mul_const]
      refine mul_le_mul (srcMean_pair_le hh hb hjj) (foldMean_sum_sq_le hh hb _) ?_ (by positivity)
      exact dsg_avg_nonneg fun s _ => sq_nonneg _
  -- expand the sum over sampled pairs
  have h2 : ∀ a : Fin K → Finset (Fin b), ∑ p ∈ (srcPts a).offDiag, (∑ i ∈ srcPts a, Y i p.1 p.2) ^ 2
      ≤ ∑ j, ∑ j', if j ≠ j' then K * ∑ k : Fin K,
          (if j.2 ∈ a j.1 ∧ j'.2 ∈ a j'.1 then (1 : ℝ) else 0) * (∑ v ∈ a k, Y (k, v) j j') ^ 2 else 0 := by
    intro a
    have e1 : (srcPts a).offDiag = (univ : Finset (Pt K b × Pt K b)).filter
        (fun p => (p.1.2 ∈ a p.1.1 ∧ p.2.2 ∈ a p.2.1) ∧ p.1 ≠ p.2) := by
      ext p
      simp only [mem_offDiag, dsg_mem_srcPts, mem_filter, mem_univ, true_and]
      tauto
    rw [e1, Finset.sum_filter, Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b)]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
    by_cases hjj : j ≠ j'
    · by_cases hm : j.2 ∈ a j.1 ∧ j'.2 ∈ a j'.1
      · simp only [hm, hjj, and_self, ite_true, one_mul, ne_eq, not_false_eq_true]
        rw [dsg_sum_srcPts]
        exact dsg_sq_sum_fin_le _
      · simp only [hm, false_and, ite_false, hjj, ne_eq, not_false_eq_true, ite_true, zero_mul, Finset.sum_const_zero,
          mul_zero, le_refl]
    · simp only [hjj, and_false, ite_false, le_refl]
  refine (dsg_srcMean_mono fun a _ => h2 a).trans ?_
  rw [dsg_srcMean_sum]
  calc ∑ j, srcMean h (fun a : Fin K → Finset (Fin b) => ∑ j', if j ≠ j' then K * ∑ k : Fin K,
          (if j.2 ∈ a j.1 ∧ j'.2 ∈ a j'.1 then (1 : ℝ) else 0) * (∑ v ∈ a k, Y (k, v) j j') ^ 2 else 0)
      ≤ ∑ j, ∑ j', K * ∑ k : Fin K, ρ ^ 2 * (ρ ^ 2 * (∑ v : Fin b, Y (k, v) j j') ^ 2 + ρ * ∑ v : Fin b, Y (k, v) j j' ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [dsg_srcMean_sum]
        refine Finset.sum_le_sum fun j' _ => ?_
        by_cases hjj : j ≠ j'
        · simp only [hjj, ne_eq, not_false_eq_true, ite_true]
          rw [dsg_srcMean_const_mul, dsg_srcMean_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h1 j j' k hjj) (Nat.cast_nonneg _)
        · simp only [hjj, ite_false]
          rw [dsg_srcMean_const hb]
          have : ∀ k : Fin K, 0 ≤ ρ ^ 2 * (ρ ^ 2 * (∑ v : Fin b, Y (k, v) j j') ^ 2 + ρ * ∑ v : Fin b, Y (k, v) j j' ^ 2) := by
            intro k
            have : 0 ≤ ∑ v : Fin b, Y (k, v) j j' ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            positivity
          exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => this k)
    _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        ring

/-- One reading of the quadratic form `Qform M`: sources `a`, signs `e`. With `signed = false` the
signs are ignored. -/
noncomputable def sampledForm (signed : Bool) (h : ℕ) (M : Pt K b → Pt K b → ℝ) (a : Fin K → Finset (Fin b))
    (e : Pt K b → Bool) : ℝ :=
  ((b : ℝ) / h) ^ 2 * (if signed then
      ∑ i ∈ srcPts a, (∑ j ∈ srcPts a, sg (e j) * M i j) * (∑ j ∈ srcPts a, sg (e j) * M j i)
    else ∑ i ∈ srcPts a, ∑ j ∈ srcPts a, M i j * M j i) / ((K : ℝ) * b)

/-- `Qform` of a table that vanishes inside the folds. -/
theorem Qform_of_zero {M : Pt K b → Pt K b → ℝ} : Qform M = (∑ i, ∑ j, if i.1 = j.1 then 0 else M i j * M j i) / ((K : ℝ) * b) := rfl

theorem sum_srcPts_of_zero {M : Pt K b → Pt K b → ℝ} (hM : ∀ i j : Pt K b, i.1 = j.1 → M i j = 0) (a : Fin K → Finset (Fin b)) :
    ∑ i ∈ srcPts a, ∑ j ∈ srcPts a, M i j * M j i
      = ∑ i ∈ srcPts a, ∑ j ∈ srcPts a, if i.1 = j.1 then 0 else M i j * M j i := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h, hM i j h, zero_mul]
  · rw [ite_eq_right h]

/-- **Unbiasedness of one reading.** -/
theorem mean_sampledForm (signed : Bool) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) {M : Pt K b → Pt K b → ℝ}
    (hM : ∀ i j : Pt K b, i.1 = j.1 → M i j = 0) :
    srcMean h (fun a => signMean fun e => sampledForm signed h M a e) = Qform M := by
  have h1 : ∀ a : Fin K → Finset (Fin b), signMean (fun e => sampledForm signed h M a e)
      = ((b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a, if i.1 = j.1 then 0 else M i j * M j i) / ((K : ℝ) * b) := by
    intro a
    unfold sampledForm
    rw [dsg_signMean_div_const, dsg_signMean_const_mul, ← sum_srcPts_of_zero hM a]
    cases signed
    · simp only [Bool.false_eq_true, ite_false, dsg_signMean_const]
    · simp only [ite_true]; rw [dsg_sign_mean]
  simp only [h1]
  rw [dsg_srcMean_div_const, dsg_src_unbiased hh hb fun i j => M i j * M j i]
  rfl

/-- **Second moment of the reading error for the difference of two tables.** -/
theorem mean_sq_sampledForm_sub (signed : Bool) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ b) (hK : 1 ≤ K) {M N : Pt K b → Pt K b → ℝ}
    (hM : ∀ i j : Pt K b, i.1 = j.1 → M i j = 0) (hN : ∀ i j : Pt K b, i.1 = j.1 → N i j = 0) :
    srcMean h (fun a => signMean fun e =>
        (sampledForm signed h M a e - sampledForm signed h N a e - (Qform M - Qform N)) ^ 2)
      ≤ 8 / h * (∑ i, ∑ j, (M i j * M j i - N i j * N j i) ^ 2)
        + 4 * K / ((K : ℝ) * b) ^ 2 * ((∑ j, ∑ j', ∑ k : Fin K, (∑ v : Fin b, (M (k, v) j * M j' (k, v) - N (k, v) j * N j' (k, v))) ^ 2)
          + (b : ℝ) / h * ∑ j, ∑ j', ∑ k : Fin K, ∑ v : Fin b, (M (k, v) j * M j' (k, v) - N (k, v) j * N j' (k, v)) ^ 2) := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hh.trans hb
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by positivity
  set c : ℝ := ((b : ℝ) / h) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set q : Pt K b → Pt K b → ℝ := fun i j => M i j * M j i - N i j * N j i with hq
  set Y : Pt K b → Pt K b → Pt K b → ℝ := fun i j j' => M i j * M j' i - N i j * N j' i with hY
  have hY0 : ∀ i j j', i.1 = j.1 ∨ i.1 = j'.1 → Y i j j' = 0 := by
    intro i j j' hor
    rcases hor with h1 | h1
    · simp only [hY, hM i j h1, hN i j h1, zero_mul, sub_zero]
    · simp only [hY, hM j' i h1.symm, hN j' i h1.symm, mul_zero, sub_zero]
  -- error of the unsigned reading
  let E : (Fin K → Finset (Fin b)) → ℝ := fun a =>
    c * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a, if i.1 = j.1 then 0 else q i j) - ∑ i, ∑ j, if i.1 = j.1 then 0 else q i j
  have hE : srcMean h (fun a => E a ^ 2) ≤ 4 * K * K * (b : ℝ) ^ 2 / h * ∑ i, ∑ j, q i j ^ 2 := by
    refine (dsg_src_var hh hb q).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : i.1 = j.1
    · rw [ite_eq_left h1]; exact sq_nonneg _
    · rw [ite_eq_right h1]
  -- error added by the signs
  let S : (Fin K → Finset (Fin b)) → (Pt K b → Bool) → ℝ := fun a e =>
    if signed then ∑ p ∈ (srcPts a).offDiag, (sg (e p.1) * sg (e p.2)) * ∑ i ∈ srcPts a, Y i p.1 p.2 else 0
  have hSm : ∀ a, signMean (fun e => S a e ^ 2) ≤ 2 * ∑ p ∈ (srcPts a).offDiag, (∑ i ∈ srcPts a, Y i p.1 p.2) ^ 2 := by
    intro a
    cases signed
    · have h0 : ∀ e : Pt K b → Bool, S a e ^ 2 = 0 := fun e => by simp [S]
      rw [dsg_signMean_congr h0, dsg_signMean_const]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun p _ => sq_nonneg (∑ i ∈ srcPts a, Y i p.1 p.2))
    · simp only [S, ite_true]
      exact dsg_sign_quad_le (srcPts a) fun j j' => ∑ i ∈ srcPts a, Y i j j'
  have hdec : ∀ a e, sampledForm signed h M a e - sampledForm signed h N a e - (Qform M - Qform N)
      = E a / n + c * S a e / n := by
    intro a e
    have e1 : ∑ i, ∑ j, (if i.1 = j.1 then 0 else q i j)
        = (∑ i : Pt K b, ∑ j : Pt K b, if i.1 = j.1 then 0 else M i j * M j i) - ∑ i : Pt K b, ∑ j : Pt K b, if i.1 = j.1 then 0 else N i j * N j i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : i.1 = j.1 <;> simp [h1, hq]
    have e2 : ∑ i ∈ srcPts a, ∑ j ∈ srcPts a, (if i.1 = j.1 then 0 else q i j)
        = (∑ i ∈ srcPts a, ∑ j ∈ srcPts a, M i j * M j i) - ∑ i ∈ srcPts a, ∑ j ∈ srcPts a, N i j * N j i := by
      rw [sum_srcPts_of_zero hM, sum_srcPts_of_zero hN, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : i.1 = j.1 <;> simp [h1, hq]
    have e3 : (if signed then ∑ i ∈ srcPts a, (∑ j ∈ srcPts a, sg (e j) * M i j) * (∑ j ∈ srcPts a, sg (e j) * M j i)
          else ∑ i ∈ srcPts a, ∑ j ∈ srcPts a, M i j * M j i)
        - (if signed then ∑ i ∈ srcPts a, (∑ j ∈ srcPts a, sg (e j) * N i j) * (∑ j ∈ srcPts a, sg (e j) * N j i)
          else ∑ i ∈ srcPts a, ∑ j ∈ srcPts a, N i j * N j i)
        = ((∑ i ∈ srcPts a, ∑ j ∈ srcPts a, M i j * M j i) - ∑ i ∈ srcPts a, ∑ j ∈ srcPts a, N i j * N j i) + S a e := by
      cases signed
      · simp only [S, Bool.false_eq_true, ite_false, add_zero]
      · simp only [S, ite_true]
        have h1 := dsg_sign_expand (srcPts a) M e
        have h2 := dsg_sign_expand (srcPts a) N e
        have h3 : ∑ p ∈ (srcPts a).offDiag, (sg (e p.1) * sg (e p.2)) * ∑ i ∈ srcPts a, Y i p.1 p.2
            = ∑ p ∈ (srcPts a).offDiag, (sg (e p.1) * sg (e p.2)) * ∑ i ∈ srcPts a, M i p.1 * M p.2 i
              - ∑ p ∈ (srcPts a).offDiag, (sg (e p.1) * sg (e p.2)) * ∑ i ∈ srcPts a, N i p.1 * N p.2 i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]
        rw [h3, ← h1, ← h2]; ring
    show c * _ / n - c * _ / n - (_ / n - _ / n) = _
    simp only [E]
    rw [e1, e2, ← sub_div, ← sub_div, ← sub_div, ← add_div, ← mul_sub, e3]
    ring
  have hsq : ∀ a, signMean (fun e => (sampledForm signed h M a e - sampledForm signed h N a e - (Qform M - Qform N)) ^ 2)
      ≤ 2 / n ^ 2 * E a ^ 2 + 2 * c ^ 2 / n ^ 2 * (2 * ∑ p ∈ (srcPts a).offDiag, (∑ i ∈ srcPts a, Y i p.1 p.2) ^ 2) := by
    intro a
    have h1 : ∀ e, (sampledForm signed h M a e - sampledForm signed h N a e - (Qform M - Qform N)) ^ 2
        ≤ 2 / n ^ 2 * E a ^ 2 + 2 * c ^ 2 / n ^ 2 * S a e ^ 2 := by
      intro e
      rw [hdec]
      have h2 : 2 / n ^ 2 * E a ^ 2 + 2 * c ^ 2 / n ^ 2 * S a e ^ 2 = 2 * (E a / n) ^ 2 + 2 * (c * S a e / n) ^ 2 := by
        field_simp
      rw [h2]
      nlinarith [sq_nonneg (E a / n - c * S a e / n)]
    refine (dsg_signMean_mono h1).trans ?_
    rw [dsg_signMean_add, dsg_signMean_const, dsg_signMean_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hSm a) (by positivity))
  refine (dsg_srcMean_mono fun a _ => hsq a).trans ?_
  rw [dsg_srcMean_add, dsg_srcMean_const_mul, dsg_srcMean_const_mul, dsg_srcMean_const_mul]
  have hO := srcMean_offDiag_le hh hb Y hY0
  set F₁ := ∑ j, ∑ j', ∑ k : Fin K, (∑ v : Fin b, Y (k, v) j j') ^ 2 with hF₁
  set F₂ := ∑ j, ∑ j', ∑ k : Fin K, ∑ v : Fin b, Y (k, v) j j' ^ 2 with hF₂
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans (le_of_eq ?_)
    rw [hnd]; field_simp; ring
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hO (by norm_num)) (by positivity)).trans (le_of_eq ?_)
    show _ = 4 * K / n ^ 2 * (F₁ + (b : ℝ) / h * F₂)
    rw [hc]; field_simp; ring

end CVNet
