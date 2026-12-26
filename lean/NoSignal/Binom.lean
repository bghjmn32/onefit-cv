import Mathlib

/-! The combinatorial constant `μ_{K,b}` and its limit. -/

namespace NoSignal
open Finset Filter Topology

lemma choose_succ_real (n m : ℕ) :
    (n.choose (m + 1) : ℝ) * (m + 1) = n.choose m * ((n : ℝ) - m) := by
  rcases le_or_gt m n with h | h
  · have := Nat.choose_succ_right_eq n m
    have h2 : ((n.choose (m + 1) * (m + 1) : ℕ) : ℝ) = ((n.choose m * (n - m) : ℕ) : ℝ) := by
      rw [this]
    push_cast [Nat.cast_sub h] at h2
    exact h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- the ratio `C(d,m)/C(L,m+1)` with `d = k b`, `L = (k+1) b` is largest at `m = k` -/
lemma choose_ratio_le (k b : ℕ) (hb : 1 ≤ b) (m : ℕ) (hm : m + 1 ≤ (k + 1) * b) :
    ((k * b).choose m : ℝ) * ((k + 1) * b).choose (k + 1) ≤
      (k * b).choose k * ((k + 1) * b).choose (m + 1) := by
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  set d := k * b with hd
  set L := (k + 1) * b with hL
  have hdR : (d:ℝ) = k * b := by rw [hd]; push_cast; ring
  have hLR : (L:ℝ) = (k + 1) * b := by rw [hL]; push_cast; ring
  have hkey : ∀ m : ℝ, ((d:ℝ) - m) * (m + 2) - (m + 1) * ((L:ℝ) - (m + 1)) = (k - 1 - m) * b + 1 := by
    intro m; rw [hdR, hLR]; ring
  have hG : (0:ℝ) ≤ d.choose k := by positivity
  have hH : (0:ℝ) ≤ L.choose (k + 1) := by positivity
  rcases le_total k m with h | h
  · -- upward
    induction m, h using Nat.le_induction with
    | base => exact le_rfl
    | succ m hkm ih =>
      have ih' := ih (by omega)
      have e1 := choose_succ_real d m
      have e2 := choose_succ_real L (m + 1)
      push_cast at e2
      have hkmR : (k:ℝ) ≤ m := by exact_mod_cast hkm
      have hLm : (0:ℝ) ≤ (L:ℝ) - (m + 1) := by
        have : ((m + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : m + 1 ≤ L)
        push_cast at this; linarith
      have h1 : ((d:ℝ) - m) * (m + 2) ≤ (m + 1) * ((L:ℝ) - (m + 1)) := by
        have := hkey m
        nlinarith
      have hc1 : (0:ℝ) ≤ d.choose m := by positivity
      have hc2 : (0:ℝ) ≤ L.choose (m + 1) := by positivity
      have hm0 : (0:ℝ) ≤ m := by positivity
      have goal : ((d.choose (m + 1) : ℝ) * L.choose (k + 1)) * ((m + 1) * (m + 2)) ≤
          (d.choose k * L.choose (m + 1 + 1)) * ((m + 1) * (m + 2)) := by
        have l1 : ((d.choose (m + 1) : ℝ) * L.choose (k + 1)) * ((m + 1) * (m + 2)) =
            (d.choose m * L.choose (k + 1)) * (((d:ℝ) - m) * (m + 2)) := by
          calc _ = ((d.choose (m + 1) : ℝ) * (m + 1)) * L.choose (k + 1) * (m + 2) := by ring
            _ = _ := by rw [e1]; ring
        have l2 : (d.choose k * L.choose (m + 1 + 1) : ℝ) * ((m + 1) * (m + 2)) =
            (d.choose k * L.choose (m + 1)) * ((m + 1) * ((L:ℝ) - (m + 1))) := by
          calc _ = (d.choose k : ℝ) * (m + 1) * (L.choose (m + 1 + 1) * (m + 1 + 1)) := by ring
            _ = _ := by rw [e2]; ring
        rw [l1, l2]
        calc (d.choose m * L.choose (k + 1) : ℝ) * (((d:ℝ) - m) * (m + 2)) ≤
            (d.choose m * L.choose (k + 1)) * ((m + 1) * ((L:ℝ) - (m + 1))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right ih' (by positivity)
      exact le_of_mul_le_mul_right goal (by positivity)
  · -- downward
    have main : ∀ r m : ℕ, m + r = k → ((d.choose m : ℝ) * L.choose (k + 1)) ≤
        d.choose k * L.choose (m + 1) := by
      intro r
      induction r with
      | zero => intro m hmr; rw [← hmr]; simp
      | succ r ih =>
        intro m hmr
        have ih' := ih (m + 1) (by omega)
        have e1 := choose_succ_real d m
        have e2 := choose_succ_real L (m + 1)
        push_cast at e2
        have hmk : (m:ℝ) + 1 ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
        have hm0 : (0:ℝ) ≤ m := by positivity
        have hdm : (0:ℝ) < (d:ℝ) - m := by rw [hdR]; nlinarith
        have h1 : (m + 1) * ((L:ℝ) - (m + 1)) ≤ ((d:ℝ) - m) * (m + 2) := by
          have := hkey m
          nlinarith
        have hc1 : (0:ℝ) ≤ d.choose m := by positivity
        have hc2 : (0:ℝ) ≤ L.choose (m + 1) := by positivity
        have l1 : ((d.choose m : ℝ) * L.choose (k + 1)) * (((d:ℝ) - m) * (m + 2)) =
            ((d.choose (m + 1) : ℝ) * L.choose (k + 1)) * ((m + 1) * (m + 2)) := by
          calc _ = ((d.choose m : ℝ) * ((d:ℝ) - m)) * L.choose (k + 1) * (m + 2) := by ring
            _ = _ := by rw [← e1]; ring
        have l2 : (d.choose k * L.choose (m + 1 + 1) : ℝ) * ((m + 1) * (m + 2)) =
            (d.choose k * L.choose (m + 1)) * ((m + 1) * ((L:ℝ) - (m + 1))) := by
          calc _ = (d.choose k : ℝ) * (m + 1) * (L.choose (m + 1 + 1) * (m + 1 + 1)) := by ring
            _ = _ := by rw [e2]; ring
        have goal : ((d.choose m : ℝ) * L.choose (k + 1)) * (((d:ℝ) - m) * (m + 2)) ≤
            (d.choose k * L.choose (m + 1)) * (((d:ℝ) - m) * (m + 2)) := by
          rw [l1]
          calc _ ≤ (d.choose k * L.choose (m + 1 + 1) : ℝ) * ((m + 1) * (m + 2)) :=
                mul_le_mul_of_nonneg_right ih' (by positivity)
            _ = _ := l2
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
        exact le_of_mul_le_mul_right goal (by positivity)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    exact main r m hr.symm

/-- `μ_{K,b}` with `K = k + 2` folds: `L C(L-b, K-2) / C(L, K-1)`, which equals
`(K-1) C(L-b, K-2) / C(L-1, K-2)` -/
noncomputable def muB (k b : ℕ) : ℝ :=
  ((k + 1) * b : ℕ) * (k * b).choose k / ((k + 1) * b).choose (k + 1)

/-- `μ_K = (K-1) ((K-2)/(K-1))^(K-2)` with `K = k + 2` -/
noncomputable def muLim (k : ℕ) : ℝ := (k + 1) * ((k : ℝ) / (k + 1)) ^ k

/-- the explicit binomial form -/
lemma muB_eq (k b : ℕ) (hb : 1 ≤ b) :
    muB k b = (k + 1) * (k * b).choose k / ((k + 1) * b - 1).choose k := by
  have hL : 1 ≤ (k + 1) * b := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_le hL
  have hkN : k ≤ N := by
    have : k + 1 ≤ (k + 1) * b := Nat.le_mul_of_pos_right _ hb
    omega
  have h1 : (0:ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hkN
  have h2 : (0:ℝ) < (N + 1).choose (k + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : ((N + 1 : ℕ) : ℝ) * N.choose k = (N + 1).choose (k + 1) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N k
  unfold muB
  rw [hN, add_comm 1 N, Nat.add_sub_cancel, div_eq_div_iff h2.ne' h1.ne']
  calc ((N + 1 : ℕ) : ℝ) * (k * b).choose k * N.choose k =
      (((N + 1 : ℕ) : ℝ) * N.choose k) * (k * b).choose k := by ring
    _ = _ := by rw [h3]; ring

/-- weighted form used for the bound on `q` -/
lemma sum_choose_le (k b : ℕ) (hb : 1 ≤ b) (a : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m) :
    (((k + 1) * b : ℕ) : ℝ) * ∑ m ∈ range (k * b + 1), (k * b).choose m * a (m + 1) ≤
      muB k b * ∑ m ∈ range ((k + 1) * b + 1), ((k + 1) * b).choose m * a m := by
  have hkL : k + 1 ≤ (k + 1) * b := Nat.le_mul_of_pos_right _ hb
  have hH : (0:ℝ) < ((k + 1) * b).choose (k + 1) := by exact_mod_cast Nat.choose_pos hkL
  have hmu : 0 ≤ muB k b := by unfold muB; positivity
  have hdL : k * b + 1 ≤ (k + 1) * b := by nlinarith
  have h1 : ∀ m ∈ range (k * b + 1), (((k + 1) * b : ℕ) : ℝ) * ((k * b).choose m * a (m + 1)) ≤
      muB k b * (((k + 1) * b).choose (m + 1) * a (m + 1)) := by
    intro m hm
    have hm' := mem_range.1 hm
    have h2 := choose_ratio_le k b hb m (by omega)
    have h3 : (((k + 1) * b : ℕ) : ℝ) * (k * b).choose m ≤ muB k b * ((k + 1) * b).choose (m + 1) := by
      unfold muB
      rw [div_mul_eq_mul_div, le_div_iff₀ hH]
      calc (((k + 1) * b : ℕ) : ℝ) * (k * b).choose m * ((k + 1) * b).choose (k + 1) =
          (((k + 1) * b : ℕ) : ℝ) * ((k * b).choose m * ((k + 1) * b).choose (k + 1)) := by ring
        _ ≤ (((k + 1) * b : ℕ) : ℝ) * ((k * b).choose k * ((k + 1) * b).choose (m + 1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    calc _ = ((((k + 1) * b : ℕ) : ℝ) * (k * b).choose m) * a (m + 1) := by ring
      _ ≤ (muB k b * ((k + 1) * b).choose (m + 1)) * a (m + 1) :=
          mul_le_mul_of_nonneg_right h3 (ha _)
      _ = _ := by ring
  rw [mul_sum]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hmu
  calc ∑ m ∈ range (k * b + 1), ((k + 1) * b).choose (m + 1) * a (m + 1) ≤
      ∑ m ∈ range ((k + 1) * b), (((k + 1) * b).choose (m + 1) : ℝ) * a (m + 1) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hdL) fun m _ _ =>
          mul_nonneg (by positivity) (ha _)
    _ ≤ ∑ m ∈ range ((k + 1) * b), (((k + 1) * b).choose (m + 1) : ℝ) * a (m + 1) +
        ((k + 1) * b).choose 0 * a 0 := le_add_of_nonneg_right (mul_nonneg (by positivity) (ha _))
    _ = _ := by
      rw [Finset.sum_range_succ' (fun m => (((k + 1) * b).choose m : ℝ) * a m)]

/-- falling factorials of a multiple of `b`, relative to `b ^ r` -/
lemma tendsto_descFactorial (c r : ℕ) :
    Tendsto (fun b : ℕ => ((c * b).descFactorial r : ℝ) / (b:ℝ) ^ r) atTop (𝓝 ((c:ℝ) ^ r)) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have : ∀ b : ℕ, ((0 * b).descFactorial r : ℝ) / (b:ℝ) ^ r = 0 := by
        intro b
        obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
        rw [zero_mul, Nat.succ_eq_add_one, Nat.zero_descFactorial_succ]; simp
      simp_rw [this]
      rw [Nat.cast_zero, zero_pow hr.ne']; exact tendsto_const_nhds
  have h1 : Tendsto (fun b : ℕ => ∏ i ∈ range r, ((c:ℝ) - i / b)) atTop (𝓝 (∏ _i ∈ range r, (c:ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have : Tendsto (fun b : ℕ => (i:ℝ) / b) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    simpa using this.const_sub (c:ℝ)
  rw [prod_const, card_range] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (r + 1)] with b hb
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e : (b:ℝ) ^ r = ∏ _i ∈ range r, (b:ℝ) := by rw [prod_const, card_range]
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, e, ← prod_div_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have hle : i ≤ c * b := by nlinarith
  rw [Nat.cast_sub hle]
  push_cast
  field_simp

lemma tendsto_muB (k : ℕ) : Tendsto (fun b => muB k b) atTop (𝓝 (muLim k)) := by
  have h1 := tendsto_descFactorial k k
  have h2 := tendsto_descFactorial (k + 1) (k + 1)
  have hne : (((k + 1 : ℕ) : ℝ)) ^ (k + 1) ≠ 0 := by positivity
  have h3 := (h1.div h2 hne).const_mul (((k:ℝ) + 1) * (k + 1))
  have e : ((k:ℝ) + 1) * (k + 1) * ((k:ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ (k + 1)) = muLim k := by
    unfold muLim
    push_cast
    rw [div_pow, pow_succ]
    field_simp
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hkL : k + 1 ≤ (k + 1) * b := Nat.le_mul_of_pos_right _ hb
  have hD : (0:ℝ) < (((k + 1) * b).descFactorial (k + 1) : ℕ) := by
    exact_mod_cast Nat.descFactorial_pos.2 hkL
  have f1 : (((k * b).descFactorial k : ℕ) : ℝ) = k.factorial * (k * b).choose k := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (k * b) k
  have f2 : ((((k + 1) * b).descFactorial (k + 1) : ℕ) : ℝ) =
      (k + 1).factorial * ((k + 1) * b).choose (k + 1) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose ((k + 1) * b) (k + 1)
  have hH : (0:ℝ) < ((k + 1) * b).choose (k + 1) := by exact_mod_cast Nat.choose_pos hkL
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  unfold muB
  simp only [Pi.div_apply]
  rw [f1, f2, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

end NoSignal
