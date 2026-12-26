import PriceLean.Mu
/-! # Product formula and limit of `μ_{K,b}` -/
open Finset Filter Topology

namespace PriceOfTable

/-- The limit `μ_K = (K-1)((K-2)/(K-1))^{K-2}` of the sharp constant as `b → ∞`. -/
noncomputable def muLim (K : ℕ) : ℝ := ((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2)

lemma choose_ratio (m M j : ℕ) (hj : j ≤ M) :
    ((m.choose j : ℕ) : ℝ) / M.choose j = ∏ i ∈ range j, ((m : ℝ) - i) / ((M : ℝ) - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjM : j < M := hj
    rw [prod_range_succ, ← ih hjM.le]
    have c1 : ((m.choose (j + 1) : ℕ) : ℝ) * (j + 1) = m.choose j * ((m : ℝ) - j) := by
      rcases le_or_gt j m with h | h
      · have := Nat.choose_succ_right_eq m j
        rw [← Nat.cast_sub h]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have c2 : ((M.choose (j + 1) : ℕ) : ℝ) * (j + 1) = M.choose j * ((M : ℝ) - j) := by
      have := Nat.choose_succ_right_eq M j
      rw [← Nat.cast_sub hjM.le]; exact_mod_cast this
    have p1 : (0 : ℝ) < M.choose j := by exact_mod_cast Nat.choose_pos hjM.le
    have p2 : (0 : ℝ) < M.choose (j + 1) := by exact_mod_cast Nat.choose_pos hj
    have p3 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have p4 : (0 : ℝ) < (M : ℝ) - j := by
      have : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
      linarith
    have e1 : ((m.choose (j + 1) : ℕ) : ℝ) = m.choose j * ((m : ℝ) - j) / (j + 1) := by
      rw [eq_div_iff p3.ne', c1]
    have e2 : ((M.choose (j + 1) : ℕ) : ℝ) = M.choose j * ((M : ℝ) - j) / (j + 1) := by
      rw [eq_div_iff p3.ne', c2]
    rw [e1, e2]; field_simp

theorem mu_prod {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) : mu K b = ((K : ℝ) - 1)
    * ∏ i ∈ range (K - 2), (((K : ℝ) - 2) * b - i) / (((K : ℝ) - 1) * b - 1 - i) := by
  rw [mu_eq hK hb]
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 2 := ⟨K - 2, by omega⟩
  have hL : 1 ≤ (j + 1) * b := Nat.mul_pos (by omega) hb
  have hj : j ≤ (j + 1) * b - 1 := by
    have := Nat.le_mul_of_pos_right (j + 1) hb; omega
  unfold wt
  simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
  rw [mul_div_assoc, choose_ratio _ _ _ hj]
  have e : (((j + 1) * b - 1 : ℕ) : ℝ) = ((j : ℝ) + 1) * b - 1 := by
    rw [Nat.cast_sub hL]; push_cast; ring
  rw [e]
  push_cast
  congr 1
  · ring
  · refine prod_congr rfl fun i _ => ?_
    congr 1 <;> ring

theorem muLim_le_mu {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) : muLim K ≤ mu K b := by
  rw [mu_prod hK hb]
  unfold muLim
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [← card_range (K - 2), ← prod_const, card_range]
  refine Finset.prod_le_prod₀ (fun i _ => div_nonneg (by linarith) (by linarith)) fun i hi => ?_
  have hi' : (i : ℝ) + 1 ≤ (K : ℝ) - 2 := by
    have h : i < K - 2 := mem_range.1 hi
    have : i + 1 + 2 ≤ K := by omega
    have : ((i + 1 + 2 : ℕ) : ℝ) ≤ K := by exact_mod_cast this
    push_cast at this; linarith
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have den : 0 < ((K : ℝ) - 1) * b - 1 - i := by nlinarith
  rw [div_le_div_iff₀ (by linarith) den]
  nlinarith

theorem mu_tendsto {K : ℕ} (hK : 2 ≤ K) : Tendsto (fun b => mu K b) atTop (𝓝 (muLim K)) := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h : Tendsto (fun b : ℕ => ((K : ℝ) - 1)
      * ∏ i ∈ range (K - 2), (((K : ℝ) - 2) * b - i) / (((K : ℝ) - 1) * b - 1 - i)) atTop
      (𝓝 (((K : ℝ) - 1) * ∏ _i ∈ range (K - 2), ((K : ℝ) - 2) / ((K : ℝ) - 1))) := by
    refine Tendsto.const_mul _ (tendsto_finsetProd _ fun i _ => ?_)
    have h1 : Tendsto (fun b : ℕ => ((K : ℝ) - 2) - (i : ℝ) / b) atTop (𝓝 (((K : ℝ) - 2) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    have h2 : Tendsto (fun b : ℕ => ((K : ℝ) - 1) - (1 + (i : ℝ)) / b) atTop
        (𝓝 (((K : ℝ) - 1) - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    have h3 := h1.div h2 (by linarith)
    simp only [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with b hb
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have e1 : ((K : ℝ) - 2) - (i : ℝ) / b = (((K : ℝ) - 2) * b - i) / b := by field_simp
    have e2 : ((K : ℝ) - 1) - (1 + (i : ℝ)) / b = (((K : ℝ) - 1) * b - 1 - i) / b := by
      field_simp; ring
    show (((K : ℝ) - 2) - (i : ℝ) / b) / (((K : ℝ) - 1) - (1 + (i : ℝ)) / b) = _
    rw [e1, e2, div_div_div_cancel_right₀ hb']
  rw [prod_const, card_range] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  exact (mu_prod hK hb).symm

theorem one_add_muLim_five : 1 + muLim 5 = 43 / 16 := by unfold muLim; norm_num

theorem sqrt_muLim_five : (1.639 : ℝ) < √(1 + muLim 5) := by
  rw [one_add_muLim_five]; exact Real.lt_sqrt_of_sq_lt (by norm_num)

end PriceOfTable
