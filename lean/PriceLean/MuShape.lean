import PriceLean.MuLimit
/-! # The shape of `μ_{K,b}`: two folds, leave-one-out, monotonicity -/
open Finset

namespace PriceOfTable

theorem mu_two {b : ℕ} (hb : 1 ≤ b) : mu 2 b = 1 := by
  rw [mu_prod le_rfl hb]; norm_num

theorem mu_one {K : ℕ} (hK : 2 ≤ K) : mu K 1 = (K : ℝ) - 1 := by
  rw [mu_eq_count hK le_rfl]
  simp only [mul_one, Nat.choose_self, Nat.cast_one, div_one]
  rw [Nat.cast_sub (by omega)]; simp

theorem mu_succ_lt {K b : ℕ} (hK : 3 ≤ K) (hb : 1 ≤ b) : mu K (b + 1) < mu K b := by
  rw [mu_prod (by omega) hb, mu_prod (by omega) (by omega)]
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hi' : ∀ i ∈ range (K - 2), (i : ℝ) + 1 ≤ (K : ℝ) - 2 := fun i hi => by
    have h : i < K - 2 := mem_range.1 hi
    have : ((i + 1 + 2 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : i + 1 + 2 ≤ K)
    push_cast at this; linarith
  refine mul_lt_mul_of_pos_left ?_ (by linarith)
  refine prod_lt_prod_of_nonempty₀ (fun i hi => ?_) (fun i hi => ?_) ⟨0, mem_range.2 (by omega)⟩
  · have h := hi' i hi
    push_cast
    exact div_pos (by nlinarith) (by nlinarith)
  · have h := hi' i hi
    push_cast
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith

theorem mu_strictAntiOn {K : ℕ} (hK : 3 ≤ K) : StrictAntiOn (mu K) (Set.Ici 1) :=
  strictAntiOn_of_succ_lt Set.ordConnected_Ici fun _ _ ha _ => mu_succ_lt hK ha

end PriceOfTable
