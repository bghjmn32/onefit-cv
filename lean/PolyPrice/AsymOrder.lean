import PolyPrice.AsymPrice
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # Three prices, determined by the order of training -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice
open CVNet
open PriceOfTable (zq zq_pos_iff muLim)

theorem muLim_lt {K : ℕ} (hK : 3 ≤ K) : muLim K < (K : ℝ) - 1 := by
  have h3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  unfold PriceOfTable.muLim
  have h1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have h2 : ((K : ℝ) - 2) / ((K : ℝ) - 1) < 1 := by rw [div_lt_one h1]; linarith
  have h4 : 0 ≤ ((K : ℝ) - 2) / ((K : ℝ) - 1) := div_nonneg (by linarith) h1.le
  have h5 : (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2) < 1 := pow_lt_one₀ h4 h2 (by omega)
  calc ((K : ℝ) - 1) * (((K : ℝ) - 2) / ((K : ℝ) - 1)) ^ (K - 2) < ((K : ℝ) - 1) * 1 := mul_lt_mul_of_pos_left h5 h1
    _ = (K : ℝ) - 1 := mul_one _

theorem one_lt_muLim {K : ℕ} (hK : 4 ≤ K) : 1 < muLim K := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  have hn : 2 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  unfold PriceOfTable.muLim
  have e1 : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
  have e2 : ((n + 2 : ℕ) : ℝ) - 2 = n := by push_cast; ring
  have e3 : n + 2 - 2 = n := by omega
  rw [e1, e2, e3]
  have h1 : (((n : ℝ) + 1) / n) ^ n < 3 := by
    have a : ((n : ℝ) + 1) / n ≤ Real.exp (1 / n) := by
      have := Real.add_one_le_exp (1 / (n : ℝ))
      refine le_trans (le_of_eq ?_) this
      field_simp
      ring
    calc (((n : ℝ) + 1) / n) ^ n ≤ Real.exp (1 / n) ^ n := pow_le_pow_left₀ (by positivity) a n
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
      _ < 3 := Real.exp_one_lt_three
  have h2 : (0 : ℝ) < ((n : ℝ) + 1) / n := by positivity
  have h3 : ((n : ℝ) / (n + 1)) ^ n = ((((n : ℝ) + 1) / n) ^ n)⁻¹ := by rw [← inv_pow, inv_div]
  rw [h3, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos h2 n), one_mul]
  linarith

/-- The price of keeping only the loss table is determined by the order of training. For `K ≥ 3`
folds and level `0 < α < 1`, `price` is the least worst-case ratio of expected length to textbook
width (upper limit, infimum over uniformly asymptotically valid measurable confidence sets that
read only the loss table), followed by the supremum over tables of constants. (1) One step of
training, all training rules of the table: exactly `√2`. (2) Symmetric training (one initial
value for all folds, full batch, so that the order of the training points does not matter) with
`T ≥ 2` steps: exactly `√(1+μ_K)`, `μ_K = (K-1)((K-2)/(K-1))^{K-2}`. (3) Without symmetry, with
`T ≥ K-1` steps: exactly `√K`; mini-batch gradient descent with batches fixed by index, step size
1 and one algorithm for all folds already has the price `√K`, with sample weights arbitrarily
close to 1. (4) The order of the three numbers: `2 ≤ 1+μ_K < K`, with `2 < 1+μ_K` for `K ≥ 4` and
`1+μ_K = 2` for `K = 3`. -/
theorem price_by_order (K : ℕ) (hK : 3 ≤ K) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (⨆ κ : Tab K 1, price κ.1 (fun _ => True) 1 α (usualW α)) = ENNReal.ofReal √2 ∧
    (∀ T, 2 ≤ T → (⨆ κ : Tab K T, price κ.1 NetPrice.Sym 1 α (usualW α)) = ENNReal.ofReal √(1 + muLim K)) ∧
    (∀ T, K - 1 ≤ T → (⨆ κ : Tab K T, price κ.1 (fun _ => True) 1 α (usualW α)) = ENNReal.ofReal √(K : ℝ) ∧
      ∀ γ : ℝ, 0 < γ → (⨆ κ : Tab K T, price κ.1 (SteadyByIndex γ) 1 α (usualW α)) = ENNReal.ofReal √(K : ℝ)) ∧
    ((4 ≤ K → 2 < 1 + muLim K) ∧ (K = 3 → 1 + muLim K = 2) ∧ 1 + muLim K < K) := by
  have hK2 : 2 ≤ K := by omega
  refine ⟨?_, fun T hT => ?_, fun T hT => ⟨?_, fun γ hγ => ?_⟩, fun h => ?_, fun h => ?_, ?_⟩
  · have e : (1 : ℝ) + cKT K 1 = 2 := by unfold cKT; rw [ite_eq_left rfl]; norm_num
    obtain ⟨e1, e2⟩ := exact_price K 1 hK2 le_rfl h0 h1 one_pos le_rfl (fun _ _ => True) (fun _ _ _ => trivial)
      (fun h => absurd rfl h)
    rw [e] at e1 e2
    exact le_antisymm ((iSup_mono fun κ => price_le_priceHi _ _ _ _ _).trans_eq e1)
      (e2.symm.trans_le (iSup_mono fun κ => priceLo_le_price _ _ _ _ _))
  · have h := paper_price K T hK2 (by omega) h0 h1
    rwa [cKT_multi K hT] at h
  · exact asym_price K T hK hT h0 h1 one_pos (fun _ _ => True) fun _ _ _ => trivial
  · exact asym_price K T hK hT h0 h1 hγ (fun _ => SteadyByIndex γ) fun _ _ h => h
  · linarith [one_lt_muLim h]
  · rw [h, NetPrice.muLim_three]; norm_num
  · linarith [muLim_lt hK]

theorem price_strict (K T : ℕ) (hK : 4 ≤ K) (hT : K - 1 ≤ T) {α γ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hγ : 0 < γ) :
    (⨆ κ : Tab K 1, price κ.1 (fun _ => True) 1 α (usualW α)) < (⨆ κ : Tab K T, price κ.1 NetPrice.Sym 1 α (usualW α)) ∧
    (⨆ κ : Tab K T, price κ.1 NetPrice.Sym 1 α (usualW α)) < (⨆ κ : Tab K T, price κ.1 (SteadyByIndex γ) 1 α (usualW α)) := by
  obtain ⟨p1, p2, p3, p4, -, p5⟩ := price_by_order K (by omega) h0 h1
  rw [p1, p2 T (by omega), (p3 T hT).2 γ hγ]
  have hm := p4 hK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  constructor
  · rw [ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 (by linarith))]
    exact Real.sqrt_lt_sqrt (by norm_num) hm
  · rw [ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 hK0)]
    exact Real.sqrt_lt_sqrt (by linarith) p5

end PolyPrice
