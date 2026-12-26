import PubRecord.OwnPrice
/-! # Numbers for five folds -/
namespace PubRecord
open PriceOfTable PolyPrice

theorem five_folds {T : ℕ} (hT : 2 ≤ T) :
    cKT 5 T = 27 / 16 ∧ (1.639 : ℝ) < √(1 + cKT 5 T) ∧ (cKT 5 T - 1) / (cKT 5 T + 1) = 11 / 43 := by
  have h : cKT 5 T = muLim 5 := by unfold cKT; rw [ite_eq_right (by omega)]
  have h2 : muLim 5 = 27 / 16 := by have := one_add_muLim_five; linarith
  refine ⟨by rw [h, h2], by rw [h]; exact sqrt_muLim_five, ?_⟩
  rw [h, h2]; norm_num

theorem one_step_or_few_folds {K T : ℕ} (h : T = 1 ∨ K = 2 ∨ K = 3) : cKT K T = 1 ∧ (cKT K T - 1) / (cKT K T + 1) = 0 := by
  have e : cKT K T = 1 := by
    unfold cKT
    split_ifs with hT
    · rfl
    · rcases h with h | h | h
      · exact absurd h hT
      · subst h; exact NetPrice.muLim_two
      · subst h; exact NetPrice.muLim_three
  rw [e]; norm_num
end PubRecord
