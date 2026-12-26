import BW.Lift
/-! # The black-box price for the misclassification loss -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

lemma level_pick {α ζ : ℝ} (hα : 0 < α) (hα1 : α < 1) (z0 : 0 < ζ) :
    ∃ α₁ α₂ : ℝ, α < α₁ ∧ α₁ < 1 ∧ 0 < α₂ ∧ α₂ < α ∧ (1 - ζ) * zq (α / 2) ≤ zq (α₁ / 2) ∧
      zq (α₂ / 2) ≤ (1 + ζ) * zq (α / 2) := by
  have zp : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have c : ContinuousAt zq (α / 2) := zq_continuousAt (by linarith) (by linarith)
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.continuousAt_iff.1 c (ζ * zq (α / 2)) (by positivity)
  have m1 : 0 < min ρ ((1 - α) / 2) := lt_min ρ0 (by linarith)
  have m2 : 0 < min ρ (α / 2) := lt_min ρ0 (by linarith)
  have l1 := min_le_left ρ ((1 - α) / 2)
  have l2 := min_le_right ρ ((1 - α) / 2)
  have l3 := min_le_left ρ (α / 2)
  have l4 := min_le_right ρ (α / 2)
  refine ⟨α + min ρ ((1 - α) / 2), α - min ρ (α / 2), by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · have h := hρ (x := (α + min ρ ((1 - α) / 2)) / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.1]
  · have h := hρ (x := (α - min ρ (α / 2)) / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.2]

lemma zeta_pick {S η : ℝ} (hS : 0 ≤ S) (hη : 0 < η) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 / 4 ∧ ζ * (3 * S + 2 * η + 2) ≤ η / 2 ∧ ζ * (S ^ 2 + 3) ≤ η / 2 := by
  have p1 : 0 < 3 * S + 2 * η + 2 := by linarith
  have p2 : 0 < S ^ 2 + 3 := by positivity
  refine ⟨min (1 / 4) (min (η / 2 / (3 * S + 2 * η + 2)) (η / 2 / (S ^ 2 + 3))), by positivity, min_le_left _ _, ?_, ?_⟩
  · exact (le_div_iff₀ p1).1 ((min_le_right _ _).trans (min_le_left _ _))
  · exact (le_div_iff₀ p2).1 ((min_le_right _ _).trans (min_le_right _ _))

theorem price_blackbox_01 {K : ℕ} (hK : 2 ≤ K) {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ (X : Type) (_ : Fintype X) (_ : MeasurableSpace X) (_ : MeasurableSingletonClass X)
      (E H : Set (BProb X)), BlackBoxPrice K b α η X E H := by
  have zp : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = √(1 + (muLim K + 1)) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hSdef]; exact Real.sqrt_nonneg _
  obtain ⟨ζ, z0, h4, H1, H2⟩ := zeta_pick S0 hη
  obtain ⟨α₁, α₂, a1, a1', a2', a2, hz1, hz2⟩ := level_pick hα hα1 z0
  have ev1 := price_of_real2 hK (α := α₁) (η := ζ) (by linarith) a1' z0
  have ev2 := price_of_real2 hK (α := α₂) (η := ζ) a2' (by linarith) z0
  have ev3 := (mu_tendsto hK).eventually (ge_mem_nhds (show muLim K < muLim K + 1 by linarith))
  obtain ⟨b₀, h⟩ := eventually_atTop.1 (ev1.and (ev2.and (ev3.and (eventually_gt_atTop 0))))
  refine ⟨b₀, fun b hbb => ?_⟩
  obtain ⟨h1, h2, h3, hb⟩ := h b hbb
  have hN : (K * b) ^ 4 ≠ 0 := pow_ne_zero _ (Nat.mul_ne_zero (by omega) (by omega))
  have : NeZero ((K * b) ^ 4) := ⟨hN⟩
  have r := real2_wrap (N := (K * b) ^ 4) hK hb (qq_nonneg K b) (qq_le_one K b) (del_pos hb).le (del_le_one hb)
  have hS : √(1 + mu K b) ≤ S := by rw [hSdef]; exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨M, H, _, _, E, Hd, P⟩ := lift hK hb (clf K ((K * b) ^ 4) (qq K b) (pp K b (qq K b)) (del b))
    (ZO.pop ((K * b) ^ 4) false) (ZO.pop ((K * b) ^ 4) true) (measB_clf _ _ _) (h1 _ _ _ r) (h2 _ _ _ r) hα a1 a1' a2 hη zp hz1 hz2
    hS z0 h4 H1 H2
  exact ⟨Xin M H, inferInstance, inferInstance, inferInstance, E, Hd, P⟩

end PriceOfTable.BW
