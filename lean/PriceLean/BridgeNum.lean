import PriceLean.BridgePrice
import PriceLean.Limit
/-! # The constants of the bridge learner -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

/-- Moments of the standard normal, integer version. -/
def gMn : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | j + 2 => (j + 1) * gMn j

lemma gM_eq : ∀ j, gM j = gMn j
  | 0 => by simp [gM_zero, gMn]
  | 1 => by simp [gM_one, gMn]
  | j + 2 => by rw [gM_add_two, gM_eq j]; simp [gMn]

lemma gMn_odd (i : ℕ) : gMn (2 * i + 1) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by ring, gMn, ih, mul_zero]

lemma sum_even_odd (f : ℕ → ℝ) (k : ℕ) (h : ∀ i, f (2 * i + 1) = 0) :
    ∑ i ∈ Finset.range (2 * k + 1), f i = ∑ i ∈ Finset.range (k + 1), f (2 * i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, h,
      Finset.sum_range_succ _ (k + 1), add_zero]
    rfl

theorem brC_formula (hK : 2 ≤ K) (k : ℕ) : brC K (2 * k + 1) = ((2 * k + 1 : ℕ) : ℝ) ^ 2
    * (∑ i ∈ Finset.range (k + 1), ((2 * k).choose (2 * i) : ℝ) * (rK K ^ 2) ^ i * (1 - rK K ^ 2) ^ (k - i)
        * gMn (2 * k + 2 * i) * gMn (2 * k - 2 * i)) / gMn (2 * (2 * k + 1)) := by
  obtain ⟨r0, r1⟩ := rK_mem hK
  have q : √(1 - rK K ^ 2) ^ 2 = 1 - rK K ^ 2 := Real.sq_sqrt (by nlinarith)
  unfold brC
  rw [show 2 * k + 1 - 1 = 2 * k by omega, jm_eq, gM_eq, sum_even_odd]
  · congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    have : 2 * k - 2 * i = 2 * (k - i) := by omega
    rw [gM_eq, gM_eq, this, pow_mul, pow_mul, q]
  · intro i
    rw [gM_eq, show 2 * k + (2 * i + 1) = 2 * (k + i) + 1 by ring, gMn_odd]
    simp

theorem brC_one (hK : 2 ≤ K) : brC K 1 = 1 := by
  have h := brC_formula hK 0
  rw [show 2 * 0 + 1 = 1 from rfl] at h
  rw [h]; simp [gMn]

theorem brC_three (hK : 2 ≤ K) : brC K 3 = (3 + 6 * rK K ^ 2) / 5 := by
  have h := brC_formula hK 1
  rw [show 2 * 1 + 1 = 3 from rfl] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gMn]
  norm_num [gMn]
  ring

lemma rK_five : rK 5 = 3 / 4 := by unfold rK; norm_num
lemma rK_ten : rK 10 = 8 / 9 := by unfold rK; norm_num

theorem brC_five_three : brC 5 3 = 51 / 40 := by rw [brC_three (by norm_num), rK_five]; norm_num
theorem brC_ten_three : brC 10 3 = 209 / 135 := by rw [brC_three (by norm_num), rK_ten]; norm_num

theorem brC_five_seven : brC 5 7 = 172823 / 109824 := by
  have h := brC_formula (K := 5) (by norm_num) 3
  rw [show 2 * 3 + 1 = 7 from rfl] at h
  rw [h, rK_five]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gMn]
  norm_num [Nat.choose, gMn]

theorem brC_ten_seventeen : 3.407 ≤ brC 10 17 := by
  have h := brC_formula (K := 10) (by norm_num) 8
  rw [show 2 * 8 + 1 = 17 from rfl] at h
  rw [h, rK_ten]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gMn]
  norm_num [Nat.choose, gMn]

theorem sqrt_brC_five : 1.604 ≤ √(1 + brC 5 7) ∧ √(1 + brC 5 7) ≤ 1.6044 := by
  rw [brC_five_seven]
  exact ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

theorem sqrt_brC_ten : 2.099 ≤ √(1 + brC 10 17) := by
  have := brC_ten_seventeen
  exact Real.le_sqrt_of_sq_le (by norm_num at this ⊢; linarith)

theorem five_fold_bridge {b : ℕ} (hb : 1 ≤ b) {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), BridgeGap 5 b 7 α η P₀ P₁ ∧
      ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
        ∀ C : Set (((Pt 5 b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage 5 b (bridge 7 _) P₁ ν C →
          ENNReal.ofReal ((1.604 - η) * plainWidth (((5 : ℕ) : ℝ) * b) α 1) ≤ meanWidth 5 b (bridge 7 _) P₀ ν C := by
  obtain ⟨m, P₀, P₁, h⟩ := price_bridge (K := 5) (b := b) (by norm_num) hb (s := 7) (by decide) hα hα1 hη
  refine ⟨m, P₀, P₁, h, fun 𝒰 i ν hν C hC hcov => le_trans (ENNReal.ofReal_le_ofReal ?_) (h.width 𝒰 i ν hν C hC hcov)⟩
  have hn : (0 : ℝ) < ((5 : ℕ) : ℝ) * b := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    positivity
  exact mul_le_mul_of_nonneg_right (by linarith [sqrt_brC_five.1]) (plainWidth_pos hn one_pos hα hα1).le

theorem ten_fold_bridge {b : ℕ} (hb : 1 ≤ b) {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), BridgeGap 10 b 17 α η P₀ P₁ ∧
      ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
        ∀ C : Set (((Pt 10 b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage 10 b (bridge 17 _) P₁ ν C →
          ENNReal.ofReal ((2.099 - η) * plainWidth (((10 : ℕ) : ℝ) * b) α 1) ≤ meanWidth 10 b (bridge 17 _) P₀ ν C := by
  obtain ⟨m, P₀, P₁, h⟩ := price_bridge (K := 10) (b := b) (by norm_num) hb (s := 17) (by decide) hα hα1 hη
  refine ⟨m, P₀, P₁, h, fun 𝒰 i ν hν C hC hcov => le_trans (ENNReal.ofReal_le_ofReal ?_) (h.width 𝒰 i ν hν C hC hcov)⟩
  have hn : (0 : ℝ) < ((10 : ℕ) : ℝ) * b := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    positivity
  exact mul_le_mul_of_nonneg_right (by linarith [sqrt_brC_ten]) (plainWidth_pos hn one_pos hα hα1).le

end PriceOfTable
