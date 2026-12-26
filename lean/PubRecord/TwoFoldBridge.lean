import PolyPrice.TwoFold
import NetPrice.Fixed
import CVNet.TwoFoldIntegrable
/-! # One interval, two ways of writing it

`headline_two_folds` is stated with the variance estimate `VtwoFold`, written as a program that sweeps once forward along the trajectory of fold `k` and once backward along that of fold `l`;
`trace_reading_two_folds`, `two_folds_width`, `two_folds_any_choice` are stated with `D̂ + Ĉ^{pair,ξ}_{kl}`, written as a double sum.

* `VtwoFold_eq_rad`: the two are the same function of the data;
* `pairCover_eq_rad`, `pairErr_eq_rad`, `pairWidth_eq_rad`: hence the coverage, the error and the width in `headline_two_folds` are those of the interval of the other three theorems;
* `headline_fixed_fold`: the headline on the price of publishing only the table of losses, where the interval that keeps the training run is the main-text interval
  `D̂ + Ĉ_h^ξ` (`GDSpec.ChatFoldRad`: centred inside each fold, summed over pairs of folds), on the same class and the same pair of laws. The estimate `Inst.Vtr` used in
  `headline_fixed` is a different statistic (no centring, one signed sum over all other folds), so there is no pointwise identity between the two; both cost a factor one. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open CVNet PolyPrice NetPrice
universe u v

section
variable {κ : Const} (I : Inst.{u} κ)

/-- **The two-pass program computes the double sum**: for `k ≠ l`, `VtwoFold = D̂ + Ĉ^{pair,ξ}_{kl}` for every sample, every design of sources and every assignment of signs. -/
theorem VtwoFold_eq_rad (h : ℕ) (k l : Fin κ.K) (hkl : k ≠ l) (a : Fin κ.K → Finset (Fin I.b)) (ξ : Pt κ.K I.b → Bool) (x : I.Ω) :
    VtwoFold I h k l a ξ x = I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ :=
  VtwoFold_eq I h hkl a ξ x

/-- A negative variance estimate gives half width zero in both conventions. -/
theorem sqrt_div_eq_posPart {n : ℝ} (hn : 0 < n) (V : ℝ) : √(V / n) = √(max V 0 / n) := by
  rcases le_total 0 V with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, zero_div, Real.sqrt_zero]
    exact Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hn.le)

/-- The coverage in `headline_two_folds` is the coverage of the interval of `trace_reading_two_folds` (signed version). -/
theorem pairCover_eq_rad (h : ℕ) (k l : Fin κ.K) (hkl : k ≠ l) (z : ℝ) :
    pairCover I h k l z = srcMean h fun a => signMean fun ξ => I.law.real {x | I.cv.Rbar I.P x ∈ Set.Icc
      (I.cv.Rhat x - z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))
      (I.cv.Rhat x + z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n))} := by
  unfold pairCover
  refine congrArg (srcMean h) (funext fun a => congrArg signMean (funext fun ξ => congrArg I.law.real (Set.ext fun x => ?_)))
  show (_ ≤ _ ∧ _ ≤ _) ↔ (_ ≤ _ ∧ _ ≤ _)
  rw [VtwoFold_eq_rad I h k l hkl a ξ x, sqrt_div_eq_posPart I.n_pos]

/-- The error in `headline_two_folds` is the error of `D̂ + Ĉ^{pair,ξ}_{kl}`. -/
theorem pairErr_eq_rad (h : ℕ) (k l : Fin κ.K) (hkl : k ≠ l) (s : ℝ) :
    pairErr I h k l s = (∑ a ∈ srcs κ.K I.b h, ∑ ξ : Pt κ.K I.b → Bool,
      ∫⁻ x, ENNReal.ofReal |I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ - s| ∂I.law) / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b)) := by
  unfold pairErr
  refine congrArg (· / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b) : ℝ≥0∞)) ?_
  exact sum_congr rfl fun a _ => sum_congr rfl fun ξ _ => lintegral_congr fun x => by rw [VtwoFold_eq_rad I h k l hkl a ξ x]

/-- The width in `headline_two_folds` is the width of the interval of `two_folds_width` (signed version). -/
theorem pairWidth_eq_rad (h : ℕ) (k l : Fin κ.K) (hkl : k ≠ l) (z : ℝ) :
    pairWidth I h k l z = (∑ a ∈ srcs κ.K I.b h, ∑ ξ : Pt κ.K I.b → Bool,
      ∫⁻ x, ENNReal.ofReal (2 * z * √(max (I.cv.Dhat x + I.S.ChatPairRad κ.T h k l x a ξ) 0 / I.n)) ∂I.law)
        / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b)) := by
  unfold pairWidth
  refine congrArg (· / ((srcs κ.K I.b h).card * 2 ^ (κ.K * I.b) : ℝ≥0∞)) ?_
  refine sum_congr rfl fun a _ => sum_congr rfl fun ξ _ => lintegral_congr fun x => ?_
  rw [VtwoFold_eq_rad I h k l hkl a ξ x, sqrt_div_eq_posPart I.n_pos, mul_assoc]

/-- The main-text variance estimate `D̂ + Ĉ_h^ξ` is integrable, and its coverage event is measurable. -/
theorem fold_rad_integrable {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) {a : Fin κ.K → Finset (Fin I.b)} (ha : a ∈ srcs κ.K I.b h) (ξ : Pt κ.K I.b → Bool) (z : ℝ) :
    Integrable (fun x => I.cv.Dhat x + I.S.ChatFoldRad κ.T h x a ξ) I.law ∧
    MeasurableSet {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.cv.Dhat x + I.S.ChatFoldRad κ.T h x a ξ)} ∧
    Integrable (fun x => |√(max (I.cv.Dhat x + I.S.ChatFoldRad κ.T h x a ξ) 0) / √(I.cv.s2 I.P) - 1|) I.law := by
  have hV : Integrable (fun x => I.cv.Dhat x + I.S.ChatFoldRad κ.T h x a ξ) I.law := Reading.integrable_VtrFoldSign I hh hb ha fun _ => ξ
  have e : ∀ x, I.S.ChatFoldRad κ.T h x a ξ
      = (∑ k : Fin κ.K, ∑ l : Fin κ.K, if k = l then 0 else I.S.ChatPairRad κ.T h k l x a ξ) / ((κ.K : ℝ) * ((κ.K : ℝ) - 1)) := fun x =>
    I.S.ChatFoldRad_eq_avg κ.two_le_K κ.T h x a ξ
  have mD : Measurable fun x : I.Ω => I.cv.Dhat x + I.S.ChatFoldRad κ.T h x a ξ := by
    have m1 : Measurable fun x : I.Ω => I.cv.Dhat x := by
      unfold CVArray.Dhat
      exact (Finset.measurable_fun_sum _ fun k _ => (Finset.measurable_fun_sum _ fun i _ =>
        ((I.cv.measurable_loss (k, i) ∅).sub ((Finset.measurable_fun_sum _ fun u _ => I.cv.measurable_loss (k, u) ∅).div_const _)).pow_const 2).div_const _).div_const _
    have m2 : ∀ k l : Fin κ.K, Measurable fun x : I.Ω => I.S.ChatPairRad κ.T h k l x a ξ := fun k l =>
      (two_folds_wellposed I k l hh hb (Pooled.mem_srcs.1 ha) ξ).2.1.1
    refine m1.add ?_
    simp only [e]
    refine (Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun l _ => ?_).div_const _
    by_cases hkl : k = l
    · simp only [hkl, ite_true]; exact measurable_const
    · simp only [hkl, ite_false]; exact m2 k l
  refine ⟨hV, Reading.measurableSet_cover I mD z, ?_⟩
  exact (((integrable_sqrt_posPart hV).div_const _).sub (integrable_const 1)).abs

end

/-- **The price of publishing only the table of losses, with the main-text interval.** Parts 1 and 2 are those of `NetPrice.headline_fixed`: an interval that reads only the table of losses
and covers with probability at least `1 - α` on the hard law pays at least the factor `√2 - ε` on the easy law, and a factor `√2 + ε` is attained. Part 3: on the same class and for the same `σ`, the interval built from the main-text estimate
`D̂ + Ĉ_h^ξ` read along the training run covers with probability within `ε` of `1 - α`, and the ratio of its width to `2 z √(s²/n)` is within `ε` of `1` on average; for every design and every
assignment of signs the estimate is integrable, the coverage event is measurable and the width ratio is integrable. -/
theorem headline_fixed_fold (K : ℕ) (hK : 2 ≤ K) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧
      (∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ p : Pair.{0} (κU K 1 hK), p.easy.b = b ∧ Plain p.easy ∧ Plain p.hard ∧
        σ ^ 2 ≤ p.easy.cv.s2 p.easy.P ∧ σ ^ 2 ≤ p.hard.cv.s2 p.hard.P ∧
        |p.easy.cv.Cn p.easy.P| ≤ ε * p.easy.cv.Dn p.easy.P ∧
        ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
          (A B : (Pt (κU K 1 hK).K p.easy.b → ℝ) × 𝒰 → ℝ), Measurable A → Measurable B → 1 - α ≤ NetPrice.tableCover p.hard ν A B →
            ENNReal.ofReal ((√2 - ε) * (2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n)))
              ≤ NetPrice.tableWidth p.easy ν A B) ∧
      (∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ I : Inst.{0} (κU K 1 hK), N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
        ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
          1 - α ≤ NetPrice.tableCover I ν (loT ((1 + η) * PriceOfTable.zq (α / 2)) 2) (hiT ((1 + η) * PriceOfTable.zq (α / 2)) 2) ∧
          NetPrice.tableWidth I ν (loT ((1 + η) * PriceOfTable.zq (α / 2)) 2) (hiT ((1 + η) * PriceOfTable.zq (α / 2)) 2)
            ≤ ENNReal.ofReal ((√2 + ε) * (2 * PriceOfTable.zq (α / 2) * √(I.cv.Dn I.P / I.n)))) ∧
      (∀ τ : ℝ, 0 < τ → ∃ N : ℕ, ∀ (I : Inst.{0} (κU K 1 hK)) (h : ℕ), N ≤ I.b →
        (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → σ ^ 2 ≤ I.cv.s2 I.P →
          (∀ a ∈ srcs (κU K 1 hK).K I.b h, ∀ ξ : Pt (κU K 1 hK).K I.b → Bool,
            Integrable (fun x => I.cv.Dhat x + I.S.ChatFoldRad (κU K 1 hK).T h x a ξ) I.law ∧
            MeasurableSet {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)|
              ≤ PriceOfTable.zq (α / 2) * √(I.cv.Dhat x + I.S.ChatFoldRad (κU K 1 hK).T h x a ξ)} ∧
            Integrable (fun x => |√(max (I.cv.Dhat x + I.S.ChatFoldRad (κU K 1 hK).T h x a ξ) 0) / √(I.cv.s2 I.P) - 1|) I.law) ∧
          |srcMean h (fun a => signMean fun ξ => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)|
                ≤ PriceOfTable.zq (α / 2) * √(I.cv.Dhat x + I.S.ChatFoldRad (κU K 1 hK).T h x a ξ)}) - (1 - α)| ≤ ε ∧
          srcMean h (fun a => signMean fun ξ =>
            ∫ x, |√(max (I.cv.Dhat x + I.S.ChatFoldRad (κU K 1 hK).T h x a ξ) 0) / √(I.cv.s2 I.P) - 1| ∂I.law) ≤ ε) := by
  obtain ⟨σ, hσ, H1, H2, -⟩ := headline_fixed.{v} K hK h0 h1 hε
  refine ⟨σ, hσ, H1, H2, fun τ hτ => ?_⟩
  obtain ⟨N₁, h₁⟩ := (trace_reading_fold_rad.{0} (κU K 1 hK)).2 σ hσ _ α (isTwoSided_zq h0 h1) τ hτ ε hε
  obtain ⟨N₂, h₂⟩ := trace_reading_fold_rad_width.{0} (κU K 1 hK) hσ hτ hε
  refine ⟨max N₁ N₂, fun I h hb a1 a2 hs => ⟨fun a ha ξ => ?_, h₁ I h ((le_max_left _ _).trans hb) a1 a2 hs,
    h₂ I h ((le_max_right _ _).trans hb) a1 a2 hs⟩⟩
  obtain ⟨hh, hhb⟩ := window_range (le_trans one_le_two I.two_le_b) hτ a1 a2
  exact fold_rad_integrable I hh hhb ha ξ _

end PubRecord
