import NetPrice.Fixed
import CVNet.PooledReading.AllMoments
import CVNet.ReadTable.Measurable
/-! # The price-of-the-table headline, with integrability of the widths in the conclusion

Part 3 of `NetPrice.headline_fixed` bounds the mean width of the interval read along the training run by a real-valued integral. Here the integrability of that width, and
the measurability of the coverage events, are part of the conclusion. Parts 1 and 2 use lower Lebesgue integrals of measurable functions and are unchanged. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open CVNet NetPrice
universe u v

/-- For every instance, `1 ≤ h ≤ b`, every pair weight `|w - 1| ≤ 2 h / b`, every design and signs: the coverage event of the trace interval is measurable and its width is integrable. -/
theorem trace_width_integrable {κ : Const} (I : Inst.{u} κ) {h : ℕ} {w : ℝ} (all : Bool) (hh : 1 ≤ h) (hhb : h ≤ I.b) (hw : |w - 1| ≤ 2 * h / I.b)
    {a : Fin κ.K → Finset (Fin I.b)} (ha : a ∈ srcs κ.K I.b h) (e : Pt κ.K I.b → Bool) (z : ℝ) :
    Measurable (fun x => I.Vtr h w all a e x) ∧ Integrable (fun x => I.Vtr h w all a e x) I.law ∧
    MeasurableSet {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ z * √(I.Vtr h w all a e x)} ∧
    Integrable (fun x => 2 * z * √(I.Vtr h w all a e x / I.n)) I.law := by
  have m := tbl_measurable_dtil I w all a
  have ml : ∀ p, Measurable fun x => I.cv.loss x p ∅ := fun p => I.cv.measurable_loss p ∅
  have m1 : Measurable fun x => I.cv.Dhat x := by
    unfold CVArray.Dhat
    exact (Finset.measurable_fun_sum _ fun k _ => (Finset.measurable_fun_sum _ fun i _ =>
      ((ml (k, i)).sub ((Finset.measurable_fun_sum _ fun u _ => ml (k, u)).div_const _)).pow_const 2).div_const _).div_const _
  have m2 : Measurable fun x => I.S.ChatSign κ.T h w all x a e := by
    unfold GDSpec.ChatSign
    exact ((Finset.measurable_fun_sum _ fun i _ => (Finset.measurable_fun_sum _ fun j _ => (m i j).const_mul _).mul
      (Finset.measurable_fun_sum _ fun j _ => (m j i).const_mul _)).const_mul _).div_const _
  have mV : Measurable (fun x => I.Vtr h w all a e x) := m1.add m2
  have hi : Integrable (fun x => I.Vtr h w all a e x) I.law :=
    (Pooled.am_Vtr I ⟨h, a, w, all, hh, hhb, Pooled.mem_srcs.1 ha, hw⟩ e).integrable
  have mR : Measurable fun x => I.cv.Rhat x := by
    unfold CVArray.Rhat
    exact (Finset.measurable_fun_sum _ fun p _ => ml p).div_const _
  have mB : Measurable fun x => I.cv.Rbar I.P x := by
    unfold CVArray.Rbar
    exact (Finset.measurable_fun_sum _ fun k _ => I.cv.measurable_risk I.P k ∅).div_const _
  refine ⟨mV, hi, measurableSet_le (((mR.sub mB).const_mul _).abs) (mV.sqrt.const_mul z), ?_⟩
  have h2 := hi.div_const I.n
  have h3 : Integrable (fun x => √(I.Vtr h w all a e x / I.n)) I.law := by
    refine ((integrable_const (1 : ℝ)).add h2.abs).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable h2.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h4 := le_abs_self (I.Vtr h w all a e x / I.n)
    have h5 := abs_nonneg (I.Vtr h w all a e x / I.n)
    refine Real.sqrt_le_iff.2 ⟨by show (0 : ℝ) ≤ 1 + |I.Vtr h w all a e x / I.n|; linarith, ?_⟩
    show _ ≤ (1 + |I.Vtr h w all a e x / I.n|) ^ 2
    nlinarith
  exact h3.const_mul (2 * z)

/-- **The headline on the price of publishing only the table of losses, table of constants fixed in advance; every expected width is that of an integrable function.**
The statement of `NetPrice.headline_fixed`; in part 3, for every design `a` of `h` sources per fold and every assignment `e` of signs, the coverage event is measurable and the width
`2 z √(V̂/n)` is integrable. -/
theorem headline_fixed_integrable (K : ℕ) (hK : 2 ≤ K) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧
      (∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∃ p : Pair.{0} (κU K 1 hK), p.easy.b = b ∧ Plain p.easy ∧ Plain p.hard ∧
        σ ^ 2 ≤ p.easy.cv.s2 p.easy.P ∧ σ ^ 2 ≤ p.hard.cv.s2 p.hard.P ∧
        |p.easy.cv.Cn p.easy.P| ≤ ε * p.easy.cv.Dn p.easy.P ∧
        ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
          (A B : (Pt (κU K 1 hK).K p.easy.b → ℝ) × 𝒰 → ℝ), Measurable A → Measurable B → 1 - α ≤ tableCover p.hard ν A B →
            ENNReal.ofReal ((√2 - ε) * (2 * PriceOfTable.zq (α / 2) * √(p.easy.cv.Dn p.easy.P / p.easy.n)))
              ≤ tableWidth p.easy ν A B) ∧
      (∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ I : Inst.{0} (κU K 1 hK), N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
        ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
          1 - α ≤ tableCover I ν (loT ((1 + η) * PriceOfTable.zq (α / 2)) 2) (hiT ((1 + η) * PriceOfTable.zq (α / 2)) 2) ∧
          tableWidth I ν (loT ((1 + η) * PriceOfTable.zq (α / 2)) 2) (hiT ((1 + η) * PriceOfTable.zq (α / 2)) 2)
            ≤ ENNReal.ofReal ((√2 + ε) * (2 * PriceOfTable.zq (α / 2) * √(I.cv.Dn I.P / I.n)))) ∧
      (∀ τ : ℝ, 0 < τ → ∃ N : ℕ, ∀ (I : Inst.{0} (κU K 1 hK)) (h : ℕ) (w : ℝ) (all : Bool), N ≤ I.b →
        (I.b : ℝ) ^ τ ≤ h → (h : ℝ) ≤ (I.b : ℝ) ^ (1 - τ) → |w - 1| ≤ 2 * h / I.b → σ ^ 2 ≤ I.cv.s2 I.P →
          (∀ a ∈ srcs (κU K 1 hK).K I.b h, ∀ e : Pt (κU K 1 hK).K I.b → Bool,
            MeasurableSet {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ PriceOfTable.zq (α / 2) * √(I.Vtr h w all a e x)} ∧
            Integrable (fun x => 2 * PriceOfTable.zq (α / 2) * √(I.Vtr h w all a e x / I.n)) I.law) ∧
          |srcMean h (fun a => signMean fun e => I.law.real
              {x | |√(I.n) * (I.cv.Rhat x - I.cv.Rbar I.P x)| ≤ PriceOfTable.zq (α / 2) * √(I.Vtr h w all a e x)})
                - (1 - α)| ≤ ε ∧
          srcMean h (fun a => signMean fun e => ∫ x, 2 * PriceOfTable.zq (α / 2) * √(I.Vtr h w all a e x / I.n) ∂I.law)
            ≤ (1 + ε) * (2 * PriceOfTable.zq (α / 2) * √(I.cv.s2 I.P / I.n))) := by
  obtain ⟨σ, hσ, H1, H2, H3⟩ := headline_fixed.{v} K hK h0 h1 hε
  refine ⟨σ, hσ, H1, H2, fun τ hτ => ?_⟩
  obtain ⟨N, hN⟩ := H3 τ hτ
  refine ⟨N, fun I h w all hNb a1 a2 a3 a4 => ⟨fun a ha e => ?_, hN I h w all hNb a1 a2 a3 a4⟩⟩
  have hb1 : (1 : ℝ) ≤ I.b := by exact_mod_cast le_trans one_le_two I.two_le_b
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ h := (Real.one_le_rpow hb1 hτ.le).trans a1
    exact_mod_cast this
  have hhb : h ≤ I.b := by
    have : (h : ℝ) ≤ I.b := a2.trans (by
      calc (I.b : ℝ) ^ (1 - τ) ≤ (I.b : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
        _ = I.b := Real.rpow_one _)
    exact_mod_cast this
  exact (trace_width_integrable I all hh hhb a3 ha e _).2.2

end PubRecord
