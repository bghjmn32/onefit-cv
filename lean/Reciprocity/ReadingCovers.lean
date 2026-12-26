import PriceLean.Normal
import Reciprocity.HeadlineSwap
/-! # From a reading that is seldom too small to an interval that seldom misses

`miss_le` splits the event that the interval misses into a low reading and the two tails of the error. `cantelli` is the one-sided
Chebyshev inequality, and `low_reading` applies it to a reading whose mean is large enough. -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold)

namespace Reciprocity.Covers

section Miss
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E V : Ω → ℝ}

/-- The interval of half width `z √(V / N)` misses only if the reading is low or the error is in one of two tails. -/
theorem miss_le (hE : AEMeasurable E μ) {σ N z d ε η : ℝ} (hσ : 0 < σ) (hN : 0 < N) (hz : 0 ≤ z)
    (hn : ∀ x, |μ.real {ω | E ω / σ ≤ x} - PriceOfTable.Phi x| ≤ ε) (hr : μ.real {ω | V ω < d * (N * σ ^ 2)} ≤ η) :
    μ.real {ω | z * √(V ω / N) < |E ω|} ≤ 2 * (1 - PriceOfTable.Phi (z * √d)) + 2 * ε + η := by
  obtain ⟨t, ht⟩ : ∃ t, t = z * √d := ⟨_, rfl⟩
  rw [← ht]
  have sub : {ω | z * √(V ω / N) < |E ω|} ⊆ ({ω | V ω < d * (N * σ ^ 2)} ∪ {ω | E ω / σ ≤ t}ᶜ) ∪ {ω | E ω / σ ≤ -t} := by
    intro ω hω
    by_cases h1 : V ω < d * (N * σ ^ 2)
    · exact Or.inl (Or.inl h1)
    have h2 : d * σ ^ 2 ≤ V ω / N := by
      rw [le_div_iff₀ hN]
      have := not_lt.1 h1
      linarith
    have h3 : √d * σ ≤ √(V ω / N) := by
      calc √d * σ = √(d * σ ^ 2) := by rw [Real.sqrt_mul' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
        _ ≤ _ := Real.sqrt_le_sqrt h2
    have h4 : t * σ < |E ω| := lt_of_le_of_lt (by rw [ht, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hz) hω
    rcases lt_abs.1 h4 with h5 | h5
    · refine Or.inl (Or.inr ?_)
      show ¬ E ω / σ ≤ t
      rw [not_le, lt_div_iff₀ hσ]; exact h5
    · refine Or.inr ?_
      show E ω / σ ≤ -t
      rw [div_le_iff₀ hσ]; linarith
  have m : NullMeasurableSet {ω | E ω / σ ≤ t} μ := (hE.div_const σ).nullMeasurable measurableSet_Iic
  have a := abs_le.1 (hn t)
  have b := abs_le.1 (hn (-t))
  rw [PriceOfTable.Phi_neg] at b
  have u1 := measureReal_mono (μ := μ) sub
  have u2 := measureReal_union_le (μ := μ) ({ω | V ω < d * (N * σ ^ 2)} ∪ {ω | E ω / σ ≤ t}ᶜ) {ω | E ω / σ ≤ -t}
  have u3 := measureReal_union_le (μ := μ) {ω | V ω < d * (N * σ ^ 2)} {ω | E ω / σ ≤ t}ᶜ
  rw [probReal_compl_eq_one_sub₀ m] at u3
  linarith [a.1, b.2]

/-- Cantelli's inequality for the lower tail. -/
theorem cantelli (hV : MemLp V 2 μ) {s : ℝ} (hs : 0 < s) :
    μ.real {ω | V ω ≤ ∫ x, V x ∂μ - s} ≤ Var[V; μ] / (Var[V; μ] + s ^ 2) := by
  have hm : Var[V; μ] = ∫ ω, (V ω - ∫ x, V x ∂μ) ^ 2 ∂μ := variance_eq_integral hV.aestronglyMeasurable.aemeasurable
  have v0 : 0 ≤ Var[V; μ] := variance_nonneg _ _
  obtain ⟨m, em⟩ : ∃ m, m = ∫ x, V x ∂μ := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v, v = Var[V; μ] := ⟨_, rfl⟩
  rw [← em] at hm ⊢
  rw [← ev] at hm v0 ⊢
  have i1 : Integrable V μ := hV.integrable one_le_two
  have i3 : Integrable (fun ω => V ω - m) μ := i1.sub (integrable_const _)
  have i2 : Integrable (fun ω => (V ω - m) ^ 2) μ := (hV.sub (memLp_const m)).integrable_sq
  have e0 : ∫ ω, (V ω - m) ∂μ = 0 := by rw [integral_sub i1 (integrable_const _), ← em]; simp
  have e : ∀ u : ℝ, Integrable (fun ω => (m - V ω + u) ^ 2) μ ∧ ∫ ω, (m - V ω + u) ^ 2 ∂μ = v + u ^ 2 := fun u => by
    have h : (fun ω => (m - V ω + u) ^ 2) = fun ω => (V ω - m) ^ 2 + (-2 * u) * (V ω - m) + u ^ 2 := funext fun ω => by ring
    rw [h]
    refine ⟨(i2.add (i3.const_mul _)).add (integrable_const _), ?_⟩
    rw [Ladder.integral_comb3 i2 (i3.const_mul _) (integrable_const _), integral_const_mul, e0, ← hm]
    simp
  obtain ⟨e1, e2⟩ := e (v / s)
  have M := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg (m - V ω + v / s)) e1 ((s + v / s) ^ 2)
  have u0 : 0 ≤ v / s := div_nonneg v0 hs.le
  have sub : {ω | V ω ≤ m - s} ⊆ {ω | (s + v / s) ^ 2 ≤ (m - V ω + v / s) ^ 2} := fun ω hω => by
    have hω' : V ω ≤ m - s := hω
    have k1 : 0 ≤ s + v / s := by linarith
    have k2 : s + v / s ≤ m - V ω + v / s := by linarith
    exact pow_le_pow_left₀ k1 k2 2
  have M2 := mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) sub) (sq_nonneg (s + v / s))
  have M3 := M2.trans (M.trans e2.le)
  obtain ⟨p, ep⟩ : ∃ p, p = μ.real {ω | V ω ≤ m - s} := ⟨_, rfl⟩
  rw [← ep] at M3 ⊢
  have k1 : (s + v / s) ^ 2 * p = (v + s ^ 2) / s ^ 2 * (p * (v + s ^ 2)) := by field_simp; ring
  have k2 : v + (v / s) ^ 2 = (v + s ^ 2) / s ^ 2 * v := by field_simp; ring
  rw [k1, k2] at M3
  rw [le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left M3 (by positivity)

/-- A reading whose mean is at least `(1 + γ) A` and whose standard deviation is at most `c` times its mean is seldom below
`(1 + γ) (1 - β) A`. -/
theorem low_reading (hV : MemLp V 2 μ) {A γ c β : ℝ} (hA : 0 < A) (hγ : 0 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hm : (1 + γ) * A ≤ ∫ ω, V ω ∂μ) (hc : √(Var[V; μ]) ≤ c * ∫ ω, V ω ∂μ) :
    μ.real {ω | V ω < (1 + γ) * (1 - β) * A} ≤ c ^ 2 / (c ^ 2 + β ^ 2) := by
  have v0 : 0 ≤ Var[V; μ] := variance_nonneg _ _
  have C := fun s (hs : (0 : ℝ) < s) => cantelli hV hs
  obtain ⟨m, em⟩ : ∃ m, m = ∫ x, V x ∂μ := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ v, v = Var[V; μ] := ⟨_, rfl⟩
  simp only [← em, ← ev] at C hm hc v0
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hv : v ≤ c ^ 2 * m ^ 2 := by
    rw [← mul_pow, ← Real.sq_sqrt v0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2
  have sub : {ω | V ω < (1 + γ) * (1 - β) * A} ⊆ {ω | V ω ≤ m - β * m} := fun ω hω => by
    have hω' : V ω < (1 + γ) * (1 - β) * A := hω
    show V ω ≤ m - β * m
    nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 1 - β by linarith)]
  refine (measureReal_mono sub).trans ((C (β * m) (by positivity)).trans ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg β)]

end Miss

section Swap
variable {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} {ρ : Measure 𝒱} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {K b : ℕ}

/-- The error of cross-validation is a measurable function of the sample and the seed. -/
lemma cv_error_meas (h : SqAt T P ν ((K - 1) * b)) (hK : 1 ≤ K) (hb : 1 ≤ b) :
    AEMeasurable (fun ω : (Fin K × Fin b → Z) × (𝒰 × 𝒱) => (∑ p, T ω.2.1 ((outFold K b p.1).val.map ω.1) (ω.1 p)) / (K * b)
      - (∑ k, ∫ ζ, T ω.2.1 ((outFold K b k).val.map ω.1) ζ ∂P) / K) ((Measure.pi fun _ : Fin K × Fin b => P).prod (ν.prod ρ)) := by
  have m : Measurable (fun q : (Fin K × Fin b → Z) × 𝒰 => (∑ p, T q.2 ((outFold K b p.1).val.map q.1) (q.1 p)) / (K * b)
      - (∑ k, ∫ ζ, T q.2 ((outFold K b k).val.map q.1) ζ ∂P) / K) := by
    simp only [cv_dev hK hb]
    exact (Finset.measurable_fun_sum _ fun p _ => (h.held (card_outFold p.1) (notMem_own p)).1).div_const _
  exact (m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).aemeasurable

end Swap

end Reciprocity.Covers
