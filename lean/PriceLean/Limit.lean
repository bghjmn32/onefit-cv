import PriceLean.CV
/-! # The limit of the widening factor -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- The width lower bound `2 z_{α/2+ε} √((1+c*)D/n)`. -/
noncomputable def priceWidth (n α ε cs D : ℝ) : ℝ := 2 * zq (α / 2 + ε) * √((1 + cs) * D / n)

/-- Textbook width `2 z_{α/2} √(D/n)` when the cross-fold covariance is zero and `D` is known. -/
noncomputable def plainWidth (n α D : ℝ) : ℝ := 2 * zq (α / 2) * √(D / n)

lemma priceWidth_pos {n α ε cs D : ℝ} (hn : 0 < n) (hD : 0 < D) (hcs : -1 < cs)
    (hα : 0 < α) (hε : 0 < ε) (hε' : ε < (1 - α) / 2) : 0 < priceWidth n α ε cs D := by
  have h1 : 0 < zq (α / 2 + ε) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h3 : 0 < 1 + cs := by linarith
  have h2 : 0 < √((1 + cs) * D / n) := Real.sqrt_pos.2 (by positivity)
  unfold priceWidth; positivity

lemma plainWidth_pos {n α D : ℝ} (hn : 0 < n) (hD : 0 < D) (hα : 0 < α) (hα1 : α < 1) :
    0 < plainWidth n α D := by
  have h1 : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  unfold plainWidth; positivity

theorem corollary2_width {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]
    (ℓ : Rule Z) (P₀ P₁ : Measure Z) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (hR : Measurable (Rbar (K := K) (b := b) ℓ P₁))
    {cs D n : ℝ} (hcs : -1 < cs) (hD : 0 < D) (hn : 0 < n) {α ε : ℝ}
    (hT : TVLe (tableLaw K b ℓ P₁) (tableLaw K b ℓ P₀) ε)
    (hJ : TVLe (jointLaw K b ℓ P₁)
      (gaussTarget (tableLaw K b ℓ P₁) Rhat (Real.toNNReal ((1 + cs) * D / n))) ε)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hcov : 1 - α ≤ coverage K b ℓ P₁ ν C) :
    ENNReal.ofReal (priceWidth n α ε cs D) ≤ meanWidth K b ℓ P₀ ν C := by
  have h3 : 0 < 1 + cs := by linarith
  have hv : 0 < (1 + cs) * D / n := by positivity
  have : IsProbabilityMeasure (tableLaw K b ℓ P₁) := by unfold tableLaw; infer_instance
  have h := cv_width_lower_bound ℓ P₀ P₁ hℓ hR (tableLaw K b ℓ P₁)
    (v := Real.toNNReal ((1 + cs) * D / n)) (by simpa using hv) hT hJ ν hC hcov
  rw [Real.coe_toNNReal _ hv.le] at h
  rwa [show 2 * √((1 + cs) * D / n) * zq ((α + ε + ε) / 2) = priceWidth n α ε cs D by
    unfold priceWidth; rw [show (α + ε + ε) / 2 = α / 2 + ε by ring]; ring] at h

theorem price_ratio_eq {n α ε cs D : ℝ} (hn : 0 < n) (hD : 0 < D) (hcs : -1 ≤ cs) :
    priceWidth n α ε cs D / plainWidth n α D = zq (α / 2 + ε) / zq (α / 2) * √(1 + cs) := by
  have h : √((1 + cs) * D / n) = √(1 + cs) * √(D / n) := by
    rw [mul_div_assoc, Real.sqrt_mul (by linarith)]
  have hs : √(D / n) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  unfold priceWidth plainWidth
  rw [h]
  by_cases hz : zq (α / 2) = 0
  · simp [hz]
  · field_simp

theorem ratio_tendsto {μ : ℝ} (hμ : 0 < μ) {n α D : ℝ} (hn : 0 < n) (hD : 0 < D)
    (hα : 0 < α) (hα1 : α < 1) :
    Tendsto (fun x : ℝ × ℝ => priceWidth n α x.1 x.2 D / plainWidth n α D)
      (𝓝[>] 0 ×ˢ 𝓝[<] μ) (𝓝 √(1 + μ)) := by
  have hz : zq (α / 2) ≠ 0 := (zq_pos_iff.2 ⟨by linarith, by linarith⟩).ne'
  have c1 : Tendsto (fun x : ℝ × ℝ => zq (α / 2 + x.1) / zq (α / 2) * √(1 + x.2))
      (𝓝 (0, μ)) (𝓝 √(1 + μ)) := by
    have hc : ContinuousAt (fun x : ℝ × ℝ => zq (α / 2 + x.1) / zq (α / 2) * √(1 + x.2))
        (0, μ) := by
      have h1 : ContinuousAt (fun x : ℝ × ℝ => zq (α / 2 + x.1)) (0, μ) := by
        have hz' : ContinuousAt zq (α / 2 + ((0 : ℝ), μ).1) := by
          simpa using zq_continuousAt (q := α / 2) (by linarith) (by linarith)
        exact ContinuousAt.comp (f := fun x : ℝ × ℝ => α / 2 + x.1) hz' (by fun_prop)
      exact (h1.div_const _).mul (by fun_prop)
    have := hc.tendsto
    simpa [div_self hz] using this
  have hle : (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] μ) ≤ 𝓝 ((0 : ℝ), μ) := by
    rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  refine (c1.mono_left hle).congr' ?_
  have ev : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] μ), -1 ≤ x.2 := by
    have : ∀ᶠ y in 𝓝[<] μ, -1 ≤ y :=
      nhdsWithin_le_nhds ((lt_mem_nhds (by linarith : (-1 : ℝ) < μ)).mono fun y hy => hy.le)
    exact this.prod_inr _
  filter_upwards [ev] with x hx
  rw [price_ratio_eq hn hD hx]

theorem price_ratio_tendsto {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {n α D : ℝ} (hn : 0 < n) (hD : 0 < D)
    (hα : 0 < α) (hα1 : α < 1) :
    Tendsto (fun x : ℝ × ℝ => priceWidth n α x.1 x.2 D / plainWidth n α D)
      (𝓝[>] 0 ×ˢ 𝓝[<] (mu K b)) (𝓝 √(1 + mu K b)) :=
  ratio_tendsto (mu_pos hK hb) hn hD hα hα1

theorem ratio_approach {μ : ℝ} (hμ : 0 < μ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ ε cs : ℝ, 0 < ε ∧ ε < (1 - α) / 2 ∧ 0 ≤ cs ∧ cs < μ ∧
      ∀ n D : ℝ, 0 < n → 0 < D →
        (√(1 + μ) - η) * plainWidth n α D ≤ priceWidth n α ε cs D := by
  have h := ratio_tendsto hμ (n := 1) (D := 1) one_pos one_pos hα hα1
  have h1 : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] μ),
      √(1 + μ) - η < priceWidth 1 α x.1 x.2 1 / plainWidth 1 α 1 :=
    h.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] μ),
      x.1 ∈ Ioo 0 ((1 - α) / 2) :=
    Filter.Eventually.prod_inl (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < (1 - α) / 2)) _
  have h3 : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] μ), x.2 ∈ Ico 0 μ :=
    Filter.Eventually.prod_inr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hμ) Ioo_subset_Ico_self) _
  obtain ⟨⟨ε, cs⟩, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  refine ⟨ε, cs, h2.1, h2.2, h3.1, h3.2, fun n D hn hD => ?_⟩
  have e : priceWidth n α ε cs D / plainWidth n α D
      = priceWidth 1 α ε cs 1 / plainWidth 1 α 1 := by
    rw [price_ratio_eq hn hD (by linarith [h3.1]),
      price_ratio_eq one_pos one_pos (by linarith [h3.1])]
  rw [← div_le_div_iff_of_pos_right (plainWidth_pos hn hD hα hα1), e,
    mul_div_cancel_right₀ _ (plainWidth_pos hn hD hα hα1).ne']
  exact h1.le

theorem price_ratio_approach {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ ε cs : ℝ, 0 < ε ∧ ε < (1 - α) / 2 ∧ 0 ≤ cs ∧ cs < mu K b ∧
      ∀ n D : ℝ, 0 < n → 0 < D →
        (√(1 + mu K b) - η) * plainWidth n α D ≤ priceWidth n α ε cs D :=
  ratio_approach (mu_pos hK hb) hα hα1 hη

end PriceOfTable
