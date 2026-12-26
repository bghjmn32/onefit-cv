import LengthBound.Reduction
/-! # Random placements, and a quartic below the envelope

The rows for the extra fit may be chosen at random, before the data are seen. The reduction is applied once, to the pair (placement,
observation), so the miss probability is only controlled on average over the placements (`withDensity_placement`, `wide_placement`). Four
moments of the log density under each placement then bound the mean of the envelope (`quartic_mean_le`), and the moments follow from the
mean, the variance, the third central moment and the fourth cumulant (`moments_of_cumulants`). -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LengthBound

variable {𝒜 𝒪 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒪]

lemma Wide.mono {s σ : ℝ} (hs : 0 < s) (h : s ≤ σ) {μ : Measure ℝ} (hμ : Wide σ μ) : Wide s μ := fun r hr =>
  (ENNReal.ofReal_le_ofReal (tail_anti (div_le_div_of_nonneg_left hr hs h))).trans (hμ r hr)

/-- `Wide` only needs to be checked at rational half widths. -/
lemma wide_iff_rat {s : ℝ} {μ : Measure ℝ} :
    Wide s μ ↔ ∀ r : ℚ, 0 ≤ (r : ℝ) → ENNReal.ofReal (tail (r / s)) ≤ μ {f | (r : ℝ) < |f|} := by
  refine ⟨fun h r hr => h r hr, fun h r hr => le_of_forall_lt fun c hc => ?_⟩
  have hcont : Continuous fun x : ℝ => ENNReal.ofReal (tail (x / s)) :=
    ENNReal.continuous_ofReal.comp (tail_continuous.comp (continuous_id.div_const s))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((hcont.tendsto r).eventually (lt_mem_nhds hc))
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show r < r + ε by linarith)
  have h3 : c < ENNReal.ofReal (tail ((q : ℝ) / s)) := hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  exact h3.trans_le ((h q (hr.trans h1.le)).trans (measure_mono fun f (hf : (q : ℝ) < |f|) => h1.trans hf))

lemma measurableSet_wide (s : ℝ) (κ : Kernel (𝒜 × 𝒪) ℝ) : MeasurableSet {p | Wide s (κ p)} := by
  have e : {p | Wide s (κ p)} = ⋂ r : ℚ, ⋂ _ : 0 ≤ (r : ℝ), {p | ENNReal.ofReal (tail (r / s)) ≤ κ p {f | (r : ℝ) < |f|}} := by
    ext p; simp only [mem_ofPred_eq, wide_iff_rat, mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (κ.measurable_coe (measurableSet_lt measurable_const (by fun_prop)))

lemma wide_placement {π : Measure 𝒜} [SFinite π] {P₁ : Kernel 𝒜 𝒪} [IsSFiniteKernel P₁] {s : ℝ} {κ : Kernel (𝒜 × 𝒪) ℝ}
    (h : ∀ a, ∀ᵐ o ∂P₁ a, Wide s (κ (a, o))) : ∀ᵐ p ∂(π ⊗ₘ P₁), Wide s (κ p) :=
  Measure.ae_compProd_of_ae_ae (measurableSet_wide s κ) (Eventually.of_forall h)

/-- The density of the pair (placement, observation) is the density of the observation given the placement. -/
lemma withDensity_placement {π : Measure 𝒜} [SFinite π] {P₀ P₁ : Kernel 𝒜 𝒪} [IsSFiniteKernel P₀] [IsSFiniteKernel P₁]
    {w : 𝒜 × 𝒪 → ℝ≥0∞} (hw : Measurable w) (hP : ∀ a, P₁ a = (P₀ a).withDensity fun o => w (a, o)) :
    π ⊗ₘ P₁ = (π ⊗ₘ P₀).withDensity w := by
  ext S hS
  rw [Measure.compProd_apply hS, withDensity_apply _ hS, ← lintegral_indicator hS, Measure.lintegral_compProd (hw.indicator hS)]
  refine lintegral_congr fun a => ?_
  rw [hP a, withDensity_apply _ (measurable_prodMk_left hS), ← lintegral_indicator (measurable_prodMk_left hS)]
  rfl

lemma integrable_pow_of_four {P : Measure 𝒪} [IsProbabilityMeasure P] {T : 𝒪 → ℝ} (hT : Measurable T)
    (h4i : Integrable (fun o => T o ^ 4) P) {n : ℕ} (hn : n ≤ 4) : Integrable (fun o => T o ^ n) P :=
  ((integrable_const (1 : ℝ)).add h4i).mono' (hT.pow_const n).aestronglyMeasurable (Eventually.of_forall fun o => by
    show ‖T o ^ n‖ ≤ 1 + T o ^ 4
    rw [Real.norm_eq_abs, abs_pow, ← (by decide : Even 4).pow_abs (T o)]
    rcases le_total |T o| 1 with h | h
    · linarith [pow_le_one₀ (n := n) (abs_nonneg _) h, pow_nonneg (abs_nonneg (T o)) 4]
    · linarith [pow_le_pow_right₀ h hn])

lemma integral_quartic {P : Measure 𝒪} [IsProbabilityMeasure P] {T : 𝒪 → ℝ} (hT : Measurable T)
    (h4i : Integrable (fun o => T o ^ 4) P) (a b c d e : ℝ) :
    Integrable (fun o => a + b * T o + c * T o ^ 2 + d * T o ^ 3 + e * T o ^ 4) P ∧
    ∫ o, (a + b * T o + c * T o ^ 2 + d * T o ^ 3 + e * T o ^ 4) ∂P
      = a + b * ∫ o, T o ∂P + c * ∫ o, T o ^ 2 ∂P + d * ∫ o, T o ^ 3 ∂P + e * ∫ o, T o ^ 4 ∂P := by
  have i1 : Integrable T P := by simpa using integrable_pow_of_four hT h4i (n := 1) (by norm_num)
  have i2 := integrable_pow_of_four hT h4i (n := 2) (by norm_num)
  have i3 := integrable_pow_of_four hT h4i (n := 3) (by norm_num)
  have j1 : Integrable (fun o => a + b * T o) P := (integrable_const a).add (i1.const_mul b)
  have j2 : Integrable (fun o => a + b * T o + c * T o ^ 2) P := j1.add (i2.const_mul c)
  have j3 : Integrable (fun o => a + b * T o + c * T o ^ 2 + d * T o ^ 3) P := j2.add (i3.const_mul d)
  refine ⟨j3.add (h4i.const_mul e), ?_⟩
  rw [integral_add j3 (h4i.const_mul e), integral_add j2 (i3.const_mul d), integral_add j1 (i2.const_mul c),
    integral_add (integrable_const a) (i1.const_mul b)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

/-- Four moments bound the mean of a function above a quartic whose signs alternate. -/
lemma quartic_mean_le {P : Measure 𝒪} [IsProbabilityMeasure P] {T : 𝒪 → ℝ} (hT : Measurable T) {f : ℝ → ℝ}
    (hf : Integrable (fun o => f (T o)) P) {A B C D E k m₂ m₃ m₄ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : ∀ t, A + B * t - C * t ^ 2 + D * t ^ 3 - E * t ^ 4 ≤ f t) (h4i : Integrable (fun o => T o ^ 4) P)
    (h1 : -k ≤ ∫ o, T o ∂P) (h2 : ∫ o, T o ^ 2 ∂P ≤ m₂) (h3 : -m₃ ≤ ∫ o, T o ^ 3 ∂P) (h4 : ∫ o, T o ^ 4 ∂P ≤ m₄) :
    A - B * k - C * m₂ - D * m₃ - E * m₄ ≤ ∫ o, f (T o) ∂P := by
  obtain ⟨j4, e⟩ := integral_quartic hT h4i A B (-C) D (-E)
  have h5 := integral_mono j4 hf fun o => (le_of_eq (by ring)).trans (h (T o))
  rw [e] at h5
  linarith [mul_le_mul_of_nonneg_left h1 hB, mul_le_mul_of_nonneg_left h2 hC, mul_le_mul_of_nonneg_left h3 hD,
    mul_le_mul_of_nonneg_left h4 hE]

/-! ### From the cumulants of the log density to its moments -/

/-- The log density of a probability law has mean at most zero. -/
lemma mean_log_density_nonpos {P : Measure 𝒪} [IsProbabilityMeasure P] {T : 𝒪 → ℝ} (hT : Measurable T)
    (h1 : ∫⁻ o, ENNReal.ofReal (Real.exp (T o)) ∂P = 1) (hi : Integrable T P) : ∫ o, T o ∂P ≤ 0 := by
  have iE : Integrable (fun o => Real.exp (T o)) P :=
    (lintegral_ofReal_ne_top_iff_integrable (f := fun o => Real.exp (T o)) (Real.measurable_exp.comp hT).aestronglyMeasurable
      (Eventually.of_forall fun o => (Real.exp_pos _).le)).1 (by rw [h1]; exact ENNReal.one_ne_top)
  have e : ∫ o, Real.exp (T o) ∂P = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun o => (Real.exp_pos _).le) iE.aestronglyMeasurable, h1,
      ENNReal.toReal_one]
  have h := integral_mono hi (iE.sub (integrable_const 1)) fun o => by
    show T o ≤ Real.exp (T o) - 1
    linarith [Real.add_one_le_exp (T o)]
  simp only [Pi.sub_apply] at h
  rw [integral_sub iE (integrable_const 1), e] at h
  simpa using h

/-- Mean at least `-k`, variance at most `v`, third central moment at least `-c₃` and at most `c₃`, and fourth cumulant at most `c₄` give the
four moment bounds. -/
lemma moments_of_cumulants {P : Measure 𝒪} [IsProbabilityMeasure P] {T : 𝒪 → ℝ} (hT : Measurable T)
    (h4i : Integrable (fun o => T o ^ 4) P) {m k v c₃ c₄ : ℝ} (hm : m = ∫ o, T o ∂P) (hm0 : m ≤ 0) (hk : -k ≤ m)
    (hv : ∫ o, (T o - m) ^ 2 ∂P ≤ v) (h3 : |∫ o, (T o - m) ^ 3 ∂P| ≤ c₃)
    (h4 : ∫ o, (T o - m) ^ 4 ∂P - 3 * (∫ o, (T o - m) ^ 2 ∂P) ^ 2 ≤ c₄) :
    ∫ o, T o ^ 2 ∂P ≤ k ^ 2 + v ∧ -(k ^ 3 + 3 * k * v + c₃) ≤ ∫ o, T o ^ 3 ∂P ∧
    ∫ o, T o ^ 4 ∂P ≤ k ^ 4 + 6 * k ^ 2 * v + 3 * v ^ 2 + 4 * k * c₃ + c₄ := by
  have v0 : 0 ≤ ∫ o, (T o - m) ^ 2 ∂P := integral_nonneg fun o => sq_nonneg _
  have q := integral_quartic hT h4i
  have e2 : ∫ o, (T o - m) ^ 2 ∂P = ∫ o, T o ^ 2 ∂P - m ^ 2 :=
    (integral_congr_ae (Eventually.of_forall fun o => by ring)).trans ((q (m ^ 2) (-2 * m) 1 0 0).2.trans (by rw [← hm]; ring))
  have e3 : ∫ o, (T o - m) ^ 3 ∂P = ∫ o, T o ^ 3 ∂P - 3 * m * ∫ o, T o ^ 2 ∂P + 2 * m ^ 3 :=
    (integral_congr_ae (Eventually.of_forall fun o => by ring)).trans
      ((q (-m ^ 3) (3 * m ^ 2) (-3 * m) 1 0).2.trans (by rw [← hm]; ring))
  have e4 : ∫ o, (T o - m) ^ 4 ∂P = ∫ o, T o ^ 4 ∂P - 4 * m * ∫ o, T o ^ 3 ∂P + 6 * m ^ 2 * ∫ o, T o ^ 2 ∂P - 3 * m ^ 4 :=
    (integral_congr_ae (Eventually.of_forall fun o => by ring)).trans
      ((q (m ^ 4) (-4 * m ^ 3) (6 * m ^ 2) (-4 * m) 1).2.trans (by rw [← hm]; ring))
  obtain ⟨h31, h32⟩ := abs_le.1 h3
  generalize ∫ o, (T o - m) ^ 2 ∂P = V at *
  generalize ∫ o, (T o - m) ^ 3 ∂P = W at *
  generalize ∫ o, (T o - m) ^ 4 ∂P = Q at *
  generalize ∫ o, T o ^ 2 ∂P = a2 at *
  generalize ∫ o, T o ^ 3 ∂P = a3 at *
  generalize ∫ o, T o ^ 4 ∂P = a4 at *
  -- with `n = -m` in `[0, k]`
  obtain ⟨n, rfl⟩ : ∃ n, m = -n := ⟨-m, by ring⟩
  have hn0 : 0 ≤ n := by linarith
  have hnk : n ≤ k := by linarith
  have hk0 : 0 ≤ k := hn0.trans hnk
  have hv0 : 0 ≤ v := v0.trans hv
  have hc0 : 0 ≤ c₃ := by linarith
  have q2 : n ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hn0 hnk 2
  have q3 : n ^ 3 ≤ k ^ 3 := pow_le_pow_left₀ hn0 hnk 3
  have q4 : n ^ 4 ≤ k ^ 4 := pow_le_pow_left₀ hn0 hnk 4
  have r1 : n * V ≤ k * v := mul_le_mul hnk hv v0 hk0
  have r2 : n ^ 2 * V ≤ k ^ 2 * v := mul_le_mul q2 hv v0 (by positivity)
  have r3 : V ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ v0 hv 2
  have r4 : -(n * W) ≤ k * c₃ := by linarith [mul_le_mul_of_nonneg_left h31 hn0, mul_le_mul_of_nonneg_right hnk hc0]
  have s2 : a2 = V + n ^ 2 := by linarith
  subst s2
  have s3 : a3 = W - 3 * n * V - n ^ 3 := by linarith
  subst s3
  have s4 : a4 = Q - 4 * n * W + 6 * n ^ 2 * V + n ^ 4 := by linarith
  refine ⟨by linarith, by linarith, by linarith⟩

end LengthBound
