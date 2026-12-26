import EchoFit.Limit
import OneFit.ERate
/-! # One more fit in the limit

If the error of the reading and `ℓ⁴ n^{-1/2}` tend to zero, the coverage tends to the nominal level, the ratio of the estimated to
the true variance tends to one in mean, and so does the ratio of the width of the interval to that of the interval with the true
variance. This is uniform over all learners and data laws that satisfy the hypotheses. It applies when `ℓ` is a multiple of
`√(log (e n))` and the group has between `n^{4/5}` and `2 n^{4/5}` points; the choice `h = ⌈n^{4/5}⌉` is one instance. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Filter Topology
open EchoFit (DeletionTablesUpTo EqualPairs Reads Exact Within ranged foldPairs s2_le_mul)

namespace OneFit

universe u

namespace BlkE

/-- Powers of `√(log (e n))` are of smaller order than every positive power of `n`. -/
theorem tendsto_log_pow_mul {K : ℕ} (hK : 0 < K) (κ : ℝ) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun b : ℕ => (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ m * ((K : ℝ) * b) ^ (-a)) atTop (𝓝 0) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : Tendsto (fun b : ℕ => Real.exp 1 * ((K : ℝ) * b)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hK').const_mul_atTop (Real.exp_pos 1)
  have h2 := ((isLittleO_log_rpow_rpow_atTop (1 / 2 * (m : ℝ)) ha).tendsto_div_nhds_zero.comp h1).const_mul
    (κ ^ m * Real.exp 1 ^ a)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : 0 < (K : ℝ) * b := by positivity
  have hL := EchoFit.BlkD.one_le_logE hK hb
  simp only [Function.comp]
  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log _ ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul (by linarith),
    Real.mul_rpow (Real.exp_pos 1).le hn.le, Real.rpow_neg hn.le]
  have e1 := (Real.rpow_pos_of_pos (Real.exp_pos 1) a).ne'
  have e2 := (Real.rpow_pos_of_pos hn a).ne'
  field_simp

/-- For every tolerance there is a bound on the two errors that is small enough. -/
theorem exists_small {C c₀ ε : ℝ} (hC : 0 ≤ C) (hc : 0 < c₀) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ ρ η : ℝ, ρ ≤ δ → η ≤ δ →
    C * √ρ + C * η ≤ ε ∧ C * ρ / c₀ ≤ ε := by
  have h0 : 0 < 2 * C + 1 := by positivity
  refine ⟨min ((ε / (2 * C + 1)) ^ 2) (min (ε / (2 * C + 1)) (ε * c₀ / (C + 1))), by positivity, fun ρ η h1 h2 => ?_⟩
  have d1 : √ρ ≤ ε / (2 * C + 1) := Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans (min_le_left _ _)⟩
  have d2 : η ≤ ε / (2 * C + 1) := h2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have d3 : ρ ≤ ε * c₀ / (C + 1) := h1.trans ((min_le_right _ _).trans (min_le_right _ _))
  constructor
  · calc C * √ρ + C * η ≤ C * (ε / (2 * C + 1)) + C * (ε / (2 * C + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left d1 hC) (mul_le_mul_of_nonneg_left d2 hC)
      _ = 2 * C * (ε / (2 * C + 1)) := by ring
      _ ≤ (2 * C + 1) * (ε / (2 * C + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by field_simp
  · rw [div_le_iff₀ hc]
    calc C * ρ ≤ C * (ε * c₀ / (C + 1)) := mul_le_mul_of_nonneg_left d3 hC
      _ ≤ (C + 1) * (ε * c₀ / (C + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε * c₀ := by field_simp

/-- From the mean error of a variance estimate to the ratios of the variances and of the widths. -/
theorem ratio_facts {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {w : Ω → ℝ} {v c₀ B ε : ℝ} (hc : 0 < c₀) (hv : c₀ ≤ v)
    (hi : Integrable (fun y => w y - v) ν) (hB : ∫ y, |w y - v| ∂ν ≤ B) (hε : B / c₀ ≤ ε) :
    (Integrable (fun y => w y / v - 1) ν ∧ ∫ y, |w y / v - 1| ∂ν ≤ ε) ∧
      Integrable (fun y => √(w y) / √v - 1) ν ∧ ∫ y, |√(w y) / √v - 1| ∂ν ≤ ε := by
  have h3 : 0 < v := hc.trans_le hv
  have e : (fun y => w y / v - 1) = fun y => (w y - v) / v := funext fun y => by rw [sub_div, div_self h3.ne']
  have i1 : Integrable (fun y => w y / v - 1) ν := by rw [e]; exact hi.div_const _
  have m1 : ∫ y, |w y / v - 1| ∂ν ≤ ε := by
    have e' : (fun y => |w y / v - 1|) = fun y => |w y - v| / v := funext fun y => by rw [congrFun e y, abs_div, abs_of_pos h3]
    rw [e', integral_div]
    have h4 : 0 ≤ ∫ y, |w y - v| ∂ν := integral_nonneg fun y => abs_nonneg _
    exact ((div_le_div_of_nonneg_left h4 hc hv).trans (div_le_div_of_nonneg_right hB hc.le)).trans hε
  have h5 : ∀ y, |√(w y) / √v - 1| ≤ |w y / v - 1| := fun y => by
    rw [← Real.sqrt_div' _ h3.le]; exact EchoFit.abs_sqrt_sub_one_le _
  have h6 : AEMeasurable w ν := by
    refine (hi.aemeasurable.add_const v).congr (Filter.Eventually.of_forall fun y => ?_)
    simp
  have i2 : Integrable (fun y => √(w y) / √v - 1) ν :=
    i1.mono ((h6.sqrt.div_const _).sub_const _).aestronglyMeasurable (Filter.Eventually.of_forall h5)
  exact ⟨⟨i1, m1⟩, i2, (integral_mono i2.abs i1.abs h5).trans m1⟩

/-- A sequence of nonnegative numbers that is eventually below every positive number tends to zero. -/
theorem tendsto_zero_of {F : ℕ → ℝ} (hF0 : ∀ m, 0 ≤ F m) (hF : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, F m ≤ ε) :
    Tendsto F atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hF (ε / 2) (half_pos hε)] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hF0 m)]
  exact hm.trans_lt (half_lt_self hε)

/-- With `ℓ = κ √(log (e n))` and groups of `n^{4/5}` to `2 n^{4/5}` points all conditions hold for large folds. -/
theorem eventually_sizes {K : ℕ} (hK : 0 < K) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ h : ℕ,
    ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h → (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) →
    2 ≤ b ∧ √((K : ℝ) * b) ≤ h ∧ 4 * h ≤ b ∧
      (1 ≤ κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b))) → rate K b h (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ≤ δ ∧
        (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ 4 / √((K : ℝ) * b) ≤ δ) := by
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    ((((tendsto_log_pow_mul hK κ 3 (by norm_num : (0 : ℝ) < 1 / 5)).eventually (ge_mem_nhds (show (0 : ℝ) < δ / 3 by positivity))).and
      ((tendsto_log_pow_mul hK κ 4 (by norm_num : (0 : ℝ) < 1 / 2)).eventually (ge_mem_nhds hδ))).and
        (eventually_ge_atTop (32768 * K ^ 4)))
  refine ⟨b₀, fun b hb h h1 h2 => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ := hb₀ b hb
  obtain ⟨g1, g2, g3, g4⟩ := size_facts hK e3 h1 h2
  refine ⟨g1, g2, g3, fun hℓ => ⟨(g4 _ hℓ).trans (by linarith), ?_⟩⟩
  have hn : 0 ≤ (K : ℝ) * b := by positivity
  rw [div_eq_mul_inv, Real.sqrt_eq_rpow ((K : ℝ) * b), ← Real.rpow_neg hn]
  exact e2

theorem ceil_mem' {K b : ℕ} (hK : 1 ≤ K) (hb : 1 ≤ b) :
    ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ (⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊ : ℝ) ∧
      (⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊ : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) := by
  refine ceil_mem ?_
  exact_mod_cast Nat.mul_pos hK hb

end BlkE

/-- **A guarantee with small errors.** For every tolerance `ε` there is a number `δ > 0` such that a guarantee with `ρ ≤ δ` and
`η ≤ δ` puts the coverage within `ε` of nominal and the two ratios within `ε` of one in mean, for the estimate `D̂ + Ĉ` and for this
estimate restricted to the range from `0` to `κ₀ D̂` with a constant `κ₀ ≥ K`. -/
theorem reads_within {K : ℕ} (hK : 2 ≤ K) (κ₀ : ℝ) (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ C : ℝ} (hc₀ : 0 < c₀) (hC0 : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (A : CVNet.CVArray Z K b)
      (A₀ ρ η : ℝ), 2 ≤ b → (∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) → c₀ ≤ A.s2 P → ρ ≤ δ → η ≤ δ →
      ∀ (Y : Type) [MeasurableSpace Y] (Q : Measure Y) [IsProbabilityMeasure Q] (Ĉ : (CVNet.Pt K b → Z) × Y → ℝ),
        Reads A P Q Ĉ κ₀ C ρ η →
        Within A P Q (fun y => A.Dhat y.1 + Ĉ y) ε ∧ Within A P Q (fun y => ranged κ₀ (A.Dhat y.1) (Ĉ y)) ε := by
  obtain ⟨δ, hδ, H⟩ := BlkE.exists_small hC0 hc₀ hε
  refine ⟨δ, hδ, fun Z _ P _ b A A₀ ρ η hb hM hs h1 h2 Y _ Q _ Ĉ R => ?_⟩
  obtain ⟨e1, e2⟩ := H ρ η h1 h2
  exact ⟨R.plain.within hc₀ hs e1 e2, (R.range κ₀ ((Nat.cast_nonneg K).trans hκ₀) le_rfl
    (s2_le_mul hK (by omega) A P hM hκ₀)).within hc₀ hs e1 e2⟩

/-- **One more fit, uniformly over learners and data laws.** For every tolerance `ε` there is a number `δ > 0` such that
`n h^{-3/2} + ℓ³ h / n ≤ δ` and `ℓ⁴ n^{-1/2} ≤ δ` are enough for coverage within `ε` of nominal and for the ratios of the variances
and of the widths to be within `ε` of one in mean. -/
theorem one_more_fit_uniform_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (H : PairMean.{u} K s A₀ Cω) (κ₀ : ℝ) (hκ₀ : (K : ℝ) ≤ κ₀)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → EqualPairs A P → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      rate K b h ℓ ≤ δ → ℓ ^ 4 / √((K : ℝ) * b) ≤ δ → ∀ k q : Fin K, k ≠ q →
        Within A P (dice b) (fun y => A.Dhat y.1 + Cone A s A₀ h k q y.1 y.2) ε ∧
        Within A P (dice b) (fun y => ranged κ₀ (A.Dhat y.1) (Cone A s A₀ h k q y.1 y.2)) ε := by
  obtain ⟨C, hC0, hC⟩ := one_more_fit_of.{u} hK H c₀ κ₀ hc₀ ((Nat.cast_nonneg K).trans hκ₀)
  obtain ⟨δ, hδ, G⟩ := reads_within.{u} hK κ₀ hκ₀ hc₀ hC0 hε
  exact ⟨δ, hδ, fun Z _ P _ b h A ℓ hb T hE h1 h2 h3 h4 k q hkq => G Z P b A A₀ _ _ hb T.bdd T.nondeg h3 h4 _ _ _
    (hC Z P b h A ℓ hb T h1 h2 hE k q hkq)⟩

/-- **The same for every learner**, without any condition on the pairs of folds, when each pair is read once. -/
theorem all_pairs_uniform_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (H : PairMean.{u} K s A₀ Cω) (κ₀ : ℝ) (hκ₀ : (K : ℝ) ≤ κ₀)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      rate K b h ℓ ≤ δ → ℓ ^ 4 / √((K : ℝ) * b) ≤ δ →
        Within A P (diceRounds (foldPairs K) b)
          (fun y => A.Dhat y.1 + ConeAvg A s A₀ h (fun r : foldPairs K => r.1) y.1 y.2) ε ∧
        Within A P (diceRounds (foldPairs K) b)
          (fun y => ranged κ₀ (A.Dhat y.1) (ConeAvg A s A₀ h (fun r : foldPairs K => r.1) y.1 y.2)) ε := by
  obtain ⟨C, hC0, hC⟩ := all_pairs_of.{u} hK H c₀ κ₀ hc₀ ((Nat.cast_nonneg K).trans hκ₀)
  obtain ⟨δ, hδ, G⟩ := reads_within.{u} hK κ₀ hκ₀ hc₀ hC0 hε
  exact ⟨δ, hδ, fun Z _ P _ b h A ℓ hb T h1 h2 h3 h4 => G Z P b A A₀ _ _ hb T.bdd T.nondeg h3 h4 _ _ _
    (hC Z P b h A ℓ hb T h1 h2)⟩

/-- **One more fit in the limit, for a sequence of problems.** If `n h^{-3/2} + ℓ³ h / n` and `ℓ⁴ n^{-1/2}` tend to zero, the
coverage tends to `1 - α`, and the ratio of the estimated to the true variance and the ratio of the width to that of the interval
with the true variance tend to one in mean, hence in probability. The variance estimate is `D̂ + Ĉ₁`, restricted to the range from
`0` to `κ₀ D̂` with a constant `κ₀ ≥ K`. -/
theorem one_more_fit_limit_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (H : PairMean.{u} K s A₀ Cω) (κ₀ : ℝ) (hκ₀ : (K : ℝ) ≤ κ₀)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (b h : ℕ → ℕ) (ℓ : ℕ → ℝ) (hb : ∀ m, 2 ≤ b m) (h1 : ∀ m, √((K : ℝ) * b m) ≤ h m)
    (h2 : ∀ m, 4 * h m ≤ b m) (hρ : Tendsto (fun m => rate K (b m) (h m) (ℓ m)) atTop (𝓝 0))
    (hη : Tendsto (fun m => ℓ m ^ 4 / √((K : ℝ) * b m)) atTop (𝓝 0))
    (Z : ℕ → Type u) [∀ m, MeasurableSpace (Z m)] (P : ∀ m, Measure (Z m)) [∀ m, IsProbabilityMeasure (P m)]
    (A : ∀ m, CVNet.CVArray (Z m) K (b m)) (T : ∀ m, DeletionTablesUpTo (A m) (P m) A₀ c₀ Cω (ℓ m) (2 * h m))
    (hE : ∀ m, EqualPairs (A m) (P m)) {k q : Fin K} (hkq : k ≠ q) :
    (∀ z α : ℝ, CVNet.IsTwoSided z α → Tendsto (fun m => ((CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))).real
        {y | |√((K : ℝ) * b m) * ((A m).Rhat y.1 - (A m).Rbar (P m) y.1)|
          ≤ z * √(ranged κ₀ ((A m).Dhat y.1) (Cone (A m) s A₀ (h m) k q y.1 y.2))}) atTop (𝓝 (1 - α))) ∧
    Tendsto (fun m => ∫ y, |ranged κ₀ ((A m).Dhat y.1) (Cone (A m) s A₀ (h m) k q y.1 y.2) / (A m).s2 (P m) - 1|
        ∂(CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ y, |√(ranged κ₀ ((A m).Dhat y.1) (Cone (A m) s A₀ (h m) k q y.1 y.2)) / √((A m).s2 (P m)) - 1|
        ∂(CVNet.sampleLaw K (b m) (P m)).prod (dice (b m))) atTop (𝓝 0) := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, Within (A m) (P m) (dice (b m))
      (fun y => ranged κ₀ ((A m).Dhat y.1) (Cone (A m) s A₀ (h m) k q y.1 y.2)) ε := by
    intro ε hε
    obtain ⟨δ, hδ, G⟩ := one_more_fit_uniform_of hK H κ₀ hκ₀ hc₀ hε
    filter_upwards [hρ.eventually (ge_mem_nhds hδ), hη.eventually (ge_mem_nhds hδ)] with m e1 e2
    exact (G (Z m) (P m) (b m) (h m) (A m) (ℓ m) (hb m) (T m) (hE m) (h1 m) (h2 m) e1 e2 k q hkq).2
  refine ⟨fun z α hz => ?_, BlkE.tendsto_zero_of (fun m => integral_nonneg fun y => abs_nonneg _) fun ε hε =>
      (key ε hε).mono fun m g => g.ratio, BlkE.tendsto_zero_of (fun m => integral_nonneg fun y => abs_nonneg _) fun ε hε =>
      (key ε hε).mono fun m g => g.width⟩
  refine tendsto_iff_dist_tendsto_zero.mpr (BlkE.tendsto_zero_of (fun m => dist_nonneg) fun ε hε => ?_)
  exact (key ε hε).mono fun m g => by rw [Real.dist_eq]; exact g.cover z α hz

/-- **Many data points.** Let `ℓ = κ √(log (e n))`. For every tolerance `ε` there is a fold size from which on the conclusions
hold for every group size between `n^{4/5}` and `2 n^{4/5}`, uniformly over learners and data laws. -/
theorem one_more_fit_limit_uniform_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (H : PairMean.{u} K s A₀ Cω) (κ κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVNet.CVArray Z K b) (h : ℕ), ((K : ℝ) * b) ^ (4 / 5 : ℝ) ≤ h → (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (4 / 5 : ℝ) →
      DeletionTablesUpTo A P A₀ c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) (2 * h) → EqualPairs A P →
      ∀ k q : Fin K, k ≠ q → Within A P (dice b) (fun y => A.Dhat y.1 + Cone A s A₀ h k q y.1 y.2) ε ∧
        Within A P (dice b) (fun y => ranged κ₀ (A.Dhat y.1) (Cone A s A₀ h k q y.1 y.2)) ε := by
  obtain ⟨δ, hδ, G⟩ := one_more_fit_uniform_of.{u} hK H κ₀ hκ₀ hc₀ hε
  obtain ⟨b₀, hb₀⟩ := BlkE.eventually_sizes (K := K) (by omega) κ hδ
  refine ⟨b₀, fun b hb Z _ P _ A h h1 h2 T hE k q hkq => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hb₀ b hb h h1 h2
  exact G Z P b h A _ g1 T hE g2 g3 (g4 T.one_le).1 (g4 T.one_le).2 k q hkq

/-- **The group size `h = ⌈n^{4/5}⌉`.** Let `ℓ = κ √(log (e n))`. For every tolerance `ε` there is a fold size from which on the
conclusions hold, uniformly over learners and data laws. -/
theorem one_more_fit_ceil_of {K : ℕ} (hK : 2 ≤ K) {s A₀ Cω : ℝ} (H : PairMean.{u} K s A₀ Cω) (κ κ₀ : ℝ)
    (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ : ℝ} (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVNet.CVArray Z K b),
      DeletionTablesUpTo A P A₀ c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) (2 * ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊) →
      EqualPairs A P → ∀ k q : Fin K, k ≠ q →
        Within A P (dice b) (fun y => A.Dhat y.1 + Cone A s A₀ ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊ k q y.1 y.2) ε ∧
        Within A P (dice b) (fun y => ranged κ₀ (A.Dhat y.1) (Cone A s A₀ ⌈((K : ℝ) * b) ^ (4 / 5 : ℝ)⌉₊ k q y.1 y.2)) ε := by
  obtain ⟨b₀, G⟩ := one_more_fit_limit_uniform_of.{u} hK H κ κ₀ hκ₀ hc₀ hε
  refine ⟨max b₀ 1, fun b hb Z _ P _ A T hE k q hkq => ?_⟩
  obtain ⟨h1, h2⟩ := BlkE.ceil_mem' (K := K) (b := b) (by omega) ((le_max_right _ _).trans hb)
  exact G b ((le_max_left _ _).trans hb) Z P A _ h1 h2 T hE k q hkq

end OneFit
