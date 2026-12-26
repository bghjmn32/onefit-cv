import EchoFit.Final
/-! # Two more fits in the limit

If `ℓ⁵ h^{-1/2}` tends to zero, the coverage tends to the nominal level, the ratio of the estimated to the true variance tends
to one in mean, and so does the ratio of the width of the interval to that of the interval with the true variance. This is
uniform over all learners and data laws that satisfy the hypotheses. It applies when `ℓ` is a multiple of `√(log (e n))` and
`h` lies between `⌊√b⌋` and `a √n`; the choice `h = ⌈√n⌉` is one instance. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace EchoFit
universe u
variable [Tuning]

namespace BlkD

omit [Tuning] in
/-- Powers of `log (e K b)` are of smaller order than `b`. -/
theorem log_pow_div (m : ℕ) {K : ℕ} (hK : 0 < K) :
    Tendsto (fun b : ℕ => Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ m / (b : ℝ)) atTop (𝓝 0) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : Tendsto (fun b : ℕ => Real.exp 1 * ((K : ℝ) * b)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hK').const_mul_atTop (Real.exp_pos 1)
  have h2 := ((Real.isLittleO_pow_log_id_atTop (n := m)).tendsto_div_nhds_zero.comp h1).const_mul (Real.exp 1 * K)
  rw [mul_zero] at h2
  refine h2.congr fun b => ?_
  simp only [Function.comp, id]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have := Real.exp_pos 1
    field_simp

omit [Tuning] in
theorem one_le_logE {K b : ℕ} (hK : 0 < K) (hb : 0 < b) : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := by
  have h : (1 : ℝ) ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_pos hK hb
  rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
  linarith [Real.log_nonneg h]

omit [Tuning] in
/-- `b ≤ 4 ⌊√b⌋²`. -/
theorem le_four_sqrt_sq {b : ℕ} (hb : 0 < b) : (b : ℝ) ≤ 4 * (Nat.sqrt b : ℝ) ^ 2 := by
  have h1 : b < (Nat.sqrt b + 1) ^ 2 := Nat.lt_succ_sqrt' b
  have h2 : 1 ≤ Nat.sqrt b := Nat.sqrt_pos.mpr hb
  have h3 : b ≤ 4 * Nat.sqrt b ^ 2 := by nlinarith
  exact_mod_cast h3

omit [Tuning] in
/-- Conditions on the sizes for `h = ⌊√b⌋`. -/
theorem eventually_log_le_sqrt {K : ℕ} (hK : 0 < K) :
    ∀ᶠ b : ℕ in atTop, 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ (Nat.sqrt b : ℝ) := by
  filter_upwards [(log_pow_div 2 hK).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 3600 by norm_num)),
    eventually_gt_atTop 0] with b h1 hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 := le_four_sqrt_sq hb
  rw [div_le_iff₀ hb'] at h1
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (Nat.cast_nonneg _))
  nlinarith

omit [Tuning] in
/-- `ℓ⁵ ⌊√b⌋^{-1/2} → 0` for `ℓ = κ √(log (e K b))`. -/
theorem tendsto_rate {K : ℕ} (hK : 0 < K) (κ : ℝ) :
    Tendsto (fun b : ℕ => (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ 5 * (1 / √(Nat.sqrt b : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℕ => |κ| ^ 5 * √√(4 * (Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 10 / (b : ℝ)))) atTop (𝓝 0) := by
    have h2 := ((Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto 0).comp ((log_pow_div 10 hK).const_mul 4 |>.trans
      (by rw [mul_zero]))
    simpa [Function.comp_def] using h2.const_mul (|κ| ^ 5)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hL := one_le_logE hK hb
  have hN : (0 : ℝ) < Nat.sqrt b := by exact_mod_cast Nat.sqrt_pos.mpr hb
  set L := Real.log (Real.exp 1 * ((K : ℝ) * b)) with hLd
  have hL0 : 0 ≤ L := by linarith
  have e1 : ‖(κ * √L) ^ 5 * (1 / √(Nat.sqrt b : ℝ))‖ = |κ| ^ 5 * √(L ^ 5 / Nat.sqrt b) := by
    have e0 : √(L ^ 5) = √L ^ 5 := by
      rw [show L ^ 5 = √L ^ 5 * √L ^ 5 by rw [← mul_pow, Real.mul_self_sqrt hL0], Real.sqrt_mul_self (by positivity)]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg L),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √(Nat.sqrt b : ℝ)), Real.sqrt_div (by positivity), mul_pow, e0]
    ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le ?_)) (by positivity)
  rw [div_pow, ← pow_mul, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hb']
  have h3 := mul_le_mul_of_nonneg_left (le_four_sqrt_sq hb) (by positivity : 0 ≤ L ^ 10)
  calc L ^ (5 * 2) * b ≤ L ^ 10 * (4 * (Nat.sqrt b : ℝ) ^ 2) := h3
    _ = _ := by ring

end BlkD

omit [Tuning] in
/-- The group size `⌈√n⌉` lies in the range. -/
theorem ceil_sqrt_mem_range {K b : ℕ} (hK : 1 ≤ K) (hb : 1 ≤ b) :
    Nat.sqrt b ≤ ⌈√((K : ℝ) * b)⌉₊ ∧ (⌈√((K : ℝ) * b)⌉₊ : ℝ) ≤ 2 * √((K : ℝ) * b) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (b : ℝ) ≤ (K : ℝ) * b := le_mul_of_one_le_left (by linarith) hK'
  constructor
  · have h2 : (Nat.sqrt b : ℝ) ≤ √((K : ℝ) * b) := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ h1)
      exact_mod_cast Nat.sqrt_le' b
    exact_mod_cast h2.trans (Nat.le_ceil _)
  · have h2 : 1 ≤ √((K : ℝ) * b) := Real.one_le_sqrt.mpr (hb'.trans h1)
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg ((K : ℝ) * b))]

/-- The interval with variance estimate `w` has coverage within `ε` of nominal. In mean, the ratio of the estimated to the true
variance is within `ε` of one, and so is the ratio of the width to that of the interval with the true variance. -/
structure Within {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b) (P : Measure Z) {Y : Type}
    [MeasurableSpace Y] (Q : Measure Y) (w : (CVNet.Pt K b → Z) × Y → ℝ) (ε : ℝ) : Prop where
  cover : ∀ z α : ℝ, CVNet.IsTwoSided z α → |((CVNet.sampleLaw K b P).prod Q).real
      {s | |√((K : ℝ) * b) * (A.Rhat s.1 - A.Rbar P s.1)| ≤ z * √(w s)} - (1 - α)| ≤ ε
  integrable_ratio : Integrable (fun s => w s / A.s2 P - 1) ((CVNet.sampleLaw K b P).prod Q)
  ratio : ∫ s, |w s / A.s2 P - 1| ∂(CVNet.sampleLaw K b P).prod Q ≤ ε
  integrable_width : Integrable (fun s => √(w s) / √(A.s2 P) - 1) ((CVNet.sampleLaw K b P).prod Q)
  width : ∫ s, |√(w s) / √(A.s2 P) - 1| ∂(CVNet.sampleLaw K b P).prod Q ≤ ε

omit [Tuning] in
theorem abs_sqrt_sub_one_le (x : ℝ) : |√x - 1| ≤ |x - 1| := by
  rcases le_total x 0 with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos h, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have h1 := Real.sqrt_nonneg x
    have h2 : x - 1 = (√x - 1) * (√x + 1) := by nlinarith [Real.sq_sqrt h]
    rw [h2, abs_mul, abs_of_pos (by linarith : 0 < √x + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

omit [Tuning] in
/-- An exact interval with small rates. -/
theorem Exact.within {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVNet.CVArray Z K b} {P : Measure Z}
    [IsProbabilityMeasure P] {Y : Type} [MeasurableSpace Y] {Q : Measure Y} [IsProbabilityMeasure Q]
    {w : (CVNet.Pt K b → Z) × Y → ℝ} {C ρ η c₀ ε : ℝ}
    (H : Exact A P Q w C ρ η) (hc₀ : 0 < c₀) (hs : c₀ ≤ A.s2 P) (h1 : C * √ρ + C * η ≤ ε) (h2 : C * ρ / c₀ ≤ ε) :
    Within A P Q w ε := by
  have h3 : 0 < A.s2 P := hc₀.trans_le hs
  have e : (fun s => w s / A.s2 P - 1) = fun s => (w s - A.s2 P) / A.s2 P := funext fun s => by
    rw [sub_div, div_self h3.ne']
  have i1 : Integrable (fun s => w s / A.s2 P - 1) ((CVNet.sampleLaw K b P).prod Q) := by
    rw [e]; exact H.integrable.div_const _
  have m1 : ∫ s, |w s / A.s2 P - 1| ∂(CVNet.sampleLaw K b P).prod Q ≤ ε := by
    have e' : (fun s => |w s / A.s2 P - 1|) = fun s => |w s - A.s2 P| / A.s2 P := funext fun s => by
      rw [congrFun e s, abs_div, abs_of_pos h3]
    rw [e', integral_div]
    have h4 : 0 ≤ ∫ s, |w s - A.s2 P| ∂(CVNet.sampleLaw K b P).prod Q := integral_nonneg fun s => abs_nonneg _
    exact ((div_le_div_of_nonneg_left h4 hc₀ hs).trans (div_le_div_of_nonneg_right H.mean hc₀.le)).trans h2
  have h5 : ∀ s, |√(w s) / √(A.s2 P) - 1| ≤ |w s / A.s2 P - 1| := fun s => by
    rw [← Real.sqrt_div' _ h3.le]; exact abs_sqrt_sub_one_le _
  have mw : AEStronglyMeasurable (fun s => √(w s) / √(A.s2 P) - 1) ((CVNet.sampleLaw K b P).prod Q) := by
    have h6 : AEMeasurable w ((CVNet.sampleLaw K b P).prod Q) := by
      refine (H.integrable.aemeasurable.add_const (A.s2 P)).congr (Filter.Eventually.of_forall fun s => ?_)
      simp
    exact ((h6.sqrt.div_const _).sub_const _).aestronglyMeasurable
  have i2 : Integrable (fun s => √(w s) / √(A.s2 P) - 1) ((CVNet.sampleLaw K b P).prod Q) :=
    i1.mono mw (Filter.Eventually.of_forall h5)
  exact ⟨fun z α hz => (H.cover z α hz).trans h1, i1, m1, i2, (integral_mono i2.abs i1.abs h5).trans m1⟩

omit [Tuning] in
/-- **A guarantee with a small rate.** For every tolerance `ε` there is a number `δ > 0` such that a guarantee with
`ℓ⁵ h^{-1/2} ≤ δ` puts the coverage within `ε` of nominal and the two ratios within `ε` of one in mean, for the estimate `D̂ + Ĉ`
and for this estimate restricted to the range from `0` to `κ₀ D̂` with a constant `κ₀ ≥ K`. -/
theorem reads_within {K : ℕ} (hK : 2 ≤ K) (a κ₀ : ℝ) (hκ₀ : (K : ℝ) ≤ κ₀) {c₀ C : ℝ} (hc₀ : 0 < c₀) (hC0 : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ A₀ : ℝ), 2 ≤ b → (∀ x k B ζ, |A.φ x k B ζ| ≤ A₀) → c₀ ≤ A.s2 P → 1 ≤ ℓ →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) → ℓ ^ 5 * (1 / √(h : ℝ)) ≤ δ →
      ∀ (Y : Type) [MeasurableSpace Y] (Q : Measure Y) [IsProbabilityMeasure Q] (Ĉ : (CVNet.Pt K b → Z) × Y → ℝ),
        Reads A P Q Ĉ κ₀ C (ℓ ^ 5 * (1 / √(h : ℝ))) (ℓ ^ 4 / √((K : ℝ) * b)) →
        Within A P Q (fun s => A.Dhat s.1 + Ĉ s) ε ∧ Within A P Q (fun s => ranged κ₀ (A.Dhat s.1) (Ĉ s)) ε := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set B : ℝ := C * (2 + |a|) + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨min 1 (min ((ε / B) ^ 2) (ε * c₀ / (C + 1))), by positivity, ?_⟩
  intro Z _ P _ b h A ℓ A₀ hb hM hs hℓ1 h1 h2 h3 Y _ Q _ Ĉ R
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hn1 : 1 ≤ (K : ℝ) * b := by nlinarith
  have hhr : (0 : ℝ) < h := by
    have h4 : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
      linarith [Real.log_nonneg hn1]
    linarith
  have hη := rate_le hn1 hhr h2 hℓ1 (by norm_num : 4 ≤ 5)
  set ρ : ℝ := ℓ ^ 5 * (1 / √(h : ℝ)) with hρ
  set η : ℝ := ℓ ^ 4 / √((K : ℝ) * b) with hηd
  have hρ0 : 0 ≤ ρ := by positivity
  have d1 : ρ ≤ 1 := h3.trans (min_le_left _ _)
  have d2 : √ρ ≤ ε / B := Real.sqrt_le_iff.mpr ⟨by positivity, h3.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have d3 : ρ ≤ ε * c₀ / (C + 1) := h3.trans ((min_le_right _ _).trans (min_le_right _ _))
  have d4 : ρ ≤ √ρ := Real.le_sqrt_of_sq_le (by nlinarith)
  have e1 : C * √ρ + C * η ≤ ε := by
    have h4 : C * η ≤ C * ((1 + |a|) * √ρ) :=
      mul_le_mul_of_nonneg_left (hη.trans (mul_le_mul_of_nonneg_left d4 (by positivity))) hC0
    calc C * √ρ + C * η ≤ C * (2 + |a|) * √ρ := by linarith
      _ ≤ B * √ρ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ B * (ε / B) := mul_le_mul_of_nonneg_left d2 hB0.le
      _ = ε := by field_simp
  have e2 : C * ρ / c₀ ≤ ε := by
    rw [div_le_iff₀ hc₀]
    calc C * ρ ≤ (C + 1) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ0
      _ ≤ (C + 1) * (ε * c₀ / (C + 1)) := mul_le_mul_of_nonneg_left d3 (by positivity)
      _ = ε * c₀ := by field_simp
  exact ⟨R.plain.within hc₀ hs e1 e2, (R.range κ₀ (by linarith) le_rfl
    (s2_le_mul hK (by omega) A P hM hκ₀)).within hc₀ hs e1 e2⟩

/-- **Two more fits, uniformly over learners and data laws.** For every tolerance `ε` there is a number `δ > 0` such that
`ℓ⁵ h^{-1/2} ≤ δ` is enough for coverage within `ε` of nominal and for the ratios of the variances and of the widths to be
within `ε` of one in mean. -/
theorem two_more_fits_uniform {K : ℕ} (hK : 2 ≤ K) (a κ₀ : ℝ) (hκ₀ : (K : ℝ) ≤ κ₀) {A₀ c₀ Cω : ℝ} (hc₀ : 0 < c₀)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → EqualPairs A P →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) → ℓ ^ 5 * (1 / √(h : ℝ)) ≤ δ →
      ∀ k q : Fin K, k ≠ q → Within A P (diceLaw b) (fun s => A.Dhat s.1 + Chat A h k q s.1 s.2) ε ∧
        Within A P (diceLaw b) (fun s => ranged κ₀ (A.Dhat s.1) (Chat A h k q s.1 s.2)) ε := by
  obtain ⟨C, hC0, hC⟩ := two_more_fits.{u} hK a A₀ c₀ Cω κ₀ hc₀
  obtain ⟨δ, hδ, H⟩ := reads_within.{u} hK a κ₀ hκ₀ hc₀ hC0 hε
  exact ⟨δ, hδ, fun Z _ P _ b h A ℓ hb T hE h1 h2 h3 k q hkq => H Z P b h A ℓ A₀ hb T.bdd T.nondeg T.one_le h1 h2 h3 _ _ _
    (hC Z P b h A ℓ hb T hE h1 h2 k q hkq)⟩

/-- **The same for every learner**, without any condition on the pairs of folds, when each pair is read once. -/
theorem all_pairs_uniform {K : ℕ} (hK : 2 ≤ K) (a κ₀ : ℝ) (hκ₀ : (K : ℝ) ≤ κ₀) {A₀ c₀ Cω : ℝ} (hc₀ : 0 < c₀)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b)
      (ℓ : ℝ), 2 ≤ b → DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) → ℓ ^ 5 * (1 / √(h : ℝ)) ≤ δ →
      Within A P (diceLawRounds (foldPairs K) b)
          (fun s => A.Dhat s.1 + ChatAvg A h (fun r : foldPairs K => r.1) s.1 s.2) ε ∧
        Within A P (diceLawRounds (foldPairs K) b)
          (fun s => ranged κ₀ (A.Dhat s.1) (ChatAvg A h (fun r : foldPairs K => r.1) s.1 s.2)) ε := by
  obtain ⟨C, hC0, hC⟩ := all_pairs.{u} hK a A₀ c₀ Cω κ₀ hc₀
  obtain ⟨δ, hδ, H⟩ := reads_within.{u} hK a κ₀ hκ₀ hc₀ hC0 hε
  exact ⟨δ, hδ, fun Z _ P _ b h A ℓ hb T h1 h2 h3 => H Z P b h A ℓ A₀ hb T.bdd T.nondeg T.one_le h1 h2 h3 _ _ _
    (hC Z P b h A ℓ hb T h1 h2)⟩

/-- **Two more fits in the limit, for a sequence of problems.** If `ℓ⁵ h^{-1/2}` tends to zero, the coverage tends to `1 - α`,
and the ratio of the estimated to the true variance and the ratio of the width to that of the interval with the true variance
tend to one in mean, hence in probability. The variance estimate is `D̂ + Ĉ`, restricted to the range from `0` to `κ₀ D̂` with a
constant `κ₀ ≥ K`. -/
theorem two_more_fits_limit {K : ℕ} (hK : 2 ≤ K) (a κ₀ : ℝ) (hκ₀ : (K : ℝ) ≤ κ₀) {A₀ c₀ Cω : ℝ} (hc₀ : 0 < c₀)
    (b h : ℕ → ℕ) (ℓ : ℕ → ℝ) (hb : ∀ m, 2 ≤ b m) (h1 : ∀ m, 30 * Real.log (Real.exp 1 * ((K : ℝ) * b m)) ≤ h m)
    (h2 : ∀ m, (h m : ℝ) ≤ a * √((K : ℝ) * b m)) (hρ : Tendsto (fun m => ℓ m ^ 5 * (1 / √(h m : ℝ))) atTop (𝓝 0))
    (Z : ℕ → Type u) [∀ m, MeasurableSpace (Z m)] (P : ∀ m, Measure (Z m)) [∀ m, IsProbabilityMeasure (P m)]
    (A : ∀ m, CVNet.CVArray (Z m) K (b m)) (T : ∀ m, DeletionTablesUpTo (A m) (P m) A₀ c₀ Cω (ℓ m) (2 * h m))
    (hE : ∀ m, EqualPairs (A m) (P m)) {k q : Fin K} (hkq : k ≠ q) :
    (∀ z α : ℝ, CVNet.IsTwoSided z α → Tendsto (fun m => ((CVNet.sampleLaw K (b m) (P m)).prod (diceLaw (b m))).real
        {s | |√((K : ℝ) * b m) * ((A m).Rhat s.1 - (A m).Rbar (P m) s.1)|
          ≤ z * √(ranged κ₀ ((A m).Dhat s.1) (Chat (A m) (h m) k q s.1 s.2))}) atTop (𝓝 (1 - α))) ∧
    Tendsto (fun m => ∫ s, |ranged κ₀ ((A m).Dhat s.1) (Chat (A m) (h m) k q s.1 s.2) / (A m).s2 (P m) - 1|
        ∂(CVNet.sampleLaw K (b m) (P m)).prod (diceLaw (b m))) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ s, |√(ranged κ₀ ((A m).Dhat s.1) (Chat (A m) (h m) k q s.1 s.2)) / √((A m).s2 (P m)) - 1|
        ∂(CVNet.sampleLaw K (b m) (P m)).prod (diceLaw (b m))) atTop (𝓝 0) := by
  have key : ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → Within (A m) (P m) (diceLaw (b m))
      (fun s => ranged κ₀ ((A m).Dhat s.1) (Chat (A m) (h m) k q s.1 s.2)) ε := by
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := two_more_fits_uniform hK a κ₀ hκ₀ (A₀ := A₀) (c₀ := c₀) (Cω := Cω) hc₀ hε
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hρ.eventually (ge_mem_nhds hδ))
    exact ⟨m₀, fun m hm => (H (Z m) (P m) (b m) (h m) (A m) (ℓ m) (hb m) (T m) (hE m) (h1 m) (h2 m) (hm₀ m hm) k q hkq).2⟩
  have small : ∀ F : ℕ → ℝ, (∀ m, 0 ≤ F m) → (∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → F m ≤ ε) →
      Tendsto F atTop (𝓝 0) := fun F hF0 hF => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := hF (ε / 2) (half_pos hε)
    refine ⟨m₀, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hF0 m)]
    exact (hm₀ m hm).trans_lt (half_lt_self hε)
  refine ⟨fun z α hz => ?_, small _ (fun m => integral_nonneg fun s => abs_nonneg _) fun ε hε => ?_,
    small _ (fun m => integral_nonneg fun s => abs_nonneg _) fun ε hε => ?_⟩
  · refine tendsto_iff_dist_tendsto_zero.mpr (small _ (fun m => dist_nonneg) fun ε hε => ?_)
    obtain ⟨m₀, hm₀⟩ := key ε hε
    exact ⟨m₀, fun m hm => by rw [Real.dist_eq]; exact (hm₀ m hm).cover z α hz⟩
  · obtain ⟨m₀, hm₀⟩ := key ε hε
    exact ⟨m₀, fun m hm => (hm₀ m hm).ratio⟩
  · obtain ⟨m₀, hm₀⟩ := key ε hε
    exact ⟨m₀, fun m hm => (hm₀ m hm).width⟩

/-- **Many data points.** Let `ℓ = κ √(log (e n))`. For every tolerance `ε` there is a fold size from which on the conclusions
hold for every group size between `⌊√b⌋` and `a √n`, uniformly over learners and data laws. -/
theorem two_more_fits_limit_uniform {K : ℕ} (hK : 2 ≤ K) (a κ κ₀ : ℝ) (hκ₀ : (K : ℝ) ≤ κ₀) {A₀ c₀ Cω : ℝ} (hc₀ : 0 < c₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVNet.CVArray Z K b) (h : ℕ), Nat.sqrt b ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      DeletionTablesUpTo A P A₀ c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) (2 * h) → EqualPairs A P →
      ∀ k q : Fin K, k ≠ q → Within A P (diceLaw b) (fun s => A.Dhat s.1 + Chat A h k q s.1 s.2) ε ∧
        Within A P (diceLaw b) (fun s => ranged κ₀ (A.Dhat s.1) (Chat A h k q s.1 s.2)) ε := by
  obtain ⟨δ, hδ, H⟩ := two_more_fits_uniform.{u} hK a κ₀ hκ₀ (A₀ := A₀) (c₀ := c₀) (Cω := Cω) hc₀ hε
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp ((BlkD.eventually_log_le_sqrt (K := K) (by omega)).and
    (((BlkD.tendsto_rate (K := K) (by omega) κ).eventually (ge_mem_nhds hδ)).and (eventually_ge_atTop 2)))
  refine ⟨b₀, fun b hb Z _ P _ A h h1 h2 T hE k q hkq => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hb₀ b hb
  have hs : (0 : ℝ) < Nat.sqrt b := by exact_mod_cast Nat.sqrt_pos.mpr (by omega)
  have hh : (Nat.sqrt b : ℝ) ≤ h := by exact_mod_cast h1
  have hℓ := T.one_le
  refine H Z P b h A _ e3 T hE (e1.trans hh) h2 (le_trans ?_ e2) k q hkq
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hs) (Real.sqrt_le_sqrt hh)) (by positivity)

/-- **The group size `h = ⌈√n⌉`.** Let `ℓ = κ √(log (e n))`. For every tolerance `ε` there is a fold size from which on the
conclusions hold, uniformly over learners and data laws. -/
theorem two_more_fits_ceil_sqrt {K : ℕ} (hK : 2 ≤ K) (κ κ₀ : ℝ) (hκ₀ : (K : ℝ) ≤ κ₀) {A₀ c₀ Cω : ℝ} (hc₀ : 0 < c₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVNet.CVArray Z K b),
      DeletionTablesUpTo A P A₀ c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) (2 * ⌈√((K : ℝ) * b)⌉₊) →
      EqualPairs A P → ∀ k q : Fin K, k ≠ q →
        Within A P (diceLaw b) (fun s => A.Dhat s.1 + Chat A ⌈√((K : ℝ) * b)⌉₊ k q s.1 s.2) ε ∧
        Within A P (diceLaw b) (fun s => ranged κ₀ (A.Dhat s.1) (Chat A ⌈√((K : ℝ) * b)⌉₊ k q s.1 s.2)) ε := by
  obtain ⟨b₀, H⟩ := two_more_fits_limit_uniform.{u} hK 2 κ κ₀ hκ₀ (A₀ := A₀) (c₀ := c₀) (Cω := Cω) hc₀ hε
  refine ⟨max b₀ 1, fun b hb Z _ P _ A T hE k q hkq => ?_⟩
  obtain ⟨h1, h2⟩ := ceil_sqrt_mem_range (K := K) (b := b) (by omega) ((le_max_right _ _).trans hb)
  exact H b ((le_max_left _ _).trans hb) Z P A _ h1 h2 T hE k q hkq

end EchoFit
