import PriceLean.Pivot
/-! # An error bar that rarely misses under `P₁` is long on average under `P₀`

Given the observation the error is normal, so an interval of half width `r` around the estimate misses it at least as often as if the
error had mean zero (`wide_gaussian`). Averaged over the observation this bounds a function of the half width under `P₁`
(`miss_ge`), and one multiplier turns the bound into a lower bound for the mean half width under `P₀` (`reduction`). -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open PriceOfTable (Phi Phi_zero Phi_strictMono Phi_continuous Phi_lt_one bathtub gauss_abs_le)

namespace LengthBound

/-- Two-sided tail of the standard normal law, `2 (1 - Φ(x))`. -/
noncomputable def tail (x : ℝ) : ℝ := 2 * (1 - Phi x)

lemma tail_nonneg (x : ℝ) : 0 ≤ tail x := by unfold tail; linarith [Phi_lt_one x]

lemma tail_anti : Antitone tail := fun x y h => by unfold tail; linarith [Phi_strictMono.monotone h]

lemma tail_continuous : Continuous tail := (continuous_const.sub Phi_continuous).const_mul 2

lemma tail_zero : tail 0 = 1 := by unfold tail; rw [Phi_zero]; norm_num

/-- Under the law `μ` every interval `[-r, r]` is missed at least as often as under the centred normal law with standard deviation `s`. -/
def Wide (s : ℝ) (μ : Measure ℝ) : Prop := ∀ r, 0 ≤ r → ENNReal.ofReal (tail (r / s)) ≤ μ {f | r < |f|}

/-- Among the normal laws with variance at least `s ^ 2` and any mean, the centred one with variance `s ^ 2` misses least often. -/
lemma wide_gaussian {s : ℝ} (hs : 0 < s) {m : ℝ} {v : ℝ≥0} (hv : s ^ 2 ≤ v) : Wide s (gaussianReal m v) := by
  intro r hr
  have hv0 : 0 < (v : ℝ) := (by positivity : 0 < s ^ 2).trans_le hv
  have hvne : v ≠ 0 := by rintro rfl; simp at hv0
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv0
  have mI : MeasurableSet {f : ℝ | |f| ≤ r} := measurableSet_le (by fun_prop) (by fun_prop)
  -- moving the mean to zero can only help the interval
  have h1 : (gaussianReal m v).real {f | |f| ≤ r} ≤ (gaussianReal 0 v).real (Icc (-r) r) := by
    have e : gaussianReal m v {f | |f| ≤ r} = gaussianReal 0 v (Icc (-r - m) (r - m)) := by
      have h := gaussianReal_map_add_const (μ := 0) (v := v) m
      rw [zero_add] at h
      rw [← h, Measure.map_apply (measurable_add_const m) mI]
      congr 1; ext x
      simp only [mem_preimage, mem_ofPred_eq, abs_le, mem_Icc]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    have h := bathtub hvne (ℓ := 2 * r) (by linarith) (measurableSet_Icc (a := -r - m) (b := r - m))
    rw [Real.volume_Icc, show r - m - (-r - m) = 2 * r by ring, show 2 * r / 2 = r by ring] at h
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [e]
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).1 h
  -- the centred law, rescaled
  have h2 : (gaussianReal 0 v).real (Icc (-r) r) = 1 - tail (r / √v) := by
    have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · simp
      · ext; simp
    rw [hmap, map_measureReal_apply (measurable_const_mul _) measurableSet_Icc]
    have e : (fun x => √(v : ℝ) * x) ⁻¹' Icc (-r) r = {x | |x| ≤ r / √v} := by
      ext x
      show √(v : ℝ) * x ∈ Icc (-r) r ↔ |x| ≤ r / √v
      rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hσ, le_div_iff₀ hσ, mul_comm]
    rw [e, gauss_abs_le (by positivity)]; unfold tail; ring
  have h3 : tail (r / s) ≤ tail (r / √v) :=
    tail_anti (div_le_div_of_nonneg_left hr hs (Real.le_sqrt_of_sq_le hv))
  have h4 : {f : ℝ | r < |f|} = {f | |f| ≤ r}ᶜ := by ext f; simp
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def, h4, probReal_compl_eq_one_sub mI]
  linarith

variable {𝒪 𝒰 : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒰] {s z lam α : ℝ} {X : 𝒪 × 𝒰 → ℝ}

lemma measurable_tail_comp (hX : Measurable X) (z s : ℝ) : Measurable fun q => ENNReal.ofReal (tail (z * X q / s)) :=
  (tail_continuous.measurable.comp ((hX.const_mul z).div_const s)).ennreal_ofReal

/-- The miss probability is at least the mean of `2 (1 - Φ(z X / s))`. The number `u` that the bar may also use is independent of the
observation and of the error. -/
lemma miss_ge {μ : Measure 𝒪} [SFinite μ] {κ : Kernel 𝒪 ℝ} [IsSFiniteKernel κ] {ν : Measure 𝒰} [SFinite ν] (hz : 0 < z)
    (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q) (hκ : ∀ᵐ o ∂μ, Wide s (κ o)) :
    ∫⁻ q, ENNReal.ofReal (tail (z * X q / s)) ∂(μ.prod ν) ≤ ((μ ⊗ₘ κ).prod ν) {q | z * X (q.1.1, q.2) < |q.1.2|} := by
  have hS : MeasurableSet {q : (𝒪 × ℝ) × 𝒰 | z * X (q.1.1, q.2) < |q.1.2|} := measurableSet_lt (by fun_prop) (by fun_prop)
  rw [Measure.prod_apply hS, Measure.lintegral_compProd (measurable_measure_prodMk_left hS),
    lintegral_prod _ (measurable_tail_comp hX z s).aemeasurable]
  refine lintegral_mono_ae (hκ.mono fun o ho => ?_)
  have hSo : MeasurableSet {p : ℝ × 𝒰 | z * X (o, p.2) < |p.1|} := measurableSet_lt (by fun_prop) (by fun_prop)
  calc ∫⁻ u, ENNReal.ofReal (tail (z * X (o, u) / s)) ∂ν
      ≤ ∫⁻ u, κ o {f | z * X (o, u) < |f|} ∂ν := lintegral_mono fun u => ho _ (mul_nonneg hz.le (hX0 _))
    _ = ((κ o).prod ν) {p | z * X (o, p.2) < |p.1|} := (Measure.prod_apply_symm hSo).symm
    _ = _ := Measure.prod_apply hSo

/-- The least value over half widths `x ≥ 0` of `x + lam * exp t * 2 (1 - Φ(z x / s))`. -/
noncomputable def low (s z lam t : ℝ) : ℝ := ⨅ x : ℝ≥0, ((x : ℝ) + lam * Real.exp t * tail (z * (x / s)))

lemma low_term_nonneg (hlam : 0 ≤ lam) (s z t : ℝ) (x : ℝ≥0) : 0 ≤ (x : ℝ) + lam * Real.exp t * tail (z * (x / s)) :=
  add_nonneg x.2 (mul_nonneg (mul_nonneg hlam (Real.exp_pos t).le) (tail_nonneg _))

lemma low_nonneg (hlam : 0 ≤ lam) (t : ℝ) : 0 ≤ low s z lam t := Real.iInf_nonneg (low_term_nonneg hlam s z t)

lemma low_le (hlam : 0 ≤ lam) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) : low s z lam t ≤ x + lam * Real.exp t * tail (z * (x / s)) :=
  ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact low_term_nonneg hlam s z t y⟩ (⟨x, hx⟩ : ℝ≥0)

lemma low_mono (hlam : 0 ≤ lam) : Monotone (low s z lam) := fun t t' h =>
  ciInf_mono ⟨0, by rintro _ ⟨y, rfl⟩; exact low_term_nonneg hlam s z t y⟩ fun x => by
    have := tail_nonneg (z * ((x : ℝ) / s))
    gcongr

/-- **Reduction**, for a bar whose half width satisfies the averaged miss bound. -/
theorem reduction {P₀ : Measure 𝒪} [IsProbabilityMeasure P₀] {T : 𝒪 → ℝ} (hT : Measurable T)
    (hP : ∫⁻ o, ENNReal.ofReal (Real.exp (T o)) ∂P₀ = 1) {ν : Measure 𝒰} [IsProbabilityMeasure ν] (hlam : 0 ≤ lam)
    (hX : Measurable X) (hX0 : ∀ q, 0 ≤ X q) (hα0 : 0 ≤ α)
    (hα : ∫⁻ q, ENNReal.ofReal (tail (z * X q / s)) ∂((P₀.withDensity fun o => ENNReal.ofReal (Real.exp (T o))).prod ν)
      ≤ ENNReal.ofReal α) :
    Integrable (fun o => low s z lam (T o)) P₀ ∧
    ENNReal.ofReal (∫ o, low s z lam (T o) ∂P₀ - lam * α) ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂(P₀.prod ν) := by
  have mE : Measurable fun o => ENNReal.ofReal (Real.exp (T o)) := (Real.measurable_exp.comp hT).ennreal_ofReal
  have mG := measurable_tail_comp hX z s
  have mL : Measurable fun o => low s z lam (T o) := (low_mono hlam).measurable.comp hT
  -- the mean of `low` is finite, because `low t ≤ lam * exp t`
  have iE : Integrable (fun o => Real.exp (T o)) P₀ :=
    (lintegral_ofReal_ne_top_iff_integrable (f := fun o => Real.exp (T o)) (Real.measurable_exp.comp hT).aestronglyMeasurable
      (Eventually.of_forall fun o => (Real.exp_pos _).le)).1 (by rw [hP]; exact ENNReal.one_ne_top)
  have iL : Integrable (fun o => low s z lam (T o)) P₀ :=
    (iE.const_mul lam).mono' mL.aestronglyMeasurable (Eventually.of_forall fun o => by
      rw [Real.norm_eq_abs, abs_of_nonneg (low_nonneg hlam _)]
      simpa [tail_zero] using low_le (s := s) (z := z) hlam (T o) le_rfl)
  refine ⟨iL, ?_⟩
  rw [lintegral_prod _ mG.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ mE mG.lintegral_prod_right'] at hα
  have key : ENNReal.ofReal (∫ o, low s z lam (T o) ∂P₀)
      ≤ ∫⁻ q, ENNReal.ofReal (X q) ∂(P₀.prod ν) + ENNReal.ofReal (lam * α) := by
    calc ENNReal.ofReal (∫ o, low s z lam (T o) ∂P₀)
        = ∫⁻ o, ENNReal.ofReal (low s z lam (T o)) ∂P₀ :=
          ofReal_integral_eq_lintegral_ofReal iL (Eventually.of_forall fun o => low_nonneg hlam _)
      _ ≤ ∫⁻ o, (∫⁻ u, ENNReal.ofReal (X (o, u)) ∂ν + ENNReal.ofReal lam
            * (ENNReal.ofReal (Real.exp (T o)) * ∫⁻ u, ENNReal.ofReal (tail (z * X (o, u) / s)) ∂ν)) ∂P₀ := by
          refine lintegral_mono fun o => ?_
          have mX : Measurable fun u => ENNReal.ofReal (X (o, u)) := (hX.comp measurable_prodMk_left).ennreal_ofReal
          have mg : Measurable fun u => ENNReal.ofReal (tail (z * X (o, u) / s)) := mG.comp measurable_prodMk_left
          rw [← lintegral_const_mul _ mg, ← lintegral_const_mul _ (mg.const_mul _), ← lintegral_add_left mX]
          calc ENNReal.ofReal (low s z lam (T o)) = ∫⁻ _, ENNReal.ofReal (low s z lam (T o)) ∂ν := by simp
            _ ≤ _ := lintegral_mono fun u => by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hlam,
                ← ENNReal.ofReal_add (hX0 _) (mul_nonneg hlam (mul_nonneg (Real.exp_pos _).le (tail_nonneg _)))]
              refine ENNReal.ofReal_le_ofReal ((low_le hlam (T o) (hX0 (o, u))).trans (le_of_eq ?_))
              rw [mul_div_assoc]; ring
      _ = ∫⁻ q, ENNReal.ofReal (X q) ∂(P₀.prod ν) + ENNReal.ofReal lam
            * ∫⁻ o, ENNReal.ofReal (Real.exp (T o)) * ∫⁻ u, ENNReal.ofReal (tail (z * X (o, u) / s)) ∂ν ∂P₀ := by
          have h := lintegral_const_mul (μ := P₀) (ENNReal.ofReal lam) (mE.mul (mG.lintegral_prod_right' (ν := ν)))
          simp only [Pi.mul_apply] at h
          rw [lintegral_add_left hX.ennreal_ofReal.lintegral_prod_right', h, lintegral_prod _ hX.ennreal_ofReal.aemeasurable]
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul hlam]
          gcongr
          exact hα
  rw [ENNReal.ofReal_sub _ (mul_nonneg hlam hα0)]
  exact tsub_le_iff_right.2 key

end LengthBound
