import PriceLean.Perturb
import PriceLean.Smooth
/-! # Small perturbations of the identity in total variation, uniformly over a compact set of parameters -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable

section Perturb
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `PriceOfTable.perturb` with a parameter from any normed space: if `T q₀` is the identity, then `T q` moves `μ`
by little in total variation for all `q` near `q₀`. -/
theorem perturb_at (m : Measure E) [m.IsAddHaarMeasure] {f : E → ℝ} (hf : Continuous f) (f0 : ∀ x, 0 ≤ f x)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ = m.withDensity fun x => ENNReal.ofReal (f x))
    {T : V → E → E} (hT : ContDiff ℝ 1 fun q : V × E => T q.1 q.2) {q₀ : V} (h0 : ∀ x, T q₀ x = x) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 q₀, TVLe (μ.map (T ε)) μ η := by
  obtain ⟨R, hR⟩ := exists_ball μ (η := η / 2) (by linarith)
  set B := Metric.closedBall (0 : E) R with hB
  have cB : IsCompact B := isCompact_closedBall _ _
  have mB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have fB : m B ≠ ∞ := cB.measure_lt_top.ne
  set A : V × E → E →L[ℝ] E := fun q => (fderiv ℝ (fun q : V × E => T q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ V E)
    with hA
  have cA : Continuous A := by
    have h := hT.continuous_fderiv one_ne_zero
    exact (h.clm_comp continuous_const)
  have hd : ∀ ε x, HasFDerivAt (T ε) (A (ε, x)) x := by
    intro ε x
    have h1 : HasFDerivAt (fun q : V × E => T q.1 q.2) (fderiv ℝ (fun q : V × E => T q.1 q.2) (ε, x)) (ε, x) :=
      (hT.differentiable one_ne_zero (ε, x)).hasFDerivAt
    exact h1.comp x (hasFDerivAt_prodMk_right ε x)
  have A0 : ∀ x, A (q₀, x) = ContinuousLinearMap.id ℝ E := by
    intro x
    have h1 := hd q₀ x
    have h2 : T q₀ = id := funext h0
    rw [h2] at h1
    exact h1.unique (hasFDerivAt_id x)
  have cT : ∀ ε, Continuous (T ε) := fun ε => hT.continuous.comp (by fun_prop : Continuous fun x : E => (ε, x))
  set c := η / (2 * (m.real B + 1)) with hc
  have mB0 : 0 ≤ m.real B := measureReal_nonneg
  have c0 : 0 < c := by positivity
  have cc : c * m.real B ≤ η / 2 := by
    rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have ev : ∀ᶠ ε in 𝓝 q₀, ∀ x ∈ B, ‖A (ε, x) - ContinuousLinearMap.id ℝ E‖ < 1 / 2 ∧
      f x - |(A (ε, x)).det| * f (T ε x) < c := by
    refine cB.eventually_forall_of_forall_eventually fun x _ => ?_
    have k1 : Continuous fun q : V × E => ‖A q - ContinuousLinearMap.id ℝ E‖ := (cA.sub continuous_const).norm
    have k2 : Continuous fun q : V × E => f q.2 - |(A q).det| * f (T q.1 q.2) :=
      (hf.comp continuous_snd).sub (((ContinuousLinearMap.continuous_det.comp cA).abs).mul (hf.comp hT.continuous))
    have e1 := (k1.continuousAt (x := (q₀, x))).eventually_lt (continuousAt_const (y := (1 / 2 : ℝ))) (by
      simp [A0])
    have e2 := (k2.continuousAt (x := (q₀, x))).eventually_lt (continuousAt_const (y := c)) (by
      simp only [A0, h0]
      have : (ContinuousLinearMap.id ℝ E).det = 1 := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
      rw [this]; simpa using c0)
    exact e1.and e2
  filter_upwards [ev] with ε hε
  have pP : IsProbabilityMeasure (μ.map (T ε)) :=
    (Measure.isProbabilityMeasure_map_iff (cT ε).measurable.aemeasurable).2 inferInstance
  have inj : InjOn (T ε) B := by
    intro x hx y hy hxy
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun z => T ε z - z)
      (f' := fun z => A (ε, z) - ContinuousLinearMap.id ℝ E) (s := B) (C := 1 / 2)
      (fun z _ => ((hd ε z).sub (hasFDerivAt_id z)).hasFDerivWithinAt) (fun z hz => (hε z hz).1.le)
      (convex_closedBall _ _) hx hy
    have e : T ε y - y - (T ε x - x) = x - y := by rw [hxy]; abel
    rw [e, norm_sub_rev x y] at h
    have : ‖y - x‖ ≤ 0 := by linarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm
  refine tvLe_of_one_sided fun S hS => ?_
  set W := T ε ⁻¹' S ∩ B with hW
  have mW : MeasurableSet W := ((cT ε).measurable hS).inter mB
  have key : μ W ≤ μ S + ENNReal.ofReal c * m B := by
    calc μ W = ∫⁻ x in W, ENNReal.ofReal (f x) ∂m := by rw [hμ, withDensity_apply _ mW]
      _ ≤ ∫⁻ x in W, (ENNReal.ofReal |(A (ε, x)).det| * ENNReal.ofReal (f (T ε x)) + ENNReal.ofReal c) ∂m := by
          refine setLIntegral_mono' mW fun x hx => ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (f0 _)) c0.le]
          exact ENNReal.ofReal_le_ofReal (by linarith [(hε x hx.2).2])
      _ = ∫⁻ x in W, ENNReal.ofReal |(A (ε, x)).det| * ENNReal.ofReal (f (T ε x)) ∂m + ENNReal.ofReal c * m W := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ = ∫⁻ y in T ε '' W, ENNReal.ofReal (f y) ∂m + ENNReal.ofReal c * m W := by
          rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul m mW (fun x _ => (hd ε x).hasFDerivWithinAt)
            (inj.mono inter_subset_right) fun y => ENNReal.ofReal (f y)]
      _ ≤ μ S + ENNReal.ofReal c * m B := by
          refine add_le_add ?_ (mul_le_mul_right (measure_mono inter_subset_right) _)
          rw [← withDensity_apply' _ (T ε '' W), ← hμ]
          exact measure_mono (image_subset_iff.2 inter_subset_left)
  have key' : μ.real W ≤ μ.real S + c * m.real B := by
    have h := ENNReal.toReal_mono (by finiteness) key
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal c0.le] at h
  rw [map_measureReal_apply (cT ε).measurable hS]
  have sub : T ε ⁻¹' S ⊆ W ∪ Bᶜ := fun x hx => by
    by_cases h : x ∈ B
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
  linarith

end Perturb

/-- Standard Gaussian vectors under maps `T ε v` that are the identity for `ε = 0`: the total variation distance is small
uniformly over `v` in a compact set. -/
theorem perturb_unif {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ → V → (ι → ℝ) → ι → ℝ} (hT : ContDiff ℝ 1 fun q : (ℝ × V) × (ι → ℝ) => T q.1.1 q.1.2 q.2)
    (h0 : ∀ v x, T 0 v x = x) {B : Set V} (hB : IsCompact B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ B, TVLe ((stdG ι).map (T ε v)) (stdG ι) η := by
  refine hB.eventually_forall_of_forall_eventually (P := fun ε v => TVLe ((stdG ι).map (T ε v)) (stdG ι) η) fun v _ => ?_
  exact perturb_at (volume : Measure (ι → ℝ)) (f := fun x => ∏ c, gaussianPDFReal 0 1 (x c))
    (continuous_finsetProd _ fun c _ => continuous_pdf.comp (continuous_apply c))
    (fun x => Finset.prod_nonneg fun c _ => gaussianPDFReal_nonneg 0 1 _) (stdG ι) (stdG_dens ι)
    (T := fun q : ℝ × V => T q.1 q.2) hT (q₀ := ((0 : ℝ), v)) (fun x => h0 v x) hη

/-- Two mixtures with the same mixing law: compare the components on a set of large probability. -/
theorem tvLe_mix {𝒟 Γ α : Type*} [MeasurableSpace 𝒟] [MeasurableSpace Γ] [MeasurableSpace α]
    (μ : Measure 𝒟) [IsProbabilityMeasure μ] (ρ : Measure Γ) [IsProbabilityMeasure ρ]
    {F F' : 𝒟 × Γ → α} (hF : Measurable F) (hF' : Measurable F') {G : Set 𝒟} (hG : MeasurableSet G) {ε η : ℝ}
    (hη : 0 ≤ η) (hμ : μ.real Gᶜ ≤ ε)
    (h : ∀ δ ∈ G, TVLe (ρ.map fun γ => F (δ, γ)) (ρ.map fun γ => F' (δ, γ)) η) :
    TVLe ((μ.prod ρ).map F) ((μ.prod ρ).map F') (ε + η) := by
  have hP : IsProbabilityMeasure ((μ.prod ρ).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hP' : IsProbabilityMeasure ((μ.prod ρ).map F') :=
    (Measure.isProbabilityMeasure_map_iff hF'.aemeasurable).2 inferInstance
  refine tvLe_of_one_sided fun S hS => ?_
  have mA := hF hS
  have mA' := hF' hS
  have key : ((μ.prod ρ).map F) S ≤ ((μ.prod ρ).map F') S + ENNReal.ofReal η + μ Gᶜ := by
    rw [Measure.map_apply hF hS, Measure.map_apply hF' hS, Measure.prod_apply mA, Measure.prod_apply mA']
    calc ∫⁻ δ, ρ (Prod.mk δ ⁻¹' (F ⁻¹' S)) ∂μ
        ≤ ∫⁻ δ, (ρ (Prod.mk δ ⁻¹' (F' ⁻¹' S)) + (ENNReal.ofReal η + Gᶜ.indicator 1 δ)) ∂μ := by
          refine lintegral_mono fun δ => ?_
          by_cases hδ : δ ∈ G
          · have a := (abs_le.1 (h δ hδ S hS)).2
            have p1 : ∀ {F : 𝒟 × Γ → α}, Measurable F →
                (ρ.map fun γ => F (δ, γ)).real S = ρ.real (Prod.mk δ ⁻¹' (F ⁻¹' S)) := fun {F} hF => by
              rw [map_measureReal_apply (f := fun γ => F (δ, γ)) (hF.comp measurable_prodMk_left) hS]; rfl
            rw [p1 hF, p1 hF'] at a
            have b : ρ (Prod.mk δ ⁻¹' (F ⁻¹' S)) ≤ ρ (Prod.mk δ ⁻¹' (F' ⁻¹' S)) + ENNReal.ofReal η := by
              rw [← ofReal_measureReal (μ := ρ), ← ofReal_measureReal (μ := ρ) (s := Prod.mk δ ⁻¹' (F' ⁻¹' S)),
                ← ENNReal.ofReal_add measureReal_nonneg hη]
              exact ENNReal.ofReal_le_ofReal (by linarith)
            refine b.trans ?_
            rw [← add_assoc]; exact le_self_add
          · refine le_trans prob_le_one (le_trans ?_ le_add_self)
            refine le_trans ?_ le_add_self
            simp [hδ]
      _ = _ := by
          rw [lintegral_add_left (measurable_measure_prodMk_left mA'), lintegral_add_left measurable_const,
            lintegral_indicator_one hG.compl]
          simp [add_assoc]
  have h2 : ((μ.prod ρ).map F).real S ≤ ((μ.prod ρ).map F').real S + η + μ.real Gᶜ := by
    rw [measureReal_def, measureReal_def, measureReal_def]
    conv_rhs => rw [← ENNReal.toReal_ofReal hη]
    rw [← ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ← ENNReal.toReal_add (by finiteness) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (by finiteness) key
  linarith

/-! ## Functions of polynomial growth -/

section Growth
variable {V W : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]

/-- Size of the counts `v` and of the normal numbers `w`. -/
noncomputable def sz (v : V) (w : W) : ℝ := 1 + ‖v‖ + ‖w‖

lemma one_le_sz (v : V) (w : W) : 1 ≤ sz v w := by
  unfold sz; have := norm_nonneg v; have := norm_nonneg w; linarith

/-- Polynomial growth, with a change from `0` to `ε` of order `ε`. -/
def Gro (F : ℝ → V → W → ℝ) : Prop := ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ ε v w, |ε| ≤ 1 →
  |F ε v w| ≤ C * sz v w ^ N ∧ |F ε v w - F 0 v w| ≤ |ε| * (C * sz v w ^ N)

namespace Gro
variable {F G : ℝ → V → W → ℝ}

lemma const (c : ℝ) : Gro fun _ (_ : V) (_ : W) => c :=
  ⟨|c|, 0, abs_nonneg c, fun ε v w _ => ⟨by simp, by simpa using mul_nonneg (abs_nonneg ε) (abs_nonneg c)⟩⟩

lemma eps : Gro fun ε (_ : V) (_ : W) => ε := ⟨1, 0, zero_le_one, fun ε v w hε => ⟨by simpa using hε, by simp⟩⟩

lemma left {f : V → ℝ} (hf : ∀ v, |f v| ≤ ‖v‖) : Gro fun _ v (_ : W) => f v :=
  ⟨1, 1, zero_le_one, fun ε v w _ => ⟨by
    have := hf v; have := norm_nonneg w; unfold sz; linarith, by
    have := one_le_sz v w; simpa using mul_nonneg (abs_nonneg ε) (by linarith)⟩⟩

lemma right {f : W → ℝ} (hf : ∀ w, |f w| ≤ ‖w‖) : Gro fun _ (_ : V) w => f w :=
  ⟨1, 1, zero_le_one, fun ε v w _ => ⟨by
    have := hf w; have := norm_nonneg v; unfold sz; linarith, by
    have := one_le_sz v w; simpa using mul_nonneg (abs_nonneg ε) (by linarith)⟩⟩

lemma add (hF : Gro F) (hG : Gro G) : Gro fun ε v w => F ε v w + G ε v w := by
  obtain ⟨C, N, hC, h⟩ := hF
  obtain ⟨C', N', hC', h'⟩ := hG
  refine ⟨C + C', N + N', by positivity, fun ε v w hε => ?_⟩
  obtain ⟨a, d⟩ := h ε v w hε
  obtain ⟨a', d'⟩ := h' ε v w hε
  have s := one_le_sz v w
  have e1 : C * sz v w ^ N ≤ C * sz v w ^ (N + N') :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s (by omega)) hC
  have e2 : C' * sz v w ^ N' ≤ C' * sz v w ^ (N + N') :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s (by omega)) hC'
  have e3 : C * sz v w ^ N + C' * sz v w ^ N' ≤ (C + C') * sz v w ^ (N + N') := by rw [add_mul]; exact add_le_add e1 e2
  refine ⟨(abs_add_le _ _).trans ((add_le_add a a').trans e3), ?_⟩
  have : F ε v w + G ε v w - (F 0 v w + G 0 v w) = (F ε v w - F 0 v w) + (G ε v w - G 0 v w) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ((add_le_add d d').trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left e3 (abs_nonneg ε)

lemma mul (hF : Gro F) (hG : Gro G) : Gro fun ε v w => F ε v w * G ε v w := by
  obtain ⟨C, N, hC, h⟩ := hF
  obtain ⟨C', N', hC', h'⟩ := hG
  refine ⟨2 * (C * C'), N + N', by positivity, fun ε v w hε => ?_⟩
  obtain ⟨a, d⟩ := h ε v w hε
  obtain ⟨a', d'⟩ := h' ε v w hε
  have a0 := (h' 0 v w (by simp)).1
  have s0 : 0 ≤ sz v w := zero_le_one.trans (one_le_sz v w)
  have e : 2 * (C * C') * sz v w ^ (N + N') = 2 * ((C * sz v w ^ N) * (C' * sz v w ^ N')) := by rw [pow_add]; ring
  have X0 : 0 ≤ C * sz v w ^ N := by positivity
  have Y0 : 0 ≤ C' * sz v w ^ N' := by positivity
  rw [e]
  generalize C * sz v w ^ N = X at *
  generalize C' * sz v w ^ N' = Y at *
  constructor
  · rw [abs_mul]
    have := mul_le_mul a a' (abs_nonneg _) X0
    linarith [mul_nonneg X0 Y0]
  · have : F ε v w * G ε v w - F 0 v w * G 0 v w
        = F ε v w * (G ε v w - G 0 v w) + (F ε v w - F 0 v w) * G 0 v w := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 := mul_le_mul a d' (abs_nonneg _) X0
    have t2 := mul_le_mul d a0 (abs_nonneg _) (by positivity)
    calc _ ≤ X * (|ε| * Y) + |ε| * X * Y := add_le_add t1 t2
      _ = |ε| * (2 * (X * Y)) := by ring

lemma cmul (c : ℝ) (hF : Gro F) : Gro fun ε v w => c * F ε v w := (const c).mul hF
lemma sub (hF : Gro F) (hG : Gro G) : Gro fun ε v w => F ε v w - G ε v w := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hF.add (hG.cmul (-1))
lemma neg (hF : Gro F) : Gro fun ε v w => -F ε v w := by simpa only [neg_one_mul] using hF.cmul (-1)
lemma sq (hF : Gro F) : Gro fun ε v w => F ε v w ^ 2 := by simpa only [pow_two] using hF.mul hF

lemma sum {τ : Type*} (s : Finset τ) {F : τ → ℝ → V → W → ℝ} (h : ∀ t, Gro (F t)) : Gro fun ε v w => ∑ t ∈ s, F t ε v w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (V := V) (W := W) 0
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

lemma prod {τ : Type*} (s : Finset τ) {F : τ → ℝ → V → W → ℝ} (h : ∀ t, Gro (F t)) : Gro fun ε v w => ∏ t ∈ s, F t ε v w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (V := V) (W := W) 1
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (h a).mul ih

end Gro

lemma sz_pow_le (v : V) (w : W) (N : ℕ) :
    sz v w ^ N ≤ N.factorial * Real.exp 1 * (Real.exp ‖v‖ * Real.exp ‖w‖) := by
  have h := Real.pow_div_factorial_le_exp (x := sz v w) (zero_le_one.trans (one_le_sz v w)) N
  rw [div_le_iff₀ (by positivity)] at h
  have e : Real.exp (sz v w) = Real.exp 1 * (Real.exp ‖v‖ * Real.exp ‖w‖) := by
    unfold sz; rw [Real.exp_add, Real.exp_add]; ring
  rw [e] at h
  linarith

end Growth

lemma exp_norm_le {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    Real.exp ‖v‖ ≤ ∑ i, (Real.exp (1 * v i) + Real.exp (-1 * v i)) := by
  have h1 : ∀ i, Real.exp |v i| ≤ ∑ i, (Real.exp (1 * v i) + Real.exp (-1 * v i)) := fun i => by
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_univ i))
    have p1 := Real.exp_pos (1 * v i)
    have p2 := Real.exp_pos (-1 * v i)
    rcases abs_choice (v i) with e | e
    · rw [e, one_mul] at *; linarith
    · rw [e, ← neg_one_mul]; linarith
  have h0 := (Real.exp_pos _).trans_le (h1 (Classical.arbitrary ι))
  rw [← Real.le_log_iff_exp_le h0, pi_norm_le_iff_of_nonneg]
  · intro i; rw [Real.norm_eq_abs, Real.le_log_iff_exp_le h0]; exact h1 i
  · exact Real.log_nonneg ((Real.one_le_exp (abs_nonneg _)).trans (h1 (Classical.arbitrary ι)))

/-- Products of functions of single coordinates of independent identically distributed variables. -/
lemma integral_pi_mul {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f g : α → ℝ} (mf : Measurable f) (mg : Measurable g) (f0 : ∫ a, f a ∂μ = 0) (i j : ι) :
    ∫ x, f (x i) * g (x j) ∂(Measure.pi fun _ : ι => μ) = if i = j then ∫ a, f a * g a ∂μ else 0 := by
  have mp := fun i : ι => measurePreserving_eval (fun _ : ι => μ) i
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have := integral_map (μ := Measure.pi fun _ : ι => μ) (mp i).measurable.aemeasurable (f := fun a => f a * g a)
      (mf.mul mg).aestronglyMeasurable
    rw [(mp i).map_eq] at this
    exact this.symm
  · rw [ite_eq_right hij]
    have ind : IndepFun (fun x : ι → α => x i) (fun x => x j) (Measure.pi fun _ => μ) :=
      (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ x => x) (fun _ => aemeasurable_id)).indepFun hij
    have e := (ind.comp mf mg).integral_mul_eq_mul_integral (mf.comp (measurable_pi_apply i)).aestronglyMeasurable
      (mg.comp (measurable_pi_apply j)).aestronglyMeasurable
    refine e.trans ?_
    have e1 : ∫ x : ι → α, f (x i) ∂(Measure.pi fun _ => μ) = 0 := by
      have := integral_map (μ := Measure.pi fun _ : ι => μ) (mp i).measurable.aemeasurable (f := f) mf.aestronglyMeasurable
      rw [(mp i).map_eq, f0] at this
      exact this.symm
    show (∫ x : ι → α, f (x i) ∂(Measure.pi fun _ => μ)) * _ = 0
    rw [e1, zero_mul]

lemma integral_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ = ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ + ∫ x, f₄ x ∂μ := by
  have h12 : Integrable (fun x => f₁ x + f₂ x) μ := h₁.add h₂
  have h123 : Integrable (fun x => f₁ x + f₂ x + f₃ x) μ := h12.add h₃
  rw [integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-- A standard normal vector has a finite exponential moment of its norm. -/
lemma integrable_exp_normal {ι : Type*} [Fintype ι] [Nonempty ι] :
    Integrable (fun g : ι → ℝ => Real.exp ‖g‖) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have i1 : ∀ (c : ℝ) (i : ι), Integrable (fun g : ι → ℝ => Real.exp (c * g i)) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    fun c i => (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
      (integrable_exp_mul_gaussianReal c)
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (i1 1 i).add (i1 (-1) i))
    (Real.measurable_exp.comp measurable_norm).aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_norm_le g

end OpenPrice
