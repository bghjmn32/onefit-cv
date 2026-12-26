import PriceLean.CV
/-! # Truncation to bounded losses -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PriceOfTable

/-- Clips to `[-H, H]`. -/
def clip (H x : ℝ) : ℝ := max (-H) (min H x)

lemma clip_eq {H x : ℝ} (h : |x| ≤ H) : clip H x = x := by
  unfold clip; rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

lemma abs_clip_le_bound {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : |clip H x| ≤ H := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma abs_clip_le {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : |clip H x| ≤ |x| := by
  rcases le_total |x| H with h | h
  · rw [clip_eq h]
  · exact (abs_clip_le_bound hH x).trans h

lemma tendsto_clip (x : ℝ) : Tendsto (fun H => clip H x) atTop (𝓝 x) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop |x|).mono fun _ h => (clip_eq h).symm)

lemma measurable_clip (H : ℝ) : Measurable (clip H) :=
  measurable_const.max (measurable_const.min measurable_id)

variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- The clipped rule. -/
def clipRule (ℓ : Rule Z) (H : ℝ) : Rule Z := fun S z => clip H (ℓ S z)

/-- The rule clipped and rescaled into `[0,1]`. -/
noncomputable def unitRule (ℓ : Rule Z) (H : ℝ) : Rule Z := fun S z => clip H (ℓ S z) / (2 * H) + 1 / 2

omit [MeasurableSpace Z] in
lemma unitRule_mem {H : ℝ} (hH : 0 < H) (ℓ : Rule Z) (S : Multiset Z) (z : Z) :
    unitRule ℓ H S z ∈ Icc (0 : ℝ) 1 := by
  have h := abs_le.1 (abs_clip_le_bound hH.le (ℓ S z))
  unfold unitRule
  constructor
  · have : -(1 / 2) ≤ clip H (ℓ S z) / (2 * H) := by rw [le_div_iff₀ (by positivity)]; linarith [h.1]
    linarith
  · have : clip H (ℓ S z) / (2 * H) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith [h.2]
    linarith

omit [MeasurableSpace Z] in
lemma trainSet_update_self (x : Pt K b → Z) (p : Pt K b) (z : Z) :
    trainSet (Function.update x p z) p.1 = trainSet x p.1 := by
  unfold trainSet
  refine Multiset.map_congr rfl fun a ha => ?_
  have : a ≠ p := by
    rintro rfl
    simp [outFold] at ha
  simp [this]

omit [MeasurableSpace Z] in
lemma newLoss_eq (ℓ : Rule Z) (x : Pt K b → Z) (p : Pt K b) (z : Z) :
    ℓ (trainSet x p.1) z = lossTable ℓ (Function.update x p z) p := by
  unfold lossTable; rw [trainSet_update_self, Function.update_self]

lemma update_mp (P : Measure Z) [IsProbabilityMeasure P] (p : Pt K b) :
    MeasurePreserving (fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2)
      ((sampleLaw K b P).prod P) (sampleLaw K b P) := by
  have m : Measurable fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2 := measurable_update'
  refine ⟨m, ?_⟩
  unfold sampleLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply m (.univ_pi hs)]
  have e : (fun q : (Pt K b → Z) × Z => Function.update q.1 p q.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s p univ)) ×ˢ (s p) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h p⟩
      by_cases hi : i = p
      · subst hi; simp
      · simpa [hi] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = p
      · subst hi; simpa using h2
      · simpa [hi] using h1 i
  rw [e, Measure.prod_prod, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ p),
    ← Finset.prod_erase_mul (Finset.univ) (fun i => P (s i)) (Finset.mem_univ p)]
  simp only [Function.update_self, measure_univ, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [(Finset.mem_erase.1 hi).1]

section Conv
variable {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]

lemma measurable_newLoss (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (p : Pt K b) :
    Measurable fun q : (Pt K b → Z) × Z => ℓ (trainSet q.1 p.1) q.2 := by
  have h : Measurable fun q : (Pt K b → Z) × Z => lossTable ℓ (Function.update q.1 p q.2) p :=
    (measurable_pi_apply p).comp (hℓ.comp measurable_update')
  simpa only [newLoss_eq] using h

lemma measurable_clipTable (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (H : ℝ) :
    Measurable (lossTable (K := K) (b := b) (clipRule ℓ H)) :=
  Measurable.of_eval fun p => (measurable_clip H).comp ((measurable_pi_apply p).comp hℓ)

lemma measurable_foldRisk_gen (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (k : Fin K) :
    Measurable fun x : Pt K b → Z => foldRisk ℓ P x k := by
  have h := measurable_newLoss hℓ (k, ⟨0, hb⟩)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

lemma measurable_Rbar_gen (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) :
    Measurable (Rbar (K := K) (b := b) ℓ P) := by
  unfold Rbar
  have := fun k => measurable_foldRisk_gen (P := P) hb hℓ k
  fun_prop

/-- Population expectation of the absolute loss at a new point. -/
noncomputable def absRisk (ℓ : Rule Z) (P : Measure Z) (x : Pt K b → Z) (k : Fin K) : ℝ :=
  ∫ z, |ℓ (trainSet x k) z| ∂P

lemma memLp_absRisk (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (p : Pt K b)
    (h : MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) :
    MemLp (fun x : Pt K b → Z => absRisk ℓ P x p.1) 2 (sampleLaw K b P) := by
  have mn := measurable_newLoss hℓ p
  have h1 : MemLp (fun q : (Pt K b → Z) × Z => ℓ (trainSet q.1 p.1) q.2) 2
      ((sampleLaw K b P).prod P) := by
    have := h.comp_measurePreserving (update_mp P p)
    refine this.congr_norm mn.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    show ‖lossTable ℓ (Function.update q.1 p q.2) p‖ = _
    rw [← newLoss_eq]
  have i2 : Integrable (fun q : (Pt K b → Z) × Z => ℓ (trainSet q.1 p.1) q.2 ^ 2)
      ((sampleLaw K b P).prod P) := h1.integrable_sq
  have ma : Measurable fun x : Pt K b → Z => absRisk ℓ P x p.1 :=
    (StronglyMeasurable.integral_prod_right' (ν := P)
      (f := fun q : (Pt K b → Z) × Z => |ℓ (trainSet q.1 p.1) q.2|) mn.abs.stronglyMeasurable).measurable
  rw [memLp_two_iff_integrable_sq ma.aestronglyMeasurable]
  refine Integrable.mono' i2.integral_prod_left (ma.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [i2.prod_right_ae] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have mx : Measurable fun z => |ℓ (trainSet x p.1) z| := (mn.comp measurable_prodMk_left).abs
  have h2 : MemLp (fun z => |ℓ (trainSet x p.1) z|) 2 P := by
    rw [memLp_two_iff_integrable_sq mx.aestronglyMeasurable]
    simpa only [sq_abs] using hx
  have h3 := variance_nonneg (fun z => |ℓ (trainSet x p.1) z|) P
  rw [variance_eq_sub h2] at h3
  simp only [Pi.pow_apply, sq_abs] at h3
  unfold absRisk
  linarith

lemma abs_foldRisk_clip_le (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    {x : Pt K b → Z} {k : Fin K} (hi : Integrable (fun z => ℓ (trainSet x k) z) P) {H : ℝ} (hH : 0 ≤ H) :
    |foldRisk (clipRule ℓ H) P x k| ≤ absRisk ℓ P x k := by
  have mz : Measurable fun z => ℓ (trainSet x k) z :=
    (measurable_newLoss hℓ (k, ⟨0, hb⟩)).comp measurable_prodMk_left
  unfold foldRisk absRisk clipRule
  refine (abs_integral_le_integral_abs).trans (integral_mono ?_ hi.abs fun z => abs_clip_le hH _)
  exact (hi.mono ((measurable_clip H).comp mz).aestronglyMeasurable
    (ae_of_all _ fun z => by simpa using abs_clip_le hH _)).abs

lemma tendsto_foldRisk_clip (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    {x : Pt K b → Z} {k : Fin K} (hi : Integrable (fun z => ℓ (trainSet x k) z) P) :
    Tendsto (fun H => foldRisk (clipRule ℓ H) P x k) atTop (𝓝 (foldRisk ℓ P x k)) := by
  have mz : Measurable fun z => ℓ (trainSet x k) z :=
    (measurable_newLoss hℓ (k, ⟨0, hb⟩)).comp measurable_prodMk_left
  unfold foldRisk clipRule
  refine tendsto_integral_filter_of_dominated_convergence (fun z => |ℓ (trainSet x k) z|)
    (Eventually.of_forall fun H => ((measurable_clip H).comp mz).aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun H hH => ae_of_all _ fun z => abs_clip_le hH _) hi.abs
    (ae_of_all _ fun z => tendsto_clip _)

lemma tendsto_resid_clip (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (hi : ∀ (x : Pt K b → Z) (k : Fin K), Integrable (fun z => ℓ (trainSet x k) z) P)
    (x : Pt K b → Z) (p : Pt K b) :
    Tendsto (fun H => resid (clipRule ℓ H) P x p) atTop (𝓝 (resid ℓ P x p)) :=
  (tendsto_clip _).sub (tendsto_foldRisk_clip hb hℓ (hi x p.1))

theorem tendsto_moment_clip (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (hi : ∀ (x : Pt K b → Z) (k : Fin K), Integrable (fun z => ℓ (trainSet x k) z) P)
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) (p q : Pt K b) :
    Tendsto (fun H => ∫ x, resid (clipRule ℓ H) P x p * resid (clipRule ℓ H) P x q ∂sampleLaw K b P)
      atTop (𝓝 (∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P)) := by
  have mr : ∀ (H : ℝ) (p : Pt K b), Measurable fun x : Pt K b → Z => resid (clipRule ℓ H) P x p :=
    fun H p => ((measurable_pi_apply p).comp (measurable_clipTable hℓ H)).sub
      (measurable_foldRisk_gen hb (measurable_clipTable hℓ H) p.1)
  have g2 : ∀ p : Pt K b, MemLp (fun x => |lossTable ℓ x p| + absRisk ℓ P x p.1) 2 (sampleLaw K b P) :=
    fun p => (h2 p).abs.add (memLp_absRisk hℓ p (h2 p))
  have bd : ∀ (H : ℝ), 0 ≤ H → ∀ (x : Pt K b → Z) (p : Pt K b), |resid (clipRule ℓ H) P x p|
      ≤ |lossTable ℓ x p| + absRisk ℓ P x p.1 := fun H hH x p => by
    unfold resid
    exact (abs_sub _ _).trans (add_le_add (abs_clip_le hH _) (abs_foldRisk_clip_le hb hℓ (hi x p.1) hH))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (|lossTable ℓ x p| + absRisk ℓ P x p.1) * (|lossTable ℓ x q| + absRisk ℓ P x q.1))
    (Eventually.of_forall fun H => ((mr H p).mul (mr H q)).aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun H hH => ae_of_all _ fun x => ?_)
    ((g2 p).integrable_mul (g2 q))
    (ae_of_all _ fun x => (tendsto_resid_clip hb hℓ hi x p).mul (tendsto_resid_clip hb hℓ hi x q))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (bd H hH x p) (bd H hH x q) (abs_nonneg _) ((abs_nonneg _).trans (bd H hH x p))

theorem tendsto_Dn_clip (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (hi : ∀ (x : Pt K b → Z) (k : Fin K), Integrable (fun z => ℓ (trainSet x k) z) P)
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) :
    Tendsto (fun H => Dn K b (clipRule ℓ H) P) atTop (𝓝 (Dn K b ℓ P)) := by
  unfold Dn
  simp only [sq]
  exact (tendsto_finsetSum _ fun p _ => tendsto_moment_clip hb hℓ hi h2 p p).div_const _

theorem tendsto_Cn_clip (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (hi : ∀ (x : Pt K b → Z) (k : Fin K), Integrable (fun z => ℓ (trainSet x k) z) P)
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) :
    Tendsto (fun H => Cn K b (clipRule ℓ H) P) atTop (𝓝 (Cn K b ℓ P)) := by
  unfold Cn
  refine (tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ?_).div_const _
  by_cases h : p.1 = q.1
  · simp only [h, ite_true]; exact tendsto_const_nhds
  · simp only [h, ite_false]; exact tendsto_moment_clip hb hℓ hi h2 p q

lemma tendsto_Rbar_clip (hb : 1 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (hi : ∀ (x : Pt K b → Z) (k : Fin K), Integrable (fun z => ℓ (trainSet x k) z) P)
    (x : Pt K b → Z) : Tendsto (fun H => Rbar (clipRule ℓ H) P x) atTop (𝓝 (Rbar ℓ P x)) := by
  unfold Rbar
  exact (tendsto_finsetSum _ fun k _ => tendsto_foldRisk_clip hb hℓ (hi x k)).div_const _

omit [MeasurableSpace Z] in
lemma tendsto_Rhat_clip (x : Pt K b → Z) :
    Tendsto (fun H => Rhat (lossTable (clipRule ℓ H) x)) atTop (𝓝 (Rhat (lossTable ℓ x))) := by
  unfold Rhat
  exact (tendsto_finsetSum _ fun p _ => tendsto_clip _).div_const _

end Conv

lemma tendsto_prob_of_pointwise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℝ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ H, Measurable (f H)) (hg : Measurable g)
    (h : ∀ x, Tendsto (fun H => f H x) atTop (𝓝 (g x))) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun H => μ.real {x | u < |f H x - g x|}) atTop (𝓝 0) := by
  have mS : ∀ H, MeasurableSet {x | u < |f H x - g x|} := fun H =>
    measurableSet_lt measurable_const ((hf H).sub hg).abs
  have e : ∀ H, μ.real {x | u < |f H x - g x|}
      = ∫ x, ({x | u < |f H x - g x|}).indicator (fun _ => (1 : ℝ)) x ∂μ := fun H => by
    rw [integral_indicator_const _ (mS H)]; simp
  simp only [e]
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (H : ℝ) (x : Ω) => ({x | u < |f H x - g x|}).indicator (fun _ => (1 : ℝ)) x)
    (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun H => (measurable_const.indicator (mS H)).aestronglyMeasurable)
    (Eventually.of_forall fun H => ae_of_all _ fun x => by
      by_cases hx : x ∈ {x | u < |f H x - g x|} <;> simp [hx])
    (integrable_const _)
    (ae_of_all _ fun x => by
      refine tendsto_const_nhds.congr' ?_
      have := (Metric.tendsto_nhds.1 (h x)) u hu
      filter_upwards [this] with H hH
      rw [Real.dist_eq] at hH
      rw [indicator_of_notMem]
      exact not_lt.2 hH.le)
  simpa using this

end PriceOfTable
