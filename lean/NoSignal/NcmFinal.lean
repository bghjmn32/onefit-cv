import NoSignal.NcmBound
import NoSignal.NcmErr

/-! Nearest class mean with random class counts and midpoint cut: the limit `1 + 2/π`. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset Filter Topology
open PriceOfTable (gaussCoord)

section product
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma errOf_mem_Icc [Nonempty ι] (f : ι → (ι → ℝ) → ℝ) {y : ι → ℝ} (hy : ∀ i, |y i| ≤ 1) :
    0 ≤ errOf f y ∧ errOf f y ≤ 1 := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ i, |y i * sgn (f i y)| ≤ 1 := by
    intro i
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hy i)).trans (abs_sgn_le_one _)
  unfold errOf
  constructor
  · refine div_nonneg (sum_nonneg fun i _ => ?_) hn.le
    have := (abs_le.1 (h1 i)).2
    linarith
  · rw [div_le_one hn]
    calc _ ≤ ∑ i : ι, (1:ℝ) := by
          refine sum_le_sum fun i _ => ?_
          have := (abs_le.1 (h1 i)).1
          linarith
      _ = _ := by simp

lemma variance_prod_errOf [Nonempty ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {fold : ι → κ}
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {F : A → ι → (ι → ℝ) → ℝ} (hF : ∀ a, OwnBlind fold (F a))
    (hFm : ∀ i, Measurable fun q : A × (ι → ℝ) => F q.1 i q.2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → Ω → ℝ}
    (hy : FairSigns P y) :
    ∫ q, errOf (F q.1) (fun i => y i q.2) ∂(μ.prod P) = 1 / 2 ∧
    variance (fun q : A × Ω => errOf (F q.1) (fun i => y i q.2)) (μ.prod P) =
      ∫ a, variance (fun ω => errOf (F a) (fun i => y i ω)) P ∂μ := by
  set f : A × Ω → ℝ := fun q => errOf (F q.1) (fun i => y i q.2) with hf
  have hy' : Measurable fun q : A × Ω => (q.1, fun i => y i q.2) :=
    measurable_fst.prodMk (Measurable.of_eval fun i => (hy.meas i).comp measurable_snd)
  have hm : Measurable f := by
    simp only [hf, errOf]
    refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
    refine measurable_const.sub (Measurable.const_mul ?_ _)
    exact ((hy.meas i).comp measurable_snd).mul (measurable_sgn.comp ((hFm i).comp hy'))
  have hae : ∀ᵐ ω ∂P, ∀ i, |y i ω| ≤ 1 := by
    filter_upwards [ae_eq_sg hy] with ω hω i
    rw [hω i, abs_sg]
  have hae2 : ∀ᵐ q ∂(μ.prod P), ∀ i, |y i q.2| ≤ 1 :=
    Measure.quasiMeasurePreserving_snd.ae hae
  have hb : ∀ᵐ q ∂(μ.prod P), 0 ≤ f q ∧ f q ≤ 1 := by
    filter_upwards [hae2] with q hq
    exact errOf_mem_Icc _ hq
  have hint : Integrable f (μ.prod P) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [hb] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg hq.1]; exact hq.2
  have hint2 : Integrable (fun q => (f q - 1 / 2) ^ 2) (μ.prod P) := by
    refine Integrable.of_bound ((hm.sub_const _).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hb] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hq.1, hq.2]
  have hmean : ∀ a, ∫ ω, f (a, ω) ∂P = 1 / 2 := fun a => (variance_errOf (hF a) hy).2.1
  have h1 : ∫ q, f q ∂(μ.prod P) = 1 / 2 := by
    rw [integral_prod _ hint]
    simp_rw [hmean]
    simp
  refine ⟨h1, ?_⟩
  rw [variance_eq_integral hm.aemeasurable, h1, integral_prod _ hint2]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have hma : Measurable fun ω => f (a, ω) := hm.comp (measurable_const.prodMk measurable_id)
  show ∫ ω, (f (a, ω) - 1 / 2) ^ 2 ∂P = variance (fun ω => f (a, ω)) P
  rw [variance_eq_integral hma.aemeasurable, hmean a]

end product

variable {K : ℕ}

lemma measurable_ncm_joint {b p : ℕ} (i : Fin K × Fin b) :
    Measurable fun q : (Fin K × Fin b → Fin p → ℝ) × (Fin K × Fin b → ℝ) => ncmRule q.1 i q.2 := by
  unfold ncmRule ncmScore; fun_prop

/-- **No signal, nearest class mean, independent standard normal features.**
`n = K b` points in `K` folds of size `b`; features `x_i ∼ N(0, I_p)`; labels fair signs,
independent of the features.  The prediction at a held-out point is the class whose training mean is
nearest (class counts random, cut at the midpoint of the two means).  As `b, p → ∞` with `K` fixed
and `p / b² → 0`, `4 n Var(error rate) → 1 + 2/π`. -/
theorem nearest_class_mean (hK : 2 ≤ K) (b p : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hp : Tendsto p atTop atTop) (hpn : Tendsto (fun t => (p t : ℝ) / (b t : ℝ) ^ 2) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (y : ∀ t, Fin K × Fin (b t) → Ω t → ℝ) (hy : ∀ t, FairSigns (P t) (y t)) :
    -- given the features, in mean
    ((∀ᶠ t in atTop, Integrable (fun X => |4 * (K * b t : ℝ) *
          variance (fun ω => errOf (ncmRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|)
        (gaussCoord (Fin K × Fin (b t)) (Fin (p t)))) ∧
      Tendsto (fun t => ∫ X, |4 * (K * b t : ℝ) *
          variance (fun ω => errOf (ncmRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|
        ∂gaussCoord (Fin K × Fin (b t)) (Fin (p t))) atTop (𝓝 0)) ∧
    -- given the features, in probability
    (∀ e : ℝ, 0 < e → Tendsto (fun t => (gaussCoord (Fin K × Fin (b t)) (Fin (p t))).real
        {X | e ≤ |4 * (K * b t : ℝ) *
          variance (fun ω => errOf (ncmRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|})
      atTop (𝓝 0)) ∧
    -- jointly over features and labels
    Tendsto (fun t => 4 * (K * b t : ℝ) *
        variance (fun q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t =>
          errOf (ncmRule q.1) (fun i => y t i q.2))
          ((gaussCoord (Fin K × Fin (b t)) (Fin (p t))).prod (P t))) atTop (𝓝 (1 + 2 / Real.pi)) := by
  set η : ℕ → ℝ := fun t => trn K (b t) ^ (-(1 / 8) : ℝ) with hη
  have hev : ∀ᶠ t in atTop, 1 ≤ b t ∧ 1 ≤ p t ∧ 0 < η t ∧ η t ≤ 1 := by
    filter_upwards [hb.eventually_ge_atTop 1, hp.eventually_ge_atTop 1,
      (tendsto_trn hK hb).eventually_ge_atTop 1] with t h1 h2 h3
    refine ⟨h1, h2, Real.rpow_pos_of_pos (by linarith) _, ?_⟩
    exact Real.rpow_le_one_of_one_le_of_nonpos h3 (by norm_num)
  have hmain := fun t (h : 1 ≤ b t ∧ 1 ≤ p t ∧ 0 < η t ∧ η t ≤ 1) (τ : ℝ) (hτ : 0 < τ) =>
    ncm_bound hK h.1 h.2.1 (hy t) h.2.2.1 h.2.2.2 hτ
  have hL1 : Tendsto (fun t => ∫ X, |4 * (K * b t : ℝ) *
          variance (fun ω => errOf (ncmRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|
        ∂gaussCoord (Fin K × Fin (b t)) (Fin (p t))) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t =>
      ha.trans_le (integral_nonneg fun X => abs_nonneg _), fun e he => ?_⟩
    have hc : Tendsto (fun τ : ℝ => 2 * ((K:ℝ) + 1) * √(8 * (τ * √(2 * Real.pi) / 2)))
        (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun τ : ℝ => 2 * ((K:ℝ) + 1) * √(8 * (τ * √(2 * Real.pi) / 2)) := by
        fun_prop
      have h2 := h.tendsto 0
      simp only [zero_mul, zero_div, mul_zero, Real.sqrt_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨τ, h1, h2⟩ := ((hc.eventually_lt_const he).and self_mem_nhdsWithin).exists
    have hB := (tendsto_nmErr hK hb hp).add
      ((tendsto_ncmErr hK hb hp hpn h2).sqrt.const_mul (2 * ((K:ℝ) + 1)))
    rw [zero_add] at hB
    filter_upwards [hev, hB.eventually_lt_const h1] with t ht h3
    exact (hmain t ht τ h2).2.trans_lt h3
  refine ⟨⟨?_, hL1⟩, fun e he => ?_, ?_⟩
  · filter_upwards [hev] with t ht
    exact (hmain t ht 1 one_pos).1
  · have h1 := hL1.div_const e
    rw [zero_div] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun t => measureReal_nonneg) ?_
    filter_upwards [hev] with t ht
    rw [le_div_iff₀ he, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => abs_nonneg _) (hmain t ht 1 one_pos).1 e
  · rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL1
      (Eventually.of_forall fun t => dist_nonneg) ?_
    filter_upwards [hev] with t ht
    have hne : Nonempty (Fin K × Fin (b t)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    have hcard : (Fintype.card (Fin K × Fin (b t)) : ℝ) = K * b t := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
    have hv := (variance_prod_errOf (μ := gaussCoord (Fin K × Fin (b t)) (Fin (p t)))
      (fold := Prod.fst) (F := fun X => ncmRule X) (fun X => ncmRule_blind X)
      (fun i => measurable_ncm_joint i) (hy t)).2
    have hm := measurable_condVar_ncm (p := p t) (hy t)
    rw [hcard] at hm
    have hi : Integrable (fun X => 4 * (K * b t : ℝ) *
        variance (fun ω => errOf (ncmRule X) (fun i => y t i ω)) (P t))
        (gaussCoord (Fin K × Fin (b t)) (Fin (p t))) := by
      have h1 : Integrable (fun X => 4 * (K * b t : ℝ) *
          variance (fun ω => errOf (ncmRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi))
          (gaussCoord (Fin K × Fin (b t)) (Fin (p t))) :=
        (integrable_norm_iff (hm.sub_const _).aestronglyMeasurable).1 (hmain t ht 1 one_pos).1
      have h2 := h1.add (integrable_const (1 + 2 / Real.pi))
      refine h2.congr (ae_of_all _ fun X => ?_)
      simp
    rw [Real.dist_eq, hv, ← integral_const_mul]
    have h3 : (∫ X, 4 * (K * b t : ℝ) *
        variance (fun ω => errOf (ncmRule X) (fun i => y t i ω)) (P t)
        ∂gaussCoord (Fin K × Fin (b t)) (Fin (p t))) - (1 + 2 / Real.pi) =
        ∫ X, (4 * (K * b t : ℝ) *
        variance (fun ω => errOf (ncmRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi))
        ∂gaussCoord (Fin K × Fin (b t)) (Fin (p t)) := by
      rw [integral_sub hi (integrable_const _)]; simp
    rw [h3]
    exact abs_integral_le_integral_abs

end NoSignal
