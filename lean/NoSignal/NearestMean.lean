import NoSignal.NMBound

/-! # The nearest-mean rule: the limit -/

set_option linter.unusedSectionVars false

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset Filter Topology
open PriceOfTable (gaussCoord)

section product
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma errRate_mem_Icc [Nonempty ι] (h : ι → ι → ℝ) {y : ι → ℝ} (hy : ∀ i, |y i| ≤ 1) :
    0 ≤ errRate h y ∧ errRate h y ≤ 1 := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ i, |y i * sgn (∑ j, h i j * y j)| ≤ 1 := by
    intro i
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hy i)).trans (abs_sgn_le_one _)
  unfold errRate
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

/-- total variance: the conditional means are constant, so the unconditional variance is the mean
of the conditional one -/
lemma variance_prod [Nonempty ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {fold : ι → κ}
    {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ] {H : A → ι → ι → ℝ}
    (hH : ∀ a i j, fold i = fold j → H a i j = 0) (hHm : ∀ i j, Measurable fun a => H a i j)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → Ω → ℝ}
    (hy : FairSigns P y) :
    ∫ q, errRate (H q.1) (fun i => y i q.2) ∂(μ.prod P) = 1 / 2 ∧
    variance (fun q : A × Ω => errRate (H q.1) (fun i => y i q.2)) (μ.prod P) =
      ∫ a, variance (fun ω => errRate (H a) (fun i => y i ω)) P ∂μ := by
  set f : A × Ω → ℝ := fun q => errRate (H q.1) (fun i => y i q.2) with hf
  have hm : Measurable f := by
    simp only [hf, errRate]
    refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
    refine measurable_const.sub (Measurable.const_mul ?_ _)
    refine ((hy.meas i).comp measurable_snd).mul (measurable_sgn.comp
      (Finset.measurable_sum _ fun j _ => ?_))
    exact ((hHm i j).comp measurable_fst).mul ((hy.meas j).comp measurable_snd)
  have hae : ∀ᵐ ω ∂P, ∀ i, |y i ω| ≤ 1 := by
    filter_upwards [ae_eq_sg hy] with ω hω i
    rw [hω i, abs_sg]
  have hae2 : ∀ᵐ q ∂(μ.prod P), ∀ i, |y i q.2| ≤ 1 :=
    Measure.quasiMeasurePreserving_snd.ae hae
  have hb : ∀ᵐ q ∂(μ.prod P), 0 ≤ f q ∧ f q ≤ 1 := by
    filter_upwards [hae2] with q hq
    exact errRate_mem_Icc _ hq
  have hint : Integrable f (μ.prod P) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [hb] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg hq.1]; exact hq.2
  have hint2 : Integrable (fun q => (f q - 1 / 2) ^ 2) (μ.prod P) := by
    refine Integrable.of_bound ((hm.sub_const _).pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hb] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hq.1, hq.2]
  have hmean : ∀ a, ∫ ω, f (a, ω) ∂P = 1 / 2 := fun a => (variance_errRate (hH a) hy).1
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

section limit
variable {K : ℕ}

lemma tendsto_trn (hK : 2 ≤ K) {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun t => trn K (b t)) atTop atTop := by
  unfold trn
  have h1 : (0:ℝ) < ((K - 1 : ℕ) : ℝ) := by
    have : 0 < K - 1 := by omega
    exact_mod_cast this
  exact (tendsto_natCast_atTop_atTop.comp hb).const_mul_atTop h1

lemma tendsto_nmErr (hK : 2 ≤ K) {b p : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (hp : Tendsto p atTop atTop) :
    Tendsto (fun t => nmErr K (b t) (p t) (trn K (b t) ^ (-(1 / 8) : ℝ))) atTop (𝓝 0) := by
  have hL := tendsto_trn hK hb
  have hLinv : Tendsto (fun t => 1 / trn K (b t)) atTop (𝓝 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp hL
  have hpinv : Tendsto (fun t => 1 / (p t : ℝ)) atTop (𝓝 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp)
  have hq : Tendsto (fun t => smq K (b t) (p t)) atTop (𝓝 0) := by
    unfold smq
    simpa using (hLinv.add hpinv).const_mul cst
  have h1 : Tendsto (fun t => 4 * cst / (trn K (b t) * (trn K (b t) ^ (-(1 / 8) : ℝ)) ^ 4))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun t => 4 * cst * trn K (b t) ^ (-(1 / 2) : ℝ)) atTop (𝓝 (4 * cst * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp hL).const_mul _
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with t ht
    have e : trn K (b t) * (trn K (b t) ^ (-(1 / 8) : ℝ)) ^ 4 = trn K (b t) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      nth_rw 1 [← Real.rpow_one (trn K (b t))]
      rw [← Real.rpow_add ht]
      norm_num
    rw [e, Real.rpow_neg ht.le]
    exact (div_eq_mul_inv _ _).symm
  have h3 : Tendsto (fun t => (trn K (b t) ^ (-(1 / 8) : ℝ)) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h4 := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 8)).comp hL
    have h5 := h4.rpow_const (p := 1 / 4) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at h5
  have s1 := (((hq.const_mul 4).add h1).add h3).sqrt
  have s2 := ((hq.const_mul 4).add (hq.sqrt.const_mul (2 * cst + 8))).sqrt
  have s3 := (s1.const_mul (21 * (K:ℝ))).add
    (((s2.const_mul √(K:ℝ)).add (hq.const_mul 3)).const_mul (2 / Real.pi))
  unfold nmErr
  simpa using s3

/-- **No signal, nearest-mean rule, independent standard normal features.**
`n = K b` points in `K` folds of size `b`; features `x_i ∼ N(0, I_p)`; labels fair signs on any
probability space, independent of the features.  The prediction at `i` is the sign of
`∑_{j not in the fold of i} ⟨x_i, x_j⟩ y_j`.  As `b, p → ∞` with `K` fixed, `4 n Var(error rate)`
tends to `1 + 2/π`: given the features in mean (hence in probability), and unconditionally. -/
theorem nearest_mean (hK : 2 ≤ K) (b p : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (hp : Tendsto p atTop atTop) {Ω : ℕ → Type*} [∀ t, MeasurableSpace (Ω t)]
    (P : ∀ t, Measure (Ω t)) [∀ t, IsProbabilityMeasure (P t)]
    (y : ∀ t, Fin K × Fin (b t) → Ω t → ℝ) (hy : ∀ t, FairSigns (P t) (y t)) :
    -- given the features, in mean
    ((∀ᶠ t in atTop, Integrable (fun X => |4 * (K * b t : ℝ) *
          variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|)
        (gaussCoord (Fin K × Fin (b t)) (Fin (p t)))) ∧
      Tendsto (fun t => ∫ X, |4 * (K * b t : ℝ) *
          variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|
        ∂gaussCoord (Fin K × Fin (b t)) (Fin (p t))) atTop (𝓝 0)) ∧
    -- given the features, in probability
    (∀ e : ℝ, 0 < e → Tendsto (fun t => (gaussCoord (Fin K × Fin (b t)) (Fin (p t))).real
        {X | e ≤ |4 * (K * b t : ℝ) *
          variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|})
      atTop (𝓝 0)) ∧
    -- jointly over features and labels
    Tendsto (fun t => 4 * (K * b t : ℝ) *
        variance (fun q : (Fin K × Fin (b t) → Fin (p t) → ℝ) × Ω t =>
          errRate (meanRule q.1) (fun i => y t i q.2))
          ((gaussCoord (Fin K × Fin (b t)) (Fin (p t))).prod (P t))) atTop (𝓝 (1 + 2 / Real.pi)) := by
  set η : ℕ → ℝ := fun t => trn K (b t) ^ (-(1 / 8) : ℝ) with hη
  have hev : ∀ᶠ t in atTop, 1 ≤ b t ∧ 1 ≤ p t ∧ 0 < η t ∧ η t ≤ 1 := by
    filter_upwards [hb.eventually_ge_atTop 1, hp.eventually_ge_atTop 1,
      (tendsto_trn hK hb).eventually_ge_atTop 1] with t h1 h2 h3
    refine ⟨h1, h2, Real.rpow_pos_of_pos (by linarith) _, ?_⟩
    exact Real.rpow_le_one_of_one_le_of_nonpos h3 (by norm_num)
  have herr := tendsto_nmErr hK hb hp
  have hmain := fun t (h : 1 ≤ b t ∧ 1 ≤ p t ∧ 0 < η t ∧ η t ≤ 1) =>
    nearest_mean_bound hK h.1 h.2.1 (hy t) h.2.2.1 h.2.2.2
  have hL1 : Tendsto (fun t => ∫ X, |4 * (K * b t : ℝ) *
          variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi)|
        ∂gaussCoord (Fin K × Fin (b t)) (Fin (p t))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
      (Eventually.of_forall fun t => integral_nonneg fun X => abs_nonneg _) ?_
    filter_upwards [hev] with t ht
    exact (hmain t ht).2
  refine ⟨⟨?_, hL1⟩, fun e he => ?_, ?_⟩
  · filter_upwards [hev] with t ht
    exact (hmain t ht).1
  · have h1 := hL1.div_const e
    rw [zero_div] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun t => measureReal_nonneg) ?_
    filter_upwards [hev] with t ht
    rw [le_div_iff₀ he, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => abs_nonneg _) (hmain t ht).1 e
  · rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL1
      (Eventually.of_forall fun t => dist_nonneg) ?_
    filter_upwards [hev] with t ht
    have hne : Nonempty (Fin K × Fin (b t)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    have hcard : (Fintype.card (Fin K × Fin (b t)) : ℝ) = K * b t := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
    have hv := (variance_prod (μ := gaussCoord (Fin K × Fin (b t)) (Fin (p t)))
      (fold := Prod.fst) (H := fun X => meanRule X) (fun X => meanRule_same X)
      (fun i j => measurable_meanRule i j) (hy t)).2
    have hm := measurable_condVar (p := p t) (hy t)
    rw [hcard] at hm
    have hi : Integrable (fun X => 4 * (K * b t : ℝ) *
        variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t))
        (gaussCoord (Fin K × Fin (b t)) (Fin (p t))) := by
      have h1 : Integrable (fun X => 4 * (K * b t : ℝ) *
          variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi))
          (gaussCoord (Fin K × Fin (b t)) (Fin (p t))) :=
        (integrable_norm_iff (hm.sub_const _).aestronglyMeasurable).1 (hmain t ht).1
      have h2 := h1.add (integrable_const (1 + 2 / Real.pi))
      refine h2.congr (ae_of_all _ fun X => ?_)
      simp
    rw [Real.dist_eq, hv, ← integral_const_mul]
    have h3 : (∫ X, 4 * (K * b t : ℝ) *
        variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t)
        ∂gaussCoord (Fin K × Fin (b t)) (Fin (p t))) - (1 + 2 / Real.pi) =
        ∫ X, (4 * (K * b t : ℝ) *
        variance (fun ω => errRate (meanRule X) (fun i => y t i ω)) (P t) - (1 + 2 / Real.pi))
        ∂gaussCoord (Fin K × Fin (b t)) (Fin (p t)) := by
      rw [integral_sub hi (integrable_const _)]; simp
    rw [h3]
    exact abs_integral_le_integral_abs

end limit

end NoSignal
