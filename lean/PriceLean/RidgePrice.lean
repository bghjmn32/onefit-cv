import PriceLean.RidgeRef
import PriceLean.Pivot
/-! # The price for the ridge-type learner is at least `√2` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

theorem ratio_near_two {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ ε cs : ℝ, 0 < ε ∧ 0 ≤ cs ∧ 1 - η ≤ cs ∧ cs < 1 ∧
      Phi (zq (α / 2) / √(1 + cs)) ≤ Phi (zq (α / 2) / √2) + η ∧
      ∀ n D : ℝ, 0 < n → 0 < D → (√2 - η) * plainWidth n α D ≤ priceWidth n α ε cs D := by
  have h := ratio_tendsto (μ := 1) one_pos (n := 1) (D := 1) one_pos one_pos hα hα1
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
  have h1 : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)),
      √2 - η < priceWidth 1 α x.1 x.2 1 / plainWidth 1 α 1 := h.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)), x.1 ∈ Ioi (0 : ℝ) :=
    Filter.Eventually.prod_inl self_mem_nhdsWithin _
  have h3 : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)), x.2 ∈ Ioo (max 0 (1 - η)) 1 :=
    Filter.Eventually.prod_inr (Ioo_mem_nhdsLT (max_lt one_pos (by linarith))) _
  have c : ContinuousAt (fun cs : ℝ => Phi (zq (α / 2) / √(1 + cs))) 1 := by
    have : ContinuousAt (fun cs : ℝ => zq (α / 2) / √(1 + cs)) 1 := by
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      exact (Real.sqrt_pos.2 (by norm_num)).ne'
    exact ContinuousAt.comp (g := Phi) Phi_continuous.continuousAt this
  have c' : Tendsto (fun cs : ℝ => Phi (zq (α / 2) / √(1 + cs))) (𝓝 1) (𝓝 (Phi (zq (α / 2) / √2))) := by
    have := c.tendsto
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at this
  have h4 : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)),
      Phi (zq (α / 2) / √(1 + x.2)) < Phi (zq (α / 2) / √2) + η :=
    Filter.Eventually.prod_inr (nhdsWithin_le_nhds (c'.eventually (gt_mem_nhds (by linarith)))) _
  obtain ⟨⟨ε, cs⟩, h1, h2, h3, h4⟩ := (h1.and (h2.and (h3.and h4))).exists
  have k0 : 0 < cs := (le_max_left _ _).trans_lt h3.1
  have k1 : 1 - η < cs := (le_max_right _ _).trans_lt h3.1
  refine ⟨ε, cs, h2, k0.le, k1.le, h3.2, h4.le, fun n D hn hD => ?_⟩
  have e : priceWidth n α ε cs D / plainWidth n α D = priceWidth 1 α ε cs 1 / plainWidth 1 α 1 := by
    rw [price_ratio_eq hn hD (by linarith), price_ratio_eq one_pos one_pos (by linarith)]
  rw [← div_le_div_iff_of_pos_right (plainWidth_pos hn hD hα hα1), e,
    mul_div_cancel_right₀ _ (plainWidth_pos hn hD hα hα1).ne']
  exact h1.le

lemma ridge_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {cs t : ℝ} (h0 : 0 ≤ cs) (h1 : cs < 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (ht8 : t ≤ (1 - cs) / 8) :
    ∃ (π₀ π₁ : RPar) (δ : ℝ), 0 ≤ δ ∧ δ ≤ t ∧ (π₀.τ ≠ 0 ∧ π₁.τ ≠ 0) ∧ (π₀.τ ^ 2 = t ∧ π₁.τ ^ 2 = t) ∧
      (0 ≤ π₀.lam ∧ 0 ≤ π₁.lam) ∧ (√((1 - cs) / 2) ≤ π₀.r0 ∧ √((1 - cs) / 2) ≤ π₁.r0) ∧
      π₀.θ = π₁.θ ∧ π₀.κ = π₁.κ ∧ π₀.τ ^ 4 / (((K - 1) * b : ℕ) : ℝ) = δ ∧ π₁.τ ^ 4 / (((K - 1) * b : ℕ) : ℝ) = δ ∧
      π₀.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) = 0 ∧ π₁.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) = cs + δ ∧
      π₀.r0 ^ 2 + π₀.a ^ 2 = 1 - δ ∧ π₁.r0 ^ 2 + π₁.a ^ 2 = 1 - 2 * δ - cs ∧
      2 * π₀.a * π₀.κ = 2 - δ + cs ∧ π₁.a * π₁.κ = 1 + cs := by
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ) with hL
  have L1 : (1 : ℝ) ≤ L := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
    rw [hL]; exact_mod_cast this
  have L0 : 0 < L := by linarith
  set s := 1 - cs with hs
  have s0 : 0 < s := by linarith
  have s1 : s ≤ 1 := by linarith
  set δ := t ^ 2 / L with hδ
  have δ0 : 0 ≤ δ := by positivity
  have δt : δ ≤ t := by
    rw [hδ, div_le_iff₀ L0]; nlinarith
  have qs : 0 < √s := Real.sqrt_pos.2 s0
  have ss : √s * √s = s := Real.mul_self_sqrt s0.le
  have tt : √t ^ 2 = t := Real.sq_sqrt ht.le
  have t4 : √t ^ 4 = t ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, tt]
  have a1 : ((1 + cs) * √s / 4) ^ 2 = (1 + cs) ^ 2 * s / 16 := by
    rw [div_pow, mul_pow, pow_two (√s), ss]; norm_num
  have a0 : ((2 - δ + cs) * √s / 8) ^ 2 = (2 - δ + cs) ^ 2 * s / 64 := by
    rw [div_pow, mul_pow, pow_two (√s), ss]; norm_num
  have A1 : s / 2 ≤ 1 - 2 * δ - cs - (1 + cs) ^ 2 * s / 16 := by
    have : (1 + cs) ^ 2 ≤ 4 := by nlinarith
    have : (1 + cs) ^ 2 * s ≤ 4 * s := mul_le_mul_of_nonneg_right this s0.le
    linarith
  have A0 : s / 2 ≤ 1 - δ - (2 - δ + cs) ^ 2 * s / 64 := by
    have : (2 - δ + cs) ^ 2 ≤ 9 := by nlinarith
    have : (2 - δ + cs) ^ 2 * s ≤ 9 * s := mul_le_mul_of_nonneg_right this s0.le
    linarith
  refine ⟨⟨0, √(1 - δ - (2 - δ + cs) ^ 2 * s / 64), (2 - δ + cs) * √s / 8, 4 / √s, √t, 0⟩,
    ⟨0, √(1 - 2 * δ - cs - (1 + cs) ^ 2 * s / 16), (1 + cs) * √s / 4, 4 / √s, √t, √((cs + δ) * L)⟩, δ, δ0, δt,
    ⟨(Real.sqrt_pos.2 ht).ne', (Real.sqrt_pos.2 ht).ne'⟩, ⟨tt, tt⟩, ⟨le_rfl, Real.sqrt_nonneg _⟩,
    ⟨Real.sqrt_le_sqrt A0, Real.sqrt_le_sqrt A1⟩, rfl, rfl, by simp only [t4, hδ], by simp only [t4, hδ], by simp, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only
    rw [Real.sq_sqrt (by positivity), mul_div_cancel_right₀ _ L0.ne']
  · simp only
    rw [Real.sq_sqrt (by linarith), a0]; ring
  · simp only
    rw [Real.sq_sqrt (by linarith), a1]; ring
  · simp only
    field_simp; ring
  · simp only
    field_simp

lemma gauss_abs_scale {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 v).real {x | |x| ≤ r * √v} = 2 * Phi r - 1 := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp
  have mS : MeasurableSet {x : ℝ | |x| ≤ r * √(v : ℝ)} := measurableSet_le (by fun_prop) measurable_const
  rw [hmap, map_measureReal_apply (measurable_const_mul _) mS, ← gauss_abs_le hr]
  congr 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, abs_mul, abs_of_pos hσ]
  rw [mul_comm r, mul_le_mul_iff_right₀ hσ]

/-- The conclusions of the main theorem, item by item, for the fixed learner `ridge` and `n =
K·b`. -/
structure RidgeGap (K b : ℕ) (α η : ℝ) {ι : Type} [Fintype ι] (P₀ P₁ : Measure (ℝ × (ι → ℝ))) : Prop where
  /-- both populations are Gaussian -/
  gauss₀ : IsGaussian P₀
  gauss₁ : IsGaussian P₁
  /-- the within-fold variances agree and equal 1 -/
  D₀ : Dn K b (ridge ι) P₀ = 1
  D₁ : Dn K b (ridge ι) P₁ = 1
  /-- almost no cross-fold covariance under `P₀` -/
  C₀ : 0 ≤ Cn K b (ridge ι) P₀ ∧ Cn K b (ridge ι) P₀ ≤ η
  /-- under `P₁` the cross-fold covariance is almost as large as the within-fold variance -/
  C₁ : 1 - η ≤ Cn K b (ridge ι) P₁ ∧ Cn K b (ridge ι) P₁ < 1
  /-- the loss table does not separate the two sides -/
  table : TVLe (tableLaw K b (ridge ι) P₀) (tableLaw K b (ridge ι) P₁) η
  /-- the textbook interval is valid under `P₀` -/
  usual₀ : 1 - α - η ≤ (sampleLaw K b P₀).real
    {x | |Rhat (lossTable (ridge ι) x) - Rbar (ridge ι) P₀ x| ≤ zq (α / 2) * √(1 / ((K : ℝ) * b))}
  /-- the same interval undercovers under `P₁` -/
  usual₁ : (sampleLaw K b P₁).real
    {x | |Rhat (lossTable (ridge ι) x) - Rbar (ridge ι) P₁ x| ≤ zq (α / 2) * √(1 / ((K : ℝ) * b))}
      ≤ 2 * Phi (zq (α / 2) / √2) - 1 + η
  /-- `C_n` cannot be estimated from the loss table alone -/
  noest : ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
    ∀ est : (Pt K b → ℝ) × 𝒰 → ℝ, Measurable est →
      (1 - η) / 2 ≤ ((sampleLaw K b P₀).prod ν).real
        {q | 1 / 2 - η ≤ |est (lossTable (ridge ι) q.1, q.2) - Cn K b (ridge ι) P₀|} ∨
      (1 - η) / 2 ≤ ((sampleLaw K b P₁).prod ν).real
        {q | 1 / 2 - η ≤ |est (lossTable (ridge ι) q.1, q.2) - Cn K b (ridge ι) P₁|}
  /-- the price: a confidence set that reads only the table and covers well enough under `P₁` has
  expected width at least `√2 - η` times the textbook width under `P₀` -/
  width : ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
    ∀ C : Set (((Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage K b (ridge ι) P₁ ν C →
      ENNReal.ofReal ((√2 - η) * plainWidth ((K : ℝ) * b) α 1) ≤ meanWidth K b (ridge ι) P₀ ν C

lemma jointLaw_fst {Z : Type*} [MeasurableSpace Z] {ℓ : Rule Z} {P : Measure Z}
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (hR : Measurable (Rbar (K := K) (b := b) ℓ P)) :
    (jointLaw K b ℓ P).map Prod.fst = tableLaw K b ℓ P := by
  unfold jointLaw tableLaw
  rw [Measure.map_map measurable_fst (hℓ.prodMk hR)]; rfl

lemma jointLaw_err {Z : Type*} [MeasurableSpace Z] {ℓ : Rule Z} {P : Measure Z}
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (hR : Measurable (Rbar (K := K) (b := b) ℓ P)) :
    (jointLaw K b ℓ P).map (fun q => Rhat q.1 - q.2)
      = (sampleLaw K b P).map fun x => Rhat (lossTable ℓ x) - Rbar ℓ P x := by
  have mE : Measurable fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2 :=
    (measurable_Rhat.comp measurable_fst).sub measurable_snd
  unfold jointLaw
  rw [Measure.map_map mE (hℓ.prodMk hR)]; rfl

theorem price_ridge (hK : 2 ≤ K) (hb : 1 ≤ b) {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), RidgeGap K b α η P₀ P₁ := by
  obtain ⟨ε, cs, hε, hcs0, hcsη, hcs1, hΦ, hw⟩ := ratio_near_two hα hα1 (η := η / 4) (by linarith)
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  set e := min ε (η / 2) with he
  have e0 : 0 < e := lt_min hε (by linarith)
  have eε : e ≤ ε := min_le_left _ _
  have eη : e ≤ η / 2 := min_le_right _ _
  set M := nuisM K b
  have M0 : 0 ≤ M := nuisM_nonneg
  set c := √((1 - cs) / 2) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  set t := min (min 1 ((1 - cs) / 8)) (min (η / 4) (e * c / (4 * (M + 1)))) with ht
  have t0 : 0 < t := lt_min (lt_min one_pos (by linarith)) (lt_min (by linarith) (by positivity))
  have t1 : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : t ≤ (1 - cs) / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : t ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have t4 : t ≤ e * c / (4 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have tM : t * M ≤ e / 4 * c := by
    calc t * M ≤ e * c / (4 * (M + 1)) * M := mul_le_mul_of_nonneg_right t4 M0
      _ = e / 4 * c * (M / (M + 1)) := by
        have : M + 1 ≠ 0 := by positivity
        field_simp
      _ ≤ e / 4 * c * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by linarith)]; linarith
      _ = _ := mul_one _
  obtain ⟨π₀, π₁, δ, δ0, δt, ⟨hτ0, hτ1⟩, ⟨hs0, hs1⟩, ⟨hl0, hl1⟩, ⟨hr0, hr1⟩, hθ, hκ, d0, d1, l0, l1, q0, q1, k0, k1⟩ :=
    ridge_pair hK hb hcs0 hcs1 t0 t1 t2
  have near : ∀ π : RPar, π.τ ≠ 0 → 0 ≤ π.lam → c ≤ π.r0 → π.τ ^ 2 = t → ∀ᶠ m in atTop,
      TVLe (jointLaw K b (ridge _) (rpop π m)) (refJ K b π) (e / 2) := by
    intro π h1 h2 h3 h4
    filter_upwards [ridge_near hK hb π h1 h2 (c0.trans_le h3) (ε := e / 4) (by linarith)] with m hm
    refine hm.mono ?_
    have : π.τ ^ 2 * nuisM K b / π.r0 ≤ e / 4 := by
      rw [h4, div_le_iff₀ (c0.trans_le h3)]
      exact tM.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
    linarith
  obtain ⟨m, hm1, N0, N1⟩ := ((eventually_ge_atTop 1).and
    ((near π₀ hτ0 hl0 hr0 hs0).and (near π₁ hτ1 hl1 hr1 hs1))).exists
  have mT : Measurable (lossTable (K := K) (b := b) (ridge (Option (Fin m)))) := measurable_ridge_table
  have mR : ∀ π : RPar, Measurable (Rbar (K := K) (b := b) (ridge (Option (Fin m))) (rpop π m)) := fun π =>
    measurable_Rbar_gen hb mT
  have pT : ∀ π : RPar, IsProbabilityMeasure (tableLaw K b (ridge (Option (Fin m))) (rpop π m)) := fun π =>
    isProb_tableLaw mT _
  have T0 := N0.map measurable_fst
  have T1 := N1.map measurable_fst
  rw [jointLaw_fst mT (mR _), refJ_fst] at T0 T1
  have same : refTable K b π₀ = refTable K b π₁ := by
    refine refTable_same hK hb hθ hκ ?_ ?_
    · rw [l0, l1]; linarith
    · rw [l0, l1]
      have : -2 * π₁.a * π₁.κ = -2 * (π₁.a * π₁.κ) := by ring
      have h' : -2 * π₀.a * π₀.κ = -(2 * π₀.a * π₀.κ) := by ring
      rw [this, h', k0, k1]; ring
  rw [same] at T0
  have T10 : TVLe (tableLaw K b (ridge _) (rpop π₁ m)) (tableLaw K b (ridge _) (rpop π₀ m)) e :=
    (T1.trans T0.symm).mono (by linarith)
  have hard := refJ_hard hK hb π₁ (by rw [l1, k1]; linarith)
  rw [k1] at hard
  have pR : IsProbabilityMeasure (refTable K b π₁) := by
    unfold refTable
    refine (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (Measurable.of_eval fun p => ?_))).2 inferInstance
    exact measurable_const.add (measurable_lin _)
  have J1 : TVLe (jointLaw K b (ridge _) (rpop π₁ m)) (gaussTarget (tableLaw K b (ridge _) (rpop π₁ m)) Rhat
      (Real.toNNReal ((1 + cs) * 1 / ((K : ℝ) * b)))) e := by
    rw [mul_one]
    rw [hard] at N1
    exact (N1.trans (T1.symm.gaussTarget measurable_Rhat _)).mono (by linarith)
  have C0 : Cn K b (ridge _) (rpop π₀ m) = δ := by rw [rpop_Cn π₀ m hK hb hm1 hl0, add_div, d0, l0, add_zero]
  have C1 : Cn K b (ridge _) (rpop π₁ m) = cs + 2 * δ := by rw [rpop_Cn π₁ m hK hb hm1 hl1, add_div, d1, l1]; ring
  have D0 : Dn K b (ridge _) (rpop π₀ m) = 1 := by
    rw [rpop_Dn π₀ m hK hb hm1 hl0 hτ0, add_div, d0, l0, q0]; ring
  have D1 : Dn K b (ridge _) (rpop π₁ m) = 1 := by
    rw [rpop_Dn π₁ m hK hb hm1 hl1 hτ1, add_div, d1, l1, q1]; ring
  have mE : Measurable fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2 :=
    (measurable_Rhat.comp measurable_fst).sub measurable_snd
  have E0 := N0.map mE
  have E1 := N1.map mE
  rw [jointLaw_err mT (mR _), refJ_err hK hb] at E0 E1
  rw [l0, q0, mul_zero, add_zero] at E0
  rw [l1, q1, show 1 - 2 * δ - cs + 2 * (cs + δ) = 1 + cs by ring] at E1
  have hz : 0 ≤ zq (α / 2) := (zq_pos_iff.2 ⟨by linarith, by linarith⟩).le
  have hδ1 : δ < 1 := by linarith
  refine ⟨m, rpop π₀ m, rpop π₁ m, ?_⟩
  exact
    { gauss₀ := isGaussian_rpop _ _
      gauss₁ := isGaussian_rpop _ _
      D₀ := D0
      D₁ := D1
      C₀ := by rw [C0]; exact ⟨δ0, by linarith⟩
      C₁ := by rw [C1]; exact ⟨by linarith, by linarith⟩
      table := (T10.mono (by linarith)).symm
      usual₀ := by
        have v0 : 0 < (1 - δ) / ((K : ℝ) * b) := div_pos (by linarith) hn
        have := cover_of_err_near mT (mR π₀) (v := Real.toNNReal ((1 - δ) / ((K : ℝ) * b))) (by simpa using v0) hα hα1
          (w := zq (α / 2) * √(1 / ((K : ℝ) * b))) (by
            rw [Real.coe_toNNReal _ v0.le, mul_comm]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by gcongr; linarith)) hz) E0
        linarith
      usual₁ := by
        have v1 : 0 < (1 + cs) / ((K : ℝ) * b) := div_pos (by linarith) hn
        have hv : Real.toNNReal ((1 + cs) / ((K : ℝ) * b)) ≠ 0 := by simpa using v1
        have q : 0 < √(1 + cs) := Real.sqrt_pos.2 (by linarith)
        have g := gauss_abs_scale hv (r := zq (α / 2) / √(1 + cs)) (by positivity)
        have mS : MeasurableSet {x : ℝ | |x| ≤ zq (α / 2) * √(1 / ((K : ℝ) * b))} :=
          measurableSet_le (by fun_prop) measurable_const
        have es : zq (α / 2) / √(1 + cs) * √((Real.toNNReal ((1 + cs) / ((K : ℝ) * b)) : ℝ≥0) : ℝ)
            = zq (α / 2) * √(1 / ((K : ℝ) * b)) := by
          rw [Real.coe_toNNReal _ v1.le, div_eq_mul_one_div (1 + cs), Real.sqrt_mul (by linarith)]
          field_simp
        rw [es] at g
        have h := (abs_le.1 (E1 _ mS)).2
        have mErr : Measurable fun x : Pt K b → ℝ × (Option (Fin m) → ℝ) =>
            Rhat (lossTable (ridge _) x) - Rbar (ridge _) (rpop π₁ m) x := (measurable_Rhat.comp mT).sub (mR π₁)
        rw [map_measureReal_apply mErr mS, g] at h
        have h' : (sampleLaw K b (rpop π₁ m)).real {x | |Rhat (lossTable (ridge _) x) - Rbar (ridge _) (rpop π₁ m) x|
            ≤ zq (α / 2) * √(1 / ((K : ℝ) * b))} - (2 * Phi (zq (α / 2) / √(1 + cs)) - 1) ≤ e / 2 := h
        linarith
      noest := by
        intro 𝒰 _ ν _ est hest
        have h := two_point_floor mT T10.symm ν hest (t₀ := Cn K b (ridge _) (rpop π₀ m))
          (t₁ := Cn K b (ridge _) (rpop π₁ m)) (r := 1 / 2 - η) (by rw [C0, C1]; linarith)
        rcases h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      width := by
        intro 𝒰 _ ν _ C hC hcov
        have h := corollary2_width (ridge _) (rpop π₀ m) (rpop π₁ m) mT (mR π₁) (cs := cs) (D := 1)
          (n := (K : ℝ) * b) (by linarith) one_pos hn (α := α) (ε := ε) (T10.mono eε) (J1.mono eε) ν hC hcov
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
        refine le_trans ?_ (hw _ 1 hn one_pos)
        exact mul_le_mul_of_nonneg_right (by linarith) (plainWidth_pos hn one_pos hα hα1).le }

end PriceOfTable
