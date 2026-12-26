import PriceLean.BridgeDC
import PriceLean.RidgePrice
/-! # The price for the bridge learner is at least `√(1+c_{K,s})` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

lemma gM_nonneg : ∀ j, 0 ≤ gM j
  | 0 => by rw [gM_zero]; exact zero_le_one
  | 1 => by rw [gM_one]
  | j + 2 => by rw [gM_add_two]; exact mul_nonneg (by positivity) (gM_nonneg j)

lemma rK_mem (hK : 2 ≤ K) : 0 ≤ rK K ∧ rK K < 1 := by
  have h : (2 : ℝ) ≤ K := by exact_mod_cast hK
  unfold rK
  exact ⟨div_nonneg (by linarith) (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩

lemma brC_pos (hK : 2 ≤ K) {s : ℕ} (hs : Odd s) : 0 < brC K s := by
  obtain ⟨r0, r1⟩ := rK_mem hK
  obtain ⟨k, hk⟩ := hs
  have e : s - 1 = 2 * k := by omega
  have q : 0 < √(1 - rK K ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have j : 0 < jm (rK K) (s - 1) (s - 1) := by
    rw [jm_eq]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨0, Finset.mem_range.2 (Nat.succ_pos _), ?_⟩
    · have := gM_nonneg (s - 1 + i)
      have := gM_nonneg (s - 1 - i)
      positivity
    · have h := gM_even_pos k
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero, Nat.add_zero, e]
      positivity
  have s0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have := gM_even_pos s
  unfold brC
  positivity

theorem ratio_near {c : ℝ} (hc : 0 < c) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ ε cs : ℝ, 0 < ε ∧ 0 ≤ cs ∧ c - η ≤ cs ∧ cs < c ∧
      Phi (zq (α / 2) / √(1 + cs)) ≤ Phi (zq (α / 2) / √(1 + c)) + η ∧
      ∀ n D : ℝ, 0 < n → 0 < D → (√(1 + c) - η) * plainWidth n α D ≤ priceWidth n α ε cs D := by
  have h := ratio_tendsto (μ := c) hc (n := 1) (D := 1) one_pos one_pos hα hα1
  have h1 : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] c),
      √(1 + c) - η < priceWidth 1 α x.1 x.2 1 / plainWidth 1 α 1 := h.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] c), x.1 ∈ Ioi (0 : ℝ) :=
    Filter.Eventually.prod_inl self_mem_nhdsWithin _
  have h3 : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] c), x.2 ∈ Ioo (max 0 (c - η)) c :=
    Filter.Eventually.prod_inr (Ioo_mem_nhdsLT (max_lt hc (by linarith))) _
  have cont : ContinuousAt (fun cs : ℝ => Phi (zq (α / 2) / √(1 + cs))) c := by
    have : ContinuousAt (fun cs : ℝ => zq (α / 2) / √(1 + cs)) c := by
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      exact (Real.sqrt_pos.2 (by linarith)).ne'
    exact ContinuousAt.comp (g := Phi) Phi_continuous.continuousAt this
  have h4 : ∀ᶠ x : ℝ × ℝ in (𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] c),
      Phi (zq (α / 2) / √(1 + x.2)) < Phi (zq (α / 2) / √(1 + c)) + η :=
    Filter.Eventually.prod_inr (nhdsWithin_le_nhds (cont.tendsto.eventually (gt_mem_nhds (by linarith)))) _
  obtain ⟨⟨ε, cs⟩, h1, h2, h3, h4⟩ := (h1.and (h2.and (h3.and h4))).exists
  have k0 : 0 < cs := (le_max_left _ _).trans_lt h3.1
  have k1 : c - η < cs := (le_max_right _ _).trans_lt h3.1
  refine ⟨ε, cs, h2, k0.le, k1.le, h3.2, h4.le, fun n D hn hD => ?_⟩
  have e : priceWidth n α ε cs D / plainWidth n α D = priceWidth 1 α ε cs 1 / plainWidth 1 α 1 := by
    rw [price_ratio_eq hn hD (by linarith), price_ratio_eq one_pos one_pos (by linarith)]
  rw [← div_le_div_iff_of_pos_right (plainWidth_pos hn hD hα hα1), e,
    mul_div_cancel_right₀ _ (plainWidth_pos hn hD hα hα1).ne']
  exact h1.le

lemma bridge_pair (hK : 2 ≤ K) (hb : 1 ≤ b) {c cs t : ℝ} (hc : 0 < c) (h0 : 0 ≤ cs) (h1 : cs < c) (ht : 0 < t)
    (ht1 : t ≤ 1) (ht8 : t ≤ (1 - cs / c) * (c / (1 + c)) / 8) :
    ∃ (π₀ π₁ : RPar) (δ w : ℝ), 0 ≤ δ ∧ δ ≤ t ∧ c * w = cs + δ ∧ (π₀.τ ≠ 0 ∧ π₁.τ ≠ 0) ∧ (π₀.τ ^ 2 = t ∧ π₁.τ ^ 2 = t) ∧
      (0 ≤ π₀.lam ∧ 0 ≤ π₁.lam) ∧ (√((1 - cs / c) / 2) ≤ π₀.r0 ∧ √((1 - cs / c) / 2) ≤ π₁.r0) ∧
      π₀.θ = π₁.θ ∧ π₀.κ = π₁.κ ∧ π₀.τ ^ 4 / (((K - 1) * b : ℕ) : ℝ) = δ ∧ π₁.τ ^ 4 / (((K - 1) * b : ℕ) : ℝ) = δ ∧
      π₀.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) = 0 ∧ π₁.lam ^ 2 / (((K - 1) * b : ℕ) : ℝ) = w ∧
      π₀.r0 ^ 2 + π₀.a ^ 2 = 1 - δ ∧ π₁.r0 ^ 2 + π₁.a ^ 2 = 1 - δ - w ∧
      2 * π₀.a * π₀.κ = 2 - δ + cs ∧ π₁.a * π₁.κ = 1 + cs := by
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ) with hL
  have L1 : (1 : ℝ) ≤ L := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
    rw [hL]; exact_mod_cast this
  have L0 : 0 < L := by linarith
  have rr : cs / c < 1 := (div_lt_one hc).2 h1
  have rr0 : 0 ≤ cs / c := div_nonneg h0 hc.le
  set s := 1 - cs / c with hs
  have s0 : 0 < s := by linarith
  have s1 : s ≤ 1 := by linarith
  have c1 : 0 < 1 + c := by linarith
  set δ := t ^ 2 / L with hδ
  have δ0 : 0 ≤ δ := by positivity
  have δt : δ ≤ t := by
    rw [hδ, div_le_iff₀ L0]; nlinarith
  set w := (cs + δ) / c with hw
  have w0 : 0 ≤ w := by positivity
  have qs : 0 < √s := Real.sqrt_pos.2 s0
  have ss : √s * √s = s := Real.mul_self_sqrt s0.le
  have tt : √t ^ 2 = t := Real.sq_sqrt ht.le
  have t4 : √t ^ 4 = t ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, tt]
  have a1 : ((1 + cs) * √s / (4 * (1 + c))) ^ 2 = (1 + cs) ^ 2 * s / (16 * (1 + c) ^ 2) := by
    rw [div_pow, mul_pow, pow_two (√s), ss, mul_pow]; norm_num
  have a0 : ((2 - δ + cs) * √s / (8 * (1 + c))) ^ 2 = (2 - δ + cs) ^ 2 * s / (64 * (1 + c) ^ 2) := by
    rw [div_pow, mul_pow, pow_two (√s), ss, mul_pow]; norm_num
  have b1 : (1 + cs) ^ 2 * s / (16 * (1 + c) ^ 2) ≤ s / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 + cs) ^ 2 ≤ (1 + c) ^ 2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right this s0.le]
  have b0 : (2 - δ + cs) ^ 2 * s / (64 * (1 + c) ^ 2) ≤ s / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 - δ + cs) ^ 2 ≤ (2 * (1 + c)) ^ 2 := by
      have : δ ≤ 1 := δt.trans ht1
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_right this s0.le]
  have cc : c / (1 + c) ≤ 1 := by rw [div_le_one c1]; linarith
  have t9 : t ≤ s / 8 := ht8.trans (by
    have := mul_le_mul_of_nonneg_left cc s0.le
    linarith)
  have δw : δ + w ≤ cs / c + s / 8 := by
    have e : δ + w = cs / c + δ * ((1 + c) / c) := by rw [hw]; field_simp; ring
    rw [e]
    have : δ * ((1 + c) / c) ≤ s * (c / (1 + c)) / 8 * ((1 + c) / c) :=
      mul_le_mul_of_nonneg_right (δt.trans ht8) (by positivity)
    have e2 : s * (c / (1 + c)) / 8 * ((1 + c) / c) = s / 8 := by field_simp
    linarith
  have A1 : s / 2 ≤ 1 - δ - w - (1 + cs) ^ 2 * s / (16 * (1 + c) ^ 2) := by linarith
  have A0 : s / 2 ≤ 1 - δ - (2 - δ + cs) ^ 2 * s / (64 * (1 + c) ^ 2) := by linarith
  refine ⟨⟨0, √(1 - δ - (2 - δ + cs) ^ 2 * s / (64 * (1 + c) ^ 2)), (2 - δ + cs) * √s / (8 * (1 + c)), 4 * (1 + c) / √s, √t, 0⟩,
    ⟨0, √(1 - δ - w - (1 + cs) ^ 2 * s / (16 * (1 + c) ^ 2)), (1 + cs) * √s / (4 * (1 + c)), 4 * (1 + c) / √s, √t, √(w * L)⟩,
    δ, w, δ0, δt, by rw [hw]; field_simp,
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

/-- The conclusions of the main theorem, item by item, for `n = K·b`, the fixed learner `bridge
s` and `c = brC K s`. -/
structure BridgeGap (K b s : ℕ) (α η : ℝ) {κ : Type} [Fintype κ] (P₀ P₁ : Measure (ℝ × (Option κ → ℝ))) : Prop where
  /-- both populations are Gaussian -/
  gauss₀ : IsGaussian P₀
  gauss₁ : IsGaussian P₁
  /-- the within-fold variances agree and equal 1 -/
  D₀ : Dn K b (bridge s κ) P₀ = 1
  D₁ : Dn K b (bridge s κ) P₁ = 1
  /-- almost no cross-fold covariance under `P₀` -/
  C₀ : 0 ≤ Cn K b (bridge s κ) P₀ ∧ Cn K b (bridge s κ) P₀ ≤ η
  /-- under `P₁` the cross-fold covariance is close to `c` -/
  C₁ : brC K s - η ≤ Cn K b (bridge s κ) P₁ ∧ Cn K b (bridge s κ) P₁ < brC K s
  /-- the loss table does not separate the two sides -/
  table : TVLe (tableLaw K b (bridge s κ) P₀) (tableLaw K b (bridge s κ) P₁) η
  /-- the textbook interval is valid under `P₀` -/
  usual₀ : 1 - α - η ≤ (sampleLaw K b P₀).real
    {x | |Rhat (lossTable (bridge s κ) x) - Rbar (bridge s κ) P₀ x| ≤ zq (α / 2) * √(1 / ((K : ℝ) * b))}
  /-- the same interval undercovers under `P₁` -/
  usual₁ : (sampleLaw K b P₁).real
    {x | |Rhat (lossTable (bridge s κ) x) - Rbar (bridge s κ) P₁ x| ≤ zq (α / 2) * √(1 / ((K : ℝ) * b))}
      ≤ 2 * Phi (zq (α / 2) / √(1 + brC K s)) - 1 + η
  /-- `C_n` cannot be estimated from the loss table alone -/
  noest : ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
    ∀ est : (Pt K b → ℝ) × 𝒰 → ℝ, Measurable est →
      (1 - η) / 2 ≤ ((sampleLaw K b P₀).prod ν).real
        {q | brC K s / 2 - η ≤ |est (lossTable (bridge s κ) q.1, q.2) - Cn K b (bridge s κ) P₀|} ∨
      (1 - η) / 2 ≤ ((sampleLaw K b P₁).prod ν).real
        {q | brC K s / 2 - η ≤ |est (lossTable (bridge s κ) q.1, q.2) - Cn K b (bridge s κ) P₁|}
  /-- the price: a confidence set that reads only the table and covers well enough under `P₁` has
  expected width at least `√(1+c) - η` times the textbook width under `P₀` -/
  width : ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
    ∀ C : Set (((Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage K b (bridge s κ) P₁ ν C →
      ENNReal.ofReal ((√(1 + brC K s) - η) * plainWidth ((K : ℝ) * b) α 1) ≤ meanWidth K b (bridge s κ) P₀ ν C

theorem price_bridge (hK : 2 ≤ K) (hb : 1 ≤ b) {s : ℕ} (hs : Odd s) {α η : ℝ} (hα : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃ (m : ℕ) (P₀ P₁ : Measure (ℝ × (Option (Fin m) → ℝ))), BridgeGap K b s α η P₀ P₁ := by
  have hc := brC_pos hK hs
  set c := brC K s with hcdef
  obtain ⟨ε, cs, hε, hcs0, hcsη, hcs1, hΦ, hw⟩ := ratio_near hc hα hα1 (η := η / 4) (by linarith)
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  obtain ⟨d, gv, hg⟩ := (kern_brV hK hb s).exists_gv (⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩ : Pt K b)
  rw [← hcdef] at hg
  have sl : 0 < 1 - cs / c := by have := (div_lt_one hc).2 hcs1; linarith
  have c1 : 0 < 1 + c := by linarith
  set e := min ε (η / 2) with he
  have e0 : 0 < e := lt_min hε (by linarith)
  have eε : e ≤ ε := min_le_left _ _
  have eη : e ≤ η / 2 := min_le_right _ _
  set M := nuisM K b
  have M0 : 0 ≤ M := nuisM_nonneg
  set q := √((1 - cs / c) / 2) with hq
  have q0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  set t := min (min 1 ((1 - cs / c) * (c / (1 + c)) / 8)) (min (η / 4) (e * q / (4 * (M + 1)))) with ht
  have t0 : 0 < t := lt_min (lt_min one_pos (by positivity)) (lt_min (by linarith) (by positivity))
  have t1 : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : t ≤ (1 - cs / c) * (c / (1 + c)) / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : t ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have t4 : t ≤ e * q / (4 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have tM : t * M ≤ e / 4 * q := by
    calc t * M ≤ e * q / (4 * (M + 1)) * M := mul_le_mul_of_nonneg_right t4 M0
      _ = e / 4 * q * (M / (M + 1)) := by
        have : M + 1 ≠ 0 := by positivity
        field_simp
      _ ≤ e / 4 * q * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by linarith)]; linarith
      _ = _ := mul_one _
  obtain ⟨π₀, π₁, δ, w, δ0, δt, cw, ⟨hτ0, hτ1⟩, ⟨hs0, hs1⟩, ⟨hl0, hl1⟩, ⟨hr0, hr1⟩, hθ, hκ, d0, d1, l0, l1, q0', q1, k0, k1⟩ :=
    bridge_pair hK hb hc hcs0 hcs1 t0 t1 t2
  -- `cs + 2δ < c`
  have hC1 : cs + 2 * δ < c := by
    have a1 : (1 - cs / c) * (c / (1 + c)) / 8 = (c - cs) / (8 * (1 + c)) := by field_simp
    have a2 : (c - cs) / (8 * (1 + c)) ≤ (c - cs) / 8 := by
      refine div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith
  have near : ∀ π : RPar, π.τ ≠ 0 → 0 ≤ π.lam → q ≤ π.r0 → π.τ ^ 2 = t → ∀ᶠ m in atTop,
      TVLe (jointLaw K b (bridge s _) (bpop K b s π m)) (gref gv π) (e / 2) := by
    intro π h1 h2 h3 h4
    filter_upwards [gen_near (kern_brV hK hb s) hg π (q0.trans_le h3) (ε := e / 4) (by linarith),
      eventually_ge_atTop 1] with m hm hm1
    rw [bjoint_eq hK hb hs π h1 h2 hm1]
    refine hm.mono ?_
    have : π.τ ^ 2 * nuisM K b / π.r0 ≤ e / 4 := by
      rw [h4, div_le_iff₀ (q0.trans_le h3)]
      exact tM.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
    linarith
  obtain ⟨m, hm1, N0, N1⟩ := ((eventually_ge_atTop 1).and
    ((near π₀ hτ0 hl0 hr0 hs0).and (near π₁ hτ1 hl1 hr1 hs1))).exists
  have mT : Measurable (lossTable (K := K) (b := b) (bridge s (Fin m))) := measurable_bridge_table s
  have mR : ∀ π : RPar, Measurable (Rbar (K := K) (b := b) (bridge s (Fin m)) (bpop K b s π m)) := fun π =>
    measurable_Rbar_gen hb mT
  have pT : ∀ π : RPar, IsProbabilityMeasure (tableLaw K b (bridge s (Fin m)) (bpop K b s π m)) := fun π =>
    isProb_tableLaw mT _
  have T0 := N0.map measurable_fst
  have T1 := N1.map measurable_fst
  rw [jointLaw_fst mT (mR _), gref_fst] at T0 T1
  have same : kTable gv π₀ = kTable gv π₁ := by
    refine kTable_same hg hθ hκ ?_ ?_
    · rw [l0, l1]; linarith
    · rw [l0, l1, cw]
      have : -2 * π₁.a * π₁.κ = -2 * (π₁.a * π₁.κ) := by ring
      have h' : -2 * π₀.a * π₀.κ = -(2 * π₀.a * π₀.κ) := by ring
      rw [this, h', k0, k1]; ring
  rw [same] at T0
  have T10 : TVLe (tableLaw K b (bridge s _) (bpop K b s π₁ m)) (tableLaw K b (bridge s _) (bpop K b s π₀ m)) e :=
    (T1.trans T0.symm).mono (by linarith)
  have hard := gref_hard hK hb hg π₁ (by rw [l1, k1, add_mul, one_mul, cw]; linarith)
  rw [k1] at hard
  have J1 : TVLe (jointLaw K b (bridge s _) (bpop K b s π₁ m)) (gaussTarget (tableLaw K b (bridge s _) (bpop K b s π₁ m)) Rhat
      (Real.toNNReal ((1 + cs) * 1 / ((K : ℝ) * b)))) e := by
    rw [mul_one]
    rw [hard] at N1
    exact (N1.trans (T1.symm.gaussTarget measurable_Rhat _)).mono (by linarith)
  have C0 : Cn K b (bridge s _) (bpop K b s π₀ m) = δ := by
    rw [bpop_Cn hK hb hs π₀ hτ0 hl0 hm1, add_div, d0, mul_div_assoc, l0, mul_zero, add_zero]
  have C1 : Cn K b (bridge s _) (bpop K b s π₁ m) = cs + 2 * δ := by
    rw [bpop_Cn hK hb hs π₁ hτ1 hl1 hm1, add_div, d1, mul_div_assoc, l1, ← hcdef, cw]; ring
  have D0 : Dn K b (bridge s _) (bpop K b s π₀ m) = 1 := by
    rw [bpop_Dn hK hb hs π₀ hτ0 hl0 hm1, add_div, d0, l0, q0']; ring
  have D1 : Dn K b (bridge s _) (bpop K b s π₁ m) = 1 := by
    rw [bpop_Dn hK hb hs π₁ hτ1 hl1 hm1, add_div, d1, l1, q1]; ring
  have mE : Measurable fun q : (Pt K b → ℝ) × ℝ => Rhat q.1 - q.2 :=
    (measurable_Rhat.comp measurable_fst).sub measurable_snd
  have E0 := N0.map mE
  have E1 := N1.map mE
  rw [jointLaw_err mT (mR _), gref_err hK hb hg] at E0 E1
  rw [l0, q0', mul_zero, add_zero] at E0
  rw [l1, q1, show 1 - δ - w + (1 + c) * w = 1 - δ + c * w by ring, cw, show 1 - δ + (cs + δ) = 1 + cs by ring] at E1
  have hz : 0 ≤ zq (α / 2) := (zq_pos_iff.2 ⟨by linarith, by linarith⟩).le
  have hδ1 : δ < 1 := by
    have a1 : (1 - cs / c) * (c / (1 + c)) ≤ 1 := by
      have b1 : c / (1 + c) ≤ 1 := by rw [div_le_one c1]; linarith
      have b2 : 0 ≤ cs / c := div_nonneg hcs0 hc.le
      have b3 : 0 ≤ c / (1 + c) := by positivity
      nlinarith
    linarith
  refine ⟨m, bpop K b s π₀ m, bpop K b s π₁ m, ?_⟩
  exact
    { gauss₀ := isGaussian_bpop _ _ _
      gauss₁ := isGaussian_bpop _ _ _
      D₀ := D0
      D₁ := D1
      C₀ := by rw [C0]; exact ⟨δ0, by linarith⟩
      C₁ := by rw [C1, ← hcdef]; exact ⟨by linarith, hC1⟩
      table := (T10.mono (by linarith)).symm
      usual₀ := by
        have v0 : 0 < (1 - δ) / ((K : ℝ) * b) := div_pos (by linarith) hn
        have := cover_of_err_near mT (mR π₀) (v := Real.toNNReal ((1 - δ) / ((K : ℝ) * b))) (by simpa using v0) hα hα1
          (w := zq (α / 2) * √(1 / ((K : ℝ) * b))) (by
            rw [Real.coe_toNNReal _ v0.le, mul_comm]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by gcongr; linarith)) hz) E0
        linarith
      usual₁ := by
        rw [← hcdef]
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
            Rhat (lossTable (bridge s _) x) - Rbar (bridge s _) (bpop K b s π₁ m) x := (measurable_Rhat.comp mT).sub (mR π₁)
        rw [map_measureReal_apply mErr mS, g] at h
        have h' : (sampleLaw K b (bpop K b s π₁ m)).real
            {x | |Rhat (lossTable (bridge s _) x) - Rbar (bridge s _) (bpop K b s π₁ m) x|
            ≤ zq (α / 2) * √(1 / ((K : ℝ) * b))} - (2 * Phi (zq (α / 2) / √(1 + cs)) - 1) ≤ e / 2 := h
        linarith
      noest := by
        intro 𝒰 _ ν _ est hest
        rw [← hcdef]
        have h := two_point_floor mT T10.symm ν hest (t₀ := Cn K b (bridge s _) (bpop K b s π₀ m))
          (t₁ := Cn K b (bridge s _) (bpop K b s π₁ m)) (r := c / 2 - η) (by rw [C0, C1]; linarith)
        rcases h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      width := by
        intro 𝒰 _ ν _ C hC hcov
        rw [← hcdef]
        have h := corollary2_width (bridge s _) (bpop K b s π₀ m) (bpop K b s π₁ m) mT (mR π₁) (cs := cs) (D := 1)
          (n := (K : ℝ) * b) (by linarith) one_pos hn (α := α) (ε := ε) (T10.mono eε) (J1.mono eε) ν hC hcov
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
        refine le_trans ?_ (hw _ 1 hn one_pos)
        exact mul_le_mul_of_nonneg_right (by linarith) (plainWidth_pos hn one_pos hα hα1).le }

end PriceOfTable
