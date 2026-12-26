import PriceLean.Widen
import PriceLean.Many
/-! # The asymptotic price on a class of problems is exactly `√(1+μ_K)` -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- A sequence of problems in the class "blind to the split, `D̂` relatively consistent, normal
limit". Blindness is guaranteed by the type `Rule`. -/
structure InClass (K : ℕ) (b : ℕ → ℕ) {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)]
    (ℓ : ∀ m, Rule (Z m)) (P : ∀ m, Measure (Z m)) : Prop where
  prob : ∀ m, IsProbabilityMeasure (P m)
  /-- the fold size tends to infinity -/
  size : Tendsto b atTop atTop
  two : ∀ m, 2 ≤ b m
  meas : ∀ m, Measurable (lossTable (K := K) (b := b m) (ℓ m))
  /-- the loss is square integrable -/
  sq : ∀ m (p : Pt K (b m)), MemLp (fun x => lossTable (ℓ m) x p) 2 (sampleLaw K (b m) (P m))
  posD : ∀ m, 0 < Dn K (b m) (ℓ m) (P m)
  posS : ∀ m, 0 < Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m)
  /-- `D̂ / D_n → 1` in probability -/
  consistent : ∀ s : ℝ, 0 < s → Tendsto (fun m => (sampleLaw K (b m) (P m)).real
    {x | s * Dn K (b m) (ℓ m) (P m) < |Dhat (lossTable (ℓ m) x) - Dn K (b m) (ℓ m) (P m)|}) atTop (𝓝 0)
  /-- `√n(R̂ - R̄)/√(D_n+C_n)` converges in distribution to the standard normal: its distribution
  function converges pointwise to `Φ` -/
  normal : ∀ t : ℝ, Tendsto (fun m => (sampleLaw K (b m) (P m)).real
    {x | Rhat (lossTable (ℓ m) x) - Rbar (ℓ m) (P m) x
      ≤ t * √((Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m)) / ((K : ℝ) * b m))}) atTop (𝓝 (Phi t))

/-- Asymptotic validity on the whole class: for every sequence of problems in the class the lower
limit of the coverage is at least `1-α`. -/
def TableOnly.Valid {K : ℕ} (M : TableOnly K) (α : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
    (P : ∀ m, Measure (Z m)), InClass K b ℓ P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      1 - α - η ≤ coverage K (b m) (ℓ m) (P m) (M.law (b m)) (M.region (b m))

/-- For every sequence of problems in the class, the upper limit of expected width divided by the
textbook width `2z_{α/2}√(D_n/n)` is at most `lam`. -/
def TableOnly.CostLe {K : ℕ} (M : TableOnly K) (α lam : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
    (P : ∀ m, Measure (Z m)), InClass K b ℓ P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      meanWidth K (b m) (ℓ m) (P m) (M.law (b m)) (M.region (b m))
        ≤ ENNReal.ofReal ((lam + η) * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (ℓ m) (P m)))

/-- The same requirement for sequences whose cross-fold covariance is exactly zero; there the
textbook interval is asymptotically valid. -/
def TableOnly.CostLeEasy {K : ℕ} (M : TableOnly K) (α lam : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
    (P : ∀ m, Measure (Z m)), InClass K b ℓ P → (∀ m, Cn K (b m) (ℓ m) (P m) = 0) →
      ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      meanWidth K (b m) (ℓ m) (P m) (M.law (b m)) (M.region (b m))
        ≤ ENNReal.ofReal ((lam + η) * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (ℓ m) (P m)))

lemma TableOnly.CostLe.easy {K : ℕ} {M : TableOnly K} {α lam : ℝ} (h : M.CostLe α lam) :
    M.CostLeEasy α lam := fun b Z mZ ℓ P hc _ => h b Z mZ ℓ P hc

lemma muLim_pos {K : ℕ} (hK : 2 ≤ K) : 0 < muLim K := by
  unfold muLim
  have h1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  rcases hK.eq_or_lt with h | h
  · subst h; norm_num
  · have : (0 : ℝ) < (K : ℝ) - 2 := by
      have : (3 : ℝ) ≤ K := by exact_mod_cast h
      linarith
    positivity

theorem widened_valid {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (widened K α).Valid α := by
  intro b Z mZ ℓ P h η hη
  have := h.prob
  have hb : ∀ m, 1 ≤ b m := fun m => by have := h.two m; omega
  refine widened_valid_abs hK hα hα1 hb (μ := fun m => sampleLaw K (b m) (P m)) (fun m => inferInstance)
    (T := fun m => lossTable (ℓ m)) (R := fun m => Rbar (ℓ m) (P m)) (fun m => ?_) h.consistent h.normal hη
  have := (Cn_le_mu hK (hb m) (h.meas m) (h.sq m)).2
  linarith

lemma widened_meanWidth {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z}
    [IsProbabilityMeasure P] (hK : 2 ≤ K) (hb : 2 ≤ b) (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (h2 : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    meanWidth K b ℓ P ((widened K α).law b) ((widened K α).region b)
      ≤ ENNReal.ofReal (√(1 + mu K b) * plainWidth ((K : ℝ) * b) α (Dn K b ℓ P)) := by
  obtain ⟨hi, hm⟩ := mean_Dhat (P := P) (by omega) hb hℓ h2
  exact widened_width_abs hb hℓ hi hm hα hα1

theorem widened_cost {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (widened K α).CostLe α √(1 + muLim K) := by
  intro b Z mZ ℓ P h η hη
  have T : Tendsto (fun m => √(1 + mu K (b m))) atTop (𝓝 √(1 + muLim K)) :=
    (Real.continuous_sqrt.tendsto _).comp (((mu_tendsto hK).comp h.size).const_add 1)
  filter_upwards [T.eventually (gt_mem_nhds (by linarith : √(1 + muLim K) < √(1 + muLim K) + η))] with m hm
  have := h.prob m
  refine (widened_meanWidth hK (h.two m) (h.meas m) (h.sq m) hα hα1).trans (ENNReal.ofReal_le_ofReal ?_)
  have hb' : (0 : ℝ) < b m := by exact_mod_cast (by have := h.two m; omega : 0 < b m)
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  exact mul_le_mul_of_nonneg_right hm.le
    (plainWidth_pos (n := (K : ℝ) * b m) (by positivity) (h.posD m) hα hα1).le

lemma gauss_Iic_scale {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) : (gaussianReal 0 v).real (Iic (t * √v)) = Phi t := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp
  rw [hmap, map_measureReal_apply (measurable_const_mul _) measurableSet_Iic]
  have : (fun x => √(v : ℝ) * x) ⁻¹' Iic (t * √v) = Iic t := by
    ext x
    simp only [mem_preimage, mem_Iic, mul_comm t, mul_le_mul_iff_right₀ hσ]
  rw [this]; rfl

lemma inClass_of_near {K : ℕ} (hK : 1 ≤ K) {b : ℕ → ℕ} {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)]
    {ℓ : ∀ m, Rule (Z m)} {P : ∀ m, Measure (Z m)} (prob : ∀ m, IsProbabilityMeasure (P m))
    (size : Tendsto b atTop atTop) (two : ∀ m, 2 ≤ b m)
    (meas : ∀ m, Measurable (lossTable (K := K) (b := b m) (ℓ m)))
    {c : ℕ → ℝ} (hc : ∀ m, -1 < c m) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (reg : ∀ m, Regular K (b m) (ℓ m) (P m))
    (hD : ∀ m, Dn K (b m) (ℓ m) (P m) = 1) (hC : ∀ m, Cn K (b m) (ℓ m) (P m) = c m)
    (err : ∀ m, TVLe ((sampleLaw K (b m) (P m)).map
        fun x => Rhat (lossTable (ℓ m) x) - Rbar (ℓ m) (P m) x)
      (gaussianReal 0 (Real.toNNReal ((1 + c m) * 1 / ((K : ℝ) * b m)))) (ε m))
    (dh : ∀ m (s : ℝ), (sampleLaw K (b m) (P m)).real
      {x | s * 1 < |Dhat (lossTable (ℓ m) x) - 1|} ≤ K * chiTail (b m) s + ε m) :
    InClass K b ℓ P where
  prob := prob
  size := size
  two := two
  meas := meas
  sq m := (reg m).loss
  posD m := by rw [hD]; exact one_pos
  posS m := by rw [hD, hC]; linarith [hc m]
  consistent s hs := by
    have T : Tendsto (fun m => (K : ℝ) * chiTail (b m) s + ε m) atTop (𝓝 0) := by
      simpa using (((chiTail_tendsto hs).comp size).const_mul (K : ℝ)).add hε
    refine squeeze_zero (fun m => measureReal_nonneg) (fun m => ?_) T
    have := dh m s
    rw [hD]; exact this
  normal t := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hε)
    have := prob m
    have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hb' : (0 : ℝ) < b m := by exact_mod_cast (by have := two m; omega : 0 < b m)
    have hv : 0 < (1 + c m) * 1 / ((K : ℝ) * b m) := by
      have : 0 < 1 + c m := by linarith [hc m]
      positivity
    have h := err m (Iic (t * √((1 + c m) * 1 / ((K : ℝ) * b m)))) measurableSet_Iic
    have mE : Measurable fun x : Pt K (b m) → Z m => Rhat (lossTable (ℓ m) x) - Rbar (ℓ m) (P m) x :=
      (measurable_Rhat.comp (meas m)).sub (reg m).target
    rw [map_measureReal_apply mE measurableSet_Iic] at h
    have g := gauss_Iic_scale (v := Real.toNNReal ((1 + c m) * 1 / ((K : ℝ) * b m))) (by simpa using hv) t
    rw [Real.coe_toNNReal _ hv.le] at g
    rw [g] at h
    rw [Real.norm_eq_abs, hD, hC, show (1 : ℝ) + c m = (1 + c m) * 1 by ring]
    exact h

lemma mean_Rbar_zero {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z}
    (hr : ∀ k : Fin K, Integrable (fun x : Pt K b → Z => foldRisk ℓ P x k) (sampleLaw K b P))
    (h : ∀ k : Fin K, ∫ x : Pt K b → Z, foldRisk ℓ P x k ∂sampleLaw K b P = 0) :
    ∫ x : Pt K b → Z, Rbar ℓ P x ∂sampleLaw K b P = 0 := by
  unfold Rbar
  rw [integral_div, integral_finsetSum _ fun k _ => hr k]
  simp [h]

theorem hard_sequences {K : ℕ} (hK : 2 ≤ K) (M : ℕ → ℕ) {cs : ℝ} (h0 : 0 ≤ cs) (h1 : cs < muLim K) :
    ∃ (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m)) (P₀ P₁ : ∀ m, Measure (Z m)),
      InClass K (fun m => m + 2) ℓ P₀ ∧ InClass K (fun m => m + 2) ℓ P₁ ∧
      (∀ m, Dn K (m + 2) (ℓ m) (P₀ m) = 1) ∧ (∀ m, Dn K (m + 2) (ℓ m) (P₁ m) = 1) ∧
      (∀ m, Cn K (m + 2) (ℓ m) (P₀ m) = 0) ∧ (∀ m, Cn K (m + 2) (ℓ m) (P₁ m) = cs) ∧
      (∀ m, ∫ x, Rbar (ℓ m) (P₀ m) x ∂sampleLaw K (m + 2) (P₀ m) = 0) ∧
      (∀ m, ∫ x, Rbar (ℓ m) (P₁ m) x ∂sampleLaw K (m + 2) (P₁ m) = 0) ∧
      ∀ (α : ℝ) (m : ℕ) (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
        ∀ C : Set (((Pt K (m + 2) → ℝ) × ((Fin (M m) → Pt K (m + 2) → ℝ) × 𝒰)) × ℝ), MeasurableSet C →
          1 - α ≤ coverage K (m + 2) (ℓ m) (P₁ m) (extraLaw K (m + 2) (M m) (ℓ m) (P₁ m) ν) C →
          ENNReal.ofReal (priceWidth ((K : ℝ) * (m + 2 : ℕ)) α (1 / ((m : ℝ) + 1)) cs 1)
            ≤ meanWidth K (m + 2) (ℓ m) (P₀ m) (extraLaw K (m + 2) (M m) (ℓ m) (P₀ m) ν) C := by
  have hε : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) / ((M m : ℝ) + 1) := fun m => by positivity
  choose Z mZ ℓ hℓ H using fun m : ℕ =>
    price_of_table_only (K := K) (b := m + 2) hK (by omega) (hε m)
  choose P hP HP using fun m : ℕ => H m 0 cs 1 (by norm_num) le_rfl h0
    (h1.trans_le (muLim_le_mu hK (by omega))) one_pos
  have i0 : (0 : ℝ) ∈ Icc 0 cs := ⟨le_rfl, h0⟩
  have i1 : cs ∈ Icc 0 cs := ⟨h0, le_rfl⟩
  have lim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1) / ((M m : ℝ) + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun m => (hε m).le)
      (fun m => div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (M m)]))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have size : Tendsto (fun m : ℕ => m + 2) atTop atTop := tendsto_add_atTop_nat 2
  have mem : ∀ c ∈ Icc 0 cs, InClass K (fun m => m + 2) ℓ (fun m => P m c 0) := fun c hc => by
    have pr := fun m => hP m c 0
    refine inClass_of_near (by omega) pr size (fun m => by omega) hℓ (c := fun _ => c)
      (fun _ => by linarith [hc.1]) lim (fun m => ((HP m 0).1 c hc).1) (fun m => ((HP m 0).1 c hc).2.1)
      (fun m => by have := ((HP m 0).1 c hc).2.2.1; rwa [mul_one] at this) (fun m => ?_)
      (fun m s => (HP m 0).2.2.2.2.2.2.1 c hc s)
    exact err_near (hℓ m) ((HP m 0).1 c hc).1.target ((HP m 0).2.2.1 c hc)
  refine ⟨Z, mZ, ℓ, fun m => P m 0 0, fun m => P m cs 0, mem 0 i0, mem cs i1,
    fun m => ((HP m 0).1 0 i0).2.1, fun m => ((HP m 0).1 cs i1).2.1,
    fun m => by have := ((HP m 0).1 0 i0).2.2.1; rwa [zero_mul] at this,
    fun m => by have := ((HP m 0).1 cs i1).2.2.1; rwa [mul_one] at this,
    fun m => mean_Rbar_zero ((HP m 0).1 0 i0).1.risk ((HP m 0).1 0 i0).2.2.2,
    fun m => mean_Rbar_zero ((HP m 0).1 cs i1).1.risk ((HP m 0).1 cs i1).2.2.2, ?_⟩
  intro α m 𝒰 m𝒰 ν hν C hC hcov
  have p0 := hP m 0 0
  have p1 := hP m cs 0
  have hM : (0 : ℝ) < (M m : ℝ) + 1 := by positivity
  exact extra_tables (hℓ m) ((HP m 0).1 cs i1).1.target (M m) (hε m)
    (mul_div_cancel₀ (1 / ((m : ℝ) + 1)) hM.ne').le ((HP m 0).2.1 cs i1 0 i0)
    (fun α' 𝒰' m' ν' hν' C' hC' hcov' => (HP m 0).2.2.2.2.1 α' 𝒰' m' ν' hν' C' hC' hcov' 0 i0) α 𝒰 m𝒰 ν hν C hC hcov

theorem hard_pair {K : ℕ} (hK : 2 ≤ K) (M : ℕ → ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ}
    (hlt : lam < √(1 + muLim K)) :
    ∃ (η : ℝ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m)) (P₀ P₁ : ∀ m, Measure (Z m)),
      0 < η ∧ InClass K (fun m => m + 2) ℓ P₀ ∧ InClass K (fun m => m + 2) ℓ P₁ ∧
      (∀ m, Dn K (m + 2) (ℓ m) (P₀ m) = 1) ∧ (∀ m, Dn K (m + 2) (ℓ m) (P₁ m) = 1) ∧
      (∀ m, Cn K (m + 2) (ℓ m) (P₀ m) = 0) ∧
      (∀ m, ∫ x, Rbar (ℓ m) (P₀ m) x ∂sampleLaw K (m + 2) (P₀ m) = 0) ∧
      (∀ m, ∫ x, Rbar (ℓ m) (P₁ m) x ∂sampleLaw K (m + 2) (P₁ m) = 0) ∧
      ∀ (𝒰 : ℕ → Type) (_ : ∀ m, MeasurableSpace (𝒰 m)) (ν : ∀ m, Measure (𝒰 m)),
        (∀ m, IsProbabilityMeasure (ν m)) →
        ∀ C : ∀ m, Set (((Pt K (m + 2) → ℝ) × ((Fin (M m) → Pt K (m + 2) → ℝ) × 𝒰 m)) × ℝ),
          (∀ m, MeasurableSet (C m)) →
          (∀ᶠ m in atTop, 1 - α - η
            ≤ coverage K (m + 2) (ℓ m) (P₁ m) (extraLaw K (m + 2) (M m) (ℓ m) (P₁ m) (ν m)) (C m)) →
          ¬ ∀ᶠ m in atTop, meanWidth K (m + 2) (ℓ m) (P₀ m) (extraLaw K (m + 2) (M m) (ℓ m) (P₀ m) (ν m)) (C m)
            ≤ ENNReal.ofReal ((lam + η) * plainWidth ((K : ℝ) * (m + 2 : ℕ)) α 1) := by
  have hμ := muLim_pos hK
  set Λ := √(1 + muLim K) with hΛ
  have hΛ0 : 0 < Λ := Real.sqrt_pos.2 (by linarith)
  set g := min ((Λ - lam) / 3) (Λ / 2) with hg
  have hg0 : 0 < g := lt_min (by linarith) (by linarith)
  have hg1 : g ≤ (Λ - lam) / 3 := min_le_left _ _
  have hg2 : g ≤ Λ / 2 := min_le_right _ _
  obtain ⟨ε, cs, hε, hε1, hcs₀, hcs, hratio⟩ := ratio_approach hμ hα hα1 hg0
  obtain ⟨Z, mZ, ℓ, P₀, P₁, c0, c1, d0, d1, e0, -, t0, t1, W⟩ := hard_sequences hK M hcs₀ hcs
  refine ⟨min ε g, Z, mZ, ℓ, P₀, P₁, lt_min hε hg0, c0, c1, d0, d1, e0, t0, t1, ?_⟩
  intro 𝒰 m𝒰 ν hν C hC ev1 ev2
  have ev3 : ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) < ε / 2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, a1, a2, a3⟩ := (ev1.and (ev2.and ev3)).exists
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hn : (0 : ℝ) < (K : ℝ) * (m + 2 : ℕ) := by positivity
  have hm : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have low := W (α + ε) m (𝒰 m) (m𝒰 m) (ν m) (hν m) (C m) (hC m)
    (by have := min_le_left ε g; linarith)
  have up := low.trans a2
  have hW := plainWidth_pos (α := α) hn one_pos hα hα1
  have h2 := hratio _ 1 hn one_pos
  have h3 : priceWidth ((K : ℝ) * (m + 2 : ℕ)) α ε cs 1
      ≤ priceWidth ((K : ℝ) * (m + 2 : ℕ)) (α + ε) (1 / ((m : ℝ) + 1)) cs 1 := by
    unfold priceWidth
    have hq : zq (α / 2 + ε) ≤ zq ((α + ε) / 2 + 1 / ((m : ℝ) + 1)) :=
      (zq_strictAnti (by linarith) (by linarith : (α + ε) / 2 + 1 / ((m : ℝ) + 1) < α / 2 + ε)
        (by linarith)).le
    gcongr
  have h4 := h2.trans h3
  have h5 : 0 < (Λ - g) * plainWidth ((K : ℝ) * (m + 2 : ℕ)) α 1 := mul_pos (by linarith) hW
  rcases ENNReal.ofReal_le_ofReal_iff'.1 up with h6 | h6
  · have h7 := le_of_mul_le_mul_right (h4.trans h6) hW
    have := min_le_right ε g
    linarith
  · linarith

theorem cost_lower {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (M : TableOnly K) {lam : ℝ}
    (hV : M.Valid α) (hC : M.CostLeEasy α lam) : √(1 + muLim K) ≤ lam := by
  by_contra hlt
  obtain ⟨η, Z, mZ, ℓ, P₀, P₁, hη, c0, c1, d0, -, e0, -, -, W⟩ :=
    hard_pair hK (fun _ => 0) hα hα1 (not_le.1 hlt)
  refine W (fun m => M.seed (m + 2)) (fun m => M.mSeed _) (fun m => M.law (m + 2)) (fun m => M.probLaw _)
    (fun m => ignoreExtra 0 (M.region (m + 2))) (fun m => measurableSet_ignoreExtra 0 (M.meas _)) ?_ ?_
  · filter_upwards [hV _ Z mZ ℓ P₁ c1 η hη] with m hm
    have := c1.prob m
    rwa [coverage_ignoreExtra (c1.meas m) 0 (P₁ m) (measurable_Rbar_gen (by omega) (c1.meas m)) _ (M.meas _)]
  · filter_upwards [hC _ Z mZ ℓ P₀ c0 e0 η hη] with m hm
    have := c0.prob m
    rw [d0] at hm
    rwa [meanWidth_ignoreExtra (c0.meas m) 0 (P₀ m) _ (M.meas _)]

theorem price_exact {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ((widened K α).Valid α ∧ (widened K α).CostLe α √(1 + muLim K)) ∧
    ∀ (M : TableOnly K) (lam : ℝ), M.Valid α → M.CostLeEasy α lam → √(1 + muLim K) ≤ lam :=
  ⟨⟨widened_valid hK hα hα1, widened_cost hK hα hα1⟩, fun M _ hV hC => cost_lower hK hα hα1 M hV hC⟩

theorem price_isLeast {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {lam : ℝ | ∃ M : TableOnly K, M.Valid α ∧ M.CostLe α lam} √(1 + muLim K) ∧
    IsLeast {lam : ℝ | ∃ M : TableOnly K, M.Valid α ∧ M.CostLeEasy α lam} √(1 + muLim K) := by
  have h := price_exact hK hα hα1
  exact ⟨⟨⟨_, h.1.1, h.1.2⟩, fun lam ⟨M, hV, hC⟩ => h.2 M lam hV hC.easy⟩,
    ⟨⟨_, h.1.1, h.1.2.easy⟩, fun lam ⟨M, hV, hC⟩ => h.2 M lam hV hC⟩⟩

end PriceOfTable
