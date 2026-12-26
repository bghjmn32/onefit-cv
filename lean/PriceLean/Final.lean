import PriceLean.Moments
import PriceLean.Cover
import PriceLean.Dhat
import PriceLean.Pivot
import PriceLean.Member
import PriceLean.MuLimit
/-! # The price of reading only the loss table -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

/-- Regularity of the member populations: no integral takes the conventional value `0` of a
non-integrable function. -/
structure Regular {Z : Type*} [MeasurableSpace Z] (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) : Prop where
  /-- the loss at a new point is integrable, so the fold risk is a genuine expectation -/
  newLoss : ∀ (x : Pt K b → Z) (k : Fin K), Integrable (fun z => ℓ (trainSet x k) z) P
  /-- every entry of the loss table is square integrable -/
  loss : ∀ p : Pt K b, MemLp (fun x => lossTable ℓ x p) 2 (sampleLaw K b P)
  /-- the centred losses are square integrable, so `D_n` and `C_n` are genuine second moments -/
  resid : ∀ p : Pt K b, MemLp (fun x => resid ℓ P x p) 2 (sampleLaw K b P)
  /-- the fold risks are integrable -/
  risk : ∀ k : Fin K, Integrable (fun x => foldRisk ℓ P x k) (sampleLaw K b P)
  /-- the target is a measurable function of the sample -/
  target : Measurable (Rbar (K := K) (b := b) ℓ P)

/-- Number of identifiers, `N = n + ⌈2n²/ε⌉`. -/
noncomputable def idCount (K b : ℕ) (ε : ℝ) : ℕ := K * b + ⌈2 * ((K * b : ℕ) : ℝ) ^ 2 / ε⌉₊

lemma idCount_near {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ((K * b : ℕ) : ℝ) ^ 2 / (idCount K b ε : ℕ) ≤ ε / 2 := by
  have hn : 0 < K * b := Nat.mul_pos (by omega) hb
  have h1 : 2 * ((K * b : ℕ) : ℝ) ^ 2 / ε ≤ (idCount K b ε : ℕ) := by
    refine (Nat.le_ceil _).trans ?_
    unfold idCount; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (K * b), show
      (0 : ℝ) ≤ (K : ℝ) * b by positivity]
  have hN : (0 : ℝ) < (idCount K b ε : ℕ) := by
    have : 0 < idCount K b ε := by unfold idCount; omega
    exact_mod_cast this
  rw [div_le_iff₀ hN]
  rw [div_le_iff₀ hε] at h1
  linarith

/-- The price of reading only the loss table, pointwise and for every finite `n = Kb`. For all `K
≥ 2`, `b ≥ 1`, `ε > 0` there is a public deterministic learning rule `ℓ`, invariant under
permutations of the training sample, such that for all `-1 < c₀ ≤ 0 ≤ c* < μ_{K,b}` and `D > 0`
there is a family of populations `P c θ` (with `c = 0` in the family) with the following
properties. (1) For every member `c ∈ [c₀, c*]`: `D_n = D`, `C_n = cD`, and every fold risk has
mean `θ`, exactly. (2) For the same `θ`, the whole loss tables of any two members are within `ε`
in total variation. (3) The law of (deviations of the table, `R̂ - R̄`) is within `ε` of the
product of the law of the deviations and `N(0,(1+c)D/n)`. (4) For the hard member `c*`, the law
of (table, target) is within `ε` of the law with the same table and target `R̂` plus an
independent `N(0,(1+c*)D/n)`. (5) The price: every measurable confidence set that reads only the
loss table (possibly with an independent seed, not necessarily an interval) and has coverage at
least `1-α` on the single population `P c* θ` has expected width at least `2 z_{α/2+ε}
√((1+c*)D/n)` on every member with the same `θ`. (6) Sharpness: the interval `R̂ ±
z_{α/2}√((1+c*)D/n)` reads only the table, has coverage at least `1-α-ε` on every member and
width exactly `2 z_{α/2}√((1+c*)D/n)`. (7) On every member `P(|D̂ - D| > sD) ≤ K·chiTail b s +
ε`, where `chiTail b s` tends to 0 as `b → ∞` (`chiTail_tendsto`). (8) The exact coverage of the
textbook interval `R̂ ± t√(D̂/n)` on every member, up to `ε`, for every `t`. -/
theorem price_of_table_only {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z),
      Measurable (lossTable (K := K) (b := b) ℓ) ∧
      ∀ c₀ cs D : ℝ, -1 < c₀ → c₀ ≤ 0 → 0 ≤ cs → cs < mu K b → 0 < D →
      ∃ P : ℝ → ℝ → Measure Z, (∀ c θ, IsProbabilityMeasure (P c θ)) ∧
        ∀ θ : ℝ,
          (∀ c ∈ Icc c₀ cs, Regular K b ℓ (P c θ) ∧ Dn K b ℓ (P c θ) = D ∧ Cn K b ℓ (P c θ) = c * D ∧
            ∀ k, ∫ x, foldRisk ℓ (P c θ) x k ∂sampleLaw K b (P c θ) = θ) ∧
          (∀ c ∈ Icc c₀ cs, ∀ c' ∈ Icc c₀ cs,
            TVLe (tableLaw K b ℓ (P c θ)) (tableLaw K b ℓ (P c' θ)) ε) ∧
          (∀ c ∈ Icc c₀ cs, TVLe (devErrLaw K b ℓ (P c θ))
            (((tableLaw K b ℓ (P c θ)).map dev).prod
              (gaussianReal 0 (Real.toNNReal ((1 + c) * D / ((K : ℝ) * b))))) ε) ∧
          TVLe (jointLaw K b ℓ (P cs θ)) (gaussTarget (tableLaw K b ℓ (P cs θ)) Rhat
            (Real.toNNReal ((1 + cs) * D / ((K : ℝ) * b)))) ε ∧
          (∀ (α : ℝ) (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
            ∀ C : Set (((Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C →
              1 - α ≤ coverage K b ℓ (P cs θ) ν C → ∀ c ∈ Icc c₀ cs,
                ENNReal.ofReal (priceWidth ((K : ℝ) * b) α ε cs D) ≤ meanWidth K b ℓ (P c θ) ν C) ∧
          (∀ α : ℝ, 0 < α → α < 1 → ∀ c ∈ Icc c₀ cs,
            1 - α - ε ≤ (sampleLaw K b (P c θ)).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ (P c θ) x|
              ≤ zq (α / 2) * √((1 + cs) * D / ((K : ℝ) * b))}) ∧
          (∀ c ∈ Icc c₀ cs, ∀ s : ℝ, (sampleLaw K b (P c θ)).real
            {x | s * D < |Dhat (lossTable ℓ x) - D|} ≤ K * chiTail b s + ε) ∧
          (∀ c ∈ Icc c₀ cs, ∀ t : ℝ, |(sampleLaw K b (P c θ)).real
            {x | |Rhat (lossTable ℓ x) - Rbar ℓ (P c θ) x| ≤ t * √(Dhat (lossTable ℓ x) / ((K : ℝ) * b))}
              - tCover K b (t / √(1 + c))| ≤ ε) := by
  set N := idCount K b ε with hN
  have hn : 0 < K * b := Nat.mul_pos (by omega) hb
  have hNn : K * b ≤ N := by rw [hN]; unfold idCount; omega
  have : NeZero N := ⟨by omega⟩
  have hnear : ((K * b : ℕ) : ℝ) ^ 2 / N ≤ ε / 2 := idCount_near hK hb hε
  refine ⟨Pnt N, inferInstance, hashRule K N, measurable_lossTable, ?_⟩
  intro c₀ cs D h₀ hc₀ hcs₀ hcs hD
  refine ⟨fun c θ => pop N (member K b c₀ cs D c θ), fun c θ => inferInstance, fun θ => ?_⟩
  have g₀ := good_baseDisc (K := K) (b := b) hNn
  set δ₀ := baseDisc (K := K) (b := b) hNn
  have cal : ∀ c ∈ Icc c₀ cs, Calib K b (member K b c₀ cs D c θ) D c (shiftB cs c)
      (shiftA K b c₀ cs) := fun c hc => calib_member hK hb h₀ hcs₀ hcs hD hc.1 hc.2
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn' : (0 : ℝ) < (K : ℝ) * b := by positivity
  have pT : ∀ c, IsProbabilityMeasure (tableLaw K b (hashRule K N) (pop N (member K b c₀ cs D c θ))) :=
    fun c => (Measure.isProbabilityMeasure_map_iff measurable_lossTable.aemeasurable).2 inferInstance
  have near : ∀ c ∈ Icc c₀ cs, ∀ c' ∈ Icc c₀ cs,
      TVLe (tableLaw K b (hashRule K N) (pop N (member K b c₀ cs D c θ)))
        (condTable (member K b c₀ cs D c' θ) δ₀) (ε / 2) := fun c hc c' hc' => by
    have h := table_near hK hb (cal c hc) g₀
    rw [condTable_same hK hb g₀ g₀ (cal c hc) (cal c' hc') rfl
      ((shiftB_sum cs c).trans (shiftB_sum cs c').symm)] at h
    exact h.mono hnear
  have tables : ∀ c ∈ Icc c₀ cs, ∀ c' ∈ Icc c₀ cs,
      TVLe (tableLaw K b (hashRule K N) (pop N (member K b c₀ cs D c θ)))
        (tableLaw K b (hashRule K N) (pop N (member K b c₀ cs D c' θ))) ε := fun c hc c' hc' => by
    have h := (near c hc c' hc').trans (near c' hc' c' hc').symm
    rwa [add_halves] at h
  have hcsI : cs ∈ Icc c₀ cs := ⟨hc₀.trans hcs₀, le_rfl⟩
  have joint : TVLe (jointLaw K b (hashRule K N) (pop N (member K b c₀ cs D cs θ)))
      (gaussTarget (tableLaw K b (hashRule K N) (pop N (member K b c₀ cs D cs θ))) Rhat
        (Real.toNNReal ((1 + cs) * D / ((K : ℝ) * b)))) ε := by
    have h1 := (joint_near hK hb (cal cs hcsI) (shiftB_hard cs) g₀).mono hnear
    have h2 := (near cs hcsI cs hcsI).symm.gaussTarget (measurable_Rhat (K := K) (b := b))
      (Real.toNNReal ((1 + cs) * D / ((K : ℝ) * b)))
    have h3 := h1.trans h2
    rwa [add_halves] at h3
  have errs : ∀ c ∈ Icc c₀ cs, TVLe (devErrLaw K b (hashRule K N) (pop N (member K b c₀ cs D c θ)))
      (((tableLaw K b (hashRule K N) (pop N (member K b c₀ cs D c θ))).map dev).prod
        (gaussianReal 0 (Real.toNNReal ((1 + c) * D / ((K : ℝ) * b))))) ε := fun c hc => by
    have h1 := (dev_near hK hb (cal c hc) g₀).mono hnear
    have h2 := ((near c hc c hc).map measurable_dev).symm
    have p1 : IsProbabilityMeasure ((condTable (member K b c₀ cs D c θ) δ₀).map dev) :=
      (Measure.isProbabilityMeasure_map_iff measurable_dev.aemeasurable).2 inferInstance
    have p2 : IsProbabilityMeasure ((tableLaw K b (hashRule K N)
        (pop N (member K b c₀ cs D c θ))).map dev) :=
      (Measure.isProbabilityMeasure_map_iff measurable_dev.aemeasurable).2 (pT c)
    have h3 := h1.trans (h2.prod_right (gaussianReal 0 (Real.toNNReal ((1 + c) * D / ((K : ℝ) * b)))))
    rwa [add_halves] at h3
  refine ⟨fun c hc => ⟨⟨fun x k => integrable_newLoss hb _ x k, fun p => memLp_lossTable _ p, fun p => memLp_resid hK hb (cal c hc) p,
    fun k => (mean_foldRisk hb _ k).1, measurable_Rbar hb _⟩, Dn_eq hK hb (cal c hc),
    Cn_eq hK hb (cal c hc), fun k => (mean_foldRisk hb _ k).2⟩, tables, errs, joint, ?_, ?_,
    fun c hc s => (Dhat_near hK hb (cal c hc) hD g₀ s).trans (by linarith),
    fun c hc t => (usual_near hK hb (cal c hc) hD (by linarith [hc.1]) g₀ t).trans (by linarith)⟩
  · intro α 𝒰 _ ν _ C hC hcov c hc
    exact corollary2_width (hashRule K N) _ _ measurable_lossTable (measurable_Rbar hb _)
      (by linarith) hD hn' (tables cs hcsI c hc) joint ν hC hcov
  · intro α hα hα1 c hc
    have h1c : 0 < 1 + c := by linarith [hc.1]
    have hvpos : 0 < (1 + c) * D / ((K : ℝ) * b) := by positivity
    have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
    refine cover_of_err_near measurable_lossTable (measurable_Rbar hb _)
      (v := Real.toNNReal ((1 + c) * D / ((K : ℝ) * b))) (by simpa using hvpos) hα hα1 ?_
      (err_near measurable_lossTable (measurable_Rbar hb _) (errs c hc))
    rw [Real.coe_toNNReal _ hvpos.le, mul_comm]
    have : √((1 + c) * D / ((K : ℝ) * b)) ≤ √((1 + cs) * D / ((K : ℝ) * b)) := by
      apply Real.sqrt_le_sqrt; have := hc.2; gcongr
    exact mul_le_mul_of_nonneg_left this hz.le

theorem price_constant {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z), Measurable (lossTable (K := K) (b := b) ℓ) ∧ ∀ D : ℝ, 0 < D →
      ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        Regular K b ℓ P₀ ∧ Regular K b ℓ P₁ ∧
        Dn K b ℓ P₀ = D ∧ Dn K b ℓ P₁ = D ∧ Cn K b ℓ P₀ = 0 ∧
        TVLe (tableLaw K b ℓ P₀) (tableLaw K b ℓ P₁) η ∧
        1 - α - η ≤ (sampleLaw K b P₀).real
          {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x| ≤ plainWidth ((K : ℝ) * b) α D / 2} ∧
        ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
          ∀ C : Set (((Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage K b ℓ P₁ ν C →
            ENNReal.ofReal ((√(1 + mu K b) - η) * plainWidth ((K : ℝ) * b) α D)
              ≤ meanWidth K b ℓ P₀ ν C := by
  obtain ⟨ε, cs, hε, hε1, hcs₀, hcs, hratio⟩ := price_ratio_approach hK hb hα hα1 hη
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := price_of_table_only hK hb (lt_min hε hη)
  refine ⟨Z, mZ, ℓ, hℓ, fun D hD => ?_⟩
  obtain ⟨P, hP, HP⟩ := H 0 cs D (by norm_num) le_rfl hcs₀ hcs hD
  obtain ⟨h1, h2, h3, -, h5, -⟩ := HP 0
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn' : (0 : ℝ) < (K : ℝ) * b := by positivity
  have i0 : (0 : ℝ) ∈ Icc 0 cs := ⟨le_rfl, hcs₀⟩
  have i1 : cs ∈ Icc 0 cs := ⟨hcs₀, le_rfl⟩
  have := hP 0 0
  have := hP cs 0
  obtain ⟨r0, d0, c0, -⟩ := h1 0 i0
  obtain ⟨r1, d1, -, -⟩ := h1 cs i1
  refine ⟨P 0 0, P cs 0, inferInstance, inferInstance, r0, r1, d0, d1, by rw [c0, zero_mul],
    (h2 0 i0 cs i1).mono (min_le_right _ _), ?_, fun 𝒰 m𝒰 ν hν C hC hcov => ?_⟩
  ·
    have hvpos : 0 < (1 + 0) * D / ((K : ℝ) * b) := by rw [add_zero, one_mul]; positivity
    have h := cover_of_err_near hℓ r0.target (v := Real.toNNReal ((1 + 0) * D / ((K : ℝ) * b)))
      (by simpa using hvpos) hα hα1 (w := plainWidth ((K : ℝ) * b) α D / 2)
      (le_of_eq (by
        rw [Real.coe_toNNReal _ hvpos.le]; unfold plainWidth
        rw [show (1 + 0) * D = D by ring]; ring))
      (err_near hℓ r0.target (h3 0 i0))
    linarith [min_le_right ε η]
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h5 α 𝒰 m𝒰 ν hν C hC hcov 0 i0)
    refine (hratio _ D hn' hD).trans ?_
    unfold priceWidth
    have hq : zq (α / 2 + ε) ≤ zq (α / 2 + min ε η) := by
      rcases (min_le_left ε η).eq_or_lt with h | h
      · rw [h]
      · have hpos : 0 < min ε η := lt_min hε hη
        exact (zq_strictAnti (by linarith) (by linarith : α / 2 + min ε η < α / 2 + ε)
          (by linarith)).le
    gcongr

theorem five_fold_price {b : ℕ} (hb : 1 ≤ b) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z), Measurable (lossTable (K := 5) (b := b) ℓ) ∧ ∀ D : ℝ, 0 < D →
      ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        Regular 5 b ℓ P₀ ∧ Regular 5 b ℓ P₁ ∧
        Dn 5 b ℓ P₀ = D ∧ Dn 5 b ℓ P₁ = D ∧ Cn 5 b ℓ P₀ = 0 ∧
        TVLe (tableLaw 5 b ℓ P₀) (tableLaw 5 b ℓ P₁) η ∧
        1 - α - η ≤ (sampleLaw 5 b P₀).real
          {x | |Rhat (lossTable ℓ x) - Rbar ℓ P₀ x| ≤ plainWidth (5 * b) α D / 2} ∧
        ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
          ∀ C : Set (((Pt 5 b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage 5 b ℓ P₁ ν C →
            ENNReal.ofReal (1.639 * plainWidth (5 * b) α D) ≤ meanWidth 5 b ℓ P₀ ν C := by
  have h1 : (1.639 : ℝ) < √(1 + mu 5 b) := sqrt_muLim_five.trans_le
    (Real.sqrt_le_sqrt (by linarith [muLim_le_mu (K := 5) (by norm_num) hb]))
  have hη' : 0 < min η (√(1 + mu 5 b) - 1.639) := lt_min hη (by linarith)
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := price_constant (K := 5) (by norm_num) hb hα hα1 hη'
  refine ⟨Z, mZ, ℓ, hℓ, fun D hD => ?_⟩
  obtain ⟨P₀, P₁, p0, p1, r0, r1, d0, d1, c0, hT, hcov, hw⟩ := H D hD
  have e : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [e] at hcov hw
  refine ⟨P₀, P₁, p0, p1, r0, r1, d0, d1, c0, hT.mono (min_le_left _ _), ?_, fun 𝒰 m𝒰 ν hν C hC hC1 => ?_⟩
  · linarith [min_le_left η (√(1 + mu 5 b) - 1.639)]
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hw 𝒰 m𝒰 ν hν C hC hC1)
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have := plainWidth_pos (n := 5 * (b : ℝ)) (by positivity) hD hα hα1
    refine mul_le_mul_of_nonneg_right ?_ this.le
    linarith [min_le_right η (√(1 + mu 5 b) - 1.639)]

theorem cov_not_estimable {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z), Measurable (lossTable (K := K) (b := b) ℓ) ∧ ∀ D : ℝ, 0 < D →
      ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        Regular K b ℓ P₀ ∧ Regular K b ℓ P₁ ∧ Dn K b ℓ P₀ = D ∧ Dn K b ℓ P₁ = D ∧
        TVLe (tableLaw K b ℓ P₀) (tableLaw K b ℓ P₁) ε ∧
        Cn K b ℓ P₀ + (1 + mu K b - δ) * D ≤ Cn K b ℓ P₁ ∧
        ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
          ∀ est : (Pt K b → ℝ) × 𝒰 → ℝ, Measurable est →
            (1 - ε) / 2 ≤ ((sampleLaw K b P₀).prod ν).real
              {q | (1 + mu K b - δ) * D / 2 ≤ |est (lossTable ℓ q.1, q.2) - Cn K b ℓ P₀|} ∨
            (1 - ε) / 2 ≤ ((sampleLaw K b P₁).prod ν).real
              {q | (1 + mu K b - δ) * D / 2 ≤ |est (lossTable ℓ q.1, q.2) - Cn K b ℓ P₁|} := by
  have hμ := mu_pos hK hb
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := price_of_table_only hK hb hε
  refine ⟨Z, mZ, ℓ, hℓ, fun D hD => ?_⟩
  set c₀ : ℝ := -1 + min (δ / 2) 1 with hc₀
  set cs : ℝ := max 0 (mu K b - δ / 2) with hcs
  have a1 : -1 < c₀ := by have : 0 < min (δ / 2) 1 := lt_min (by linarith) one_pos
                          linarith
  have a2 : c₀ ≤ 0 := by have := min_le_right (δ / 2) 1; linarith
  have a3 : 0 ≤ cs := le_max_left _ _
  have a4 : cs < mu K b := max_lt hμ (by linarith)
  have a5 : 1 + mu K b - δ ≤ cs - c₀ := by
    have := le_max_right 0 (mu K b - δ / 2)
    have := min_le_left (δ / 2) 1
    linarith
  obtain ⟨P, hP, HP⟩ := H c₀ cs D a1 a2 a3 a4 hD
  obtain ⟨h1, h2, -⟩ := HP 0
  have i0 : c₀ ∈ Icc c₀ cs := ⟨le_rfl, a2.trans a3⟩
  have i1 : cs ∈ Icc c₀ cs := ⟨a2.trans a3, le_rfl⟩
  have := hP c₀ 0
  have := hP cs 0
  obtain ⟨r0, d0, e0, -⟩ := h1 c₀ i0
  obtain ⟨r1, d1, e1, -⟩ := h1 cs i1
  have gap : Cn K b ℓ (P c₀ 0) + (1 + mu K b - δ) * D ≤ Cn K b ℓ (P cs 0) := by
    rw [e0, e1]; nlinarith
  refine ⟨P c₀ 0, P cs 0, inferInstance, inferInstance, r0, r1, d0, d1, h2 c₀ i0 cs i1, gap,
    fun 𝒰 m𝒰 ν hν est hest => ?_⟩
  exact two_point_floor hℓ (h2 c₀ i0 cs i1) ν hest (by linarith)

end PriceOfTable
