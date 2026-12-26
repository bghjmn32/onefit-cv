import PriceLean.Final
/-! # Additional loss tables do not help -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

theorem TVLe.prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (h : TVLe P Q ε) (γ : Measure β)
    [IsProbabilityMeasure γ] : TVLe (γ.prod P) (γ.prod Q) ε := by
  have := (h.prod_right γ).map measurable_swap
  rwa [Measure.prod_swap, Measure.prod_swap] at this

theorem TVLe.prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {P Q : Measure α} {A B : Measure β}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    {ε δ : ℝ} (h : TVLe P Q ε) (h' : TVLe A B δ) : TVLe (P.prod A) (Q.prod B) (ε + δ) :=
  (h.prod_right A).trans (h'.prod_left Q)

theorem TVLe.pi_fin {α : Type*} [MeasurableSpace α] {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ε : ℝ} (h : TVLe P Q ε) (M : ℕ) :
    TVLe (Measure.pi fun _ : Fin M => P) (Measure.pi fun _ : Fin M => Q) (M * ε) := by
  induction M with
  | zero =>
    have e : (Measure.pi fun _ : Fin 0 => P) = Measure.pi fun _ : Fin 0 => Q := by
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [e]; exact TVLe.refl _ (by simp)
  | succ M ih =>
    have e : ∀ (R : Measure α) [IsProbabilityMeasure R], (Measure.pi fun _ : Fin (M + 1) => R)
        = (R.prod (Measure.pi fun _ : Fin M => R)).map (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm :=
      fun R _ => ((measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => R) 0).symm _).map_eq.symm
    rw [e P, e Q]
    refine ((h.prod ih).map (MeasurableEquiv.measurable _)).mono (le_of_eq ?_)
    push_cast; ring

section Extra
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- Law of `M` additional independent loss tables (same population, same rule, independent data)
together with an independent seed `u ~ ν`. -/
noncomputable def extraLaw (K b M : ℕ) (ℓ : Rule Z) (P : Measure Z) (ν : Measure 𝒰) :
    Measure ((Fin M → Pt K b → ℝ) × 𝒰) := (Measure.pi fun _ : Fin M => tableLaw K b ℓ P).prod ν

variable {ℓ : Rule Z}

lemma isProb_tableLaw (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (P : Measure Z)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (tableLaw K b ℓ P) :=
  (Measure.isProbabilityMeasure_map_iff hℓ.aemeasurable).2 inferInstance

lemma isProb_extraLaw (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (M : ℕ) (P : Measure Z)
    [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (extraLaw K b M ℓ P ν) := by
  have := isProb_tableLaw hℓ P
  unfold extraLaw; infer_instance

lemma extraLaw_near {P Q : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) {ε : ℝ}
    (h : TVLe (tableLaw K b ℓ P) (tableLaw K b ℓ Q) ε) (M : ℕ) (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    TVLe (extraLaw K b M ℓ P ν) (extraLaw K b M ℓ Q ν) (M * ε) := by
  have := isProb_tableLaw hℓ P
  have := isProb_tableLaw hℓ Q
  exact (h.pi_fin M).prod_right ν

theorem extra_tables {P₀ P₁ : Measure Z} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (hR : Measurable (Rbar (K := K) (b := b) ℓ P₁))
    {n cs D ε' ε : ℝ} (M : ℕ) (hε' : 0 < ε') (hM : ((M : ℝ) + 1) * ε' ≤ ε)
    (hT : TVLe (tableLaw K b ℓ P₁) (tableLaw K b ℓ P₀) ε')
    (W : ∀ (α : ℝ) (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
      ∀ C : Set (((Pt K b → ℝ) × 𝒰) × ℝ), MeasurableSet C → 1 - α ≤ coverage K b ℓ P₁ ν C →
        ENNReal.ofReal (priceWidth n α ε' cs D) ≤ meanWidth K b ℓ P₀ ν C)
    (α : ℝ) (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (_ : IsProbabilityMeasure ν)
    (C : Set (((Pt K b → ℝ) × ((Fin M → Pt K b → ℝ) × 𝒰)) × ℝ)) (hC : MeasurableSet C)
    (hcov : 1 - α ≤ coverage K b ℓ P₁ (extraLaw K b M ℓ P₁ ν) C) :
    ENNReal.ofReal (priceWidth n α ε cs D) ≤ meanWidth K b ℓ P₀ (extraLaw K b M ℓ P₀ ν) C := by
  have p0 := isProb_extraLaw hℓ M P₀ ν
  have p1 := isProb_extraLaw hℓ M P₁ ν
  have hM0 : (0 : ℝ) ≤ M * ε' := by positivity
  have mS : MeasurableSet {q : (Pt K b → Z) × ((Fin M → Pt K b → ℝ) × 𝒰) | ((lossTable ℓ q.1, q.2), Rbar ℓ P₁ q.1) ∈ C} := by
    have : Measurable fun q : (Pt K b → Z) × ((Fin M → Pt K b → ℝ) × 𝒰) =>
        ((lossTable ℓ q.1, q.2), Rbar ℓ P₁ q.1) :=
      ((hℓ.comp measurable_fst).prodMk measurable_snd).prodMk (hR.comp measurable_fst)
    exact this hC
  have h1 := (abs_le.1 ((extraLaw_near hℓ hT M ν).prod_left (sampleLaw K b P₁) _ mS)).2
  have h2 : 1 - (α + M * ε') ≤ coverage K b ℓ P₁ (extraLaw K b M ℓ P₀ ν) C := by
    unfold coverage at hcov ⊢; linarith
  have h3 := W (α + M * ε') _ _ (extraLaw K b M ℓ P₀ ν) p0 C hC h2
  refine le_trans ?_ h3
  rcases le_or_gt (zq (α / 2 + ε)) 0 with hz | hz
  · refine le_of_eq_of_le (ENNReal.ofReal_of_nonpos ?_) zero_le
    unfold priceWidth
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  · refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨a1, a2⟩ := zq_pos_iff.1 hz
    have hle1 : coverage K b ℓ P₁ (extraLaw K b M ℓ P₀ ν) C ≤ 1 := by unfold coverage; exact measureReal_le_one
    have hq0 : 0 < (α + M * ε') / 2 + ε' := by linarith
    have hq : (α + M * ε') / 2 + ε' ≤ α / 2 + ε := by linarith
    have hzz : zq (α / 2 + ε) ≤ zq ((α + M * ε') / 2 + ε') := by
      rcases hq.eq_or_lt with h | h
      · rw [h]
      · exact (zq_strictAnti hq0 h (by linarith)).le
    unfold priceWidth
    gcongr

/-- A confidence set that reads only the present loss table, viewed as one that holds `M`
additional tables and ignores them. -/
def ignoreExtra (M : ℕ) (C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)) :
    Set (((Pt K b → ℝ) × ((Fin M → Pt K b → ℝ) × 𝒰)) × ℝ) := {y | ((y.1.1, y.1.2.2), y.2) ∈ C}

lemma measurableSet_ignoreExtra (M : ℕ) {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    MeasurableSet (ignoreExtra M C) := by
  have : Measurable fun y : ((Pt K b → ℝ) × ((Fin M → Pt K b → ℝ) × 𝒰)) × ℝ => ((y.1.1, y.1.2.2), y.2) := by
    fun_prop
  exact this hC

lemma drop_extra (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (M : ℕ) (P : Measure Z)
    [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    ((sampleLaw K b P).prod (extraLaw K b M ℓ P ν)).map (fun q => (q.1, q.2.2)) = (sampleLaw K b P).prod ν := by
  have := isProb_tableLaw hℓ P
  have := isProb_extraLaw hℓ M P ν
  have e : (extraLaw K b M ℓ P ν).map Prod.snd = ν := by
    unfold extraLaw; rw [Measure.map_snd_prod]; simp
  have h := Measure.map_prod_map (sampleLaw K b P) (extraLaw K b M ℓ P ν) measurable_id measurable_snd
  rw [Measure.map_id, e] at h
  exact h.symm

lemma coverage_ignoreExtra (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (M : ℕ) (P : Measure Z)
    [IsProbabilityMeasure P] (hR : Measurable (Rbar (K := K) (b := b) ℓ P)) (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    coverage K b ℓ P (extraLaw K b M ℓ P ν) (ignoreExtra M C) = coverage K b ℓ P ν C := by
  have m1 : Measurable fun q : (Pt K b → Z) × 𝒰 => ((lossTable ℓ q.1, q.2), Rbar ℓ P q.1) :=
    ((hℓ.comp measurable_fst).prodMk measurable_snd).prodMk (hR.comp measurable_fst)
  have mS : MeasurableSet {q : (Pt K b → Z) × 𝒰 | ((lossTable ℓ q.1, q.2), Rbar ℓ P q.1) ∈ C} := m1 hC
  unfold coverage
  rw [← drop_extra hℓ M P ν, map_measureReal_apply (by fun_prop) mS]
  rfl

lemma meanWidth_ignoreExtra (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (M : ℕ) (P : Measure Z)
    [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)}
    (hC : MeasurableSet C) :
    meanWidth K b ℓ P (extraLaw K b M ℓ P ν) (ignoreExtra M C) = meanWidth K b ℓ P ν C := by
  have mf : Measurable fun q : (Pt K b → Z) × 𝒰 => volume {r : ℝ | ((lossTable ℓ q.1, q.2), r) ∈ C} :=
    (measurable_measure_prodMk_left hC).comp ((hℓ.comp measurable_fst).prodMk measurable_snd)
  unfold meanWidth
  rw [← drop_extra hℓ M P ν, lintegral_map mf (by fun_prop)]
  rfl

end Extra

theorem price_many_tables {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z),
      Measurable (lossTable (K := K) (b := b) ℓ) ∧
      ∀ c₀ cs D : ℝ, -1 < c₀ → c₀ ≤ 0 → 0 ≤ cs → cs < mu K b → 0 < D →
      ∃ P : ℝ → ℝ → Measure Z, (∀ c θ, IsProbabilityMeasure (P c θ)) ∧
        ∀ θ : ℝ,
          (∀ c ∈ Icc c₀ cs, Regular K b ℓ (P c θ) ∧ Dn K b ℓ (P c θ) = D ∧ Cn K b ℓ (P c θ) = c * D ∧
            ∀ k, ∫ x, foldRisk ℓ (P c θ) x k ∂sampleLaw K b (P c θ) = θ) ∧
          (∀ c ∈ Icc c₀ cs, ∀ c' ∈ Icc c₀ cs,
            TVLe (Measure.pi fun _ : Fin M => tableLaw K b ℓ (P c θ))
              (Measure.pi fun _ : Fin M => tableLaw K b ℓ (P c' θ)) ε) ∧
          (∀ (α : ℝ) (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
            ∀ C : Set (((Pt K b → ℝ) × ((Fin M → Pt K b → ℝ) × 𝒰)) × ℝ), MeasurableSet C →
              1 - α ≤ coverage K b ℓ (P cs θ) (extraLaw K b M ℓ (P cs θ) ν) C → ∀ c ∈ Icc c₀ cs,
                ENNReal.ofReal (priceWidth ((K : ℝ) * b) α ε cs D)
                  ≤ meanWidth K b ℓ (P c θ) (extraLaw K b M ℓ (P c θ) ν) C) := by
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hε' : 0 < ε / ((M : ℝ) + 1) := by positivity
  have hMε : ((M : ℝ) + 1) * (ε / ((M : ℝ) + 1)) ≤ ε := (mul_div_cancel₀ ε hM.ne').le
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := price_of_table_only hK hb hε'
  refine ⟨Z, mZ, ℓ, hℓ, fun c₀ cs D h₀ hc₀ hcs₀ hcs hD => ?_⟩
  obtain ⟨P, hP, HP⟩ := H c₀ cs D h₀ hc₀ hcs₀ hcs hD
  refine ⟨P, hP, fun θ => ?_⟩
  obtain ⟨h1, h2, -, -, h5, -⟩ := HP θ
  have i1 : cs ∈ Icc c₀ cs := ⟨hc₀.trans hcs₀, le_rfl⟩
  have pr := fun c => hP c θ
  refine ⟨h1, fun c hc c' hc' => ?_, fun α 𝒰 m𝒰 ν hν C hC hcov c hc => ?_⟩
  · have := isProb_tableLaw hℓ (P c θ)
    have := isProb_tableLaw hℓ (P c' θ)
    refine ((h2 c hc c' hc').pi_fin M).mono ?_
    calc (M : ℝ) * (ε / ((M : ℝ) + 1)) ≤ ((M : ℝ) + 1) * (ε / ((M : ℝ) + 1)) := by gcongr; linarith
      _ ≤ ε := hMε
  · exact extra_tables hℓ (h1 cs i1).1.target M hε' hMε (h2 cs i1 c hc)
      (fun α' 𝒰' m' ν' hν' C' hC' hcov' => h5 α' 𝒰' m' ν' hν' C' hC' hcov' c hc) α 𝒰 m𝒰 ν hν C hC hcov

lemma two_point_abs {α : Type*} [MeasurableSpace α] {A B : Measure α} [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] {ε : ℝ} (h : TVLe A B ε) {est : α → ℝ} (hest : Measurable est) {t₀ t₁ r : ℝ}
    (hr : t₀ + 2 * r ≤ t₁) :
    (1 - ε) / 2 ≤ A.real {y | r ≤ |est y - t₀|} ∨ (1 - ε) / 2 ≤ B.real {y | r ≤ |est y - t₁|} := by
  have m₀ : MeasurableSet {y | r ≤ |est y - t₀|} := measurableSet_le measurable_const (hest.sub_const _).abs
  have m₁ : MeasurableSet {y | r ≤ |est y - t₁|} := measurableSet_le measurable_const (hest.sub_const _).abs
  have cover : {y | r ≤ |est y - t₀|} ∪ {y | r ≤ |est y - t₁|} = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_contra hy
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hy
    have h1 := (abs_lt.1 hy.1).2
    have h2 := (abs_lt.1 hy.2).1
    linarith
  have h1 : 1 ≤ A.real {y | r ≤ |est y - t₀|} + A.real {y | r ≤ |est y - t₁|} := by
    have := measureReal_union_le (μ := A) {y | r ≤ |est y - t₀|} {y | r ≤ |est y - t₁|}
    rwa [cover, probReal_univ] at this
  have h2 := (abs_le.1 (h _ m₁)).2
  by_contra hh
  rw [not_or, not_le, not_le] at hh
  linarith [hh.1, hh.2]

theorem cov_not_estimable_many {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (M : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z), Measurable (lossTable (K := K) (b := b) ℓ) ∧ ∀ D : ℝ, 0 < D →
      ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
        Regular K b ℓ P₀ ∧ Regular K b ℓ P₁ ∧ Dn K b ℓ P₀ = D ∧ Dn K b ℓ P₁ = D ∧
        Cn K b ℓ P₀ + (1 + mu K b - δ) * D ≤ Cn K b ℓ P₁ ∧
        ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰), IsProbabilityMeasure ν →
          ∀ est : (Fin M → Pt K b → ℝ) × 𝒰 → ℝ, Measurable est →
            (1 - ε) / 2 ≤ (extraLaw K b M ℓ P₀ ν).real {y | (1 + mu K b - δ) * D / 2 ≤ |est y - Cn K b ℓ P₀|} ∨
            (1 - ε) / 2 ≤ (extraLaw K b M ℓ P₁ ν).real {y | (1 + mu K b - δ) * D / 2 ≤ |est y - Cn K b ℓ P₁|} := by
  have hM : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hμ := mu_pos hK hb
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := price_many_tables hK hb M hε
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
  refine ⟨P c₀ 0, P cs 0, inferInstance, inferInstance, r0, r1, d0, d1, gap, fun 𝒰 m𝒰 ν hν est hest => ?_⟩
  have := isProb_tableLaw hℓ (P c₀ 0)
  have := isProb_tableLaw hℓ (P cs 0)
  have := isProb_extraLaw hℓ M (P c₀ 0) ν
  have := isProb_extraLaw hℓ M (P cs 0) ν
  exact two_point_abs ((h2 c₀ i0 cs i1).prod_right ν) hest (by linarith)

end PriceOfTable
