import CVBasics.Defs.WithAux

/-! # Two-point experiments and estimators that see only the loss table -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace CVBasics.TwoPoint

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total variation `TV(P,Q) = sup_A |P(A) − Q(A)|` over all measurable sets, as a real number
(`Measure.real` is the `toReal` of the measure). For finite measures the quantity under the
supremum is bounded, so `⨆` is a genuine supremum. -/
noncomputable def tvN00 (P Q : Measure Ω) : ℝ :=
  ⨆ A : {s : Set Ω // MeasurableSet s}, |P.real A - Q.real A|

instance : Nonempty {s : Set Ω // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩

lemma bddAbove_range_abs_sub (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    BddAbove (Set.range fun A : {s : Set Ω // MeasurableSet s} => |P.real A - Q.real A|) := by
  refine ⟨P.real univ + Q.real univ, ?_⟩
  rintro _ ⟨A, rfl⟩
  have h1 : P.real (A : Set Ω) ≤ P.real univ := measureReal_mono (subset_univ _)
  have h2 : Q.real (A : Set Ω) ≤ Q.real univ := measureReal_mono (subset_univ _)
  have h3 : 0 ≤ P.real (A : Set Ω) := measureReal_nonneg
  have h4 : 0 ≤ Q.real (A : Set Ω) := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

lemma abs_sub_le_tvN00 (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {A : Set Ω} (hA : MeasurableSet A) : |P.real A - Q.real A| ≤ tvN00 P Q :=
  le_ciSup (f := fun A : {s : Set Ω // MeasurableSet s} => |P.real A - Q.real A|)
    (bddAbove_range_abs_sub P Q) ⟨A, hA⟩

lemma tvN00_le_of_forall {P Q : Measure Ω} {c : ℝ}
    (h : ∀ A, MeasurableSet A → |P.real A - Q.real A| ≤ c) : tvN00 P Q ≤ c :=
  ciSup_le fun A => h A A.2

lemma tvN00_nonneg (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] : 0 ≤ tvN00 P Q :=
  (abs_nonneg _).trans (abs_sub_le_tvN00 P Q MeasurableSet.empty)

lemma tvN00_le_one (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvN00 P Q ≤ 1 := by
  refine tvN00_le_of_forall fun A _ => ?_
  have h1 : P.real A ≤ 1 := measureReal_le_one
  have h2 : Q.real A ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ P.real A := measureReal_nonneg
  have h4 : 0 ≤ Q.real A := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

lemma real_split (μ : Measure Ω) [IsFiniteMeasure μ] (B : Set Ω) {t : Set Ω}
    (ht : MeasurableSet t) : μ.real B = μ.real (B ∩ t) + μ.real (B ∩ tᶜ) := by
  rw [← Set.sdiff_eq, measureReal_inter_add_sdiff ht]

/-- Shared mass at least `δ`: there is a measure of total mass at least `δ` that is dominated by
both `P₀` and `P₁`. -/
def SharesMass (P₀ P₁ : Measure Ω) (δ : ℝ) : Prop :=
  ∃ ν : Measure Ω, ν ≤ P₀ ∧ ν ≤ P₁ ∧ δ ≤ ν.real univ

end Definitions

section FiniteSample

variable {Ω : Type*} [MeasurableSpace Ω]

theorem twoPoint_core (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {V : Ω → ℝ} (hV : Measurable V) {w₀ w₁ ε : ℝ} (hε : 2 * ε ≤ |w₁ - w₀|) :
    1 - tvN00 P₀ P₁ ≤ P₀.real {ω | ε ≤ |V ω - w₀|} + P₁.real {ω | ε ≤ |V ω - w₁|} := by
  set A : Set Ω := {ω | |V ω - w₀| < ε} with hAdef
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have hcompl : {ω | ε ≤ |V ω - w₀|} = Aᶜ := by
    ext ω
    simp [A, not_lt]
  have hsub : A ⊆ {ω | ε ≤ |V ω - w₁|} := by
    intro ω hω
    simp only [A, mem_ofPred_eq] at hω ⊢
    by_contra h
    push Not at h
    have h1 := abs_lt.mp hω
    have h2 := abs_lt.mp h
    have h3 : |w₁ - w₀| < 2 * ε := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have h0 : P₀.real {ω | ε ≤ |V ω - w₀|} = 1 - P₀.real A := by
    rw [hcompl, probReal_compl_eq_one_sub hA]
  have h1 : P₁.real A ≤ P₁.real {ω | ε ≤ |V ω - w₁|} := measureReal_mono hsub
  have htv : P₀.real A - P₁.real A ≤ tvN00 P₀ P₁ :=
    (le_abs_self _).trans (abs_sub_le_tvN00 P₀ P₁ hA)
  linarith

lemma prod_real_eq_integral {R : Type*} [MeasurableSpace R] (P : Measure Ω) [IsFiniteMeasure P]
    (μ : Measure R) [IsFiniteMeasure μ] {C : Set (Ω × R)} (hC : MeasurableSet C) :
    (P.prod μ).real C = ∫ r, P.real ((fun x => (x, r)) ⁻¹' C) ∂μ := by
  show ((P.prod μ) C).toReal = _
  rw [Measure.prod_apply_symm hC, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_right hC).aemeasurable
  · exact Eventually.of_forall fun r => measure_lt_top P _

lemma tvN00_prod_le {R : Type*} [MeasurableSpace R]
    (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (μ : Measure R) [IsProbabilityMeasure μ] :
    tvN00 (P₀.prod μ) (P₁.prod μ) ≤ tvN00 P₀ P₁ := by
  refine tvN00_le_of_forall fun C hC => ?_
  have hsec : ∀ r : R, MeasurableSet ((fun x => (x, r)) ⁻¹' C) := fun r =>
    hC.preimage measurable_prodMk_right
  have hint : ∀ (P : Measure Ω) [IsProbabilityMeasure P],
      Integrable (fun r => P.real ((fun x => (x, r)) ⁻¹' C)) μ := by
    intro P _
    refine Integrable.of_mem_Icc 0 1 ?_
      (Eventually.of_forall fun r => ⟨measureReal_nonneg, measureReal_le_one⟩)
    exact (measurable_measure_prodMk_right hC).ennreal_toReal.aemeasurable
  rw [prod_real_eq_integral P₀ μ hC, prod_real_eq_integral P₁ μ hC,
    ← integral_sub (hint P₀) (hint P₁)]
  have hb : ∀ᵐ r ∂μ, ‖P₀.real ((fun x => (x, r)) ⁻¹' C) - P₁.real ((fun x => (x, r)) ⁻¹' C)‖
      ≤ tvN00 P₀ P₁ := Eventually.of_forall fun r => by
    rw [Real.norm_eq_abs]
    exact abs_sub_le_tvN00 P₀ P₁ (hsec r)
  have := norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
  exact this

lemma tvN00_map_le {Ω' : Type*} [MeasurableSpace Ω'] (P₀ P₁ : Measure Ω)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {f : Ω → Ω'} (hf : Measurable f) :
    tvN00 (P₀.map f) (P₁.map f) ≤ tvN00 P₀ P₁ := by
  refine tvN00_le_of_forall fun A hA => ?_
  rw [map_measureReal_apply hf hA, map_measureReal_apply hf hA]
  exact abs_sub_le_tvN00 P₀ P₁ (hf hA)

theorem twoPoint_finiteSample
    (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (V : Ω → ℝ) (hV : Measurable V)
    (w₀ w₁ d ε : ℝ) (hd : d = |w₁ - w₀|) (_hε : 0 < ε) (hεd : ε ≤ d / 2) :
    (1 - tvN00 P₀ P₁) / 2 ≤
      max (P₀.real {ω | ε ≤ |V ω - w₀|}) (P₁.real {ω | ε ≤ |V ω - w₁|}) := by
  have hcore := twoPoint_core P₀ P₁ hV (w₀ := w₀) (w₁ := w₁) (ε := ε) (by rw [← hd]; linarith)
  have := le_max_left (P₀.real {ω | ε ≤ |V ω - w₀|}) (P₁.real {ω | ε ≤ |V ω - w₁|})
  have := le_max_right (P₀.real {ω | ε ≤ |V ω - w₀|}) (P₁.real {ω | ε ≤ |V ω - w₁|})
  linarith

theorem twoPoint_finiteSample_randomized {R : Type*} [MeasurableSpace R]
    (P₀ P₁ : Measure Ω) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (μ : Measure R) [IsProbabilityMeasure μ]
    (V : Ω × R → ℝ) (hV : Measurable V)
    (w₀ w₁ d ε : ℝ) (hd : d = |w₁ - w₀|) (hε : 0 < ε) (hεd : ε ≤ d / 2) :
    (1 - tvN00 P₀ P₁) / 2 ≤
      max ((P₀.prod μ).real {x | ε ≤ |V x - w₀|}) ((P₁.prod μ).real {x | ε ≤ |V x - w₁|}) := by
  have h := twoPoint_finiteSample (P₀.prod μ) (P₁.prod μ) V hV w₀ w₁ d ε hd hε hεd
  have h2 := tvN00_prod_le P₀ P₁ μ
  linarith

theorem tvN00_le_one_sub_of_common
    (P₀ P₁ ν : Measure Ω) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (h₀ : ν ≤ P₀) (h₁ : ν ≤ P₁) {δ : ℝ} (hδ : δ ≤ ν.real univ) :
    tvN00 P₀ P₁ ≤ 1 - δ := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le P₀ h₀
  refine tvN00_le_of_forall fun A hA => ?_
  have a0 : ν.real A ≤ P₀.real A := ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 h₀ A)
  have a1 : ν.real A ≤ P₁.real A := ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 h₁ A)
  have c0 : ν.real Aᶜ ≤ P₀.real Aᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 h₀ Aᶜ)
  have c1 : ν.real Aᶜ ≤ P₁.real Aᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 h₁ Aᶜ)
  have hν := measureReal_add_measureReal_compl (μ := ν) hA
  have p0 := probReal_compl_eq_one_sub (μ := P₀) hA
  have p1 := probReal_compl_eq_one_sub (μ := P₁) hA
  rw [abs_le]
  constructor <;> linarith

lemma tvN00_le_one_sub_of_sharesMass {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {δ : ℝ} (h : SharesMass P₀ P₁ δ) : tvN00 P₀ P₁ ≤ 1 - δ := by
  obtain ⟨ν, h₀, h₁, hν⟩ := h
  exact tvN00_le_one_sub_of_common P₀ P₁ ν h₀ h₁ hν

theorem tvN00_eq_half_tvDist (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvN00 P Q = tvDist P Q / 2 := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  have hsm := hs.measurableSet
  have htv := hs.tvDist_eq
  rw [probReal_compl_eq_one_sub hsm, probReal_compl_eq_one_sub hsm] at htv
  have hle : ∀ B, P.real (B ∩ s) ≤ Q.real (B ∩ s) := fun B => by
    have := Measure.le_iff'.1 hs.le_on B
    rw [Measure.restrict_apply' hsm, Measure.restrict_apply' hsm] at this
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  have hge : ∀ B, Q.real (B ∩ sᶜ) ≤ P.real (B ∩ sᶜ) := fun B => by
    have := Measure.le_iff'.1 hs.ge_on_compl B
    rw [Measure.restrict_apply' hsm.compl, Measure.restrict_apply' hsm.compl] at this
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  apply le_antisymm
  · refine tvN00_le_of_forall fun A hA => ?_
    have pA := real_split P A hsm
    have qA := real_split Q A hsm
    have ps := real_split P s hA
    have qs := real_split Q s hA
    have psc := real_split P sᶜ hA
    have qsc := real_split Q sᶜ hA
    rw [inter_comm s A, inter_comm s Aᶜ] at ps qs
    rw [inter_comm sᶜ A, inter_comm sᶜ Aᶜ] at psc qsc
    have p1 := probReal_compl_eq_one_sub (μ := P) hsm
    have q1 := probReal_compl_eq_one_sub (μ := Q) hsm
    have l1 := hle A
    have l2 := hle Aᶜ
    have g1 := hge A
    have g2 := hge Aᶜ
    rw [abs_le]
    constructor <;> linarith
  · have h := abs_sub_le_tvN00 P Q hsm
    have h' := neg_abs_le (P.real s - Q.real s)
    linarith

end FiniteSample

section Asymptotic

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

lemma eventually_gap_of_tendsto {w₀ w₁ : ι → ℝ} {W₀ W₁ : ℝ} (hw₀ : Tendsto w₀ l (𝓝 W₀))
    (hw₁ : Tendsto w₁ l (𝓝 W₁)) (hΔ : 0 < |W₁ - W₀|) :
    ∀ᶠ i in l, 2 * (|W₁ - W₀| / 4) ≤ |w₁ i - w₀ i| := by
  have e0 : ∀ᶠ i in l, |w₀ i - W₀| < |W₁ - W₀| / 4 := by
    have := (Metric.tendsto_nhds.mp hw₀) (|W₁ - W₀| / 4) (by positivity)
    simpa [Real.dist_eq] using this
  have e1 : ∀ᶠ i in l, |w₁ i - W₁| < |W₁ - W₀| / 4 := by
    have := (Metric.tendsto_nhds.mp hw₁) (|W₁ - W₀| / 4) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [e0, e1] with i h0 h1
  have t1 : |W₁ - W₀| ≤ |W₁ - w₁ i| + |w₁ i - W₀| := abs_sub_le W₁ (w₁ i) W₀
  have t2 : |w₁ i - W₀| ≤ |w₁ i - w₀ i| + |w₀ i - W₀| := abs_sub_le (w₁ i) (w₀ i) W₀
  rw [abs_sub_comm W₁ (w₁ i)] at t1
  linarith

lemma eventually_twoPoint_of_tv
    (P₀ P₁ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P₀ i)]
    [∀ i, IsProbabilityMeasure (P₁ i)]
    {c : ℝ} (htv : ∀ᶠ i in l, tvN00 (P₀ i) (P₁ i) ≤ c)
    {w₀ w₁ : ι → ℝ} {ε : ℝ} (hgap : ∀ᶠ i in l, 2 * ε ≤ |w₁ i - w₀ i|) :
    ∀ᶠ i in l, ∀ V : Ω i → ℝ, Measurable V →
      (1 - c) / 2 ≤ max ((P₀ i).real {ω | ε ≤ |V ω - w₀ i|})
                        ((P₁ i).real {ω | ε ≤ |V ω - w₁ i|}) := by
  filter_upwards [htv, hgap] with i hb hg V hV
  have := twoPoint_core (P₀ i) (P₁ i) hV hg
  have := le_max_left ((P₀ i).real {ω | ε ≤ |V ω - w₀ i|}) ((P₁ i).real {ω | ε ≤ |V ω - w₁ i|})
  have := le_max_right ((P₀ i).real {ω | ε ≤ |V ω - w₀ i|}) ((P₁ i).real {ω | ε ≤ |V ω - w₁ i|})
  linarith

theorem theorem2_N05
    (P₀ P₁ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P₀ i)]
    [∀ i, IsProbabilityMeasure (P₁ i)]
    {δ : ℝ} (_hδ : 0 < δ)
    (hcommon : ∀ᶠ i in l, SharesMass (P₀ i) (P₁ i) δ)
    {w₀ w₁ : ι → ℝ} {W₀ W₁ : ℝ} (hw₀ : Tendsto w₀ l (𝓝 W₀))
    (hw₁ : Tendsto w₁ l (𝓝 W₁)) (hΔ : 0 < |W₁ - W₀|) :
    ∀ᶠ i in l, ∀ V : Ω i → ℝ, Measurable V →
      δ / 2 ≤ max ((P₀ i).real {ω | |W₁ - W₀| / 4 ≤ |V ω - w₀ i|})
                  ((P₁ i).real {ω | |W₁ - W₀| / 4 ≤ |V ω - w₁ i|}) := by
  have htv : ∀ᶠ i in l, tvN00 (P₀ i) (P₁ i) ≤ 1 - δ :=
    hcommon.mono fun i h => tvN00_le_one_sub_of_sharesMass h
  filter_upwards [eventually_twoPoint_of_tv P₀ P₁ htv (eventually_gap_of_tendsto hw₀ hw₁ hΔ)]
    with i hb V hV
  have := hb V hV
  linarith

theorem theorem2_liminf_of_tendsto_tv
    (P₀ P₁ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P₀ i)]
    [∀ i, IsProbabilityMeasure (P₁ i)]
    {T : ℝ} (hT : Tendsto (fun i => tvN00 (P₀ i) (P₁ i)) l (𝓝 T))
    {w₀ w₁ : ι → ℝ} {W₀ W₁ : ℝ} (hw₀ : Tendsto w₀ l (𝓝 W₀))
    (hw₁ : Tendsto w₁ l (𝓝 W₁)) (hΔ : 0 < |W₁ - W₀|) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ V : Ω i → ℝ, Measurable V →
      (1 - T) / 2 - η ≤ max ((P₀ i).real {ω | |W₁ - W₀| / 4 ≤ |V ω - w₀ i|})
                            ((P₁ i).real {ω | |W₁ - W₀| / 4 ≤ |V ω - w₁ i|}) := by
  have htv : ∀ᶠ i in l, tvN00 (P₀ i) (P₁ i) ≤ T + 2 * η :=
    (hT.eventually_lt_const (by linarith : T < T + 2 * η)).mono fun _ h => h.le
  filter_upwards [eventually_twoPoint_of_tv P₀ P₁ htv (eventually_gap_of_tendsto hw₀ hw₁ hΔ)]
    with i hb V hV
  have := hb V hV
  linarith

theorem theorem2_of_eventual_gap
    (P₀ P₁ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P₀ i)]
    [∀ i, IsProbabilityMeasure (P₁ i)]
    {δ : ℝ} (_hδ : 0 < δ)
    (hcommon : ∀ᶠ i in l, SharesMass (P₀ i) (P₁ i) δ)
    {w₀ w₁ : ι → ℝ} {g : ℝ} (_hg : 0 < g) (hgap : ∀ᶠ i in l, g ≤ |w₁ i - w₀ i|) :
    ∀ᶠ i in l, ∀ V : Ω i → ℝ, Measurable V →
      δ / 2 ≤ max ((P₀ i).real {ω | g / 2 ≤ |V ω - w₀ i|})
                  ((P₁ i).real {ω | g / 2 ≤ |V ω - w₁ i|}) := by
  have htv : ∀ᶠ i in l, tvN00 (P₀ i) (P₁ i) ≤ 1 - δ :=
    hcommon.mono fun i h => tvN00_le_one_sub_of_sharesMass h
  have hgap' : ∀ᶠ i in l, 2 * (g / 2) ≤ |w₁ i - w₀ i| := hgap.mono fun i h => by linarith
  filter_upwards [eventually_twoPoint_of_tv P₀ P₁ htv hgap'] with i hb V hV
  have := hb V hV
  linarith

theorem not_consistent [l.NeBot]
    (P₀ P₁ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P₀ i)]
    [∀ i, IsProbabilityMeasure (P₁ i)]
    {w₀ w₁ : ι → ℝ} {τ g : ℝ} (hτ : τ < 1) (hg : 0 < g)
    (htv : ∀ᶠ i in l, tvN00 (P₀ i) (P₁ i) ≤ τ)
    (hgap : ∀ᶠ i in l, g ≤ |w₁ i - w₀ i|)
    (V : ∀ i, Ω i → ℝ) (hV : ∀ i, Measurable (V i)) :
    ¬ ((∀ ε > 0, Tendsto (fun i => (P₀ i).real {ω | ε < |V i ω - w₀ i|}) l (𝓝 0)) ∧
       (∀ ε > 0, Tendsto (fun i => (P₁ i).real {ω | ε < |V i ω - w₁ i|}) l (𝓝 0))) := by
  rintro ⟨h₀, h₁⟩
  have t := (h₀ (g / 4) (by positivity)).add (h₁ (g / 4) (by positivity))
  rw [add_zero] at t
  have ev1 := t.eventually_lt_const (show (0 : ℝ) < 1 - τ by linarith)
  have hgap' : ∀ᶠ i in l, 2 * (g / 2) ≤ |w₁ i - w₀ i| := hgap.mono fun i h => by linarith
  have ev2 : ∀ᶠ i in l, 1 - τ ≤ (P₀ i).real {ω | g / 4 < |V i ω - w₀ i|} +
      (P₁ i).real {ω | g / 4 < |V i ω - w₁ i|} := by
    filter_upwards [htv, hgap'] with i hb hgb
    have hcore := twoPoint_core (P₀ i) (P₁ i) (hV i) hgb
    have m0 : (P₀ i).real {ω | g / 2 ≤ |V i ω - w₀ i|} ≤
        (P₀ i).real {ω | g / 4 < |V i ω - w₀ i|} :=
      measureReal_mono fun ω (hω : g / 2 ≤ |V i ω - w₀ i|) => by
        show g / 4 < |V i ω - w₀ i|
        linarith
    have m1 : (P₁ i).real {ω | g / 2 ≤ |V i ω - w₁ i|} ≤
        (P₁ i).real {ω | g / 4 < |V i ω - w₁ i|} :=
      measureReal_mono fun ω (hω : g / 2 ≤ |V i ω - w₁ i|) => by
        show g / 4 < |V i ω - w₁ i|
        linarith
    linarith
  obtain ⟨i, hb1, hb2⟩ := (ev1.and ev2).exists
  linarith

end Asymptotic

end CVBasics.TwoPoint

namespace CVBasics

open TwoPoint

/-- A measurable estimator that sees only the loss table and an independent auxiliary seed: one
measurable function `V : (Slot K b → ℝ) → Aux → ℝ`, common to both points and without the
parameter point as an input. Fold numbers are given by the slots `(t, r)`; `n, d, K` and the
known specification of the pair of candidates are constants that may be built into `V`; `Aux` is
randomisation that is independent of the data and the parameters and has the same law at both
points. No moments and no unbiasedness are required. -/
structure TableEstimator (K b : ℕ) (Aux : Type*) [MeasurableSpace Aux] where
  toFun : (Slot K b → ℝ) → Aux → ℝ
  measurable : Measurable (Function.uncurry toFun)

namespace TableEstimator
variable {K b : ℕ} {Aux : Type*} [MeasurableSpace Aux]

/-- Measurable post-processing: `g ∘ V` is again an estimator that sees only the loss table. -/
def postComp (V : TableEstimator K b Aux) (g : ℝ → ℝ) (hg : Measurable g) : TableEstimator K b Aux :=
  ⟨fun E a => g (V.toFun E a), hg.comp V.measurable⟩

/-- Measurable composition of two estimators: `g(V₁, V₂)` is again an estimator that sees only
the loss table (with a common auxiliary seed). -/
def comp₂ (V₁ V₂ : TableEstimator K b Aux) (g : ℝ → ℝ → ℝ) (hg : Measurable (Function.uncurry g)) :
    TableEstimator K b Aux :=
  ⟨fun E a => g (V₁.toFun E a) (V₂.toFun E a), hg.comp (V₁.measurable.prodMk V₂.measurable)⟩

/-- An estimator without randomisation, which reads only the table. -/
def ofTable (V : (Slot K b → ℝ) → ℝ) (hV : Measurable V) : TableEstimator K b Aux :=
  ⟨fun E _ => V E, hV.comp measurable_fst⟩

@[simp] lemma postComp_apply (V : TableEstimator K b Aux) (g : ℝ → ℝ) (hg : Measurable g)
    (E : Slot K b → ℝ) (a : Aux) : (V.postComp g hg).toFun E a = g (V.toFun E a) := rfl

end TableEstimator

namespace CVProblem
variable {K b : ℕ} {𝒵 𝒰 H : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
variable (P : CVProblem K b 𝒵 𝒰 H)

/-- The loss table with fold numbers, `E = (e_i)_i`. -/
noncomputable def lossTable (ω : Sample K b 𝒵 𝒰) : Slot K b → ℝ := fun i => P.e i ω

lemma measurable_lossTable : Measurable P.lossTable :=
  measurable_pi_iff.mpr fun i => P.measurable_e i

/-- The law of the table `P^E`: the image of the law of the sample under the loss table. -/
noncomputable def tableLaw : Measure (Slot K b → ℝ) := P.law.map P.lossTable

instance isProbabilityMeasure_tableLaw : IsProbabilityMeasure P.tableLaw :=
  (Measure.isProbabilityMeasure_map_iff P.measurable_lossTable.aemeasurable).2 inferInstance

variable {Aux : Type*} [MeasurableSpace Aux]

/-- What the estimator observes once the auxiliary seed is added: the loss table (computed from
the part of the seed that the learner reads) and the auxiliary component. -/
noncomputable def tableObs (ω : Sample K b 𝒵 (𝒰 × Aux)) : (Slot K b → ℝ) × Aux :=
  (P.lossTable (auxProj ω), ω.2.2)

lemma measurable_tableObs : Measurable (P.tableObs (Aux := Aux)) :=
  (P.measurable_lossTable.comp measurable_auxProj).prodMk (measurable_snd.comp measurable_snd)

theorem map_tableObs (νaux : Measure Aux) [IsProbabilityMeasure νaux] :
    (P.withAux Aux νaux).law.map (P.tableObs (Aux := Aux)) = P.tableLaw.prod νaux := by
  have hmp := (measurePreserving_prodAssoc (Measure.pi fun _ : Slot K b => P.μ) P.ν νaux).symm
  have hfac : P.tableObs (Aux := Aux) =
      Prod.map P.lossTable id ∘ (MeasurableEquiv.prodAssoc.symm :
        (Slot K b → 𝒵) × 𝒰 × Aux ≃ᵐ ((Slot K b → 𝒵) × 𝒰) × Aux) := by
    funext ω; rfl
  have hlaw : (P.withAux Aux νaux).law =
      (Measure.pi fun _ : Slot K b => P.μ).prod (P.ν.prod νaux) := rfl
  rw [hfac, hlaw, ← Measure.map_map (P.measurable_lossTable.prodMap measurable_id)
    MeasurableEquiv.prodAssoc.symm.measurable, hmp.map_eq,
    ← Measure.map_prod_map _ _ P.measurable_lossTable measurable_id, Measure.map_id]
  rfl

/-- The error probability `P(|V − w| ≥ ε)` under the joint law with the auxiliary seed; the
estimator reads only the loss table and the auxiliary component. -/
noncomputable def errProb (νaux : Measure Aux) [IsProbabilityMeasure νaux]
    (V : TableEstimator K b Aux) (w ε : ℝ) : ℝ :=
  (P.withAux Aux νaux).law.real {ω | ε ≤ |Function.uncurry V.toFun (P.tableObs ω) - w|}

theorem errProb_eq (νaux : Measure Aux) [IsProbabilityMeasure νaux]
    (V : TableEstimator K b Aux) (w ε : ℝ) :
    P.errProb νaux V w ε =
      (P.tableLaw.prod νaux).real {x | ε ≤ |Function.uncurry V.toFun x - w|} := by
  have hS : MeasurableSet {x : (Slot K b → ℝ) × Aux | ε ≤ |Function.uncurry V.toFun x - w|} :=
    measurableSet_le measurable_const ((V.measurable.sub measurable_const).abs)
  rw [← P.map_tableObs νaux, map_measureReal_apply P.measurable_tableObs hS]
  rfl

end CVProblem

section TwoPointCV
variable {K b : ℕ} {𝒵₀ 𝒰₀ H₀ 𝒵₁ 𝒰₁ H₁ : Type*} [MeasurableSpace 𝒵₀] [MeasurableSpace 𝒰₀]
  [MeasurableSpace 𝒵₁] [MeasurableSpace 𝒰₁] {Aux : Type*} [MeasurableSpace Aux]

theorem twoPoint_cv (P₀ : CVProblem K b 𝒵₀ 𝒰₀ H₀) (P₁ : CVProblem K b 𝒵₁ 𝒰₁ H₁)
    (νaux : Measure Aux) [IsProbabilityMeasure νaux] (V : TableEstimator K b Aux)
    (w₀ w₁ d ε : ℝ) (hd : d = |w₁ - w₀|) (hε : 0 < ε) (hεd : ε ≤ d / 2) :
    (1 - tvN00 P₀.tableLaw P₁.tableLaw) / 2 ≤
      max (P₀.errProb νaux V w₀ ε) (P₁.errProb νaux V w₁ ε) := by
  rw [P₀.errProb_eq, P₁.errProb_eq]
  exact twoPoint_finiteSample_randomized P₀.tableLaw P₁.tableLaw νaux _ V.measurable
    w₀ w₁ d ε hd hε hεd

end TwoPointCV

section TwoPointCVSeq
variable {ι : Type*} {l : Filter ι} {K b : ι → ℕ}
  {𝒵₀ 𝒰₀ H₀ 𝒵₁ 𝒰₁ H₁ : ι → Type*} [∀ i, MeasurableSpace (𝒵₀ i)] [∀ i, MeasurableSpace (𝒰₀ i)]
  [∀ i, MeasurableSpace (𝒵₁ i)] [∀ i, MeasurableSpace (𝒰₁ i)]
  {Aux : ι → Type*} [∀ i, MeasurableSpace (Aux i)]

theorem eventually_twoPoint_cv
    (P₀ : ∀ i, CVProblem (K i) (b i) (𝒵₀ i) (𝒰₀ i) (H₀ i))
    (P₁ : ∀ i, CVProblem (K i) (b i) (𝒵₁ i) (𝒰₁ i) (H₁ i))
    (νaux : ∀ i, Measure (Aux i)) [∀ i, IsProbabilityMeasure (νaux i)]
    {c : ℝ} (htv : ∀ᶠ i in l, tvN00 (P₀ i).tableLaw (P₁ i).tableLaw ≤ c)
    {w₀ w₁ : ι → ℝ} {ε : ℝ} (hgap : ∀ᶠ i in l, 2 * ε ≤ |w₁ i - w₀ i|) :
    ∀ᶠ i in l, ∀ V : TableEstimator (K i) (b i) (Aux i),
      (1 - c) / 2 ≤ max ((P₀ i).errProb (νaux i) V (w₀ i) ε) ((P₁ i).errProb (νaux i) V (w₁ i) ε) := by
  filter_upwards [htv, hgap] with i hb hg V
  rw [(P₀ i).errProb_eq, (P₁ i).errProb_eq]
  have hc := twoPoint_core ((P₀ i).tableLaw.prod (νaux i)) ((P₁ i).tableLaw.prod (νaux i))
    V.measurable hg
  have hp := tvN00_prod_le (P₀ i).tableLaw (P₁ i).tableLaw (νaux i)
  have := le_max_left (((P₀ i).tableLaw.prod (νaux i)).real
    {x | ε ≤ |Function.uncurry V.toFun x - w₀ i|})
    (((P₁ i).tableLaw.prod (νaux i)).real {x | ε ≤ |Function.uncurry V.toFun x - w₁ i|})
  have := le_max_right (((P₀ i).tableLaw.prod (νaux i)).real
    {x | ε ≤ |Function.uncurry V.toFun x - w₀ i|})
    (((P₁ i).tableLaw.prod (νaux i)).real {x | ε ≤ |Function.uncurry V.toFun x - w₁ i|})
  linarith

theorem theorem2_cv
    (P₀ : ∀ i, CVProblem (K i) (b i) (𝒵₀ i) (𝒰₀ i) (H₀ i))
    (P₁ : ∀ i, CVProblem (K i) (b i) (𝒵₁ i) (𝒰₁ i) (H₁ i))
    (νaux : ∀ i, Measure (Aux i)) [∀ i, IsProbabilityMeasure (νaux i)]
    {δ : ℝ} (_hδ : 0 < δ) (hcommon : ∀ᶠ i in l, SharesMass (P₀ i).tableLaw (P₁ i).tableLaw δ)
    {w₀ w₁ : ι → ℝ} {W₀ W₁ : ℝ} (hw₀ : Tendsto w₀ l (𝓝 W₀)) (hw₁ : Tendsto w₁ l (𝓝 W₁))
    (hΔ : 0 < |W₁ - W₀|) :
    ∀ᶠ i in l, ∀ V : TableEstimator (K i) (b i) (Aux i),
      δ / 2 ≤ max ((P₀ i).errProb (νaux i) V (w₀ i) (|W₁ - W₀| / 4))
                  ((P₁ i).errProb (νaux i) V (w₁ i) (|W₁ - W₀| / 4)) := by
  have htv : ∀ᶠ i in l, tvN00 (P₀ i).tableLaw (P₁ i).tableLaw ≤ 1 - δ :=
    hcommon.mono fun i h => tvN00_le_one_sub_of_sharesMass h
  filter_upwards [eventually_twoPoint_cv P₀ P₁ νaux htv (eventually_gap_of_tendsto hw₀ hw₁ hΔ)]
    with i hb V
  have := hb V
  linarith

theorem theorem2_cv_liminf
    (P₀ : ∀ i, CVProblem (K i) (b i) (𝒵₀ i) (𝒰₀ i) (H₀ i))
    (P₁ : ∀ i, CVProblem (K i) (b i) (𝒵₁ i) (𝒰₁ i) (H₁ i))
    (νaux : ∀ i, Measure (Aux i)) [∀ i, IsProbabilityMeasure (νaux i)]
    {T : ℝ} (hT : Tendsto (fun i => tvN00 (P₀ i).tableLaw (P₁ i).tableLaw) l (𝓝 T))
    {w₀ w₁ : ι → ℝ} {W₀ W₁ : ℝ} (hw₀ : Tendsto w₀ l (𝓝 W₀)) (hw₁ : Tendsto w₁ l (𝓝 W₁))
    (hΔ : 0 < |W₁ - W₀|) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ V : TableEstimator (K i) (b i) (Aux i),
      (1 - T) / 2 - η ≤ max ((P₀ i).errProb (νaux i) V (w₀ i) (|W₁ - W₀| / 4))
                            ((P₁ i).errProb (νaux i) V (w₁ i) (|W₁ - W₀| / 4)) := by
  have htv : ∀ᶠ i in l, tvN00 (P₀ i).tableLaw (P₁ i).tableLaw ≤ T + 2 * η :=
    (hT.eventually_lt_const (by linarith : T < T + 2 * η)).mono fun _ h => h.le
  filter_upwards [eventually_twoPoint_cv P₀ P₁ νaux htv (eventually_gap_of_tendsto hw₀ hw₁ hΔ)]
    with i hb V
  have := hb V
  linarith

theorem theorem2_cv_gap
    (P₀ : ∀ i, CVProblem (K i) (b i) (𝒵₀ i) (𝒰₀ i) (H₀ i))
    (P₁ : ∀ i, CVProblem (K i) (b i) (𝒵₁ i) (𝒰₁ i) (H₁ i))
    (νaux : ∀ i, Measure (Aux i)) [∀ i, IsProbabilityMeasure (νaux i)]
    {δ : ℝ} (hcommon : ∀ᶠ i in l, SharesMass (P₀ i).tableLaw (P₁ i).tableLaw δ)
    {w₀ w₁ : ι → ℝ} {g : ℝ} (hgap : ∀ᶠ i in l, g ≤ |w₁ i - w₀ i|) :
    ∀ᶠ i in l, ∀ V : TableEstimator (K i) (b i) (Aux i),
      δ / 2 ≤ max ((P₀ i).errProb (νaux i) V (w₀ i) (g / 2))
                  ((P₁ i).errProb (νaux i) V (w₁ i) (g / 2)) := by
  have htv : ∀ᶠ i in l, tvN00 (P₀ i).tableLaw (P₁ i).tableLaw ≤ 1 - δ :=
    hcommon.mono fun i h => tvN00_le_one_sub_of_sharesMass h
  have hgap' : ∀ᶠ i in l, 2 * (g / 2) ≤ |w₁ i - w₀ i| := hgap.mono fun i h => by linarith
  filter_upwards [eventually_twoPoint_cv P₀ P₁ νaux htv hgap'] with i hb V
  have := hb V
  linarith

theorem not_consistent_cv [l.NeBot]
    (P₀ : ∀ i, CVProblem (K i) (b i) (𝒵₀ i) (𝒰₀ i) (H₀ i))
    (P₁ : ∀ i, CVProblem (K i) (b i) (𝒵₁ i) (𝒰₁ i) (H₁ i))
    (νaux : ∀ i, Measure (Aux i)) [∀ i, IsProbabilityMeasure (νaux i)]
    {w₀ w₁ : ι → ℝ} {τ g : ℝ} (hτ : τ < 1) (hg : 0 < g)
    (htv : ∀ᶠ i in l, tvN00 (P₀ i).tableLaw (P₁ i).tableLaw ≤ τ)
    (hgap : ∀ᶠ i in l, g ≤ |w₁ i - w₀ i|)
    (V : ∀ i, TableEstimator (K i) (b i) (Aux i)) :
    ¬ ((∀ ε > 0, Tendsto (fun i => (P₀ i).errProb (νaux i) (V i) (w₀ i) ε) l (𝓝 0)) ∧
       (∀ ε > 0, Tendsto (fun i => (P₁ i).errProb (νaux i) (V i) (w₁ i) ε) l (𝓝 0))) := by
  rintro ⟨h₀, h₁⟩
  have t := (h₀ (g / 2) (by positivity)).add (h₁ (g / 2) (by positivity))
  rw [add_zero] at t
  have ev1 := t.eventually_lt_const (show (0 : ℝ) < 1 - τ by linarith)
  have hgap' : ∀ᶠ i in l, 2 * (g / 2) ≤ |w₁ i - w₀ i| := hgap.mono fun i h => by linarith
  have ev2 : ∀ᶠ i in l, 1 - τ ≤ (P₀ i).errProb (νaux i) (V i) (w₀ i) (g / 2) +
      (P₁ i).errProb (νaux i) (V i) (w₁ i) (g / 2) := by
    filter_upwards [htv, hgap'] with i hb hgb
    rw [(P₀ i).errProb_eq, (P₁ i).errProb_eq]
    have hc := twoPoint_core ((P₀ i).tableLaw.prod (νaux i)) ((P₁ i).tableLaw.prod (νaux i))
      (V i).measurable hgb
    have hp := tvN00_prod_le (P₀ i).tableLaw (P₁ i).tableLaw (νaux i)
    linarith
  obtain ⟨i, hb1, hb2⟩ := (ev1.and ev2).exists
  linarith

end TwoPointCVSeq

end CVBasics
