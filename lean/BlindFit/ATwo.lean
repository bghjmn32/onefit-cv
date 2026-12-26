import BlindFit.Iface
/-! # Two tables that look the same: the lower bound for refits fixed in advance -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit.BlkA

section Two
variable {𝒢 𝒬 𝒮 : Type*} [MeasurableSpace 𝒢] [MeasurableSpace 𝒬] [MeasurableSpace 𝒮]

/-- A guess cannot be near `d₁` under one law and near `d₀` under a second law that is close to the first one. -/
theorem two_points {Γ₁ Γ₀ : Measure 𝒮} [IsProbabilityMeasure Γ₁] [IsProbabilityMeasure Γ₀] {ε δ d₁ d₀ : ℝ}
    (h : TVLe Γ₁ Γ₀ ε) (hd : 2 * δ ≤ |d₁ - d₀|) {est : 𝒮 → ℝ} (he : Measurable est) :
    1 - ε ≤ Γ₁.real {y | δ ≤ |est y - d₁|} + Γ₀.real {y | δ ≤ |est y - d₀|} := by
  have mS : MeasurableSet {y | δ ≤ |est y - d₁|} := measurableSet_le measurable_const (he.sub_const _).abs
  have h1 := (abs_le.mp (h _ mS)).1
  have h2 : Γ₀.real {y | δ ≤ |est y - d₁|}ᶜ ≤ Γ₀.real {y | δ ≤ |est y - d₀|} := by
    refine measureReal_mono fun y hy => ?_
    have h3 : |est y - d₁| < δ := not_le.mp hy
    have h4 := abs_sub_le d₁ (est y) d₀
    rw [abs_sub_comm d₁ (est y)] at h4
    show δ ≤ |est y - d₀|
    linarith
  rw [probReal_compl_eq_one_sub mS] at h2
  linarith

/-- The probability of a set in a product, one coordinate at a time. -/
theorem prod_real_left (Γ : Measure 𝒢) [IsProbabilityMeasure Γ] (Q : Measure 𝒬) [IsProbabilityMeasure Q] {E : Set (𝒢 × 𝒬)}
    (hE : MeasurableSet E) : (Γ.prod Q).real E = ∫ G, Q.real {q | (G, q) ∈ E} ∂Γ := by
  have hi : Integrable (E.indicator (1 : 𝒢 × 𝒬 → ℝ)) (Γ.prod Q) := (integrable_const (1 : ℝ)).indicator hE
  rw [← integral_indicator_one hE, integral_prod _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
  have h := integral_indicator_one (μ := Q) (measurable_prodMk_left (x := G) hE)
  exact h

theorem prod_real_right (Γ : Measure 𝒢) [IsProbabilityMeasure Γ] (Q : Measure 𝒬) [IsProbabilityMeasure Q] {E : Set (𝒢 × 𝒬)}
    (hE : MeasurableSet E) : (Γ.prod Q).real E = ∫ q, Γ.real {G | (G, q) ∈ E} ∂Q := by
  have hi : Integrable (E.indicator (1 : 𝒢 × 𝒬 → ℝ)) (Γ.prod Q) := (integrable_const (1 : ℝ)).indicator hE
  rw [← integral_indicator_one hE, integral_prod_symm _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have h := integral_indicator_one (μ := Γ) (measurable_prodMk_right (y := q) hE)
  exact h

theorem integrable_left (Γ : Measure 𝒢) [IsProbabilityMeasure Γ] (Q : Measure 𝒬) [IsProbabilityMeasure Q] {E : Set (𝒢 × 𝒬)}
    (hE : MeasurableSet E) : Integrable (fun G => Q.real {q | (G, q) ∈ E}) Γ :=
  Measure.integrable_measure_prodMk_left hE (measure_ne_top _ _)

theorem integrable_right (Γ : Measure 𝒢) [IsProbabilityMeasure Γ] (Q : Measure 𝒬) [IsProbabilityMeasure Q] {E : Set (𝒢 × 𝒬)}
    (hE : MeasurableSet E) : Integrable (fun q => Γ.real {G | (G, q) ∈ E}) Q :=
  integrable_left Q Γ (measurable_swap hE)

/-- **The two-point bound, averaged over what the analyst knows.** `see G q` is what the analyst sees when the learner is `G` and
the data and coins are `q`. For every fixed `q` its two laws are close. -/
theorem two_points_avg {Γ₁ Γ₀ : Measure 𝒢} [IsProbabilityMeasure Γ₁] [IsProbabilityMeasure Γ₀] {Q : Measure 𝒬}
    [IsProbabilityMeasure Q] {ε δ d₁ d₀ : ℝ} {see : 𝒢 → 𝒬 → 𝒮} (hs : Measurable fun p : 𝒢 × 𝒬 => see p.1 p.2)
    (h : ∀ q, TVLe (Γ₁.map fun G => see G q) (Γ₀.map fun G => see G q) ε) (hd : 2 * δ ≤ |d₁ - d₀|)
    {est : 𝒮 → ℝ} (he : Measurable est) :
    1 - ε ≤ (Γ₁.prod Q).real {p | δ ≤ |est (see p.1 p.2) - d₁|} + (Γ₀.prod Q).real {p | δ ≤ |est (see p.1 p.2) - d₀|} := by
  have mE : ∀ d : ℝ, MeasurableSet {p : 𝒢 × 𝒬 | δ ≤ |est (see p.1 p.2) - d|} := fun d =>
    measurableSet_le measurable_const ((he.comp hs).sub_const _).abs
  have mq : ∀ q, Measurable fun G => see G q := fun q => hs.comp measurable_prodMk_right
  rw [prod_real_right Γ₁ Q (mE d₁), prod_real_right Γ₀ Q (mE d₀),
    ← integral_add (integrable_right Γ₁ Q (mE d₁)) (integrable_right Γ₀ Q (mE d₀))]
  have hc : (1 : ℝ) - ε = ∫ _q, (1 - ε) ∂Q := by simp
  rw [hc]
  refine integral_mono (integrable_const _) ((integrable_right Γ₁ Q (mE d₁)).add (integrable_right Γ₀ Q (mE d₀))) fun q => ?_
  have i1 : IsProbabilityMeasure (Γ₁.map fun G => see G q) := (Measure.isProbabilityMeasure_map_iff (mq q).aemeasurable).2 inferInstance
  have i0 : IsProbabilityMeasure (Γ₀.map fun G => see G q) := (Measure.isProbabilityMeasure_map_iff (mq q).aemeasurable).2 inferInstance
  have h1 := two_points (h q) hd he
  have mS : ∀ d : ℝ, MeasurableSet {y | δ ≤ |est y - d|} := fun d =>
    measurableSet_le measurable_const (he.sub_const _).abs
  rw [map_measureReal_apply (mq q) (mS d₁), map_measureReal_apply (mq q) (mS d₀)] at h1
  exact h1

/-- **From most learners to one learner of the class.** -/
theorem exists_good {Γ : Measure 𝒢} [IsProbabilityMeasure Γ] {Q : Measure 𝒬} [IsProbabilityMeasure Q] {E : Set (𝒢 × 𝒬)}
    (hE : MeasurableSet E) {B : Set 𝒢} {a β : ℝ} (ha : 0 ≤ a) (hB : Γ.real Bᶜ ≤ β) (h : a + β < (Γ.prod Q).real E) :
    ∃ G ∈ B, a ≤ Q.real {q | (G, q) ∈ E} := by
  by_contra hcon
  push Not at hcon
  have mT : MeasurableSet (toMeasurable Γ Bᶜ) := measurableSet_toMeasurable _ _
  have hT : Γ.real (toMeasurable Γ Bᶜ) = Γ.real Bᶜ := by simp only [Measure.real, measure_toMeasurable]
  have hi : Integrable ((toMeasurable Γ Bᶜ).indicator (1 : 𝒢 → ℝ)) Γ := (integrable_const (1 : ℝ)).indicator mT
  have h1 : (Γ.prod Q).real E ≤ ∫ G, (a + (toMeasurable Γ Bᶜ).indicator 1 G) ∂Γ := by
    rw [prod_real_left Γ Q hE]
    refine integral_mono (integrable_left Γ Q hE)
      ((integrable_const a).add hi) fun G => ?_
    by_cases hG : G ∈ B
    · have h2 : (0 : ℝ) ≤ (toMeasurable Γ Bᶜ).indicator 1 G := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have h3 := hcon G hG
      show Q.real {q | (G, q) ∈ E} ≤ a + (toMeasurable Γ Bᶜ).indicator 1 G
      linarith
    · have h2 : (toMeasurable Γ Bᶜ).indicator (1 : 𝒢 → ℝ) G = 1 :=
        Set.indicator_of_mem (subset_toMeasurable Γ Bᶜ hG) _
      have h3 : Q.real {q | (G, q) ∈ E} ≤ 1 := measureReal_le_one
      show Q.real {q | (G, q) ∈ E} ≤ a + (toMeasurable Γ Bᶜ).indicator 1 G
      rw [h2]; linarith
  rw [integral_add (integrable_const a) hi, integral_indicator_one mT, hT] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  linarith

end Two

/-! ### What the analyst sees -/

variable {N K b M : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- The multiplicities of all `K + M` training sets. -/
noncomputable def allRows (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ) (q : (CVNet.Pt K b → Fin N) × 𝒰) :
    Fin (K + M) → Fin N → ℝ := Fin.append (fun k => rows q.1 k ∅) (plan q)

omit [MeasurableSpace 𝒰] in
/-- For fixed data and coins, everything the analyst sees is a function of `K + M` combinations of the columns. -/
theorem seen_eq (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ) (q : (CVNet.Pt K b → Fin N) × 𝒰) :
    (fun G : Tab N => seen G plan q)
      = (fun T : Fin (K + M) → Fin N → ℝ => (q, fun (k : Fin K) a => T (Fin.castAdd M k) a / √((K : ℝ) * b),
          fun (s : Fin M) a => T (Fin.natAdd K s) a / √((K : ℝ) * b))) ∘ fun G s a => ∑ c, allRows plan q s c * G a c := by
  funext G
  simp only [Function.comp_apply, seen, allRows, Fin.append_left, Fin.append_right]
  rfl

/-- **The analyst cannot tell the two correlations apart.** -/
theorem seen_tv (hB : BlockSeen) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : 2 * ρ * ((K : ℝ) + M) ≤ 1)
    (plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ) (q : (CVNet.Pt K b → Fin N) × 𝒰) :
    TVLe ((tabLaw N ρ).map fun G => seen G plan q) ((tabLaw N 0).map fun G => seen G plan q) (1 / 5) := by
  have m1 : Measurable fun (G : Tab N) (s : Fin (K + M)) (a : Fin N) => ∑ c, allRows plan q s c * G a c := by fun_prop
  have m2 : Measurable fun T : Fin (K + M) → Fin N → ℝ => (q, fun (k : Fin K) a => T (Fin.castAdd M k) a / √((K : ℝ) * b),
      fun (s : Fin M) a => T (Fin.natAdd K s) a / √((K : ℝ) * b)) := by fun_prop
  rw [seen_eq, ← Measure.map_map m2 m1, ← Measure.map_map m2 m1]
  exact (hB N (K + M) ρ h0 (by push_cast; exact h1) (allRows plan q)).map m2

/-- What the analyst sees depends measurably on the learner, the data and the coins. -/
theorem measurable_seen {plan : (CVNet.Pt K b → Fin N) × 𝒰 → Fin M → Fin N → ℝ} (hp : Measurable plan) :
    Measurable fun p : Tab N × ((CVNet.Pt K b → Fin N) × 𝒰) => seen p.1 plan p.2 := by
  have mr : ∀ (k : Fin K) (c : Fin N), Measurable fun x : CVNet.Pt K b → Fin N => rows x k ∅ c :=
    fun k c => measurable_of_countable _
  have mr' : ∀ (k : Fin K) (c : Fin N), Measurable fun p : Tab N × ((CVNet.Pt K b → Fin N) × 𝒰) => rows p.2.1 k ∅ c :=
    fun k c => (mr k c).comp (measurable_fst.comp measurable_snd)
  have mp : ∀ (s : Fin M) (c : Fin N), Measurable fun p : Tab N × ((CVNet.Pt K b → Fin N) × 𝒰) => plan p.2 s c := by
    intro s c; fun_prop
  have mG : ∀ a c : Fin N, Measurable fun p : Tab N × ((CVNet.Pt K b → Fin N) × 𝒰) => p.1 a c := by
    intro a c; fun_prop
  unfold seen
  refine measurable_snd.prodMk (Measurable.prodMk ?_ ?_)
  · refine measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun a => ?_
    exact (Finset.measurable_sum _ fun c _ => (mr' k c).mul (mG a c)).div_const _
  · refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun a => ?_
    exact (Finset.measurable_sum _ fun c _ => (mp s c).mul (mG a c)).div_const _

end BlindFit.BlkA
