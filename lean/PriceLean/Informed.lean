import PriceLean.BlindClass
/-! # More information and more loss tables do not help -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- What the method is told besides the loss table: sample space, learning rule, the true value
of `D_n`, and the true mean `E R̄` of the target. -/
structure Info where
  Z : Type
  rule : Rule Z
  D : ℝ
  θ : ℝ

/-- The true values of a problem. -/
noncomputable def infoOf (K b : ℕ) {Z : Type} [MeasurableSpace Z] (ℓ : Rule Z) (P : Measure Z) : Info :=
  ⟨Z, ℓ, Dn K b ℓ P, ∫ x, Rbar ℓ P x ∂sampleLaw K b P⟩

/-- A method that reads only the loss table of the data but knows the true values in `Info` in
advance and may read `extra b` further independent loss tables: for every fold size and every
`Info` a measurable confidence set, possibly with an independent seed. -/
structure Informed (K : ℕ) where
  extra : ℕ → ℕ
  seed : ℕ → Info → Type
  mSeed : ∀ b i, MeasurableSpace (seed b i)
  law : ∀ b i, @Measure (seed b i) (mSeed b i)
  probLaw : ∀ b i, @IsProbabilityMeasure (seed b i) (mSeed b i) (law b i)
  region : ∀ b i, Set (((Pt K b → ℝ) × ((Fin (extra b) → Pt K b → ℝ) × seed b i)) × ℝ)
  meas : ∀ b i, MeasurableSet (region b i)

attribute [instance] Informed.mSeed Informed.probLaw

/-- Coverage: the present data, the loss tables of `extra b` independent data sets and the seed
are independent. -/
noncomputable def Informed.cov {K : ℕ} (M : Informed K) (b : ℕ) {Z : Type} [MeasurableSpace Z] (ℓ : Rule Z)
    (P : Measure Z) : ℝ :=
  coverage K b ℓ P (extraLaw K b (M.extra b) ℓ P (M.law b (infoOf K b ℓ P))) (M.region b (infoOf K b ℓ P))

/-- Expected width. -/
noncomputable def Informed.width {K : ℕ} (M : Informed K) (b : ℕ) {Z : Type} [MeasurableSpace Z] (ℓ : Rule Z)
    (P : Measure Z) : ℝ≥0∞ :=
  meanWidth K b ℓ P (extraLaw K b (M.extra b) ℓ P (M.law b (infoOf K b ℓ P))) (M.region b (infoOf K b ℓ P))

/-- Asymptotic validity on the whole class. -/
def Informed.Valid {K : ℕ} (M : Informed K) (α : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
    (P : ∀ m, Measure (Z m)), InClass K b ℓ P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      1 - α - η ≤ M.cov (b m) (ℓ m) (P m)

/-- For every sequence of problems in the class with `C_n = 0`, the upper limit of expected width
divided by the textbook width is at most `lam`. -/
def Informed.CostLeEasy {K : ℕ} (M : Informed K) (α lam : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
    (P : ∀ m, Measure (Z m)), InClass K b ℓ P → (∀ m, Cn K (b m) (ℓ m) (P m) = 0) →
      ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      M.width (b m) (ℓ m) (P m)
        ≤ ENNReal.ofReal ((lam + η) * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (ℓ m) (P m)))

theorem informed_lower {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (M : Informed K) {lam : ℝ}
    (hV : M.Valid α) (hC : M.CostLeEasy α lam) : √(1 + muLim K) ≤ lam := by
  by_contra hlt
  obtain ⟨η, Z, mZ, ℓ, P₀, P₁, hη, c0, c1, d0, d1, e0, t0, t1, W⟩ :=
    hard_pair hK (fun m => M.extra (m + 2)) hα hα1 (not_le.1 hlt)
  have i0 : ∀ m, infoOf K (m + 2) (ℓ m) (P₀ m) = ⟨Z m, ℓ m, 1, 0⟩ := fun m => by unfold infoOf; rw [d0, t0]
  have i1 : ∀ m, infoOf K (m + 2) (ℓ m) (P₁ m) = ⟨Z m, ℓ m, 1, 0⟩ := fun m => by unfold infoOf; rw [d1, t1]
  refine W (fun m => M.seed (m + 2) ⟨Z m, ℓ m, 1, 0⟩) (fun m => M.mSeed _ _)
    (fun m => M.law (m + 2) ⟨Z m, ℓ m, 1, 0⟩) (fun m => M.probLaw _ _)
    (fun m => M.region (m + 2) ⟨Z m, ℓ m, 1, 0⟩) (fun m => M.meas _ _) ?_ ?_
  · filter_upwards [hV _ Z mZ ℓ P₁ c1 η hη] with m hm
    unfold Informed.cov at hm
    rwa [i1] at hm
  · filter_upwards [hC _ Z mZ ℓ P₀ c0 e0 η hη] with m hm
    unfold Informed.width at hm
    rwa [i0, d0] at hm

theorem price_exact_informed {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ((widened K α).ValidB α ∧ (widened K α).CostLeB α √(1 + muLim K)) ∧
    ∀ (M : Informed K) (lam : ℝ), M.Valid α → M.CostLeEasy α lam → √(1 + muLim K) ≤ lam :=
  ⟨⟨widened_validB hK hα hα1, widened_costB hK hα hα1⟩, fun M _ hV hC => informed_lower hK hα hα1 M hV hC⟩

/-- A method that reads only one loss table, viewed as a method that is told everything and
ignores it. -/
def TableOnly.inform {K : ℕ} (M : TableOnly K) : Informed K where
  extra _ := 0
  seed b _ := M.seed b
  mSeed b _ := M.mSeed b
  law b _ := M.law b
  probLaw b _ := M.probLaw b
  region b _ := ignoreExtra 0 (M.region b)
  meas b _ := measurableSet_ignoreExtra 0 (M.meas b)

lemma TableOnly.inform_cov {K : ℕ} (M : TableOnly K) {b : ℕ} (hb : 1 ≤ b) {Z : Type} [MeasurableSpace Z]
    {ℓ : Rule Z} (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (P : Measure Z) [IsProbabilityMeasure P] :
    M.inform.cov b ℓ P = coverage K b ℓ P (M.law b) (M.region b) :=
  coverage_ignoreExtra hℓ 0 P (measurable_Rbar_gen hb hℓ) (M.law b) (M.meas b)

lemma TableOnly.inform_width {K : ℕ} (M : TableOnly K) {b : ℕ} {Z : Type} [MeasurableSpace Z]
    {ℓ : Rule Z} (hℓ : Measurable (lossTable (K := K) (b := b) ℓ)) (P : Measure Z) [IsProbabilityMeasure P] :
    M.inform.width b ℓ P = meanWidth K b ℓ P (M.law b) (M.region b) :=
  meanWidth_ignoreExtra hℓ 0 P (M.law b) (M.meas b)

theorem price_isLeast_informed {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {lam : ℝ | ∃ M : Informed K, M.Valid α ∧ M.CostLeEasy α lam} √(1 + muLim K) := by
  refine ⟨⟨(widened K α).inform, fun b Z mZ ℓ P h η hη => ?_, fun b Z mZ ℓ P h h0 η hη => ?_⟩,
    fun _ ⟨M, hV, hC⟩ => informed_lower hK hα hα1 M hV hC⟩
  · filter_upwards [widened_valid hK hα hα1 b Z mZ ℓ P h η hη] with m hm
    have := h.prob m
    rwa [TableOnly.inform_cov _ (by have := h.two m; omega) (h.meas m)]
  · filter_upwards [(widened_cost hK hα hα1).easy b Z mZ ℓ P h h0 η hη] with m hm
    have := h.prob m
    rwa [TableOnly.inform_width _ (h.meas m)]

end PriceOfTable
