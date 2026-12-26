import PriceLean.Memo
import PriceLean.Class
/-! # Methods that see the full loss matrix: the asymptotic price -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

/-- A method that reads the full `K × n` loss matrix. It sees the fold size and the matrix, not
the rule nor the population. -/
structure FullReader (K : ℕ) where
  seed : ℕ → Type
  mSeed : ∀ b, MeasurableSpace (seed b)
  law : ∀ b, @Measure (seed b) (mSeed b)
  probLaw : ∀ b, @IsProbabilityMeasure (seed b) (mSeed b) (law b)
  region : ∀ b, Set (((Fin K → Pt K b → ℝ) × seed b) × ℝ)
  meas : ∀ b, @MeasurableSet _ (@Prod.instMeasurableSpace _ _
    (@Prod.instMeasurableSpace _ _ inferInstance (mSeed b)) inferInstance) (region b)

attribute [instance] FullReader.mSeed FullReader.probLaw

/-- Asymptotic validity on the whole class. -/
def FullReader.Valid {K : ℕ} (M : FullReader K) (α : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
    (P : ∀ m, Measure (Z m)), InClass K b ℓ P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      1 - α - η ≤ coverageFull K (b m) (ℓ m) (P m) (M.law (b m)) (M.region (b m))

/-- For every sequence of problems in the class, the upper limit of expected width divided by the
textbook width is at most `lam`. -/
def FullReader.CostLe {K : ℕ} (M : FullReader K) (α lam : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
    (P : ∀ m, Measure (Z m)), InClass K b ℓ P → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      meanWidthFull K (b m) (ℓ m) (P m) (M.law (b m)) (M.region (b m))
        ≤ ENNReal.ofReal ((lam + η) * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (ℓ m) (P m)))

/-- The same requirement for sequences with `C_n = 0` only. -/
def FullReader.CostLeEasy {K : ℕ} (M : FullReader K) (α lam : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (Z m)) (ℓ : ∀ m, Rule (Z m))
    (P : ∀ m, Measure (Z m)), InClass K b ℓ P → (∀ m, Cn K (b m) (ℓ m) (P m) = 0) →
      ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      meanWidthFull K (b m) (ℓ m) (P m) (M.law (b m)) (M.region (b m))
        ≤ ENNReal.ofReal ((lam + η) * plainWidth ((K : ℝ) * b m) α (Dn K (b m) (ℓ m) (P m)))

/-- Extracts the loss table from the full matrix: entry `p` uses the model of its own fold. -/
def diag {K b : ℕ} (F : Fin K → Pt K b → ℝ) : Pt K b → ℝ := fun p => F p.1 p

lemma measurable_diag {K b : ℕ} : Measurable (diag (K := K) (b := b)) := by
  refine Measurable.of_eval fun p => ?_
  exact (measurable_pi_apply p).comp (measurable_pi_apply p.1)

lemma diag_fullLoss {Z : Type*} {K b : ℕ} (ℓ : Rule Z) (x : Pt K b → Z) :
    diag (fullLoss ℓ x) = lossTable ℓ x := rfl

/-- A method that reads only the loss table, viewed as one that reads the full matrix. -/
def TableOnly.toFull {K : ℕ} (M : TableOnly K) : FullReader K where
  seed := M.seed
  mSeed := M.mSeed
  law := M.law
  probLaw := M.probLaw
  region b := {y | ((diag y.1.1, y.1.2), y.2) ∈ M.region b}
  meas b := by
    have : Measurable fun y : ((Fin K → Pt K b → ℝ) × M.seed b) × ℝ => ((diag y.1.1, y.1.2), y.2) :=
      ((measurable_diag.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    exact this (M.meas b)

lemma TableOnly.toFull_valid {K : ℕ} {M : TableOnly K} {α : ℝ} (h : M.Valid α) : M.toFull.Valid α :=
  fun b Z mZ ℓ P hc η hη => h b Z mZ ℓ P hc η hη

lemma TableOnly.toFull_cost {K : ℕ} {M : TableOnly K} {α lam : ℝ} (h : M.CostLe α lam) :
    M.toFull.CostLe α lam := fun b Z mZ ℓ P hc η hη => h b Z mZ ℓ P hc η hη

lemma FullReader.CostLe.easy {K : ℕ} {M : FullReader K} {α lam : ℝ} (h : M.CostLe α lam) :
    M.CostLeEasy α lam := fun b Z mZ ℓ P hc _ => h b Z mZ ℓ P hc

section One
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]

lemma prob_memo (hℓ : Measurable (lossTable (K := K) (b := b) ℓ))
    (hR : Measurable (Rbar (K := K) (b := b) ℓ P)) {S : Set ((Pt K b → ℝ) × ℝ)} (hS : MeasurableSet S) :
    (sampleLaw K b (lift P)).real {x | (lossTable (memo ℓ) x, Rbar (memo ℓ) (lift P) x) ∈ S}
      = (sampleLaw K b P).real {x | (lossTable ℓ x, Rbar ℓ P x) ∈ S} := by
  have mS : MeasurableSet {x : Pt K b → Z | (lossTable ℓ x, Rbar ℓ P x) ∈ S} := (hℓ.prodMk hR) hS
  rw [← (forget_mp P).measureReal_preimage mS.nullMeasurableSet]
  refine measureReal_congr ?_
  filter_upwards [table_memo_ae (ℓ := ℓ) (P := P)] with x hx
  change (lossTable (memo ℓ) x, Rbar (memo ℓ) (lift P) x) ∈ S ↔ (lossTable ℓ (forget x), Rbar ℓ P (forget x)) ∈ S
  rw [hx, Rbar_memo]

end One

theorem InClass.memo {K : ℕ} {b : ℕ → ℕ} {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)]
    {ℓ : ∀ m, Rule (Z m)} {P : ∀ m, Measure (Z m)} (h : InClass K b ℓ P) :
    InClass K b (fun m => PriceOfTable.memo (ℓ m)) (fun m => lift (P m)) := by
  have := h.prob
  have hb : ∀ m, 1 ≤ b m := fun m => by have := h.two m; omega
  have hr : ∀ m (p : Pt K (b m)), MemLp (fun x => resid (ℓ m) (P m) x p) 2 (sampleLaw K (b m) (P m)) :=
    fun m => memLp_resid_gen (hb m) (h.meas m) (h.sq m)
  have mR : ∀ m, Measurable (Rbar (K := K) (b := b m) (ℓ m) (P m)) := fun m =>
    measurable_Rbar_gen (hb m) (h.meas m)
  refine ⟨fun m => inferInstance, h.size, h.two, fun m => measurable_table_memo (h.meas m), fun m p => ?_,
    fun m => ?_, fun m => ?_, fun s hs => ?_, fun t => ?_⟩
  · refine MemLp.ae_eq ?_ ((h.sq m p).comp_measurePreserving (forget_mp (P m)))
    filter_upwards [table_memo_ae (ℓ := ℓ m) (P := P m)] with x hx
    simp only [Function.comp_apply, hx]
  · rw [Dn_memo (hr m)]; exact h.posD m
  · rw [Dn_memo (hr m), Cn_memo (hr m)]; exact h.posS m
  · refine (h.consistent s hs).congr fun m => ?_
    rw [Dn_memo (hr m)]
    have mS : MeasurableSet {q : (Pt K (b m) → ℝ) × ℝ |
        s * Dn K (b m) (ℓ m) (P m) < |Dhat q.1 - Dn K (b m) (ℓ m) (P m)|} :=
      measurableSet_lt measurable_const ((measurable_Dhat.comp measurable_fst).sub measurable_const).abs
    exact (prob_memo (h.meas m) (mR m) mS).symm
  · refine (h.normal t).congr fun m => ?_
    rw [Dn_memo (hr m), Cn_memo (hr m)]
    have mS : MeasurableSet {q : (Pt K (b m) → ℝ) × ℝ | Rhat q.1 - q.2
        ≤ t * √((Dn K (b m) (ℓ m) (P m) + Cn K (b m) (ℓ m) (P m)) / ((K : ℝ) * b m))} :=
      measurableSet_le ((measurable_Rhat.comp measurable_fst).sub measurable_snd) measurable_const
    exact (prob_memo (h.meas m) (mR m) mS).symm

theorem cost_lower_full {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (M : FullReader K) {lam : ℝ}
    (hV : M.Valid α) (hC : M.CostLeEasy α lam) : √(1 + muLim K) ≤ lam := by
  by_contra hlt
  obtain ⟨η, Z, mZ, ℓ, P₀, P₁, hη, c0, c1, d0, -, e0, -, -, W⟩ :=
    hard_pair hK (fun _ => 0) hα hα1 (not_le.1 hlt)
  have r0 : ∀ m (p : Pt K (m + 2)), MemLp (fun x => resid (ℓ m) (P₀ m) x p) 2 (sampleLaw K (m + 2) (P₀ m)) :=
    fun m => by have := c0.prob m; exact memLp_resid_gen (by omega) (c0.meas m) (c0.sq m)
  have e0' : ∀ m, Cn K (m + 2) (memo (ℓ m)) (lift (P₀ m)) = 0 := fun m => by
    have := c0.prob m; rw [Cn_memo (r0 m)]; exact e0 m
  refine W (fun m => M.seed (m + 2)) (fun m => M.mSeed _) (fun m => M.law (m + 2)) (fun m => M.probLaw _)
    (fun m => ignoreExtra 0 (fillPre (M.region (m + 2))))
    (fun m => measurableSet_ignoreExtra 0 (measurableSet_fillPre (M.meas _))) ?_ ?_
  · filter_upwards [hV _ _ _ _ _ c1.memo η hη] with m hm
    have := c1.prob m
    have mR : Measurable (Rbar (K := K) (b := m + 2) (ℓ m) (P₁ m)) := measurable_Rbar_gen (by omega) (c1.meas m)
    have mC := measurableSet_fillPre (M.meas (m + 2))
    rw [coverageFull_eq (memo_train (ℓ m)), coverage_memo (c1.meas m) mR mC] at hm
    rwa [coverage_ignoreExtra (c1.meas m) 0 (P₁ m) mR _ mC]
  · filter_upwards [hC _ _ _ _ _ c0.memo e0' η hη] with m hm
    have := c0.prob m
    have mC := measurableSet_fillPre (M.meas (m + 2))
    rw [meanWidthFull_eq (memo_train (ℓ m)), meanWidth_memo (c0.meas m) mC, Dn_memo (r0 m), d0] at hm
    rwa [meanWidth_ignoreExtra (c0.meas m) 0 (P₀ m) _ mC]

theorem price_exact_full {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ((widened K α).toFull.Valid α ∧ (widened K α).toFull.CostLe α √(1 + muLim K)) ∧
    ∀ (M : FullReader K) (lam : ℝ), M.Valid α → M.CostLeEasy α lam → √(1 + muLim K) ≤ lam :=
  ⟨⟨TableOnly.toFull_valid (widened_valid hK hα hα1), TableOnly.toFull_cost (widened_cost hK hα hα1)⟩,
    fun M _ hV hC => cost_lower_full hK hα hα1 M hV hC⟩

theorem price_isLeast_full {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {lam : ℝ | ∃ M : FullReader K, M.Valid α ∧ M.CostLe α lam} √(1 + muLim K) := by
  have h := price_exact_full hK hα hα1
  exact ⟨⟨_, h.1.1, h.1.2⟩, fun lam ⟨M, hV, hC⟩ => h.2 M lam hV hC.easy⟩

end PriceOfTable
