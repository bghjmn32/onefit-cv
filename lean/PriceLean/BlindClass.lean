import PriceLean.BlindCases
import PriceLean.Class
/-! # The asymptotic price for learners with exogenous randomness -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable

section OneProblem
variable {𝒲 Z : Type*} [MeasurableSpace 𝒲] [MeasurableSpace Z] {K b : ℕ} {ω : Measure 𝒲}
  {P : Measure Z} {g : Learner 𝒲 Z K b}

/-- The target: average of the `K` fold risks. -/
noncomputable def gRbar (g : Learner 𝒲 Z K b) (P : Measure Z) (w : 𝒲) (x : Pt K b → Z) : ℝ :=
  (∑ k, gRisk g P w x k) / K

lemma Held.measurable_table (h : Held ω P g) :
    Measurable fun u : 𝒲 × (Pt K b → Z) => gTable g u.1 u.2 := Measurable.of_eval h.meas

variable [IsProbabilityMeasure ω] [IsProbabilityMeasure P]

theorem Held.mean_Dhat (hK : 1 ≤ K) (hb : 2 ≤ b) (h : Held ω P g) :
    Integrable (fun u : 𝒲 × (Pt K b → Z) => Dhat (gTable g u.1 u.2)) (ω.prod (sampleLaw K b P)) ∧
    ∫ u, Dhat (gTable g u.1 u.2) ∂ω.prod (sampleLaw K b P) = gD ω P g := by
  have h0 : ∀ p q : Pt K b, p ≠ q → p.1 = q.1 →
      ∫ u, gResid g P u.1 p u.2 * gResid g P u.1 q u.2 ∂ω.prod (sampleLaw K b P) = 0 := fun p q hpq hf => by
    rw [h.fubini, ← integral_zero 𝒲 ℝ (μ := ω)]
    refine integral_congr_ae ?_
    filter_upwards [h.cent] with w hw
    exact hw.same_fold hpq hf
  have m := mean_Dhat_abs hK hb (J := fun p (u : 𝒲 × (Pt K b → Z)) => gResid g P u.1 p u.2)
    (fun k u => gRisk g P u.1 u.2 k) (fun p => (h.resid p).2) h0
  have e : ∀ u : 𝒲 × (Pt K b → Z), (fun p => gResid g P u.1 p u.2 + gRisk g P u.1 u.2 p.1) = gTable g u.1 u.2 :=
    fun u => funext fun p => by unfold gResid; ring
  simp only [e] at m
  exact m

lemma gC_le_mu (hK : 2 ≤ K) (hb : 1 ≤ b) (h : Held ω P g) (hs : AvgSym ω P g) :
    gC ω P g ≤ mu K b * gD ω P g := by
  have h0 : 0 ≤ gD0 ω P g := by
    unfold gD0
    exact div_nonneg (Finset.sum_nonneg fun p _ => integral_nonneg fun z => sq_nonneg _) (by positivity)
  have := (blind_bounds hK hb h hs).2.2
  have h1 := mul_nonneg (mu_pos hK hb).le h0
  rw [mul_sub] at this
  linarith

end OneProblem

/-- A sequence of problems in the larger class: the exogenous state `w ~ ω m` is independent of
the data; the learner is blind to the split (`held`: the held-out fold does not take part in
building the model; `blind`: after averaging over the exogenous state only the number of training
points matters); `D̂` is relatively consistent; normal limit. -/
structure InBlindClass (K : ℕ) (b : ℕ → ℕ) {𝒲 Z : ℕ → Type} [∀ m, MeasurableSpace (𝒲 m)]
    [∀ m, MeasurableSpace (Z m)] (ω : ∀ m, Measure (𝒲 m)) (P : ∀ m, Measure (Z m))
    (g : ∀ m, Learner (𝒲 m) (Z m) K (b m)) : Prop where
  probW : ∀ m, IsProbabilityMeasure (ω m)
  prob : ∀ m, IsProbabilityMeasure (P m)
  size : Tendsto b atTop atTop
  two : ∀ m, 2 ≤ b m
  held : ∀ m, Held (ω m) (P m) (g m)
  blind : ∀ m, AvgSym (ω m) (P m) (g m)
  posD : ∀ m, 0 < gD (ω m) (P m) (g m)
  posS : ∀ m, 0 < gD (ω m) (P m) (g m) + gC (ω m) (P m) (g m)
  consistent : ∀ s : ℝ, 0 < s → Tendsto (fun m => ((ω m).prod (sampleLaw K (b m) (P m))).real
    {u | s * gD (ω m) (P m) (g m) < |Dhat (gTable (g m) u.1 u.2) - gD (ω m) (P m) (g m)|}) atTop (𝓝 0)
  normal : ∀ t : ℝ, Tendsto (fun m => ((ω m).prod (sampleLaw K (b m) (P m))).real
    {u | Rhat (gTable (g m) u.1 u.2) - gRbar (g m) (P m) u.1 u.2
      ≤ t * √((gD (ω m) (P m) (g m) + gC (ω m) (P m) (g m)) / ((K : ℝ) * b m))}) atTop (𝓝 (Phi t))

/-- Asymptotic validity on the larger class. -/
def TableOnly.ValidB {K : ℕ} (M : TableOnly K) (α : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (𝒲 Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (𝒲 m)) (_ : ∀ m, MeasurableSpace (Z m))
    (ω : ∀ m, Measure (𝒲 m)) (P : ∀ m, Measure (Z m)) (g : ∀ m, Learner (𝒲 m) (Z m) K (b m)),
    InBlindClass K b ω P g → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      1 - α - η ≤ covOn ((ω m).prod (sampleLaw K (b m) (P m))) (fun u => gTable (g m) u.1 u.2)
        (fun u => gRbar (g m) (P m) u.1 u.2) (M.law (b m)) (M.region (b m))

/-- For every sequence of problems in the larger class, the upper limit of expected width divided
by the textbook width is at most `lam`. -/
def TableOnly.CostLeB {K : ℕ} (M : TableOnly K) (α lam : ℝ) : Prop :=
  ∀ (b : ℕ → ℕ) (𝒲 Z : ℕ → Type) (_ : ∀ m, MeasurableSpace (𝒲 m)) (_ : ∀ m, MeasurableSpace (Z m))
    (ω : ∀ m, Measure (𝒲 m)) (P : ∀ m, Measure (Z m)) (g : ∀ m, Learner (𝒲 m) (Z m) K (b m)),
    InBlindClass K b ω P g → ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
      widthOn ((ω m).prod (sampleLaw K (b m) (P m))) (fun u => gTable (g m) u.1 u.2) (M.law (b m)) (M.region (b m))
        ≤ ENNReal.ofReal ((lam + η) * plainWidth ((K : ℝ) * b m) α (gD (ω m) (P m) (g m)))

theorem widened_validB {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (widened K α).ValidB α := by
  intro b 𝒲 Z m𝒲 mZ ω P g h η hη
  have := h.prob
  have := h.probW
  have hb : ∀ m, 1 ≤ b m := fun m => by have := h.two m; omega
  refine widened_valid_abs hK hα hα1 hb (μ := fun m => (ω m).prod (sampleLaw K (b m) (P m)))
    (fun m => inferInstance) (T := fun m u => gTable (g m) u.1 u.2) (R := fun m u => gRbar (g m) (P m) u.1 u.2)
    (fun m => ?_) h.consistent h.normal hη
  have := gC_le_mu hK (hb m) (h.held m) (h.blind m)
  linarith

theorem widened_costB {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (widened K α).CostLeB α √(1 + muLim K) := by
  intro b 𝒲 Z m𝒲 mZ ω P g h η hη
  have T : Tendsto (fun m => √(1 + mu K (b m))) atTop (𝓝 √(1 + muLim K)) :=
    (Real.continuous_sqrt.tendsto _).comp (((mu_tendsto hK).comp h.size).const_add 1)
  filter_upwards [T.eventually (gt_mem_nhds (by linarith : √(1 + muLim K) < √(1 + muLim K) + η))] with m hm
  have := h.prob m
  have := h.probW m
  obtain ⟨hi, he⟩ := (h.held m).mean_Dhat (by omega) (h.two m)
  refine (widened_width_abs (h.two m) (h.held m).measurable_table hi he hα hα1).trans (ENNReal.ofReal_le_ofReal ?_)
  have hb' : (0 : ℝ) < b m := by exact_mod_cast (by have := h.two m; omega : 0 < b m)
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  exact mul_le_mul_of_nonneg_right hm.le
    (plainWidth_pos (n := (K : ℝ) * b m) (by positivity) (h.posD m) hα hα1).le

section Det
variable {X 𝒰 : Type*} [MeasurableSpace X] [MeasurableSpace 𝒰] {K b : ℕ}

lemma integral_unit (μ : Measure X) [SFinite μ] (F : X → ℝ) :
    ∫ u : Unit × X, F u.2 ∂((Measure.dirac ()).prod μ) = ∫ x, F x ∂μ := by
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left ()).integral_map]

lemma real_unit (μ : Measure X) [SFinite μ] (s : Set X) :
    ((Measure.dirac ()).prod μ).real {u : Unit × X | u.2 ∈ s} = μ.real s := by
  have e : {u : Unit × X | u.2 ∈ s} = (univ : Set Unit) ×ˢ s := by ext u; simp
  rw [e, measureReal_prod_prod]; simp

lemma dropUnit_mp (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : (Unit × X) × 𝒰 => (q.1.2, q.2)) (((Measure.dirac ()).prod μ).prod ν) (μ.prod ν) :=
  (measurePreserving_snd (μ := Measure.dirac ()) (ν := μ)).prod (MeasurePreserving.id ν)

lemma covOn_unit (μ : Measure X) [IsProbabilityMeasure μ] {T : X → Pt K b → ℝ} {R : X → ℝ} (mT : Measurable T)
    (mR : Measurable R) (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)}
    (hC : MeasurableSet C) :
    covOn ((Measure.dirac ()).prod μ) (fun u : Unit × X => T u.2) (fun u => R u.2) ν C = covOn μ T R ν C := by
  have mS : MeasurableSet {q : X × 𝒰 | ((T q.1, q.2), R q.1) ∈ C} :=
    (((mT.comp measurable_fst).prodMk measurable_snd).prodMk (mR.comp measurable_fst)) hC
  unfold covOn Measure.real
  exact congrArg ENNReal.toReal ((dropUnit_mp μ ν).measure_preimage mS.nullMeasurableSet)

lemma widthOn_unit (μ : Measure X) [IsProbabilityMeasure μ] {T : X → Pt K b → ℝ} (mT : Measurable T)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    widthOn ((Measure.dirac ()).prod μ) (fun u : Unit × X => T u.2) ν C = widthOn μ T ν C := by
  have mf : Measurable fun q : X × 𝒰 => volume {r : ℝ | ((T q.1, q.2), r) ∈ C} :=
    (measurable_measure_prodMk_left hC).comp ((mT.comp measurable_fst).prodMk measurable_snd)
  exact (dropUnit_mp μ ν).lintegral_comp mf

end Det

/-- A deterministic rule that is symmetric in the training sample, viewed as a learner with a
trivial seed. -/
noncomputable def detL {Z : Type*} {K : ℕ} (b : ℕ) (ℓ : Rule Z) : Learner Unit Z K b := gSym b fun _ _ => ℓ

section DetEq
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]

lemma detL_gD : gD (Measure.dirac ()) P (detL (K := K) b ℓ) = Dn K b ℓ P := by
  unfold gD Dn
  congr 1
  exact Finset.sum_congr rfl fun p _ => integral_unit (sampleLaw K b P) fun x => resid ℓ P x p ^ 2

lemma detL_gC : gC (Measure.dirac ()) P (detL (K := K) b ℓ) = Cn K b ℓ P := by
  unfold gC Cn
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases hf : p.1 = q.1
  · rw [ite_eq_left hf, ite_eq_left hf]
  · rw [ite_eq_right hf, ite_eq_right hf]
    exact integral_unit (sampleLaw K b P) fun x => resid ℓ P x p * resid ℓ P x q

end DetEq

theorem InClass.toBlind {K : ℕ} {b : ℕ → ℕ} {Z : ℕ → Type} [∀ m, MeasurableSpace (Z m)]
    {ℓ : ∀ m, Rule (Z m)} {P : ∀ m, Measure (Z m)} (h : InClass K b ℓ P) :
    InBlindClass K b (fun _ => Measure.dirac ()) P (fun m => detL (b m) (ℓ m)) := by
  have := h.prob
  have hH : ∀ m, Held (Measure.dirac ()) (P m) (detL (K := K) (b m) (ℓ m)) := fun m =>
    held_sym (fun p => ((measurable_pi_apply p).comp (h.meas m)).comp measurable_snd)
      fun p => (h.sq m p).comp_measurePreserving measurePreserving_snd
  refine ⟨fun m => inferInstance, h.prob, h.size, h.two, hH, fun m => avgSym_sym (hH m), fun m => ?_,
    fun m => ?_, fun s hs => ?_, fun t => ?_⟩
  · rw [detL_gD]; exact h.posD m
  · rw [detL_gD, detL_gC]; exact h.posS m
  · simp only [detL_gD]
    refine (h.consistent s hs).congr fun m => ?_
    exact (real_unit (sampleLaw K (b m) (P m)) _).symm
  · simp only [detL_gD, detL_gC]
    refine (h.normal t).congr fun m => ?_
    exact (real_unit (sampleLaw K (b m) (P m)) _).symm

lemma TableOnly.ValidB.valid {K : ℕ} {M : TableOnly K} {α : ℝ} (hM : M.ValidB α) : M.Valid α := by
  intro b Z mZ ℓ P h η hη
  have := h.prob
  filter_upwards [hM b _ Z _ mZ _ P _ h.toBlind η hη] with m hm
  have mR : Measurable (Rbar (K := K) (b := b m) (ℓ m) (P m)) := by
    unfold Rbar
    exact (Finset.measurable_fun_sum _ fun k _ =>
      measurable_foldRisk_gen (by have := h.two m; omega) (h.meas m) k).div_const _
  exact hm.trans (covOn_unit (sampleLaw K (b m) (P m)) (h.meas m) mR (M.law (b m)) (M.meas (b m))).le

lemma TableOnly.CostLeB.costLe {K : ℕ} {M : TableOnly K} {α lam : ℝ} (hM : M.CostLeB α lam) :
    M.CostLe α lam := by
  intro b Z mZ ℓ P h η hη
  have := h.prob
  filter_upwards [hM b _ Z _ mZ _ P _ h.toBlind η hη] with m hm
  rw [detL_gD] at hm
  exact (widthOn_unit (sampleLaw K (b m) (P m)) (h.meas m) (M.law (b m)) (M.meas (b m))).ge.trans hm

theorem price_exact_blind {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ((widened K α).ValidB α ∧ (widened K α).CostLeB α √(1 + muLim K)) ∧
    ∀ (M : TableOnly K) (lam : ℝ), M.ValidB α → M.CostLeEasy α lam → √(1 + muLim K) ≤ lam :=
  ⟨⟨widened_validB hK hα hα1, widened_costB hK hα hα1⟩,
    fun M _ hV hC => cost_lower hK hα hα1 M hV.valid hC⟩

theorem price_isLeast_blind {K : ℕ} (hK : 2 ≤ K) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    IsLeast {lam : ℝ | ∃ M : TableOnly K, M.ValidB α ∧ M.CostLeB α lam} √(1 + muLim K) := by
  have h := price_exact_blind hK hα hα1
  exact ⟨⟨_, h.1.1, h.1.2⟩, fun lam ⟨M, hV, hC⟩ => h.2 M lam hV hC.costLe.easy⟩

end PriceOfTable
