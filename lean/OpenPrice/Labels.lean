import OpenPrice.Easy
import OpenPrice.Poly
import PriceLean.Exact
import PriceLean.Pivot
/-! # The analyst sees all labels and all held-out predictions: reduction to the table of held-out residuals

In both families the labels are independent of the residuals `1 - y_i f_{k(i)}(x_i)` and of the target, and
`f_{k(i)}(x_i) = y_i (1 - residual_i)`. So the labels can be moved into the independent seed. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

variable {p h K b : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- All labels of the sample. -/
def labels (x : Pt K b → Feat p × ℝ) : Pt K b → ℝ := fun i => (x i).2

/-- Probability that a confidence set `C`, computed from all labels, all held-out predictions and an independent seed
`u ~ ν`, covers the target `R̄`. -/
noncomputable def lpCoverage (η : ℝ) (ω : Fin h → ℝ) (P : Measure (Feat p × ℝ)) (ν : Measure 𝒰)
    (C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)) : ℝ :=
  ((sampleLaw K b P).prod ν).real {q | ((labels q.1, heldOut η ω q.1, q.2), Rbar (openRule p η ω) P q.1) ∈ C}

/-- Expected width (expected Lebesgue measure) of such a confidence set. -/
noncomputable def lpWidth (η : ℝ) (ω : Fin h → ℝ) (P : Measure (Feat p × ℝ)) (ν : Measure 𝒰)
    (C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)) : ℝ≥0∞ :=
  ∫⁻ q, volume {r : ℝ | ((labels q.1, heldOut η ω q.1, q.2), r) ∈ C} ∂((sampleLaw K b P).prod ν)

lemma measurable_labels : Measurable (labels (K := K) (b := b) (p := p)) :=
  Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)

/-! ## Integrals over a sample -/

/-- Integrals over a sample as integrals over normal numbers, signs, labels and the seed. -/
lemma lintegral_pop {X : Type*} [MeasurableSpace X] (ν' δ s σ : ℝ) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {F : (Pt K b → Feat p × ℝ) → X} (mF : Measurable F)
    {G : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) → X}
    (hG : ∀ w, (∀ j, w.1 j ^ 2 = 1) → F (mkSmp ν' δ s σ w) = G w) {Φ : X × 𝒰 → ℝ≥0∞} (mΦ : Measurable Φ) :
    ∫⁻ q, Φ (F q.1, q.2) ∂((sampleLaw K b (pop p ν' δ s σ)).prod ν)
      = ∫⁻ z, Φ (G (z.2.1, z.1), z.2.2) ∂(((stdTable K b).prod (signLaw p K b)).prod ((labelLaw K b).prod ν)) := by
  have mk := measurable_mkSmp (K := K) (b := b) (p := p) ν' δ s σ
  have e1 : (sampleLaw K b (pop p ν' δ s σ)).prod ν = ((srcLaw K b p).prod ν).map (Prod.map (mkSmp ν' δ s σ) id) := by
    rw [sampleLaw_pop]
    have := Measure.map_prod_map (srcLaw K b p) ν mk measurable_id
    rwa [Measure.map_id] at this
  have m1 : Measurable fun q : (Pt K b → Feat p × ℝ) × 𝒰 => Φ (F q.1, q.2) :=
    mΦ.comp ((mF.comp measurable_fst).prodMk measurable_snd)
  have e2 : ∀ᵐ q ∂(srcLaw K b p).prod ν, Φ (F (mkSmp ν' δ s σ q.1), q.2) = Φ (G q.1, q.2) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := srcLaw K b p) (ν := ν)).ae srcLaw_ae] with q hq
    rw [hG _ hq]
  rw [e1, lintegral_map m1 (mk.prodMap measurable_id)]
  refine (lintegral_congr_ae e2).trans ?_
  let e : ((Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) × 𝒰 ≃ᵐ
      ((Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) × (Pt K b → ℝ) × 𝒰 :=
    (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl 𝒰)).trans MeasurableEquiv.prodAssoc
  have mp : MeasurePreserving e ((srcLaw K b p).prod ν)
      (((stdTable K b).prod (signLaw p K b)).prod ((labelLaw K b).prod ν)) := by
    have h1 : MeasurePreserving Prod.swap (srcLaw K b p) (((stdTable K b).prod (signLaw p K b)).prod (labelLaw K b)) := by
      unfold srcLaw; exact Measure.measurePreserving_swap
    exact (measurePreserving_prodAssoc ((stdTable K b).prod (signLaw p K b)) (labelLaw K b) ν).comp
      (h1.prod (MeasurePreserving.id ν))
  exact mp.lintegral_comp_emb e.measurableEmbedding
    (fun z : ((Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) × (Pt K b → ℝ) × 𝒰 => Φ (G (z.2.1, z.1), z.2.2))

/-! ## The confidence set as a function of residuals, with the labels in the seed -/

/-- The confidence set read as a set in (residual table, (labels, seed), candidate value). -/
def resSet (C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)) : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ) :=
  {q | ((q.1.2.1, fun i => q.1.2.1 i * (1 - q.1.1 i), q.1.2.2), q.2) ∈ C}

lemma measurable_resMap : Measurable fun q : ((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ =>
    ((q.1.2.1, (fun i => q.1.2.1 i * (1 - q.1.1 i) : Pt K b → ℝ), q.1.2.2), q.2) := by
  refine Measurable.prodMk (Measurable.prodMk (by fun_prop) (Measurable.prodMk ?_ (by fun_prop))) measurable_snd
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable fun q : ((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ => q.1.2.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have h2 : Measurable fun q : ((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ => q.1.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  exact h1.mul (measurable_const.sub h2)

lemma measurableSet_resSet {C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    MeasurableSet (resSet C) := measurable_resMap hC

/-! ## The two families -/

/-- The hard family: `P_H(ϑ)`, with `x' = ν' y`, `x_u = y ζ_u` and `r = r₀ - ε (ϑ + σ₀ g)`. -/
noncomputable def hardPop (π : Prm h) (p : ℕ) (ν' ϑ : ℝ) : Measure (Feat p × ℝ) :=
  pop p ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀)

/-- The easy family: `P_E(ϑ)`, with `x' = 0`, `x_u = 0` and `r = λ₀ - ε (ϑ + √D g)`. -/
noncomputable def easyPop (K b : ℕ) (π : Prm h) (p : ℕ) (ϑ : ℝ) : Measure (Feat p × ℝ) :=
  pop p 0 0 (π.lam0 - eps p * ϑ) (eps p * √(π.D K b))

instance (π : Prm h) (p : ℕ) (ν' ϑ : ℝ) : IsProbabilityMeasure (hardPop π p ν' ϑ) := by unfold hardPop; infer_instance
instance (π : Prm h) (p : ℕ) (ϑ : ℝ) : IsProbabilityMeasure (easyPop K b π p ϑ) := by unfold easyPop; infer_instance

lemma ofReal_lpCoverage (η : ℝ) (ω : Fin h → ℝ) (P : Measure (Feat p × ℝ)) [IsProbabilityMeasure P] (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] (C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)) :
    ENNReal.ofReal (lpCoverage η ω P ν C) = ((sampleLaw K b P).prod ν)
      {q | ((labels q.1, heldOut η ω q.1, q.2), Rbar (openRule p η ω) P q.1) ∈ C} := by
  unfold lpCoverage; exact ofReal_measureReal

/-- Coverage on the hard family through `hardMap`. -/
theorem coverage_hard (hb : 1 ≤ b) {π : Prm h} {η ν' : ℝ} {ω : Fin h → ℝ} (hω : ∀ l, ω l ≠ 0)
    (hc : cst η ν' ω = π.cst K b p) (ϑ : ℝ) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ENNReal.ofReal (lpCoverage η ω (hardPop π p ν' ϑ) ν C)
      = ∫⁻ z, (resSet C).indicator 1 (((hardMap π p (ϑ, z.1)).1, z.2), (hardMap π p (ϑ, z.1)).2)
          ∂(((stdTable K b).prod (signLaw p K b)).prod ((labelLaw K b).prod ν)) := by
  have mT := measurable_openTable (K := K) (b := b) (p := p) η ω
  have mR : Measurable (Rbar (K := K) (b := b) (openRule p η ω) (hardPop π p ν' ϑ)) := measurable_Rbar_gen hb mT
  have mF : Measurable fun x : Pt K b → Feat p × ℝ =>
      ((labels x, heldOut η ω x), Rbar (openRule p η ω) (hardPop π p ν' ϑ) x) :=
    (measurable_labels.prodMk (measurable_heldOut η ω)).prodMk mR
  let Φ : (((Pt K b → ℝ) × (Pt K b → ℝ)) × ℝ) × 𝒰 → ℝ≥0∞ := fun q => C.indicator 1 ((q.1.1.1, q.1.1.2, q.2), q.1.2)
  have mΦ : Measurable Φ := (measurable_one.indicator hC).comp (by fun_prop)
  have mS : MeasurableSet {q : (Pt K b → Feat p × ℝ) × 𝒰 |
      ((labels q.1, heldOut η ω q.1, q.2), Rbar (openRule p η ω) (hardPop π p ν' ϑ) q.1) ∈ C} := by
    have : Measurable fun q : (Pt K b → Feat p × ℝ) × 𝒰 =>
        ((labels q.1, heldOut η ω q.1, q.2), Rbar (openRule p η ω) (hardPop π p ν' ϑ) q.1) :=
      ((measurable_labels.comp measurable_fst).prodMk
        (((measurable_heldOut η ω).comp measurable_fst).prodMk measurable_snd)).prodMk (mR.comp measurable_fst)
    exact this hC
  rw [ofReal_lpCoverage, ← lintegral_indicator_one mS]
  have key := lintegral_pop (K := K) (b := b) (p := p) ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) ν mF
    (G := fun w => ((w.1, fun i => w.1 i * (1 - (hardMap π p (ϑ, w.2)).1 i)), (hardMap π p (ϑ, w.2)).2)) (fun w hw => by
      have er : (fun j => π.r₀ - eps p * ϑ - eps p * π.σ₀ * w.2.1 j) = res0 π p ϑ w.2.1 := by
        funext j; unfold res0; ring
      have es : mkSmp ν' 1 (π.r₀ - eps p * ϑ) (eps p * π.σ₀) w = smp ν' w.1 (res0 π p ϑ w.2.1) w.2.2 := by
        unfold mkSmp; rw [er]; simp only [one_mul]
      have e1 : heldOut η ω (smp ν' w.1 (res0 π p ϑ w.2.1) w.2.2)
          = fun i => w.1 i * (1 - (hardMap π p (ϑ, w.2)).1 i) := by
        funext i
        rw [heldOut_smp η ν' _ _ hω hw, hc]; rfl
      have e2 : Rbar (openRule p η ω) (hardPop π p ν' ϑ) (smp ν' w.1 (res0 π p ϑ w.2.1) w.2.2)
          = (hardMap π p (ϑ, w.2)).2 := by
        unfold hardPop
        rw [Rbar_pop η ν' _ _ hω hw, hc, mul_pow]; rfl
      rw [es, e1, e2]; rfl) mΦ
  exact key

/-- Expected width on the easy family through the table of residuals. -/
theorem width_easy {π : Prm h} {η : ℝ} {ω : Fin h → ℝ} (hω : ∀ l, ω l ≠ 0) (ϑ : ℝ) (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] {C : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    lpWidth η ω (easyPop K b π p ϑ) ν C
      = ∫⁻ z, volume {r : ℝ | (((fun i => π.lam0 - eps p * (ϑ + √(π.D K b) * z.1 i)), z.2), r) ∈ resSet C}
          ∂((stdTable K b).prod ((labelLaw K b).prod ν)) := by
  have mF : Measurable fun x : Pt K b → Feat p × ℝ => (labels x, heldOut η ω x) :=
    measurable_labels.prodMk (measurable_heldOut η ω)
  let Φ : ((Pt K b → ℝ) × (Pt K b → ℝ)) × 𝒰 → ℝ≥0∞ := fun q => volume {r : ℝ | ((q.1.1, q.1.2, q.2), r) ∈ C}
  have mV : Measurable fun o : (Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰 => volume {r : ℝ | (o, r) ∈ C} :=
    measurable_measure_prodMk_left hC
  have mΦ : Measurable Φ := mV.comp (by fun_prop)
  have key := lintegral_pop (K := K) (b := b) (p := p) 0 0 (π.lam0 - eps p * ϑ) (eps p * √(π.D K b)) ν mF
    (G := fun w => (w.1, fun i => w.1 i * (1 - (π.lam0 - eps p * (ϑ + √(π.D K b) * w.2.1 i))))) (fun w hw => by
      have e1 := heldOut_easy (K := K) (b := b) (p := p) η hω (π.lam0 - eps p * ϑ) (eps p * √(π.D K b)) hw
      have e2 : labels (mkSmp 0 0 (π.lam0 - eps p * ϑ) (eps p * √(π.D K b)) w) = w.1 := rfl
      rw [e1, e2]
      refine Prod.ext rfl (funext fun i => ?_)
      show w.1 i * _ = w.1 i * _
      ring) mΦ
  refine key.trans ?_
  have mH : Measurable fun z : (Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰 =>
      volume {r : ℝ | (((fun i => π.lam0 - eps p * (ϑ + √(π.D K b) * z.1 i)), z.2), r) ∈ resSet C} := by
    have mW : Measurable fun o : (Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰 => volume {r : ℝ | (o, r) ∈ resSet C} :=
      measurable_measure_prodMk_left (measurableSet_resSet hC)
    have mm : Measurable fun z : (Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰 =>
        ((fun i => π.lam0 - eps p * (ϑ + √(π.D K b) * z.1 i) : Pt K b → ℝ), z.2) :=
      (Measurable.of_eval fun i => by fun_prop).prodMk measurable_snd
    exact mW.comp mm
  have mp : MeasurePreserving (Prod.map Prod.fst id) (((stdTable K b).prod (signLaw p K b)).prod ((labelLaw K b).prod ν))
      ((stdTable K b).prod ((labelLaw K b).prod ν)) := measurePreserving_fst.prod (MeasurePreserving.id _)
  exact mp.lintegral_comp mH

lemma measurable_hardFun (π : Prm h) (p : ℕ) : Measurable (hardMap (K := K) (b := b) π p) := by
  have h1 : ∀ (u : Fin p) (j : Pt K b), Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => q.2.2 u j :=
    fun u j => by
      have a : Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => q.2.2 := measurable_snd.comp measurable_snd
      have a2 : Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => q.2.2 u := (measurable_pi_apply u).comp a
      exact (measurable_pi_apply j).comp a2
  have h2 : ∀ j : Pt K b, Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => res0 π p q.1 q.2.1 j :=
    fun j => by
      have a : Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => q.2.1 := measurable_fst.comp measurable_snd
      have a2 : Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) => q.2.1 j := (measurable_pi_apply j).comp a
      unfold res0
      exact ((measurable_fst.add (a2.const_mul _)).const_mul _).const_sub _
  have h3 : Measurable fun q : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) =>
      (fun i => resOut (π.cst K b p) q.2.2 (res0 π p q.1 q.2.1) i : Pt K b → ℝ) :=
    Measurable.of_eval fun i => measurable_resOut _ h1 h2 i
  exact h3.prodMk (measurable_riskBar _ h1 h2 ((measurable_fst.const_mul _).const_sub _) _)

/-! ## The textbook interval

`R̂ ± t √(D̂/n)`, `n = K b`, as a confidence set computed from labels and held-out predictions. -/

section Textbook
variable {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- The losses `(y_i - f_{k(i)}(x_i))²` computed from the labels and the held-out predictions. -/
def lossOf (y f : Pt K b → ℝ) : Pt K b → ℝ := fun i => (y i - f i) ^ 2

/-- The interval `R̂ ± t √(D̂/n)`, `n = K b`, as a set of ((labels, held-out predictions, seed), value). The textbook
interval has `t = z_{α/2}`. -/
def ival (K b : ℕ) (𝒰 : Type*) (t : ℝ) : Set (((Pt K b → ℝ) × (Pt K b → ℝ) × 𝒰) × ℝ) :=
  {q | |Rhat (lossOf q.1.1 q.1.2.1) - q.2| ≤ t * √(Dhat (lossOf q.1.1 q.1.2.1) / ((K : ℝ) * b))}

lemma lossOf_eq (η : ℝ) (ω : Fin h → ℝ) (x : Pt K b → Feat p × ℝ) :
    lossOf (labels x) (heldOut η ω x) = lossTable (openRule p η ω) x := rfl

/-- The tables and targets for which the interval covers. -/
lemma measurableSet_cover (hb : 1 ≤ b) (η : ℝ) (ω : Fin h → ℝ) (P : Measure (Feat p × ℝ)) [IsProbabilityMeasure P] (t : ℝ) :
    MeasurableSet {x : Pt K b → Feat p × ℝ | |Rhat (lossTable (openRule p η ω) x) - Rbar (openRule p η ω) P x|
      ≤ t * √(Dhat (lossTable (openRule p η ω) x) / ((K : ℝ) * b))} := by
  have mT := measurable_openTable (K := K) (b := b) (p := p) η ω
  have mR : Measurable (Rbar (K := K) (b := b) (openRule p η ω) P) := measurable_Rbar_gen hb mT
  exact measurableSet_le ((measurable_Rhat.comp mT).sub mR).abs (((measurable_Dhat.comp mT).div_const _).sqrt.const_mul _)

/-- The seed plays no role for these intervals. -/
lemma ival_cover (hb : 1 ≤ b) (η : ℝ) (ω : Fin h → ℝ) (P : Measure (Feat p × ℝ)) [IsProbabilityMeasure P] (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] (t : ℝ) :
    lpCoverage η ω P ν (ival K b 𝒰 t) = (sampleLaw K b P).real {x | |Rhat (lossTable (openRule p η ω) x)
      - Rbar (openRule p η ω) P x| ≤ t * √(Dhat (lossTable (openRule p η ω) x) / ((K : ℝ) * b))} :=
  (measurePreserving_fst (μ := sampleLaw K b P) (ν := ν)).measureReal_preimage
    (measurableSet_cover hb η ω P t).nullMeasurableSet

/-- Expected width of the interval as an integral over samples. -/
lemma lpWidth_ival (η : ℝ) (ω : Fin h → ℝ) (P : Measure (Feat p × ℝ)) [IsProbabilityMeasure P] (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] (t : ℝ) :
    lpWidth η ω P ν (ival K b 𝒰 t) = ∫⁻ x : Pt K b → Feat p × ℝ,
      ENNReal.ofReal (2 * t * √(Dhat (lossTable (openRule p η ω) x) / ((K : ℝ) * b))) ∂sampleLaw K b P := by
  have mT := measurable_openTable (K := K) (b := b) (p := p) η ω
  have vol : ∀ T : Pt K b → ℝ, volume {r : ℝ | |Rhat T - r| ≤ t * √(Dhat T / ((K : ℝ) * b))}
      = ENNReal.ofReal (2 * t * √(Dhat T / ((K : ℝ) * b))) := fun T => by
    have : {r : ℝ | |Rhat T - r| ≤ t * √(Dhat T / ((K : ℝ) * b))}
        = Set.Icc (Rhat T - t * √(Dhat T / ((K : ℝ) * b))) (Rhat T + t * √(Dhat T / ((K : ℝ) * b))) := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this, Real.volume_Icc]; congr 1; ring
  have mw : Measurable fun x : Pt K b → Feat p × ℝ => 2 * t * √(Dhat (lossTable (openRule p η ω) x) / ((K : ℝ) * b)) :=
    ((measurable_Dhat.comp mT).div_const _).sqrt.const_mul _
  show ∫⁻ q : (Pt K b → Feat p × ℝ) × 𝒰, volume {r : ℝ | |Rhat (lossTable (openRule p η ω) q.1) - r|
    ≤ t * √(Dhat (lossTable (openRule p η ω) q.1) / ((K : ℝ) * b))} ∂((sampleLaw K b P).prod ν) = _
  simp only [vol]
  exact measurePreserving_fst.lintegral_comp mw.ennreal_ofReal

/-- **Expected width of the interval** on every population with square integrable losses: at most the width with the true
within-fold variance. -/
theorem ival_width (hK : 1 ≤ K) (hb : 2 ≤ b) (η : ℝ) (ω : Fin h → ℝ) (P : Measure (Feat p × ℝ)) [IsProbabilityMeasure P]
    (h2 : ∀ i : Pt K b, MemLp (fun x => lossTable (openRule p η ω) x i) 2 (sampleLaw K b P)) (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    lpWidth η ω P ν (ival K b 𝒰 t) ≤ ENNReal.ofReal (2 * t * √(Dn K b (openRule p η ω) P / ((K : ℝ) * b))) := by
  have mT := measurable_openTable (K := K) (b := b) (p := p) η ω
  obtain ⟨hi, hm⟩ := mean_Dhat hK hb mT h2
  have nD : ∀ x : Pt K b → Feat p × ℝ, 0 ≤ Dhat (lossTable (openRule p η ω) x) := fun x => Dhat_nonneg (by omega) _
  have hD : 0 ≤ Dn K b (openRule p η ω) P := by rw [← hm]; exact integral_nonneg nD
  have mX : Measurable fun x : Pt K b → Feat p × ℝ => √(Dhat (lossTable (openRule p η ω) x)) :=
    (measurable_Dhat.comp mT).sqrt
  have s2 : MemLp (fun x : Pt K b → Feat p × ℝ => √(Dhat (lossTable (openRule p η ω) x))) 2 (sampleLaw K b P) := by
    rw [memLp_two_iff_integrable_sq mX.aestronglyMeasurable]
    simpa only [Real.sq_sqrt (nD _)] using hi
  have hv := variance_nonneg (fun x : Pt K b → Feat p × ℝ => √(Dhat (lossTable (openRule p η ω) x))) (sampleLaw K b P)
  rw [variance_eq_sub s2] at hv
  simp only [Pi.pow_apply, Real.sq_sqrt (nD _), hm] at hv
  have key : ∫ x : Pt K b → Feat p × ℝ, √(Dhat (lossTable (openRule p η ω) x)) ∂sampleLaw K b P
      ≤ √(Dn K b (openRule p η ω) P) := (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have e0 : ∀ D : ℝ, 0 ≤ D → 2 * t * √(D / ((K : ℝ) * b)) = 2 * t / √((K : ℝ) * b) * √D :=
    fun D hD => by rw [Real.sqrt_div hD]; ring
  have iw : Integrable (fun x : Pt K b → Feat p × ℝ => 2 * t * √(Dhat (lossTable (openRule p η ω) x) / ((K : ℝ) * b)))
      (sampleLaw K b P) := by
    simp only [e0 _ (nD _)]
    exact (s2.integrable (by norm_num)).const_mul _
  rw [lpWidth_ival, ← ofReal_integral_eq_lintegral_ofReal iw (ae_of_all _ fun x => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [e0 _ (nD _), e0 _ hD]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-! ### The easy family: squared residuals are normal numbers bent by a small quadratic -/

/-- Coverage of `R̂ ± t √(D̂/n)` on a member of the easy family. -/
theorem ival_cover_easy (η : ℝ) {ω : Fin h → ℝ} (hω : ∀ l, ω l ≠ 0) (hK : 1 ≤ K) (hb : 1 ≤ b) {s σ : ℝ} (hs : s ≠ 0)
    (hσ : σ ≠ 0) (ν : Measure 𝒰) [IsProbabilityMeasure ν] (t : ℝ) :
    lpCoverage η ω (pop p 0 0 s σ) ν (ival K b 𝒰 t)
      = ((stdTable K b).map (bend (σ / (2 * s)))).real (pivotEv K b t) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have mB := measurable_bend (K := K) (b := b) (σ / (2 * s))
  have mV := measurableSet_pivotEv (K := K) (b := b) t
  rw [ival_cover hb, sampleLaw_pop, map_measureReal_apply (measurable_mkSmp 0 0 s σ) (measurableSet_cover hb η ω _ t),
    map_measureReal_apply mB mV, ← (mp_normals (K := K) (b := b) (p := p)).measureReal_preimage (mB mV).nullMeasurableSet]
  refine measureReal_congr ?_
  filter_upwards [srcLaw_ae] with w hw
  have e1 : lossTable (openRule p η ω) (mkSmp 0 0 s σ w)
      = fun i => (s ^ 2 + σ ^ 2) + (-2 * s * σ) * bend (σ / (2 * s)) w.2.1 i := by
    rw [lossTable_easy η hω s σ hw]; funext i; unfold bend; field_simp; ring
  have e2 : Rbar (openRule p η ω) (pop p 0 0 s σ) (mkSmp 0 0 s σ w) = s ^ 2 + σ ^ 2 := by
    unfold Rbar
    simp only [foldRisk_easy η hω s σ hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  show |Rhat (lossTable (openRule p η ω) (mkSmp 0 0 s σ w)) - Rbar (openRule p η ω) (pop p 0 0 s σ) (mkSmp 0 0 s σ w)|
    ≤ t * √(Dhat (lossTable (openRule p η ω) (mkSmp 0 0 s σ w)) / ((K : ℝ) * b)) ↔ _
  rw [e1, e2]
  exact pivot_affine hK hb _ (by simp [hs, hσ]) t _

/-- The losses of the easy family are square integrable. -/
lemma memLp_easy (η : ℝ) {ω : Fin h → ℝ} (hω : ∀ l, ω l ≠ 0) (s σ : ℝ) (i : Pt K b) :
    MemLp (fun x => lossTable (openRule p η ω) x i) 2 (sampleLaw K b (pop p 0 0 s σ)) := by
  have mT := measurable_openTable (K := K) (b := b) (p := p) η ω
  have mi : Measurable fun x : Pt K b → Feat p × ℝ => lossTable (openRule p η ω) x i := (measurable_pi_apply i).comp mT
  rw [sampleLaw_pop, memLp_map_measure_iff mi.aestronglyMeasurable (measurable_mkSmp 0 0 s σ).aemeasurable]
  have h1 : MemLp (fun g : ℝ => jEasy s σ g + (s ^ 2 + σ ^ 2)) 2 (gaussianReal 0 1) :=
    (memLp_jEasy s σ).add (memLp_const _)
  refine (memLp_congr_ae ?_).1 (h1.comp_measurePreserving (mp_normal (p := p) i))
  filter_upwards [srcLaw_ae] with w hw
  show jEasy s σ (w.2.1 i) + (s ^ 2 + σ ^ 2) = lossTable (openRule p η ω) (mkSmp 0 0 s σ w) i
  rw [lossTable_easy η hω s σ hw]; unfold jEasy; ring

/-! ### The easy family for many features -/

lemma eps_tendsto : Tendsto eps atTop (𝓝 0) := by
  unfold eps
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma eps_pos {p : ℕ} (hp : 1 ≤ p) : 0 < eps p := by
  unfold eps
  have : (0 : ℝ) < p := by exact_mod_cast hp
  positivity

/-- **Coverage on every member of the easy family**: for many features close to the exact coverage `tCover` on independent
normal losses. -/
theorem cover_near_easy.{w} (hK : 1 ≤ K) (hb : 1 ≤ b) {π : Prm h} (hl : 0 < π.lam0) (hD : 0 < π.D K b) (Λ t : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p → ∀ (η : ℝ) (ω : Fin h → ℝ), (∀ l, ω l ≠ 0) → ∀ ϑ : ℝ, |ϑ| ≤ Λ →
      ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν],
        |lpCoverage η ω (easyPop K b π p ϑ) ν (ival K b 𝒰 t) - tCover K b t| ≤ δ := by
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (bend_near K b hδ)
  have ev : ∀ᶠ e in 𝓝 (0 : ℝ), e * Λ < π.lam0 / 2 ∧ e * √(π.D K b) < r * π.lam0 := by
    have c1 : Continuous fun e : ℝ => e * Λ := by fun_prop
    have c2 : Continuous fun e : ℝ => e * √(π.D K b) := by fun_prop
    exact (c1.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hl)).and
      (c2.continuousAt.eventually_lt continuousAt_const (by simpa using mul_pos r0 hl))
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.1 (eps_tendsto.eventually ev)
  refine ⟨max p₁ 1, le_max_right _ _, fun p hp η ω hω ϑ hϑ 𝒰 _ ν _ => ?_⟩
  obtain ⟨h1, h2⟩ := hp₁ p ((le_max_left _ _).trans hp)
  have e0 := eps_pos ((le_max_right _ _).trans hp)
  have a1 := abs_le.1 hϑ
  have s0 : π.lam0 / 2 < π.lam0 - eps p * ϑ := by nlinarith
  have s1 : 0 < π.lam0 - eps p * ϑ := by linarith
  have σ0 : 0 < eps p * √(π.D K b) := mul_pos e0 (Real.sqrt_pos.2 hD)
  unfold easyPop
  rw [ival_cover_easy η hω hK hb s1.ne' σ0.ne' ν t, ← std_pivot hK hb]
  refine hr ?_ _ (measurableSet_pivotEv _)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith

/-- Squared residuals of the easy family have a sample variance that is a multiple of that of bent normal numbers. -/
lemma Dhat_lossTable_easy (η : ℝ) {ω : Fin h → ℝ} (hω : ∀ l, ω l ≠ 0) (hK : 1 ≤ K) (hb : 1 ≤ b) {s : ℝ} (hs : s ≠ 0) (σ : ℝ)
    {w : (Pt K b → ℝ) × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ)} (hw : ∀ j, w.1 j ^ 2 = 1) :
    Dhat (lossTable (openRule p η ω) (mkSmp 0 0 s σ w)) = (2 * s * σ) ^ 2 * Dhat (bend (σ / (2 * s)) w.2.1) := by
  have e1 : lossTable (openRule p η ω) (mkSmp 0 0 s σ w)
      = fun i => (s ^ 2 + σ ^ 2) + (-2 * s * σ) * bend (σ / (2 * s)) w.2.1 i := by
    rw [lossTable_easy η hω s σ hw]; funext i; unfold bend; field_simp; ring
  rw [e1, Dhat_affine hK hb]; ring

/-- **Expected width on the easy family from below**: for many data points and then many features at least `1 - ε` times
the width with the true within-fold variance. -/
theorem width_near_easy.{w} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop, ∀ π : Prm h, 0 < π.lam0 → 0 < π.D K b →
    ∀ Λ : ℝ, ∃ p₀ : ℕ, 1 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p → ∀ (η : ℝ) (ω : Fin h → ℝ), (∀ l, ω l ≠ 0) → ∀ ϑ : ℝ, |ϑ| ≤ Λ →
      ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (t : ℝ), 0 ≤ t →
        ENNReal.ofReal ((1 - ε) * (2 * t * √(Dn K b (openRule p η ω) (easyPop K b π p ϑ) / ((K : ℝ) * b))))
          ≤ lpWidth η ω (easyPop K b π p ϑ) ν (ival K b 𝒰 t) := by
  rcases le_or_gt 1 ε with h1 | h1
  · refine Eventually.of_forall fun b π _ _ Λ => ⟨1, le_rfl, fun p _ η ω _ ϑ _ 𝒰 _ ν _ t ht => ?_⟩
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
    exact zero_le
  have lim : Tendsto (fun b => (K : ℝ) * chiTail b (ε / 4)) atTop (𝓝 0) := by
    simpa using (chiTail_tendsto (s := ε / 4) (by linarith)).const_mul (K : ℝ)
  filter_upwards [lim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by linarith)), eventually_ge_atTop 1] with b hχ hb π hl hD Λ
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (bend_near K b (show (0 : ℝ) < ε / 8 by linarith))
  have ev : ∀ᶠ e in 𝓝 (0 : ℝ), e * Λ < π.lam0 / 2 ∧ e * √(π.D K b) < min r (√ε / 2) * π.lam0 := by
    have c1 : Continuous fun e : ℝ => e * Λ := by fun_prop
    have c2 : Continuous fun e : ℝ => e * √(π.D K b) := by fun_prop
    have r1 : 0 < min r (√ε / 2) := lt_min r0 (by positivity)
    exact (c1.continuousAt.eventually_lt continuousAt_const (by simpa using half_pos hl)).and
      (c2.continuousAt.eventually_lt continuousAt_const (by simpa using mul_pos r1 hl))
  obtain ⟨p₁, hp₁⟩ := eventually_atTop.1 (eps_tendsto.eventually ev)
  refine ⟨max p₁ 1, le_max_right _ _, fun p hp η ω hω ϑ hϑ 𝒰 _ ν _ t ht => ?_⟩
  obtain ⟨h2, h3⟩ := hp₁ p ((le_max_left _ _).trans hp)
  have e0 := eps_pos ((le_max_right _ _).trans hp)
  have a1 := abs_le.1 hϑ
  obtain ⟨s, hs⟩ : ∃ s, s = π.lam0 - eps p * ϑ := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = eps p * √(π.D K b) := ⟨_, rfl⟩
  have s1 : π.lam0 / 2 < s := by rw [hs]; nlinarith
  have s0 : 0 < s := by linarith
  have σ0 : 0 < σ := by rw [hσ]; exact mul_pos e0 (Real.sqrt_pos.2 hD)
  have c0 : σ / (2 * s) < min r (√ε / 2) := by
    rw [div_lt_iff₀ (by positivity)]
    rw [← hσ] at h3
    nlinarith [lt_min r0 (show 0 < √ε / 2 by positivity)]
  have c1 : (σ / (2 * s)) ^ 2 ≤ ε / 4 := by
    have h4 : σ / (2 * s) ≤ √ε / 2 := c0.le.trans (min_le_right _ _)
    calc (σ / (2 * s)) ^ 2 ≤ (√ε / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ = ε / 4 := by rw [div_pow, Real.sq_sqrt hε.le]; norm_num
  have n0 : (0 : ℝ) < (K : ℝ) * b := by
    have : (0 : ℝ) < K := by exact_mod_cast hK
    have : (0 : ℝ) < b := by exact_mod_cast hb
    positivity
  -- the sample variance is at least `1 - ε/4` times its mean with large probability
  let A : Set (Pt K b → ℝ) := {T | ε / 4 < |Dhat T - 1|}
  have mA : MeasurableSet A := measurableSet_lt measurable_const (measurable_Dhat.sub measurable_const).abs
  have mB := measurable_bend (K := K) (b := b) (σ / (2 * s))
  have pA : (stdTable K b).real (bend (σ / (2 * s)) ⁻¹' A) ≤ ε / 4 := by
    have h4 := hr (y := σ / (2 * s)) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; exact c0.trans_le (min_le_left _ _)) A mA
    rw [map_measureReal_apply mB mA] at h4
    have h5 := (abs_le.1 h4).2
    have h6 : (stdTable K b).real A ≤ K * chiTail b (ε / 4) := std_Dhat_tail hK (ε / 4)
    linarith
  let G : (Pt K b → ℝ) → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (2 * t * √((2 * s * σ) ^ 2 * Dhat (bend (σ / (2 * s)) g) / ((K : ℝ) * b)))
  have mG : Measurable G := ((((measurable_Dhat.comp mB).const_mul _).div_const _).sqrt.const_mul _).ennreal_ofReal
  have hw : lpWidth η ω (easyPop K b π p ϑ) ν (ival K b 𝒰 t) = ∫⁻ g, G g ∂stdTable K b := by
    have mF : Measurable fun x : Pt K b → Feat p × ℝ =>
        ENNReal.ofReal (2 * t * √(Dhat (lossTable (openRule p η ω) x) / ((K : ℝ) * b))) :=
      (((measurable_Dhat.comp (measurable_openTable η ω)).div_const _).sqrt.const_mul _).ennreal_ofReal
    unfold easyPop
    rw [lpWidth_ival, sampleLaw_pop, lintegral_map mF (measurable_mkSmp _ _ _ _), ← hs, ← hσ,
      ← (mp_normals (K := K) (b := b) (p := p)).lintegral_comp mG]
    refine lintegral_congr_ae ?_
    filter_upwards [srcLaw_ae] with w hw
    show ENNReal.ofReal _ = ENNReal.ofReal _
    rw [Dhat_lossTable_easy η hω hK hb s0.ne' σ hw]
  rw [hw]
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * t * √((2 * s * σ) ^ 2 * (1 - ε / 4) / ((K : ℝ) * b)) := ⟨_, rfl⟩
  have c00 : 0 ≤ c := by rw [hc]; positivity
  have cheb := mul_meas_ge_le_lintegral (μ := stdTable K b) mG (ENNReal.ofReal c)
  refine le_trans ?_ cheb
  have big : (stdTable K b).real (bend (σ / (2 * s)) ⁻¹' A)ᶜ ≤ (stdTable K b).real {g | ENNReal.ofReal c ≤ G g} := by
    refine measureReal_mono fun g hg => ENNReal.ofReal_le_ofReal ?_
    have h4 : |Dhat (bend (σ / (2 * s)) g) - 1| ≤ ε / 4 := not_lt.1 hg
    rw [hc]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4).1]) (sq_nonneg _)) n0.le)) (by positivity)
  rw [probReal_compl_eq_one_sub (mB mA)] at big
  rw [← ofReal_measureReal (μ := stdTable K b), ← ENNReal.ofReal_mul c00]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_left (show 1 - ε / 4 ≤ _ by linarith) c00))
  unfold easyPop
  rw [← hs, ← hσ, Dn_easy η hω s σ hK hb, hc]
  have q1 : 4 * s ^ 2 * σ ^ 2 + 2 * σ ^ 4 ≤ (2 * s * σ * (1 + ε / 4)) ^ 2 := by
    have h4 : σ ^ 2 ≤ ε / 4 * (2 * s) ^ 2 := by rwa [div_pow, div_le_iff₀ (by positivity)] at c1
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg σ), sq_nonneg (2 * s * σ * (ε / 4))]
  have q2 : √((4 * s ^ 2 * σ ^ 2 + 2 * σ ^ 4) / ((K : ℝ) * b)) ≤ 2 * s * σ * (1 + ε / 4) / √((K : ℝ) * b) := by
    rw [Real.sqrt_div' _ n0.le]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, q1⟩) (Real.sqrt_nonneg _)
  have q3 : 2 * s * σ * (1 - ε / 4) / √((K : ℝ) * b) ≤ √((2 * s * σ) ^ 2 * (1 - ε / 4) / ((K : ℝ) * b)) := by
    rw [Real.sqrt_div' _ n0.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity)) (Real.sqrt_nonneg _)
    nlinarith
  obtain ⟨u, hu⟩ : ∃ u, u = 2 * t * (2 * s * σ / √((K : ℝ) * b)) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  calc (1 - ε) * (2 * t * √((4 * s ^ 2 * σ ^ 2 + 2 * σ ^ 4) / ((K : ℝ) * b)))
      ≤ (1 - ε) * (2 * t * (2 * s * σ * (1 + ε / 4) / √((K : ℝ) * b))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q2 (by positivity)) (by linarith)
    _ = u * ((1 - ε) * (1 + ε / 4)) := by rw [hu]; ring
    _ ≤ u * ((1 - ε / 4) * (1 - ε / 4)) := mul_le_mul_of_nonneg_left (by nlinarith) u0
    _ = 2 * t * (2 * s * σ * (1 - ε / 4) / √((K : ℝ) * b)) * (1 - ε / 4) := by rw [hu]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q3 (by positivity)) (by linarith)

end Textbook

end OpenPrice
