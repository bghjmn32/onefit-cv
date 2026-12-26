import CVNet.FineTuningRecipe
/-! # Every event in the conclusions is measurable and every integrand is integrable

The conclusions `BarsOK` speak of probabilities of events and of integrals over the sample. `BarsMeasurable` states that the events are measurable and the integrands integrable, so these are
probabilities and expectations in the usual sense. With a random seed the same facts are part of the conclusions (`SeedBars`).

* `smooth_optimizer_measurable`: every smooth optimizer, every number of samples per fold `b ≥ 2`, every batch schedule;
* `noisy_training_measurable`: the same with dropout or random augmentation in the training loss. -/

open MeasureTheory Finset Function

namespace CVNet

/-- The events in `BarsOK` are measurable and the integrands are integrable: for the interval from deletion retraining (`intVhat`, `cover`, `width`) and, for every choice `a` of source points and all signs `ξ`, for the two
intervals read from one training run (`readCover`, `readWidth` without signs, `readCoverSign`, `readWidthSign` with signs). -/
structure BarsMeasurable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) (D : ReadTab Z K b) : Prop where
  intVhat : Integrable A.Vhat (sampleLaw K b P)
  cover : ∀ z : ℝ, MeasurableSet {x | A.Rbar P x ∈ A.ci z x}
  width : Integrable (fun x => |√(max (A.Vhat x) 0) / √(A.s2 P) - 1|) (sampleLaw K b P)
  readCover : ∀ (z : ℝ) (m : ℕ) (a : Fin K → Finset (Fin b)), MeasurableSet {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatOf m a (D x a))}
  readCoverSign : ∀ (z : ℝ) (m : ℕ) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool),
    MeasurableSet {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(A.Dhat x + chatSignOf m a (fun _ => ξ) (D x a))}
  readWidth : ∀ m : ℕ, 1 ≤ m → m ≤ b → ∀ a ∈ srcs K b m, Integrable (fun x => |√(max (A.Dhat x + chatOf m a (D x a)) 0) / √(A.s2 P) - 1|) (sampleLaw K b P)
  readWidthSign : ∀ m : ℕ, 1 ≤ m → m ≤ b → ∀ a ∈ srcs K b m, ∀ ξ : Pt K b → Bool,
    Integrable (fun x => |√(max (A.Dhat x + chatSignOf m a (fun _ => ξ) (D x a)) 0) / √(A.s2 P) - 1|) (sampleLaw K b P)

/-- A measurable function of seed and data is measurable in the data when there is only one seed. -/
theorem measurable_unit_section {X : Type*} [MeasurableSpace X] {f : Unit × X → ℝ} (hf : Measurable f) : Measurable fun x => f ((), x) := hf.comp measurable_prodMk_left

/-- Joint measurability of losses and tables, together with the error bounds, gives all the measurability and integrability statements. -/
theorem BarsMeasurable.of {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {D : ReadTab Z K b} (H : SeedMeas (fun _ : Unit => A) fun _ => D)
    (hV : Integrable A.Vhat (sampleLaw K b P)) (hR : ∀ m : ℕ, 1 ≤ m → m ≤ b → ∃ r, ReadRad A P D m r) : BarsMeasurable A P D := by
  have mR : Measurable fun x => A.Rhat x := by
    have h := measurable_unit_section H.measurable_Rhat
    exact h
  have mB : Measurable fun x => A.Rbar P x := by
    have h := measurable_unit_section (H.measurable_Rbar P)
    exact h
  have mV : Measurable fun x => A.Vhat x := by
    have h := measurable_unit_section H.measurable_Vhat
    exact h
  have m1 : ∀ m a, Measurable fun x => A.Dhat x + chatOf m a (D x a) := fun m a => by
    have h := measurable_unit_section (H.measurable_seedVar m a)
    exact h
  have m2 : ∀ m a (ξ : Pt K b → Bool), Measurable fun x => A.Dhat x + chatSignOf m a (fun _ => ξ) (D x a) := fun m a ξ => by
    have h := measurable_unit_section (H.measurable_seedVarSign m (a, ξ))
    exact h
  have cov : ∀ V : (Pt K b → Z) → ℝ, Measurable V → ∀ z : ℝ, MeasurableSet {x | |√((K : ℝ) * b) * (A.Rhat x - A.Rbar P x)| ≤ z * √(V x)} := fun V hm z =>
    measurableSet_le (continuous_abs.measurable.comp ((mR.sub mB).const_mul _)) ((Real.continuous_sqrt.measurable.comp hm).const_mul z)
  have wid : ∀ V : (Pt K b → Z) → ℝ, Integrable V (sampleLaw K b P) → Integrable (fun x => |√(max (V x) 0) / √(A.s2 P) - 1|) (sampleLaw K b P) := fun V hi =>
    (((integrable_sqrt_posPart hi).div_const _).sub (integrable_const 1)).abs
  have mW : Measurable fun x => √(max (A.Vhat x) 0 / ((K : ℝ) * b)) := Real.continuous_sqrt.measurable.comp ((mV.max measurable_const).div_const _)
  have c1 : ∀ z : ℝ, MeasurableSet {x | A.Rbar P x ∈ A.ci z x} := fun z =>
    (measurableSet_le (mR.sub (mW.const_mul z)) mB).inter (measurableSet_le mB (mR.add (mW.const_mul z)))
  exact
    { intVhat := hV
      cover := c1
      width := wid (fun x => A.Vhat x) hV
      readCover := fun z m a => cov (fun x => A.Dhat x + chatOf m a (D x a)) (m1 m a) z
      readCoverSign := fun z m a ξ => cov (fun x => A.Dhat x + chatSignOf m a (fun _ => ξ) (D x a)) (m2 m a ξ) z
      readWidth := fun m h1 h2 a ha => by
        obtain ⟨r, hr⟩ := hR m h1 h2
        exact wid (fun x => A.Dhat x + chatOf m a (D x a)) (hr.int a ha)
      readWidthSign := fun m h1 h2 a ha ξ => by
        obtain ⟨r, hr⟩ := hR m h1 h2
        exact wid (fun x => A.Dhat x + chatSignOf m a (fun _ => ξ) (D x a)) (hr.intSign a ha ξ) }

/-- Fixed initial parameters, seen as a random draw with one outcome. -/
theorem seedInit_const {Θ : Type*} [NormedAddCommGroup Θ] [MeasurableSpace Θ] {K : ℕ} (init : Fin K → Θ) : SeedInit (∑ k, ‖init k‖) fun _ : Unit => init where
  meas _ := measurable_const
  bound _ k := single_le_sum (f := fun k => ‖init k‖) (fun _ _ => norm_nonneg _) (mem_univ k)

/-- A fixed batch schedule, seen as a random draw with one outcome. -/
theorem seedBatches_const {K b T : ℕ} {ρ : ℝ} {B : Fin K → ℕ → Finset (Pt K b)} (hB : TrainBatches K b T ρ B) : SeedBatches K b T ρ fun _ : Unit => B where
  meas _ _ _ := MeasurableSet.const _
  batches _ := hB

theorem trainSize_ne_zero {K b : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) : ((K : ℝ) - 1) * b ≠ 0 := by
  have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  nlinarith

/-- **All events in the conclusions are measurable and all integrands are integrable**, for every smooth optimizer, all `b ≥ 2`, all sample laws, all initial parameters and all batch schedules. -/
theorem smooth_optimizer_measurable {Z Θ Λ V H : Type} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : ParamModel Z Θ Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) {K : ℕ} (hK : 2 ≤ K) {b : ℕ} (hb : 2 ≤ b) (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (h : H) (init : Fin K → Θ) {ρ : ℝ}
    {B : Fin K → ℕ → Finset (Pt K b)} (hB : TrainBatches K b T ρ B) :
    BarsMeasurable ((M.setup l (O h) init B).cv T (M.regular l hO h init B)) P ((M.setup l (O h) init B).table T) := by
  obtain ⟨C, -, hC⟩ := smooth_optimizer_error M hO hK ρ (∑ k, ‖init k‖) one_pos
  have key := hC b hb P l h init B ((seedInit_const init).bound ()) hB
  exact BarsMeasurable.of (M.seedMeas l hO h (trainSize_ne_zero hK hb) (seedInit_const init) (seedBatches_const hB)) key.1.1 fun m h1 h2 => ⟨_, key.2 m h1 h2⟩

/-- **The same for training with dropout or random augmentation.** -/
theorem noisy_training_measurable {Z ι Λ V H : Type} [MeasurableSpace Z] [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {K T : ℕ} (M : NoisyModel Z ι Λ K T) {O : H → Optimizer (EuclideanSpace ℝ ι) V}
    (hO : SmoothFamily T O) (hK : 2 ≤ K) {b : ℕ} (hb : 2 ≤ b) (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (h : H) (init : Fin K → EuclideanSpace ℝ ι) {ρ : ℝ} {B : Fin K → ℕ → Finset (Pt K b)}
    (hB : TrainBatches K b T ρ B) : BarsMeasurable (M.cv l hO h init B) P ((M.setup l (O h) init B).table T) := by
  obtain ⟨C, -, hC⟩ := noisy_training_error M hO hK ρ (∑ k, ‖init k‖) one_pos
  have key := hC b hb P l h init B ((seedInit_const init).bound ()) hB
  exact BarsMeasurable.of (M.seedMeas l hO h (trainSize_ne_zero hK hb) (seedInit_const init) (seedBatches_const hB)) key.1.1 fun m h1 h2 => ⟨_, key.2 m h1 h2⟩

end CVNet
