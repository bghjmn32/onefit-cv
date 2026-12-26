import CVNet.OptimizerBars
import CVNet.SeedTransformer
/-! # Any smooth optimizer, with initial parameters and batches drawn at random

The seed `w` has any law `ν` on any measurable space and is independent of the data. The initial parameters are a bounded measurable function of the seed (`SeedInit`), the batches are a measurable
function of the seed (`SeedBatches`); hyperparameters and frozen weights are the same for all seeds. No measurability assumption on the outcome of training is made: in the register form the seed
enters only through the initial register and the batch weights, so losses and tables of readings are jointly measurable in seed and data (`ParamModel.seedMeas`).

* `smooth_optimizer_random_seed`: coverage and width of all three intervals, averaged over initial parameters, batches and data;
* `smooth_optimizer_random_seed_error`: the error bounds of the variance estimates, averaged in the same way. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet
universe v

namespace TrainSetup

section smooth
variable {Z Θ V : Type*} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {K b : ℕ} {U : TrainSetup Z Θ V K b} {T : ℕ}

theorem spec_grad_differentiable (h : U.Regular T) (t : ℕ) (z : Z) : Differentiable ℝ ((U.spec h).grad t z) := by
  have hgs : ContDiff ℝ ∞ (gradient (U.loss z)) :=
    ((InnerProductSpace.toDual ℝ Θ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp (contDiff_infty_iff_fderiv.1 (h.loss_smooth z)).2
  by_cases ht : t < T
  · have h1 : ContDiff ℝ ∞ fun r : Reg T Θ => -Reg.put (T := T) (t + 1) (gradient (U.loss z) (U.opt.param (U.opt.regState r t))) :=
      ((-Reg.put (T := T) (Θ := Θ) (t + 1)).contDiff).comp (hgs.comp (U.opt.param.contDiff.comp (h.state_smooth t ht.le)))
    exact h1.differentiable (by simp)
  · have h1 : (Reg.put (t + 1) : Θ →L[ℝ] Reg T Θ) = 0 := Reg.put_of_lt (by omega)
    have h2 : (U.spec h).grad t z = fun _ => 0 := by
      funext r
      show -Reg.put (T := T) (t + 1) _ = _
      rw [h1]
      simp
    rw [h2]
    exact differentiable_const _

theorem spec_score_differentiable (h : U.Regular T) (z : Z) : Differentiable ℝ ((U.spec h).score z) := by
  have h1 : ContDiff ℝ ∞ fun r : Reg T Θ => U.score z (U.opt.param (U.opt.regState r T)) :=
    (h.score_smooth z).comp (U.opt.param.contDiff.comp (h.state_smooth T le_rfl))
  exact h1.differentiable (by simp)

end smooth

end TrainSetup

section main
variable {Z Θ Λ : Type} [MeasurableSpace Z] [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} {Ω : Type v} [MeasurableSpace Ω]

/-- In the register form the procedures for the different seeds share loss, score and optimizer; the seed enters through the initial register and the batch weights only. -/
theorem ParamModel.seedTraining (M : ParamModel Z Θ Λ) (l : Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) (h : H) {K b : ℕ} {init : Ω → Fin K → Θ}
    {B : Ω → Fin K → ℕ → Finset (Pt K b)} {C₀ ρ : ℝ} (hi : SeedInit C₀ init) (hB : SeedBatches K b T ρ B) :
    SeedTraining ((M.setup l (O h) (fun _ : Fin K => 0) (fun _ _ => (∅ : Finset (Pt K b)))).spec (M.regular l hO h _ _))
      fun w => (M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w)) where
  read _ := rfl
  grad _ := rfl
  score _ := rfl
  init k := (Reg.put (T := T) (Θ := Θ) 0).continuous.measurable.comp (hi.meas k)
  α _ _ := measurable_const
  β _ _ := measurable_const
  γ _ _ := measurable_const
  wt k t s := hB.measurable_comp k t fun S => if s ∈ S then ((K : ℝ) - 1) * b / S.card else 0

/-- **Training with a smooth optimizer is jointly measurable in the seed and the data.** -/
theorem ParamModel.seedMeas (M : ParamModel Z Θ Λ) (l : Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) (h : H) {K b : ℕ} (hL : ((K : ℝ) - 1) * b ≠ 0) {init : Ω → Fin K → Θ}
    {B : Ω → Fin K → ℕ → Finset (Pt K b)} {C₀ ρ : ℝ} (hi : SeedInit C₀ init) (hB : SeedBatches K b T ρ B) :
    SeedMeas (fun w => (M.setup l (O h) (init w) (B w)).cv T (M.regular l hO h (init w) (B w))) fun w => (M.setup l (O h) (init w) (B w)).table T := by
  have h1 := (M.seedTraining l hO h hi hB).meas (fun t z => TrainSetup.spec_grad_differentiable _ t z) (fun z => TrainSetup.spec_score_differentiable _ z) T
  have e1 : (fun w => ((M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w))).toCV T)
      = fun w => (M.setup l (O h) (init w) (B w)).cv T (M.regular l hO h (init w) (B w)) := funext fun w => (TrainSetup.cv_eq_spec _ _ hL).symm
  have e2 : (fun w => ((M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w))).dfold T) = fun w => (M.setup l (O h) (init w) (B w)).table T :=
    funext fun w => TrainSetup.spec_dfold _ hL
  rwa [e1, e2] at h1

/-- **Error bars for models trained by any smooth optimizer, with initial parameters and batches drawn at random.** The setting is that of `smooth_optimizer_bars`; the number of steps, the batch fraction
`1/ρ`, the bound `C₀` on the initial parameters and the hyperparameters `h` do not depend on the seed. The seed has any law `ν` and is independent of the data. For all large `b` the conclusions `SeedBars`
hold with the good seeds `{w | σ² ≤ s²(w)}`: over seed and data, the interval from deletion retraining and the two intervals read from one training run cover with probability within
`η + P(s²(w) < σ²)` of `1 - α`, and over the good seeds the mean of `|width / ideal width - 1|` is at most `η`. All events are measurable and all integrands are integrable. -/
theorem smooth_optimizer_random_seed (M : ParamModel Z Θ Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) {K : ℕ} (hK : 2 ≤ K) (ρ C₀ : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (h : H)
      (init : Ω → Fin K → Θ) (B : Ω → Fin K → ℕ → Finset (Pt K b)), SeedInit C₀ init → SeedBatches K b T ρ B →
        SeedBars ν (fun w => (M.setup l (O h) (init w) (B w)).cv T (M.regular l hO h (init w) (B w))) P (fun w => (M.setup l (O h) (init w) (B w)).table T)
          {w | σ ^ 2 ≤ ((M.setup l (O h) (init w) (B w)).cv T (M.regular l hO h (init w) (B w))).s2 P} τ z α η := by
  obtain ⟨C, c, hC, hg, hs⟩ := smooth_optimizer_const M hO
  obtain ⟨n₀, hn⟩ := (trace_reading_random_seed.{0, v} (optConst K T hK ρ (‖(Reg.put 0 : Θ →L[ℝ] Reg T Θ)‖ * C₀) C hC c)).2 σ hσ z α hz τ hτ η hη
  refine ⟨max n₀ 2, fun b hb {Ω} _ ν _ P _ l h init B hi hB => ?_⟩
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  have hL : ((K : ℝ) - 1) * b ≠ 0 := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    nlinarith
  have e1 : (fun w => ((M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w))).toCV T)
      = fun w => (M.setup l (O h) (init w) (B w)).cv T (M.regular l hO h (init w) (B w)) := funext fun w => (TrainSetup.cv_eq_spec _ _ hL).symm
  have e2 : (fun w => ((M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w))).dfold T) = fun w => (M.setup l (O h) (init w) (B w)).table T :=
    funext fun w => TrainSetup.spec_dfold _ hL
  have hm := M.seedMeas l hO h hL hi hB
  rw [← e1, ← e2] at hm
  have key := hn ν b ((le_max_left _ _).trans hb) P (fun _ => 0) (fun w => (M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w)))
    (fun w => (M.inst hO hK hC hg hs hb2 P l h (init w) (B w) (hi.bound w) (hB.batches w)).toR.hyp) hm
  have e3 : ∀ w, ((M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w))).toCV T = (M.setup l (O h) (init w) (B w)).cv T (M.regular l hO h (init w) (B w)) :=
    fun w => congrFun e1 w
  have e4 : {w | σ ^ 2 ≤ (((M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w))).toCV T).s2 P}
      = {w | σ ^ 2 ≤ ((M.setup l (O h) (init w) (B w)).cv T (M.regular l hO h (init w) (B w))).s2 P} := by
    ext w
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, e3 w]
  rw [← e1, ← e2, ← e4]
  exact key

/-- **Errors of the variance estimates with initial parameters and batches drawn at random, no lower bound on the true variance.** For every `ε > 0` there is a constant `C` such that for all `b ≥ 2`, averaged over
seed and data: `E|V̂ - s²| ≤ C n^{-1/2+ε}` for deletion retraining, and for `1 ≤ m ≤ b` source points per fold the readings from one training run have mean absolute error at most
`C n^ε (m/n + m^{-1/2} + n^{-1/2})`. The truth `s²` is that of the procedure with the same seed. -/
theorem smooth_optimizer_random_seed_error (M : ParamModel Z Θ Λ) {O : H → Optimizer Θ V} {T : ℕ} (hO : SmoothFamily T O) {K : ℕ} (hK : 2 ≤ K) (ρ C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 2 ≤ b → ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (h : H)
      (init : Ω → Fin K → Θ) (B : Ω → Fin K → ℕ → Finset (Pt K b)), SeedInit C₀ init → SeedBatches K b T ρ B →
        SeedError ν P {()} (fun _ (q : Ω × (Pt K b → Z)) => ((M.setup l (O h) (init q.1) (B q.1)).cv T (M.regular l hO h (init q.1) (B q.1))).Vhat q.2
          - ((M.setup l (O h) (init q.1) (B q.1)).cv T (M.regular l hO h (init q.1) (B q.1))).s2 P) (C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ b → SeedRead ν (fun w => (M.setup l (O h) (init w) (B w)).cv T (M.regular l hO h (init w) (B w))) P (fun w => (M.setup l (O h) (init w) (B w)).table T) m
          (C * ((K : ℝ) * b) ^ ε * ((m : ℝ) / ((K : ℝ) * b) + 1 / √(m : ℝ) + 1 / √((K : ℝ) * b))) := by
  obtain ⟨C, c, hC, hg, hs⟩ := smooth_optimizer_const M hO
  obtain ⟨C', hC0, h1⟩ := (trace_reading_random_seed.{0, v} (optConst K T hK ρ (‖(Reg.put 0 : Θ →L[ℝ] Reg T Θ)‖ * C₀) C hC c)).1 ε hε
  refine ⟨C', hC0, fun b hb2 {Ω} _ ν _ P _ l h init B hi hB => ?_⟩
  have hL : ((K : ℝ) - 1) * b ≠ 0 := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    nlinarith
  have e1 : (fun w => ((M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w))).toCV T)
      = fun w => (M.setup l (O h) (init w) (B w)).cv T (M.regular l hO h (init w) (B w)) := funext fun w => (TrainSetup.cv_eq_spec _ _ hL).symm
  have e2 : (fun w => ((M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w))).dfold T) = fun w => (M.setup l (O h) (init w) (B w)).table T :=
    funext fun w => TrainSetup.spec_dfold _ hL
  have e3 : ∀ w, ((M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w))).toCV T = (M.setup l (O h) (init w) (B w)).cv T (M.regular l hO h (init w) (B w)) :=
    fun w => congrFun e1 w
  have hm := M.seedMeas l hO h hL hi hB
  rw [← e1, ← e2] at hm
  have key := h1 ν b hb2 P (fun _ => 0) (fun w => (M.setup l (O h) (init w) (B w)).spec (M.regular l hO h (init w) (B w)))
    (fun w => (M.inst hO hK hC hg hs hb2 P l h (init w) (B w) (hi.bound w) (hB.batches w)).toR.hyp) hm
  rw [← e1, ← e2]
  simp only [← e3]
  exact key

end main

end CVNet
