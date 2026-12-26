import PolyPrice.DeployedRead
import CVNet.DeployedFixed
/-! # A fixed network and a fixed population

`deployed_read_fixed`: the readout map (the network's use of the input) and the population are held fixed and the sample grows. Then the
statement on the deployed model needs no assumption beyond those of the class: the training rule may change with the sample size, and the
threshold is the same for all of them. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice
open CVNet
open PriceOfTable (zq)
universe u

section
variable {κ : Const} {Z Θ E : Type u} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The instance made of a rule `S` with folds of size `b` and a population `P`. -/
def instOf {b : ℕ} (hb : 2 ≤ b) (P : Measure Z) [IsProbabilityMeasure P] (S : GDSpec Z Θ E κ.K b)
    (hS : GDHyp S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp) : Inst.{u} κ :=
  { b := b, two_le_b := hb, Z := Z, Θ := Θ, E := E, P := P, S := S, hyp := hS }

end

/-- **The reading interval for the deployed model, fixed network and population.** Fix the constants `κ`, a population `P` and a readout map
`rd`. There is one threshold `N` such that for every fold size `b ≥ N` and every balanced rule `S` with that readout map in the class of
`κ`: if the true variance is at least `σ²`, the reading interval covers `R(f_n)` with probability within `η` of `1-α`, covers `R̄` and
`R(f_n)` together with probability within `η` of `1-α`, and its average width is within a factor `1 ± η` of the exact one. -/
theorem deployed_read_fixed (κ : Const) {Z Θ E : Type u} [MeasurableSpace Z]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Z) [IsProbabilityMeasure P] (rd : Z → Θ →L[ℝ] E)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (b : ℕ) (hb : 2 ≤ b) (S : GDSpec Z Θ E κ.K b) (hS : GDHyp S P κ.T κ.A κ.C₀ κ.C κ.M κ.c κ.Cp) (h : ℕ) (w : ℝ) (all : Bool),
      N ≤ b → S.read = rd → (instOf hb P S hS).Balanced → ReadOK ρ b h w → σ ^ 2 ≤ (S.toCV κ.T).s2 P →
      |readCoverOf (instOf hb P S hS) (instOf hb P S hS).riskAll h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
      |readCoverTwo (instOf hb P S hS) (instOf hb P S hS).riskAll h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
      ENNReal.ofReal ((1 - η) * (2 * zq (α / 2) * √((S.toCV κ.T).s2 P / ((κ.K : ℝ) * b))))
        ≤ readWidth (instOf hb P S hS) h w all (zq (α / 2)) ∧
      readWidth (instOf hb P S hS) h w all (zq (α / 2))
        ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √((S.toCV κ.T).s2 P / ((κ.K : ℝ) * b)))) := by
  obtain ⟨N, H⟩ := deployed_read.{u} κ (fun q => ∫ z, ‖rd z‖ ^ q ∂P) h0 h1 hσ hρ hη
  refine ⟨N, fun b hb S hS h w all hN hrd hB hR hs => ?_⟩
  exact H (instOf hb P S hS) h w all hN hB (rowHyp_fixed hS (by have := κ.two_le_K; omega) (by omega) hrd) hR hs

end PolyPrice
