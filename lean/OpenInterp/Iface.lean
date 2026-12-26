import OpenInterp.Defs
import OpenPrice.Limit
/-! # Interfaces between the parts of the proof

Every `def … : Prop` below is proved in one part and used as a hypothesis in the assembly:
part A (`Flow`): `SolFacts`, `FlowH`, `FlowE`; part B (`Hard`): `JointH`, `PivH`; part C (`Const`): `Consts`;
part E (`Easy`): `PatAll`, `TabE`, `PivE`; part D (`Main`): `Headline` from all of them. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

/-- All entries are signs. -/
def Signs {ι : Type*} (v : ι → ℝ) : Prop := ∀ i, v i = 1 ∨ v i = -1

/-- The good event: all entries are signs and every sign pattern occurs among the columns. -/
def Good {K b q : ℕ} (ζ : Fin q → Pt K b → ℝ) : Prop := (∀ u, Signs (ζ u)) ∧ AllPat ζ

/-- The whole `K × n` table of predictions from the labels and the held-out residuals: `y_i (1 - ρ_i)` for the held-out
points of fold `k`, and `y_i` for its training points, which are fitted exactly. -/
def tabOf {K b : ℕ} (y ρ : Pt K b → ℝ) (k : Fin K) (i : Pt K b) : ℝ := if i.1 = k then y i * (1 - ρ i) else y i

/-! ## Part A: training -/

/-- Existence, uniqueness and continuity of the solution of the interpolation equations. -/
def SolFacts : Prop := ∀ (K b q : ℕ) (a : ℝ) (ζ : Fin q → Pt K b → ℝ), 0 < a → Good ζ →
  (∀ A : ℝ, 0 ≤ A → ∀ (r : Pt K b → ℝ) (k : Fin K), ∃! s, IsSol A a ζ r k s) ∧
  ∀ k : Fin K, ContinuousOn (fun c : ℝ × (Pt K b → ℝ) => sol c.1 a ζ c.2 k) (Set.Ici 0 ×ˢ Set.univ)

/-- Training on the hard family: gradient flow converges to a unique limit with training error `0` on each of the `K`
training sets, and the predictions and the target are given by the interpolation equations. -/
def FlowH : Prop := ∀ (K b p q : ℕ) (ω ν σ : ℝ), 2 ≤ K → 1 ≤ b → 0 < ω →
  ∀ (y g : Pt K b → ℝ) (ζ : Fin p → Pt K b → ℝ), Signs y → Good ζ →
    let x : Pt K b → Feat (p + q) × ℝ := fun i => ptH p q ν σ (y i, g i, fun u => ζ u i)
    let r : Pt K b → ℝ := fun j => 1 - σ * g j
    AllFit ω x ∧ predTab ω x = tabOf y (resI (ν ^ 2 / 2) (ω ^ 2 / 2) ζ r) ∧
      Rbar (flowRule (p + q) ω) (popH p q ν σ) x = rskI (ν ^ 2 / 2) (ω ^ 2 / 2) ζ r 1 (σ ^ 2)

/-- Training on the easy family (no good feature: `A = 0`). -/
def FlowE : Prop := ∀ (K b p q : ℕ) (ω m σ d : ℝ), 2 ≤ K → 1 ≤ b → 0 < ω → 0 < d →
  ∀ (y g : Pt K b → ℝ) (ζ : Fin q → Pt K b → ℝ), Signs y → Good ζ →
    let x : Pt K b → Feat (p + q) × ℝ := fun i => ptE p q m σ d (y i, g i, fun u => ζ u i)
    let r : Pt K b → ℝ := fun j => m - σ * g j
    AllFit ω x ∧ predTab ω x = tabOf y (resI 0 (ω ^ 2 * d / 2) ζ r) ∧
      Rbar (flowRule (p + q) ω) (popE p q m σ d) x = rskI 0 (ω ^ 2 * d / 2) ζ r m (σ ^ 2)

/-! ## The random draws -/

/-- `n` standard normal numbers and `p × n` fair coins, all independent. -/
noncomputable def drawI (K b p : ℕ) : Measure ((Pt K b → ℝ) × (Fin p → Pt K b → ℝ)) :=
  (stdG (Pt K b)).prod (Measure.pi fun _ : Fin p => colLaw K b)

open Classical in
/-- `o` on the good event, `0` elsewhere. -/
noncomputable def gd {K b q : ℕ} {β : Type*} [Zero β] (ζ : Fin q → Pt K b → ℝ) (o : β) : β := if Good ζ then o else 0

/-! ## Part B: the hard family for many features -/

/-- Joint law of the table of held-out residuals and the target when the location is `N(0, τ_H²)`. -/
def JointH (π : IPrm) (K b : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
  TVLe (((gaussianReal 0 (Real.toNNReal (π.τH ^ 2))).prod (drawI K b p)).map
      fun c => gd c.2.2 (π.outH c.1 c.2.1 c.2.2 : (Pt K b → ℝ) × ℝ))
    ((linG (π.uu (K := K) (b := b))).map (π.post p)) η

/-- Law of the centred losses in their own units at a fixed location, uniformly over a bounded set of locations. -/
def PivH (π : IPrm) (K b : ℕ) : Prop := ∀ Λ η : ℝ, 0 < η → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ ϑ : ℝ, |ϑ| ≤ Λ →
  TVLe ((drawI K b p).map fun c => gd c.2 (π.piv p (π.outH ϑ c.1 c.2) : Pt K b → ℝ))
    (linG fun (i : Pt K b) c => π.uu (some i) c - π.uu none c) η

/-! ## Part E: the easy family for many features -/

/-- With many columns every sign pattern occurs. -/
def PatAll (K b : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
  1 - η ≤ (Measure.pi fun _ : Fin p => colLaw K b).real {ζ | Good ζ}

/-- Law of the table of held-out residuals on the easy family. -/
def TabE (π : IPrm) (K b : ℕ) : Prop := ∀ Λ η : ℝ, 0 < η → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ ϑ : ℝ, |ϑ| ≤ Λ →
  TVLe ((drawI K b (p ^ 2)).map fun c => gd c.2 ((π.outE ϑ c.1 c.2).1 : Pt K b → ℝ))
    ((stdG (Pt K b)).map fun g i => π.lam0 K b - eps p * (ϑ + √(π.D K b) * g i)) η

/-- Law of the centred losses in their own units on the easy family. -/
def PivE (π : IPrm) (K b : ℕ) : Prop := ∀ Λ η : ℝ, 0 < η → ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ ϑ : ℝ, |ϑ| ≤ Λ →
  TVLe ((drawI K b (p ^ 2)).map fun c => gd c.2 (π.piv p (π.outE ϑ c.1 c.2) : Pt K b → ℝ))
    ((stdG (Pt K b)).map fun g i => √(π.D K b) * g i) η

/-! ## Part C: covariances and constants -/

/-- Reference law of the table: `λ₀ - ε (ϑ + √D g_i)` with `ϑ ~ N(0, β)`. -/
noncomputable def easyRef (π : IPrm) (K b : ℕ) (β : ℝ) (p : ℕ) : Measure (Pt K b → ℝ) :=
  ((gaussianReal 0 (Real.toNNReal β)).prod (stdG (Pt K b))).map
    fun c i => π.lam0 K b - eps p * (c.1 + √(π.D K b) * c.2 i)

/-- Centre of the target given the table: `λ₀² - 2 λ₀ γ (λ₀ - avg t)`. -/
noncomputable def ctr (π : IPrm) (K b : ℕ) (γ : ℝ) (t : Pt K b → ℝ) : ℝ :=
  π.lam0 K b ^ 2 - 2 * π.lam0 K b * γ * (π.lam0 K b - (∑ i, t i) / ((K : ℝ) * b))

/-- The facts about the limit experiment used in the assembly. -/
structure Ref (π : IPrm) (K b : ℕ) (β γ s2 : ℝ) : Prop where
  β_pos : 0 < β
  s2_pos : 0 < s2
  /-- covariance of the limit table: `β`, plus `D` on the diagonal -/
  tab : ∀ i j : Pt K b, ∑ c, π.uu (some i) c * π.uu (some j) c = β + if i = j then π.D K b else 0
  /-- the target has the same covariance with every entry -/
  cross : ∃ κ₀ : ℝ, ∀ i : Pt K b, ∑ c, π.uu none c * π.uu (some i) c = κ₀
  /-- variance of the average of the table minus the target -/
  piv : ∑ c, ((∑ i : Pt K b, π.uu (some i) c) / ((K : ℝ) * b) - π.uu none c) ^ 2 = (π.D K b + π.C K b) / ((K : ℝ) * b)
  /-- the limit experiment is the reference experiment -/
  law : ∀ p : ℕ, 1 ≤ p → (linG (π.uu (K := K) (b := b))).map (π.post p)
    = gaussTarget (easyRef π K b β p) (ctr π K b γ) (Real.toNNReal ((2 * π.lam0 K b * eps p) ^ 2 * s2))

/-- Admissible constants whose factor `C / D` is as close to `r_K(x)` as we like, and whose conditional variance `s2` is as
close to `(D + C) / n` as we like. -/
def Consts : Prop := ∀ (K : ℕ) (x ε : ℝ), 3 ≤ K → 0 < x → 0 < ε → ε < 1 → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → 1 ≤ b ∧
  ∃ (π : IPrm) (β γ s2 : ℝ), π.Valid K b ∧ Ref π K b β γ s2 ∧ |π.C K b / π.D K b - rK K x| ≤ ε ∧
    (1 - ε) * ((π.D K b + π.C K b) / ((K : ℝ) * b)) ≤ s2

/-! ## Part D: the theorem -/

/-- Multiplier `t` times the usual estimate of the standard error, twice. -/
noncomputable def widC {K b : ℕ} {N : ℕ} (ω t : ℝ) (x : Pt K b → Feat N × ℝ) : ℝ :=
  2 * (t * √(Dhat (lossTable (flowRule N ω) x) / ((K : ℝ) * b)))

/-- **Training to zero error, all predictions revealed.** -/
def Headline.{w} : Prop := ∀ (K : ℕ) (κ α ε : ℝ), 3 ≤ K → 0 < κ → 0 < α → α < 1 → 0 < ε →
  ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ (Λ : ℝ) (p₀ : ℕ), 0 < Λ ∧ ∀ p : ℕ, p₀ ≤ p →
  ∃ (ω W : ℝ) (PE PH : ℝ → Measure (Feat (p + p ^ 2) × ℝ)), 0 < ω ∧ 0 < W ∧
    -- two families of laws of (features, label); labels are fair coins; on the hard family the base score carries no
    -- information on the label
    (∀ ϑ, IsProbabilityMeasure (PE ϑ) ∧ IsProbabilityMeasure (PH ϑ) ∧
      (PE ϑ).map Prod.snd = signCoin ∧ (PH ϑ).map Prod.snd = signCoin ∧
      (PH ϑ).map (fun z => (z.1.1, z.2)) = ((PH ϑ).map fun z => z.1.1).prod signCoin) ∧
    (∀ ϑ, |ϑ| ≤ Λ →
      -- (0) every model reaches training error zero, on both families
      1 - ε ≤ (sampleLaw K b (PE ϑ)).real {x | AllFit ω x} ∧ 1 - ε ≤ (sampleLaw K b (PH ϑ)).real {x | AllFit ω x} ∧
      -- (i) on the easy family the usual interval is right, and its width is `W` up to a factor `1 ± ε`
      |(sampleLaw K b (PE ϑ)).real {x | |Rhat (lossTable (flowRule _ ω) x) - Rbar (flowRule _ ω) (PE ϑ) x|
          ≤ widC ω (zq (α / 2)) x / 2} - (1 - α)| ≤ ε ∧
      1 - ε ≤ (sampleLaw K b (PE ϑ)).real {x | |widC ω (zq (α / 2)) x - W| ≤ ε * W} ∧
      -- (ii) on the hard family it covers too rarely
      |(sampleLaw K b (PH ϑ)).real {x | |Rhat (lossTable (flowRule _ ω) x) - Rbar (flowRule _ ω) (PH ϑ) x|
          ≤ widC ω (zq (α / 2)) x / 2} - (2 * (gaussianReal 0 1).real (Set.Iic (zq (α / 2) / √(1 + rK K κ))) - 1)| ≤ ε ∧
      -- (iv) `√(1 + r)` times the usual interval is enough on both families
      1 - α - ε ≤ (sampleLaw K b (PE ϑ)).real {x | |Rhat (lossTable (flowRule _ ω) x) - Rbar (flowRule _ ω) (PE ϑ) x|
          ≤ widC ω (√(1 + rK K κ) * zq (α / 2)) x / 2} ∧
      1 - α - ε ≤ (sampleLaw K b (PH ϑ)).real {x | |Rhat (lossTable (flowRule _ ω) x) - Rbar (flowRule _ ω) (PH ϑ) x|
          ≤ widC ω (√(1 + rK K κ) * zq (α / 2)) x / 2}) ∧
    -- (iii) every confidence set computed from all labels, the whole `K × n` table of predictions and an independent seed
    ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (S : Set (Obs K b 𝒰 × ℝ)), MeasurableSet S →
      (∀ ϑ, |ϑ| ≤ Λ → 1 - α ≤ covI ω (PH ϑ) ν S) →
      ∃ ϑ, |ϑ| ≤ Λ ∧ ENNReal.ofReal ((√(1 + rK K κ) - ε) * W) ≤ widI ω (PE ϑ) ν S

end OpenInterp
