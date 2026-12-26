import CVBasics.Ext.TwoPoint
import CVBasics.Models.MomentRule
import CVBasics.Models.RidgeLogistic

/-! # Statements on impossibility for moment rules -/

open MeasureTheory ProbabilityTheory Filter Topology

namespace CVBasics.Statements.Section02

open TwoPoint Linear

section Defs
open Finset Linear

/-- The count of fold `t`, `S_t = Σ_{i∈I_t} e_i`. -/
def foldCount {K b : ℕ} (E : Slot K b → ℝ) (t : Fin K) : ℝ := ∑ r : Fin b, E (t, r)

/-- The event `{S = s}` that the vector of counts equals `s`. -/
def countIs {K b : ℕ} (s : Fin K → ℕ) : Set (Slot K b → ℝ) := {E | ∀ t, foldCount E t = s t}

/-- A 0–1 table. -/
def IsZeroOneTable {K b : ℕ} (E : Slot K b → ℝ) : Prop := ∀ i, E i = 0 ∨ E i = 1

/-- The central interval of one coordinate, `{0 ≤ s ≤ b : |s − b/2| ≤ C√b}`. -/
noncomputable def centerSet (b : ℕ) (C : ℝ) : Finset ℕ :=
  (range (b + 1)).filter fun s => |(s : ℝ) - b / 2| ≤ C * Real.sqrt b

/-- The central box `{s : ‖s − b1/2‖∞ ≤ C√b}` (every coordinate in `0..b`; for large `b` it is
the whole box in `ℤ^k`). -/
noncomputable def box (K b : ℕ) (C : ℝ) : Finset (Fin K → ℕ) := Fintype.piFinset fun _ => centerSet b C

/-- The size of the orbit, `M(s) = Π_a C(b, s_a)`. -/
def orbit {K : ℕ} (b : ℕ) (s : Fin K → ℕ) : ℕ := ∏ t, Nat.choose b (s t)

/-- The row law `N_d(0, I_d)`. -/
noncomputable def stdRow (d : ℕ) : Measure (Row d) := multivariateGaussian 0 1

instance (d : ℕ) : IsProbabilityMeasure (stdRow d) := by unfold stdRow; infer_instance

/-- Condition on the dimension ratio: `d_b / L → γ`, `L = (k−1)b`. -/
def RatioA5 (K : ℕ) (d : ℕ → ℕ) (γ : ℝ) : Prop :=
  Tendsto (fun b : ℕ => (d b : ℝ) / (((K : ℝ) - 1) * b)) atTop (𝓝 γ)

/-- The constant `q > 0` that solves `λq + q/(1+γq) = 1`. -/
def IsQRoot (γ lam q : ℝ) : Prop := 0 < q ∧ lam * q + q / (1 + γ * q) = 1

/-- `u = γq²/(1+γq)²`. -/
noncomputable def uConst (γ q : ℝ) : ℝ := γ * q ^ 2 / (1 + γ * q) ^ 2

/-- `q₂ = q²/(1−u)`. -/
noncomputable def q2Const (γ q : ℝ) : ℝ := q ^ 2 / (1 - uConst γ q)

/-- `α_k = (k−2)/(k−1)`. -/
noncomputable def alphaK (K : ℕ) : ℝ := ((K : ℝ) - 2) / ((K : ℝ) - 1)

/-- `H_λ = (1−u)/(1−α_k u)`. -/
noncomputable def Hlam (K : ℕ) (γ q : ℝ) : ℝ := (1 - uConst γ q) / (1 - alphaK K * uConst γ q)

/-- The three rules: a fixed direction, the normalised mean, and `LS_λ` (ridge least squares with
a fixed positive penalty). -/
inductive Rule
  | fixed
  | centroid
  | ridge (lam : ℝ)

/-- The constant `H` of a rule: 0 for a fixed direction, 1 for the normalised mean, `H_λ` for
`LS_λ` (`q` is the root for this `λ`). -/
noncomputable def Rule.H (K : ℕ) (γ : ℝ) (q : ℝ → ℝ) : Rule → ℝ
  | .fixed => 0
  | .centroid => 1
  | .ridge lam => Hlam K γ (q lam)

/-- The moment rule that belongs to a rule at layer `b` and dimension `d ≥ 1` (a fixed direction
uses the given unit vector `u`). -/
noncomputable def Rule.toMoment {d : ℕ} (hd : 0 < d) (u : Row d) (hu : ‖u‖ = 1) :
    Rule → MomentRule d Unit
  | .fixed => MomentRule.fixedDir u hu
  | .centroid => MomentRule.centroid hd
  | .ridge lam => MomentRule.ridgeLS hd lam

/-- The cross-validation problem of a rule (rows `N_d(0, I_d)`, trivial seeds). -/
noncomputable def Rule.cv (K b : ℕ) {d : ℕ} (hd : 0 < d) (u : Row d) (hu : ‖u‖ = 1) (ρ : Rule) :
    CVProblem K b (Row d) (Fin K → Unit) (Row d) :=
  (ρ.toMoment hd u hu).cv (stdRow d) (Measure.dirac ())

/-- The limiting covariance `Γ_aa = 1/4`, `Γ_ac = H/[2π(k−1)]`. -/
noncomputable def GammaH (K : ℕ) (H : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a c => if a = c then 1 / 4 else H / (2 * Real.pi * ((K : ℝ) - 1))

/-- The density `g_Γ` of the centred normal law with positive definite covariance `Γ`. -/
noncomputable def gaussDens {K : ℕ} (Γ : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(K : ℝ) / 2) * (Γ.det) ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2) * (x ⬝ᵥ (Matrix.mulVec Γ⁻¹ x)))

/-- The standardised counts `x_s = (s − b1/2)/√b`. -/
noncomputable def xs {K : ℕ} (b : ℕ) (s : Fin K → ℝ) : Fin K → ℝ := fun a => (s a - b / 2) / Real.sqrt b

end Defs

lemma qRoot_existsUnique (γ lam : ℝ) (hγ : 0 < γ) (hlam : 0 < lam) : ∃! q, IsQRoot γ lam q := by
  set f : ℝ → ℝ := fun q => lam * q + q / (1 + γ * q) with hf
  have hpos : ∀ x : ℝ, 0 ≤ x → 0 < 1 + γ * x := fun x hx => by nlinarith
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    have h1 := hpos x hx
    have h2 := hpos y hy
    show lam * x + x / (1 + γ * x) < lam * y + y / (1 + γ * y)
    have : x / (1 + γ * x) ≤ y / (1 + γ * y) := by
      rw [div_le_div_iff₀ h1 h2]; nlinarith
    nlinarith [mul_lt_mul_of_pos_left hxy hlam]
  have hcont : ContinuousOn f (Set.Icc 0 (1 / lam)) := by
    apply ContinuousOn.add (continuousOn_const.mul continuousOn_id)
    exact ContinuousOn.div continuousOn_id (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun x hx => (hpos x hx.1).ne')
  have h0 : f 0 = 0 := by simp [hf]
  have h1 : 1 ≤ f (1 / lam) := by
    have e : lam * (1 / lam) = 1 := mul_one_div_cancel hlam.ne'
    have : 0 ≤ (1 / lam) / (1 + γ * (1 / lam)) :=
      div_nonneg (by positivity) (hpos _ (by positivity)).le
    show 1 ≤ lam * (1 / lam) + (1 / lam) / (1 + γ * (1 / lam))
    linarith
  obtain ⟨q, hq, hfq⟩ : ∃ q ∈ Set.Icc 0 (1 / lam), f q = 1 :=
    intermediate_value_Icc (by positivity) hcont ⟨by rw [h0]; norm_num, h1⟩
  have hq0 : q ≠ 0 := by rintro rfl; rw [h0] at hfq; norm_num at hfq
  refine ⟨q, ⟨lt_of_le_of_ne hq.1 (Ne.symm hq0), hfq⟩, ?_⟩
  rintro q' ⟨hq'0, hq'⟩
  have e' : f q' = 1 := hq'
  rcases lt_trichotomy q' q with h | h | h
  · have := hmono (Set.mem_Ici.2 hq'0.le) (Set.mem_Ici.2 hq.1) h
    rw [e', hfq] at this; exact (lt_irrefl _ this).elim
  · exact h
  · have := hmono (Set.mem_Ici.2 hq.1) (Set.mem_Ici.2 hq'0.le) h
    rw [e', hfq] at this; exact (lt_irrefl _ this).elim

/-- Admissibility of a rule: `LS_λ` requires `λ > 0` and that `q λ` is the root. -/
def Rule.Valid (γ : ℝ) (q : ℝ → ℝ) : Rule → Prop
  | .ridge lam => 0 < lam ∧ IsQRoot γ lam (q lam)
  | _ => True

section Item3
variable {K : ℕ} {𝒵₀ 𝒰₀ H₀ 𝒵₁ 𝒰₁ H₁ : ℕ → Type*} [∀ b, MeasurableSpace (𝒵₀ b)]
  [∀ b, MeasurableSpace (𝒰₀ b)] [∀ b, MeasurableSpace (𝒵₁ b)] [∀ b, MeasurableSpace (𝒰₁ b)]
  {Aux : ℕ → Type*} [∀ b, MeasurableSpace (Aux b)]

theorem item3_finiteSample {b : ℕ} (P₀ : CVProblem K b (𝒵₀ b) (𝒰₀ b) (H₀ b))
    (P₁ : CVProblem K b (𝒵₁ b) (𝒰₁ b) (H₁ b))
    (νaux : Measure (Aux b)) [IsProbabilityMeasure νaux] (V : TableEstimator K b (Aux b))
    (ε : ℝ) (hε : 0 < ε) (hεd : ε ≤ |P₁.sSq - P₀.sSq| / 2) :
    (1 - tvN00 P₀.tableLaw P₁.tableLaw) / 2 ≤
      max (P₀.errProb νaux V P₀.sSq ε) (P₁.errProb νaux V P₁.sSq ε) :=
  twoPoint_cv P₀ P₁ νaux V _ _ _ ε rfl hε hεd

theorem item3_theorem2
    (P₀ : ∀ b, CVProblem K b (𝒵₀ b) (𝒰₀ b) (H₀ b)) (P₁ : ∀ b, CVProblem K b (𝒵₁ b) (𝒰₁ b) (H₁ b))
    (νaux : ∀ b, Measure (Aux b)) [∀ b, IsProbabilityMeasure (νaux b)]
    {δ : ℝ} (hδ : 0 < δ) (hcommon : ∀ᶠ b in atTop, SharesMass (P₀ b).tableLaw (P₁ b).tableLaw δ)
    {W₀ W₁ : ℝ} (hW₀ : Tendsto (fun b => (P₀ b).sSq) atTop (𝓝 W₀))
    (hW₁ : Tendsto (fun b => (P₁ b).sSq) atTop (𝓝 W₁)) (hΔ : 0 < |W₁ - W₀|) :
    ∀ᶠ b in atTop, ∀ V : TableEstimator K b (Aux b),
      δ / 2 ≤ max ((P₀ b).errProb (νaux b) V (P₀ b).sSq (|W₁ - W₀| / 4))
                  ((P₁ b).errProb (νaux b) V (P₁ b).sSq (|W₁ - W₀| / 4)) :=
  theorem2_cv (K := fun _ => K) (b := id) P₀ P₁ νaux hδ hcommon hW₀ hW₁ hΔ

theorem item3_not_consistent
    (P₀ : ∀ b, CVProblem K b (𝒵₀ b) (𝒰₀ b) (H₀ b)) (P₁ : ∀ b, CVProblem K b (𝒵₁ b) (𝒰₁ b) (H₁ b))
    (νaux : ∀ b, Measure (Aux b)) [∀ b, IsProbabilityMeasure (νaux b)]
    {δ : ℝ} (hδ : 0 < δ) (hcommon : ∀ᶠ b in atTop, SharesMass (P₀ b).tableLaw (P₁ b).tableLaw δ)
    {g : ℝ} (hg : 0 < g) (hgap : ∀ᶠ b in atTop, g ≤ |(P₁ b).sSq - (P₀ b).sSq|)
    (V : ∀ b, TableEstimator K b (Aux b)) :
    ¬ ((∀ ε > 0, Tendsto (fun b => (P₀ b).errProb (νaux b) (V b) (P₀ b).sSq ε) atTop (𝓝 0)) ∧
       (∀ ε > 0, Tendsto (fun b => (P₁ b).errProb (νaux b) (V b) (P₁ b).sSq ε) atTop (𝓝 0))) :=
  not_consistent_cv (K := fun _ => K) (b := id) P₀ P₁ νaux (by linarith : 1 - δ < 1) hg
    (hcommon.mono fun _ h => tvN00_le_one_sub_of_sharesMass h) hgap V

/-- the instance in the original setting: both points are moment rules (`ofFoldSeeds`, i.i.d.
seeds over the folds), and the third item applies to them as well -/
example {d : ℕ → ℕ} {Ξ₀ Ξ₁ : ℕ → Type*} [∀ b, MeasurableSpace (Ξ₀ b)] [∀ b, MeasurableSpace (Ξ₁ b)]
    (r₀ : ∀ b, MomentRule (d b) (Ξ₀ b)) (r₁ : ∀ b, MomentRule (d b) (Ξ₁ b))
    (μ₀ μ₁ : ∀ b, Measure (Linear.Row (d b))) [∀ b, IsProbabilityMeasure (μ₀ b)]
    [∀ b, IsProbabilityMeasure (μ₁ b)] (ν₀ : ∀ b, Measure (Ξ₀ b)) (ν₁ : ∀ b, Measure (Ξ₁ b))
    [∀ b, IsProbabilityMeasure (ν₀ b)] [∀ b, IsProbabilityMeasure (ν₁ b)]
    (νaux : ∀ b, Measure (Aux b)) [∀ b, IsProbabilityMeasure (νaux b)]
    {δ : ℝ} (hδ : 0 < δ)
    (hcommon : ∀ᶠ b in atTop, SharesMass ((r₀ b).cv (K := K) (b := b) (μ₀ b) (ν₀ b)).tableLaw
      ((r₁ b).cv (K := K) (b := b) (μ₁ b) (ν₁ b)).tableLaw δ)
    {W₀ W₁ : ℝ} (hW₀ : Tendsto (fun b => ((r₀ b).cv (K := K) (b := b) (μ₀ b) (ν₀ b)).sSq) atTop (𝓝 W₀))
    (hW₁ : Tendsto (fun b => ((r₁ b).cv (K := K) (b := b) (μ₁ b) (ν₁ b)).sSq) atTop (𝓝 W₁))
    (hΔ : 0 < |W₁ - W₀|) :
    ∀ᶠ b in atTop, ∀ V : TableEstimator K b (Aux b),
      δ / 2 ≤ max (((r₀ b).cv (K := K) (b := b) (μ₀ b) (ν₀ b)).errProb (νaux b) V ((r₀ b).cv (K := K) (b := b) (μ₀ b) (ν₀ b)).sSq
                    (|W₁ - W₀| / 4))
                  (((r₁ b).cv (K := K) (b := b) (μ₁ b) (ν₁ b)).errProb (νaux b) V ((r₁ b).cv (K := K) (b := b) (μ₁ b) (ν₁ b)).sSq
                    (|W₁ - W₀| / 4)) :=
  item3_theorem2 (fun b => (r₀ b).cv (μ₀ b) (ν₀ b)) (fun b => (r₁ b).cv (μ₁ b) (ν₁ b)) νaux hδ
    hcommon hW₀ hW₁ hΔ

end Item3

/-- The row law `N_d(0, ς I_d)`. -/
noncomputable def scaledRow (d : ℕ) (ς : ℝ) : Measure (Row d) := multivariateGaussian 0 (ς • 1)

instance (d : ℕ) (ς : ℝ) : IsProbabilityMeasure (scaledRow d ς) := by unfold scaledRow; infer_instance

/-- Point `i`: the cross-validation problem of `LS_λ` with row law `N_d(0, ς I_d)`. -/
noncomputable def lsScaled (K b : ℕ) {d : ℕ} (hd : 0 < d) (lam ς : ℝ) :
    CVProblem K b (Row d) (Fin K → Unit) (Row d) :=
  (MomentRule.ridgeLS hd lam).cv (scaledRow d ς) (Measure.dirac ())

end CVBasics.Statements.Section02
