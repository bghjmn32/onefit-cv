import CVBasics.Defs.FoldSeeds

/-! # Influence tables and estimators -/

open MeasureTheory Finset

namespace CVBasics

/-- An influence table: a real matrix whose rows and columns are slots. -/
abbrev Table (K b : ℕ) := Slot K b → Slot K b → ℝ

section TableAlgebra
variable {K b : ℕ}

/-- `‖A‖_n² = n⁻¹ ∑_{𝒫} A_{ij}²`. -/
noncomputable def tNormSq (A : Table K b) : ℝ :=
  ((K * b : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairSet K b, A p.1 p.2 ^ 2

/-- `𝓑(A,B) = n⁻¹ ∑_{𝒫} A_{ij} B_{ji}`. -/
noncomputable def tBil (A B : Table K b) : ℝ :=
  ((K * b : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairSet K b, A p.1 p.2 * B p.2 p.1

/-- `Q(A) = 𝓑(A,A)`, the product of the two directions. -/
noncomputable def tQ (A : Table K b) : ℝ := tBil A A

/-- `a = b/(b-1)`. -/
noncomputable def aFac (b : ℕ) : ℝ := (b : ℝ) / ((b : ℝ) - 1)

/-- The projection that removes fold means, `(P_b A)_{ij} = A_{ij} − (b−1)⁻¹ ∑_{u ∈ I_{t(i)} \
{i}} A_{uj}`. -/
noncomputable def projB (A : Table K b) : Table K b := fun i j =>
  A i j - ((b : ℝ) - 1)⁻¹ * ∑ u ∈ (testFold (b := b) i.1).erase i, A u j

/-- The matrix of fold means, `H_{iu} = b⁻¹ 1{t(i)=t(u)}`. -/
noncomputable def foldMeanMatrix : Matrix (Slot K b) (Slot K b) ℝ :=
  fun i u => if i.1 = u.1 then (b : ℝ)⁻¹ else 0

/-- The same-fold blocks are zero. -/
def VanishesOnSameFold (A : Table K b) : Prop := ∀ i j : Slot K b, i.1 = j.1 → A i j = 0

/-- Sets the same-fold blocks to zero. -/
def zeroSameFold (A : Table K b) : Table K b := fun i j => if i.1 = j.1 then 0 else A i j

end TableAlgebra

/-- `g(u) = u(1-u)`. -/
def gBin (u : ℝ) : ℝ := u * (1 - u)

namespace CVProblem
variable {K b : ℕ} {𝒵 𝒰 H : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
variable (P : CVProblem K b 𝒵 𝒰 H)

/-- The loss takes the values 0 and 1 only. -/
def IsZeroOne : Prop := ∀ h x, P.loss h x = 0 ∨ P.loss h x = 1

lemma boundedLoss_of_isZeroOne (h01 : P.IsZeroOne) : P.BoundedLoss 1 := fun h x => by
  rcases h01 h x with e | e <;> simp [e]

/-- `D̂ = K⁻¹ ∑_t a g(r̂_t)`. -/
noncomputable def DHat (ω : Sample K b 𝒵 𝒰) : ℝ := (K : ℝ)⁻¹ * ∑ t, aFac b * gBin (P.rHat t ω)

/-- The pooled estimate of the within-fold variance, `n⁻¹ ∑_i (e_i − R̂)²`: the empirical
variance, with denominator `n`, of all test scores. For a binary loss it equals `R̂(1−R̂)`. -/
noncomputable def DHatPooled (ω : Sample K b 𝒵 𝒰) : ℝ :=
  ((K * b : ℕ) : ℝ)⁻¹ * ∑ i, (P.e i ω - P.RHat ω) ^ 2

/-- `Ĉ = Q(P_b d)`, where `d` is the influence table that was actually computed. -/
noncomputable def CHat (d : Sample K b 𝒵 𝒰 → Table K b) (ω : Sample K b 𝒵 𝒰) : ℝ := tQ (projB (d ω))

/-- `V̂ = D̂ + Ĉ`. -/
noncomputable def VHat (d : Sample K b 𝒵 𝒰 → Table K b) (ω : Sample K b 𝒵 𝒰) : ℝ :=
  P.DHat ω + CHat d ω

/-- `V̂_+ = max(V̂, 0)`. -/
noncomputable def VHatPos (d : Sample K b 𝒵 𝒰 → Table K b) (ω : Sample K b 𝒵 𝒰) : ℝ :=
  max (P.VHat d ω) 0

/-- The studentised statistic: `F_n / √V̂` when `V̂ > 0`, and zero otherwise. -/
noncomputable def TStu (d : Sample K b 𝒵 𝒰 → Table K b) (ω : Sample K b 𝒵 𝒰) : ℝ :=
  if 0 < P.VHat d ω then P.F ω / Real.sqrt (P.VHat d ω) else 0

/-- The event that the interval `R̂ ± z √(V̂_+/n)` covers `R̄`. -/
def covers (d : Sample K b 𝒵 𝒰 → Table K b) (z : ℝ) : Set (Sample K b 𝒵 𝒰) :=
  {ω | P.RHat ω - z * Real.sqrt (P.VHatPos d ω / (K * b)) ≤ P.RBar ω ∧
       P.RBar ω ≤ P.RHat ω + z * Real.sqrt (P.VHatPos d ω / (K * b))}

/-- The unbiased within-fold sample variance for a general real loss, `D̂ = K⁻¹ ∑_t (b−1)⁻¹
∑_{i∈I_t} (e_i − r̂_t)²`. For 0–1 losses it equals `DHat` (`DHatGen_eq_DHat`). For `b = 1` the
denominator is zero and the value is 0 by convention, so statements must assume `b ≥ 2`. -/
noncomputable def DHatGen (ω : Sample K b 𝒵 𝒰) : ℝ :=
  (K : ℝ)⁻¹ * ∑ t, ((b : ℝ) - 1)⁻¹ * ∑ i ∈ testFold t, (P.e i ω - P.rHat t ω) ^ 2

/-- `Q(d)` without centring (without `P_b`). -/
noncomputable def CHatRaw (d : Sample K b 𝒵 𝒰 → Table K b) (ω : Sample K b 𝒵 𝒰) : ℝ := tQ (d ω)

/-- `V̂ = D̂ + Ĉ` cut off from below at `v₀/n`, `max(V̂, v₀/n)`. The definition does not restrict
the sign of `v₀`; statements that need a positive lower bound assume `0 < v₀` and `0 < K b`. -/
noncomputable def VHatFloor (d : Sample K b 𝒵 𝒰 → Table K b) (v0 : ℝ) (ω : Sample K b 𝒵 𝒰) : ℝ :=
  max (P.VHat d ω) (v0 / (K * b))

/-- The estimator with cutoff multiplied by the indicator of a good event `G`, `1_G · max(V̂,
v₀/n)`. -/
noncomputable def VHatFloorOn (d : Sample K b 𝒵 𝒰 → Table K b) (v0 : ℝ) (G : Set (Sample K b 𝒵 𝒰))
    (ω : Sample K b 𝒵 𝒰) : ℝ :=
  G.indicator (P.VHatFloor d v0) ω

/-- The effects of deletions `Δ`, viewed as a table. -/
noncomputable def deltaTable (ω : Sample K b 𝒵 𝒰) : Table K b := fun i j => P.Δ i j ω

/-- The family of column maps of a reference table. -/
structure RefMap (K b : ℕ) (𝒵 𝒰 : Type*) [MeasurableSpace 𝒵] [MeasurableSpace 𝒰] where
  ψ : Fin K → Slot K b → (Slot K b → 𝒵) → 𝒰 → 𝒵 → ℝ
  reads : ∀ t j u, ReadsOnly (trainSet t) (fun z => ψ t j z u)
  measurable : ∀ t j, Measurable (fun p : ((Slot K b → 𝒵) × 𝒰) × 𝒵 => ψ t j p.1.1 p.1.2 p.2)

/-- Column maps of a reference table with one seed per fold: `ψ_{t,j}` reads the rows of `S_t`
and the seed `𝒰₀` of this fold. -/
structure FoldSeedRefMap (K b : ℕ) (𝒵 𝒰₀ : Type*) [MeasurableSpace 𝒵] [MeasurableSpace 𝒰₀] where
  ψ : Fin K → Slot K b → (Slot K b → 𝒵) → 𝒰₀ → 𝒵 → ℝ
  reads : ∀ t j u, ReadsOnly (trainSet t) (fun z => ψ t j z u)
  measurable : ∀ t j, Measurable (fun p : ((Slot K b → 𝒵) × 𝒰₀) × 𝒵 => ψ t j p.1.1 p.1.2 p.2)

/-- Column maps with one seed per fold as an instance of the core `RefMap` (seed space `Fin K →
𝒰₀`; fold `t` reads only `u t`). -/
def RefMap.ofFoldSeeds {𝒰₀ : Type*} [MeasurableSpace 𝒰₀] (ψ₀ : FoldSeedRefMap K b 𝒵 𝒰₀) :
    RefMap K b 𝒵 (Fin K → 𝒰₀) where
  ψ t j z u x := ψ₀.ψ t j z (u t) x
  reads t j u := ψ₀.reads t j (u t)
  measurable t j := (ψ₀.measurable t j).comp
    (f := fun p : ((Slot K b → 𝒵) × (Fin K → 𝒰₀)) × 𝒵 => ((p.1.1, p.1.2 t), p.2)) (by fun_prop)

variable (ψ : RefMap K b 𝒵 𝒰)

/-- `d°_{ij}`. -/
def refTable (ω : Sample K b 𝒵 𝒰) : Table K b := fun i j => ψ.ψ i.1 j ω.1 ω.2 (ω.1 i)

/-- `μ_{tj} = ∫ ψ_{t,j}(z; 𝒢_t) dP_n(z)`. -/
noncomputable def refMean (t : Fin K) (j : Slot K b) (ω : Sample K b 𝒵 𝒰) : ℝ :=
  ∫ x, ψ.ψ t j ω.1 ω.2 x ∂P.μ

/-- `A_{ij} = d°_{ij} − μ_{t(i) j}`. -/
noncomputable def refCentered (ω : Sample K b 𝒵 𝒰) : Table K b := fun i j =>
  refTable ψ ω i j - P.refMean ψ i.1 j ω

/-- `C_n° = E Q(A)`. -/
noncomputable def Cref : ℝ := ∫ ω, tQ (P.refCentered ψ ω) ∂P.law

/-- `B = P_b d°`. -/
noncomputable def refB (ω : Sample K b 𝒵 𝒰) : Table K b := projB (refTable ψ ω)

/-- `Γ_d = P_b(d − d°)`. -/
noncomputable def gammaD (d : Sample K b 𝒵 𝒰 → Table K b) (ω : Sample K b 𝒵 𝒰) : Table K b :=
  projB (d ω - refTable ψ ω)

/-- `E_b = B − A`. -/
noncomputable def refEb (ω : Sample K b 𝒵 𝒰) : Table K b := refB ψ ω - P.refCentered ψ ω

end CVProblem

/-- `max(V, v₀/n)`: an arbitrary estimator `V` cut off from below at `v₀/n`. -/
noncomputable def floorAt {α : Type*} (n : ℕ) (v0 : ℝ) (V : α → ℝ) (ω : α) : ℝ := max (V ω) (v0 / n)

/-- Multiplies by the indicator of a good event `G`, `1_G · X`. -/
noncomputable def onGood {α : Type*} (G : Set α) (X : α → ℝ) (ω : α) : ℝ := G.indicator X ω

end CVBasics

namespace CVBasics.CVProblem
variable {K b : ℕ} {𝒵 𝒰 H : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
variable (P : CVProblem K b 𝒵 𝒰 H)

/-- `D_* = K⁻¹ ∑_t g(R_t)`, the form for 0–1 losses. -/
noncomputable def DStarBin (ω : Sample K b 𝒵 𝒰) : ℝ := (K : ℝ)⁻¹ * ∑ t, gBin (P.R t ω)

end CVBasics.CVProblem
