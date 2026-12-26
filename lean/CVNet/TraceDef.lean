import CVNet.Main
/-! # Definitions for reading the correction from a single training pass -/

open MeasureTheory Finset

namespace CVNet
universe u

/-- All source designs: `h` points drawn from every fold. -/
def srcs (K b h : ℕ) : Finset (Fin K → Finset (Fin b)) :=
  Fintype.piFinset fun _ => (univ : Finset (Fin b)).powersetCard h

/-- The points drawn. -/
def srcPts {K b : ℕ} (a : Fin K → Finset (Fin b)) : Finset (Pt K b) := univ.filter fun p => p.2 ∈ a p.1

/-- Points removed from the curvature when the sources of fold `l` are linearised: all sources if
`all = true`, only those of fold `l` if `all = false`. -/
def remSet {K b : ℕ} (all : Bool) (a : Fin K → Finset (Fin b)) (l : Fin K) : Finset (Pt K b) :=
  (srcPts a).filter fun p => all = true ∨ p.1 = l

/-- Average over the source design (independent across folds, uniform, without replacement). -/
noncomputable def srcMean {K b : ℕ} (h : ℕ) (f : (Fin K → Finset (Fin b)) → ℝ) : ℝ :=
  (∑ a ∈ srcs K b h, f a) / (srcs K b h).card

/-- A random sign. -/
def sg (e : Bool) : ℝ := if e then 1 else -1

/-- Average over independent uniform signs. -/
noncomputable def signMean {K b : ℕ} (f : (Pt K b → Bool) → ℝ) : ℝ :=
  (∑ e : Pt K b → Bool, f e) / (2 : ℝ) ^ (K * b)

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- Curvature at step `t` of fold `k` after removing `G`, applied to the direction `ϑ`; evaluated
along the full training trajectory, the denominator is still `L`. -/
noncomputable def curv (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (ϑ : Θ) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ trainPts k G, S.wt k t s • (ContinuousLinearMap.adjoint (S.read (x s)))
    (fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k ∅ t)) (S.read (x s) ϑ))

/-- Forcing of the source `j` at step `t` in fold `k`: its own gradient term. -/
noncomputable def force (x : Pt K b → Z) (k : Fin K) (t : ℕ) (j : Pt K b) : Θ :=
  (((K : ℝ) - 1) * b)⁻¹ • S.wt k t j • (ContinuousLinearMap.adjoint (S.read (x j)))
    (S.grad (x j) (S.read (x j) (S.par x k ∅ t)))

/-- Tangent trajectory (parameter direction, momentum direction) with forcing `f`; it shares the
step sizes, momentum and weight decay of the training run, and `w` is the compensation factor of
the curvature. -/
noncomputable def tanF (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (f : ℕ → Θ) : ℕ → Θ × Θ
  | 0 => (0, 0)
  | t + 1 =>
    let ϑ := (tanF w x k G f t).1
    let g := w • S.curv x k G t ϑ + f t
    let m := S.mom t • (tanF w x k G f t).2 + g
    (S.keep t • ϑ - S.lr t • m - S.ext t • g, m)

/-- Tangent trajectory of the source `j`. -/
noncomputable def tan (w : ℝ) (x : Pt K b → Z) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) : Θ × Θ :=
  S.tanF w x k G (fun t => S.force x k t j) t

/-- Difference table without retraining: first-order reading, for the source `j`, of the loss of
the fold-`i.1` model at the point `i`; zero inside a fold. Compare `CVArray.delTable` (true
deletion and retraining). -/
noncomputable def dtil (T : ℕ) (w : ℝ) (all : Bool) (x : Pt K b → Z) (a : Fin K → Finset (Fin b))
    (i j : Pt K b) : ℝ :=
  if i.1 = j.1 then 0 else
    fderiv ℝ (S.score (x i)) (S.read (x i) (S.par x i.1 ∅ T))
      (S.read (x i) (S.tan w x i.1 (remSet all a j.1) j T).1)

/-- `Ĉ`: pair-by-pair version. -/
noncomputable def Chat (T h : ℕ) (w : ℝ) (all : Bool) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) : ℝ :=
  ((b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a, ∑ j ∈ srcPts a, S.dtil T w all x a i j * S.dtil T w all x a j i)
    / ((K : ℝ) * b)

/-- `Ĉ`: version with one set of random signs. -/
noncomputable def ChatSign (T h : ℕ) (w : ℝ) (all : Bool) (x : Pt K b → Z) (a : Fin K → Finset (Fin b))
    (e : Pt K b → Bool) : ℝ :=
  ((b : ℝ) / h) ^ 2 * (∑ i ∈ srcPts a, (∑ j ∈ srcPts a, sg (e j) * S.dtil T w all x a i j)
    * (∑ j ∈ srcPts a, sg (e j) * S.dtil T w all x a j i)) / ((K : ℝ) * b)

end GDSpec
end

variable {κ : Const}

/-- Variance estimate without retraining: within-fold sample variance plus `Ĉ` (one set of random
signs). Uses only the data, the `K` training trajectories, the source design and the signs. -/
noncomputable def Inst.Vtr (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool) (a : Fin κ.K → Finset (Fin I.b))
    (e : Pt κ.K I.b → Bool) (x : I.Ω) : ℝ := I.cv.Dhat x + I.S.ChatSign κ.T h w all x a e

end CVNet
