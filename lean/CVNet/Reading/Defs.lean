import CVNet.TraceMain
/-! # Foldwise reading from a single training pass: the estimators -/

open MeasureTheory Finset

namespace CVNet
universe u

/-- Signs for every fold pair: `e k (l, j)` is `ξ_j^{(k,l)}` (`k` the fold of the test points,
`(l, j)` the source). Coordinates with `l = k` do not enter the estimator. One sign per source
shared by all fold pairs, the `ξ_j` of the estimator `Ĉ_h^ξ` for single-sign readout, is the case `e k = ξ`. -/
abbrev PairSigns (K b : ℕ) := Fin K → Pt K b → Bool

/-- Average over all signs: the coordinates are independent and equal to `±1` with probability
one half each. -/
noncomputable def pairSignMean {K b : ℕ} (f : PairSigns K b → ℝ) : ℝ :=
  (∑ e : PairSigns K b, f e) / (2 : ℝ) ^ (K * (K * b))

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- `Δ̃_ij = ⟨∇_θ e(θ_T^{(k)}; z_i), D̃_{j,T}^{(k,l)}⟩` for arbitrary `i ∈ I_k` and `j ∈ A_l`:
compensation factor 1, and only the sources of fold `l` are removed from the curvature. -/
noncomputable def dfold (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (i j : Pt K b) : ℝ :=
  S.dtil T 1 false x a i j

/-- `Δ̇_ij = Δ̃_ij - (b-1)⁻¹ ∑_{u ∈ I_k ∖ i} Δ̃_uj`: leave-one-out centring over the whole test
fold. -/
noncomputable def dcen (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (i j : Pt K b) : ℝ :=
  center (S.dfold T x a) i j

/-- `Ĉ_h = b² / (h² n) · ∑_{k ≠ l} ∑_{i ∈ A_k, j ∈ A_l} Δ̇_ij Δ̇_ji`. -/
noncomputable def ChatFold (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) : ℝ :=
  (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else
    ∑ i ∈ a k, ∑ j ∈ a l, S.dcen T x a (k, i) (l, j) * S.dcen T x a (l, j) (k, i)

/-- `Ĉ_h^ξ = b² / (h² n) · ∑_{k ≠ l} ∑_{i ∈ A_k} (∑_{j ∈ A_l} ξ_j^{(k,l)} Δ̇_ij) (∑_{j ∈ A_l}
ξ_j^{(k,l)} Δ̇_ji)`: one independent set of signs for every ordered fold pair. -/
noncomputable def ChatFoldSign (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) : ℝ :=
  (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else
    ∑ i ∈ a k, (∑ j ∈ a l, sg (e k (l, j)) * S.dcen T x a (k, i) (l, j))
      * (∑ j ∈ a l, sg (e k (l, j)) * S.dcen T x a (l, j) (k, i))

/-- The form used in the implementation: every unordered fold pair is computed once and doubled,
with one set of signs used in both directions. `Ĉ_h = b² / (h² n) · 2 ∑_{k < l} ∑_{i ∈ A_k, j ∈
A_l} Δ̇_ij Δ̇_ji` because the double sums of `(k,l)` and `(l,k)` agree, so it has the same
conditional mean `Ĉ_h` as `ChatFoldSign` (see `pairSignMean_ChatFoldSign` and
`pairSignMean_ChatFoldOnce`). -/
noncomputable def ChatFoldOnce (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) : ℝ :=
  (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k < l then
    2 * ∑ i ∈ a k, (∑ j ∈ a l, sg (e k (l, j)) * S.dcen T x a (k, i) (l, j))
      * (∑ j ∈ a l, sg (e k (l, j)) * S.dcen T x a (l, j) (k, i)) else 0

/-- Common form with fold-pair weights, used in proofs only: `c k l = 1{k ≠ l}` is the ordered
version, `c k l = 2 · 1{k < l}` the unordered one. -/
noncomputable def ChatFoldW (c : Fin K → Fin K → ℝ) (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b))
    (e : PairSigns K b) : ℝ :=
  (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, c k l *
    ∑ i ∈ a k, (∑ j ∈ a l, sg (e k (l, j)) * S.dcen T x a (k, i) (l, j))
      * (∑ j ∈ a l, sg (e k (l, j)) * S.dcen T x a (l, j) (k, i))

theorem ChatFoldSign_eq (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) :
    S.ChatFoldSign T h x a e = S.ChatFoldW (fun k l => if k = l then 0 else 1) T h x a e := by
  unfold ChatFoldSign ChatFoldW
  simp only [ite_mul, zero_mul, one_mul]

theorem ChatFoldOnce_eq (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) :
    S.ChatFoldOnce T h x a e = S.ChatFoldW (fun k l => if k < l then 2 else 0) T h x a e := by
  unfold ChatFoldOnce ChatFoldW
  simp only [ite_mul, zero_mul]

theorem remSet_false (a : Fin K → Finset (Fin b)) (l : Fin K) :
    remSet false a l = univ.filter fun p : Pt K b => p.1 = l ∧ p.2 ∈ a l := by
  ext p
  simp only [remSet, srcPts, mem_filter, mem_univ, true_and, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨h1, h2⟩; subst h2; exact ⟨rfl, h1⟩
  · rintro ⟨h1, h2⟩; subst h1; exact ⟨h2, rfl⟩

theorem dfold_congr (T : ℕ) (x : Pt K b → Z) {a a' : Fin K → Finset (Fin b)} (i j : Pt K b) (h : a j.1 = a' j.1) :
    S.dfold T x a i j = S.dfold T x a' i j := by
  have e : remSet false a j.1 = remSet false a' j.1 := by rw [remSet_false, remSet_false, h]
  unfold dfold dtil
  rw [e]

theorem dcen_congr (T : ℕ) (x : Pt K b → Z) {a a' : Fin K → Finset (Fin b)} (i j : Pt K b) (h : a j.1 = a' j.1) :
    S.dcen T x a i j = S.dcen T x a' i j := by
  unfold dcen center
  rw [S.dfold_congr T x i j h]
  congr 2
  exact sum_congr rfl fun u _ => S.dfold_congr T x (i.1, u) j h

end GDSpec
end

variable {κ : Const}

/-- Variance estimate without retraining: the within-fold sample variance `D̂` plus the fold-wise
`Ĉ_h`. -/
noncomputable def Inst.VtrFold (I : Inst.{u} κ) (h : ℕ) (a : Fin κ.K → Finset (Fin I.b)) (x : I.Ω) : ℝ :=
  I.cv.Dhat x + I.S.ChatFold κ.T h x a

/-- `D̂ + Ĉ_h^ξ` with one independent set of signs for every ordered fold pair. -/
noncomputable def Inst.VtrFoldSign (I : Inst.{u} κ) (h : ℕ) (a : Fin κ.K → Finset (Fin I.b))
    (e : PairSigns κ.K I.b) (x : I.Ω) : ℝ := I.cv.Dhat x + I.S.ChatFoldSign κ.T h x a e

/-- `D̂ + Ĉ_h^ξ` in the form used in the implementation: every unordered fold pair once, with one
set of signs used in both directions. -/
noncomputable def Inst.VtrFoldOnce (I : Inst.{u} κ) (h : ℕ) (a : Fin κ.K → Finset (Fin I.b))
    (e : PairSigns κ.K I.b) (x : I.Ω) : ℝ := I.cv.Dhat x + I.S.ChatFoldOnce κ.T h x a e

end CVNet
