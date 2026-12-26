import CVNet.Reading.SignUnbiased
import CVNet.Tangent.Adjoint
/-! # Computing the foldwise reading with one forward and one backward pass per fold pair -/

open MeasureTheory Finset

namespace CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- The signs of fold `l`, set to zero at points that were not drawn. -/
def signPad (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) (l : Fin K) (u : Fin b) : ℝ :=
  if u ∈ a l then sg (ξ (l, u)) else 0

/-- Leave-one-out centring of a column: `(P_b v)_i = v_i - (b-1)⁻¹ ∑_{u ≠ i} v_u`. -/
noncomputable def looCenter (v : Fin b → ℝ) (i : Fin b) : ℝ :=
  v i - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), v u) / ((b : ℝ) - 1)

theorem center_eq_looCenter (D : Pt K b → Pt K b → ℝ) (k : Fin K) (i : Fin b) (q : Pt K b) :
    center D (k, i) q = looCenter (fun u => D (k, u) q) i := rfl

theorem looCenter_symm (c v : Fin b → ℝ) : ∑ i, c i * looCenter v i = ∑ i, looCenter c i * v i := by
  unfold looCenter
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  simp only [mul_div_assoc', div_mul_eq_mul_div, ← sum_div, mul_sum, sum_mul]
  congr 1
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [ne_comm]

theorem looCenter_sum {ι : Type*} (A : Finset ι) (c : ι → ℝ) (f : ι → Fin b → ℝ) (i : Fin b) :
    ∑ j ∈ A, c j * looCenter (f j) i = looCenter (fun u => ∑ j ∈ A, c j * f j u) i := by
  unfold looCenter
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  simp only [mul_div_assoc', ← sum_div, mul_sum]
  congr 1
  exact sum_comm

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- End point of a forward pass in the model `k` for the source fold `l`: the forcing is the sum
of the source gradients in `A_l` times their signs, and only `{l} × A_l` is removed from the
curvature. -/
noncomputable def foldFwd (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) (k l : Fin K) : Θ :=
  (S.tanF 1 x k (remSet false a l) (fun t => ∑ j ∈ a l, sg (ξ (l, j)) • S.force x k t (l, j)) T).1

/-- Seed of a backward pass: the signs, extended by zero, centred by `P_b` over all of `I_l`, as
coefficients of the readout directions of the points. -/
noncomputable def foldSeed (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) (l : Fin K) : Θ :=
  ∑ u : Fin b, looCenter (signPad a ξ l) u • S.readDir T x (l, u)

theorem dfold_eq_inner (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) {k l : Fin K} (hkl : k ≠ l) (i j : Fin b) :
    S.dfold T x a (k, i) (l, j)
      = inner ℝ (S.readDir T x (k, i)) (S.tan 1 x k (remSet false a l) (l, j) T).1 :=
  S.tang_dtil_eq_inner T 1 false x a (i := (k, i)) (j := (l, j)) hkl

theorem fold_fwd (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) {k l : Fin K} (hkl : k ≠ l)
    (i : Fin b) :
    ∑ j ∈ a l, sg (ξ (l, j)) * S.dcen T x a (k, i) (l, j)
      = looCenter (fun u => inner ℝ (S.readDir T x (k, u)) (S.foldFwd T x a ξ k l)) i := by
  have h1 : ∀ u, inner ℝ (S.readDir T x (k, u)) (S.foldFwd T x a ξ k l)
      = ∑ j ∈ a l, sg (ξ (l, j)) * S.dfold T x a (k, u) (l, j) := by
    intro u
    unfold foldFwd
    rw [← S.tang_sum_tanF, Prod.fst_sum, inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [S.dfold_eq_inner T x a hkl, Prod.smul_fst, real_inner_smul_right]
    rfl
  simp only [h1]
  exact looCenter_sum (a l) (fun j => sg (ξ (l, j))) (fun j u => S.dfold T x a (k, u) (l, j)) i

theorem fold_bwd (T : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) {k l : Fin K} (hkl : k ≠ l)
    (i : Fin b) :
    ∑ j ∈ a l, sg (ξ (l, j)) * S.dcen T x a (l, j) (k, i)
      = ∑ t ∈ range T, inner ℝ (S.adj 1 x l (remSet false a k) T (S.foldSeed T x a ξ l) t) (S.force x l t (k, i)) := by
  rw [← S.inner_tan 1 x l (remSet false a k) (k, i), foldSeed, sum_inner]
  have h1 : ∑ j ∈ a l, sg (ξ (l, j)) * S.dcen T x a (l, j) (k, i)
      = ∑ j, signPad a ξ l j * looCenter (fun u => S.dfold T x a (l, u) (k, i)) j := by
    unfold signPad
    simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter]
    rfl
  rw [h1, looCenter_symm]
  refine sum_congr rfl fun u _ => ?_
  rw [S.dfold_eq_inner T x a (Ne.symm hkl), real_inner_smul_left]

theorem chatFoldSign_two_pass (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) :
    S.ChatFoldSign T h x a e =
      (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else
        ∑ i ∈ a k, looCenter (fun u => inner ℝ (S.readDir T x (k, u)) (S.foldFwd T x a (e k) k l)) i
          * ∑ t ∈ range T, inner ℝ (S.adj 1 x l (remSet false a k) T (S.foldSeed T x a (e k) l) t) (S.force x l t (k, i)) := by
  unfold ChatFoldSign
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp only [hkl, ite_true]
  · simp only [hkl, ite_false]
    refine sum_congr rfl fun i _ => ?_
    rw [S.fold_fwd T x a (e k) hkl i, S.fold_bwd T x a (e k) hkl i]

theorem chatFoldOnce_two_pass (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (e : PairSigns K b) :
    S.ChatFoldOnce T h x a e =
      (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k < l then
        2 * ∑ i ∈ a k, looCenter (fun u => inner ℝ (S.readDir T x (k, u)) (S.foldFwd T x a (e k) k l)) i
          * ∑ t ∈ range T, inner ℝ (S.adj 1 x l (remSet false a k) T (S.foldSeed T x a (e k) l) t) (S.force x l t (k, i))
        else 0 := by
  unfold ChatFoldOnce
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases hkl : k < l
  · simp only [hkl, ite_true]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [S.fold_fwd T x a (e k) hkl.ne i, S.fold_bwd T x a (e k) hkl.ne i]
  · simp only [hkl, ite_false]

end GDSpec
end

end CVNet
