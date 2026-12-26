import CVNet.Reading.RademacherCorollaries
/-! # Reading two folds only: definitions -/

open MeasureTheory Finset

namespace CVNet
universe u

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- The share of the fold pair `{k, l}` in `C_n`: `E[(2/n) ∑_{i∈I_k, j∈I_l} Δ_ij Δ_ji]`, where
`Δ_ij = J_i - J_i^{(-j)}` is the difference under true deletion and retraining. -/
noncomputable def CVArray.Cpair (A : CVArray Z K b) (P : Measure Z) (k l : Fin K) : ℝ :=
  ∫ x, 2 / ((K : ℝ) * b) * ∑ i : Fin b, ∑ j : Fin b, A.dJ P x (k, i) (l, j) ∅ * A.dJ P x (l, j) (k, i) ∅
    ∂sampleLaw K b P

variable {Θ E : Type*}
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- `Ĉ^{pair}_{kl} = K(K-1)/2 · 2b²/(h² n) ∑_{i∈A_k} ∑_{j∈A_l} Δ̇_ij Δ̇_ji`: the contribution of
one fold pair times the number of pairs. -/
noncomputable def ChatPair (T h : ℕ) (k l : Fin K) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) : ℝ :=
  (K : ℝ) * ((K : ℝ) - 1) / 2 * (2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) *
    ∑ i ∈ a k, ∑ j ∈ a l, S.dcen T x a (k, i) (l, j) * S.dcen T x a (l, j) (k, i))

/-- `Ĉ^{pair,ξ}_{kl} = K(K-1)/2 · 2b²/(h² n) ∑_{i∈A_k} (∑_{j∈A_l} ξ_j Δ̇_ij)(∑_{j∈A_l} ξ_j
Δ̇_ji)` with `ξ_j = sg (ξ (l, j))`: one sign for each of the `h` sources of fold `l`, the same
signs in both directions. -/
noncomputable def ChatPairRad (T h : ℕ) (k l : Fin K) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) : ℝ :=
  (K : ℝ) * ((K : ℝ) - 1) / 2 * (2 * ((b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b))) *
    ∑ i ∈ a k, (∑ j ∈ a l, sg (ξ (l, j)) * S.dcen T x a (k, i) (l, j))
      * (∑ j ∈ a l, sg (ξ (l, j)) * S.dcen T x a (l, j) (k, i)))

end GDSpec
end

/-- Aligned sample weights: the weight at step `t` depends only on the position `s.2` of the
point inside its fold, not on that fold nor on the fold held out. Points of the held-out fold
(`s.1 = k`) do not train and are not constrained. -/
def AlignedWt {K b : ℕ} (w : Fin K → ℕ → Pt K b → ℝ) : Prop :=
  ∃ v : ℕ → Fin b → ℝ, ∀ k t s, s.1 ≠ k → w k t s = v t s.2

theorem AlignedWt.of_full {K b : ℕ} {w : Fin K → ℕ → Pt K b → ℝ} (h : ∀ k t s, w k t s = 1) : AlignedWt w :=
  ⟨fun _ _ => 1, fun k t s _ => h k t s⟩

theorem AlignedWt.of_batch {K b : ℕ} {w : Fin K → ℕ → Pt K b → ℝ} (B : ℕ → Finset (Fin b)) (c : ℕ → ℝ)
    (h : ∀ k t s, s.1 ≠ k → w k t s = if s.2 ∈ B t then c t else 0) : AlignedWt w :=
  ⟨fun t i => if i ∈ B t then c t else 0, h⟩

/-- Fold-symmetric training: one initial value for all folds and aligned sample weights;
momentum, weight decay and step sizes are arbitrary. This includes full-batch training
(`NetPrice.Sym`) and mini-batch training in which all folds choose their batches by the same
positions. -/
def Inst.FoldSym {κ : Const} (I : Inst.{u} κ) : Prop :=
  (∀ k k', I.S.init k = I.S.init k') ∧ AlignedWt I.S.wt

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

theorem ChatFold_eq_avg (hK : 2 ≤ K) (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) :
    S.ChatFold T h x a = (∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else S.ChatPair T h k l x a) / ((K : ℝ) * ((K : ℝ) - 1)) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (K : ℝ) * ((K : ℝ) - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  rw [eq_div_iff h1]
  unfold ChatFold ChatPair
  rw [mul_assoc, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  split_ifs
  · ring
  · ring

theorem ChatFoldRad_eq_avg (hK : 2 ≤ K) (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) (ξ : Pt K b → Bool) :
    S.ChatFoldRad T h x a ξ
      = (∑ k : Fin K, ∑ l : Fin K, if k = l then 0 else S.ChatPairRad T h k l x a ξ) / ((K : ℝ) * ((K : ℝ) - 1)) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (K : ℝ) * ((K : ℝ) - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  rw [eq_div_iff h1]
  unfold ChatFoldRad ChatPairRad
  rw [mul_assoc, sum_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  split_ifs
  · ring
  · ring

theorem ChatPair_comm (T h : ℕ) (k l : Fin K) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) :
    S.ChatPair T h k l x a = S.ChatPair T h l k x a := by
  unfold ChatPair
  rw [sum_comm]
  congr 2
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_comm _ _

end GDSpec

theorem sum_offdiag_two {k l : Fin K} (hK : K = 2) (hkl : k ≠ l) (F : Fin K → Fin K → ℝ) :
    (∑ m : Fin K, ∑ m' : Fin K, if m = m' then 0 else F m m') = F k l + F l k := by
  subst hK
  fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | simp [Fin.sum_univ_two, add_comm]

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

theorem ChatPair_two (hK : K = 2) {k l : Fin K} (hkl : k ≠ l) (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) :
    S.ChatPair T h k l x a = S.ChatFold T h x a := by
  have hKr : (K : ℝ) = 2 := by rw [hK]; norm_num
  rw [S.ChatFold_eq_avg hK.ge, sum_offdiag_two hK hkl, S.ChatPair_comm T h l k, hKr]
  ring

theorem ChatPairRad_two (hK : K = 2) {k l : Fin K} (hkl : k < l) (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b))
    (ξ : Pt K b → Bool) : S.ChatPairRad T h k l x a ξ = S.ChatFoldOnce T h x a (fun _ => ξ) := by
  have e := sum_offdiag_two hK hkl.ne (fun m m' => if m < m' then
    2 * ∑ i ∈ a m, (∑ j ∈ a m', sg (ξ (m', j)) * S.dcen T x a (m, i) (m', j))
      * (∑ j ∈ a m', sg (ξ (m', j)) * S.dcen T x a (m', j) (m, i)) else 0)
  have e2 : ∀ m m' : Fin K, (if m = m' then 0 else (if m < m' then
      2 * ∑ i ∈ a m, (∑ j ∈ a m', sg (ξ (m', j)) * S.dcen T x a (m, i) (m', j))
        * (∑ j ∈ a m', sg (ξ (m', j)) * S.dcen T x a (m', j) (m, i)) else 0))
      = (if m < m' then
      2 * ∑ i ∈ a m, (∑ j ∈ a m', sg (ξ (m', j)) * S.dcen T x a (m, i) (m', j))
        * (∑ j ∈ a m', sg (ξ (m', j)) * S.dcen T x a (m', j) (m, i)) else 0) := by
    intro m m'
    by_cases h1 : m = m'
    · subst h1; simp
    · simp [h1]
  simp only [e2, hkl, ite_true, not_lt.2 hkl.le, ite_false, add_zero] at e
  have hKr : (K : ℝ) = 2 := by rw [hK]; norm_num
  unfold ChatFoldOnce ChatPairRad
  rw [e, hKr]
  ring

end GDSpec
end

end CVNet
