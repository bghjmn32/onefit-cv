import CVNet.Reading.Main
/-! # Conditional mean over the signs -/

open MeasureTheory Finset

namespace CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace Reading

theorem pair_sign_mean (l : Fin K) (S T : Finset (Fin b)) (M N : Fin b → Fin b → ℝ) :
    signMean (fun e : Pt K b → Bool =>
        ∑ i ∈ S, (∑ j ∈ T, sg (e (l, j)) * M i j) * (∑ j ∈ T, sg (e (l, j)) * N j i))
      = ∑ i ∈ S, ∑ j ∈ T, M i j * N j i := by
  have h0 : signMean (fun e : Pt K b → Bool =>
      (∑ i ∈ S, (∑ j ∈ T, sg (e (l, j)) * M i j) * (∑ j ∈ T, sg (e (l, j)) * N j i))
        - ∑ i ∈ S, ∑ j ∈ T, M i j * N j i) = 0 := by
    rw [dsg_signMean_congr fun e => pair_expand l S T M N e, dsg_signMean_sum]
    refine sum_eq_zero fun p hp => ?_
    rw [dsg_signMean_mul_const, dsg_signMean_sg2 (mem_offDiag.1 hp).2.2, zero_mul]
  rw [dsg_signMean_sub, dsg_signMean_const] at h0
  linarith

theorem sum_ordered_eq (F : Fin K → Fin K → ℝ) (hs : ∀ k l, F k l = F l k) :
    ∑ k, ∑ l, (if k = l then (0 : ℝ) else F k l) = ∑ k, ∑ l, if k < l then 2 * F k l else 0 := by
  have e1 : ∑ k, ∑ l, (if k = l then (0 : ℝ) else F k l)
      = (∑ k, ∑ l, (if k < l then F k l else 0)) + ∑ k, ∑ l, (if l < k then F k l else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy k l with h | h | h
    · simp [h, h.ne, h.not_gt]
    · subst h; simp
    · simp [h, h.ne', h.not_gt]
  have e2 : ∑ k, ∑ l, (if l < k then F k l else 0) = ∑ k, ∑ l, (if k < l then F k l else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hs l k]
  rw [e1, e2, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

end Reading

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

theorem ChatFold_once (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) :
    S.ChatFold T h x a = (b : ℝ) ^ 2 / ((h : ℝ) ^ 2 * ((K : ℝ) * b)) * ∑ k : Fin K, ∑ l : Fin K, if k < l then
      2 * ∑ i ∈ a k, ∑ j ∈ a l, S.dcen T x a (k, i) (l, j) * S.dcen T x a (l, j) (k, i) else 0 := by
  unfold ChatFold
  rw [Reading.sum_ordered_eq (fun k l => ∑ i ∈ a k, ∑ j ∈ a l, S.dcen T x a (k, i) (l, j) * S.dcen T x a (l, j) (k, i))]
  intro k l
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_comm _ _

theorem pairSignMean_ChatFoldSign (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) :
    pairSignMean (S.ChatFoldSign T h x a) = S.ChatFold T h x a := by
  unfold ChatFoldSign ChatFold
  rw [Reading.pairSignMean_const_mul, Reading.pairSignMean_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Reading.pairSignMean_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp only [hkl, ite_true]; exact Reading.pairSignMean_const 0
  · simp only [hkl, ite_false]
    rw [Reading.pairSignMean_one k fun e : Pt K b → Bool =>
      ∑ i ∈ a k, (∑ j ∈ a l, sg (e (l, j)) * S.dcen T x a (k, i) (l, j))
        * (∑ j ∈ a l, sg (e (l, j)) * S.dcen T x a (l, j) (k, i))]
    exact Reading.pair_sign_mean l (a k) (a l) (fun i j => S.dcen T x a (k, i) (l, j)) fun j i => S.dcen T x a (l, j) (k, i)

theorem pairSignMean_ChatFoldOnce (T h : ℕ) (x : Pt K b → Z) (a : Fin K → Finset (Fin b)) :
    pairSignMean (S.ChatFoldOnce T h x a) = S.ChatFold T h x a := by
  rw [ChatFold_once]
  unfold ChatFoldOnce
  rw [Reading.pairSignMean_const_mul, Reading.pairSignMean_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Reading.pairSignMean_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases hkl : k < l
  · simp only [hkl, ite_true]
    rw [Reading.pairSignMean_const_mul, Reading.pairSignMean_one k fun e : Pt K b → Bool =>
      ∑ i ∈ a k, (∑ j ∈ a l, sg (e (l, j)) * S.dcen T x a (k, i) (l, j))
        * (∑ j ∈ a l, sg (e (l, j)) * S.dcen T x a (l, j) (k, i))]
    congr 1
    exact Reading.pair_sign_mean l (a k) (a l) (fun i j => S.dcen T x a (k, i) (l, j)) fun j i => S.dcen T x a (l, j) (k, i)
  · simp only [hkl, ite_false]; exact Reading.pairSignMean_const 0

end GDSpec
end

end CVNet
