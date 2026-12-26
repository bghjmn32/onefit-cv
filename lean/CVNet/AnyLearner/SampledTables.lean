import CVNet.AnyLearner.SampledSources
import CVNet.AnyLearner.DeletedVariance
/-! # Conditional variance of one reading on the good event

The sums over full tables that bound the second moment of the reading error are controlled by the entrywise bound, the Frobenius
norm and the operator norm of the first-order table, and by the Frobenius norms of the changes of the
table under the removal of a point. The result is `O(ℓ⁴ / h)` for the reading and for the sum over the
removed point of the changes of the reading error. -/

open Finset

namespace CVNet
universe u

section Tables
variable {K b : ℕ}

theorem center_same {T : Pt K b → Pt K b → ℝ} (hT : ∀ p q : Pt K b, p.1 = q.1 → T p q = 0) (p q : Pt K b) (h : p.1 = q.1) :
    center T p q = 0 := by
  unfold center
  rw [hT p q h, Finset.sum_eq_zero fun u _ => hT (p.1, u) q h, zero_div, sub_zero]

theorem tableCenter_eq {T : Pt K b → Pt K b → ℝ} (hT : ∀ p q : Pt K b, p.1 = q.1 → T p q = 0) (s : Pt K b × Pt K b) :
    tableCenter (fun s => T s.1 s.2) s = center T s.1 s.2 := by
  by_cases h : s.1.1 = s.2.1
  · rw [center_same hT _ _ h]; simp [tableCenter, h]
  · simp [tableCenter, h]

theorem abs_center_entry_le (hb : 2 ≤ b) {T : Pt K b → Pt K b → ℝ} {c : ℝ} (hT : ∀ p q, |T p q| ≤ c) (p q : Pt K b) :
    |center T p q| ≤ 2 * c := by
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have h1 : |(∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), T (p.1, u) q) / ((b : ℝ) - 1)| ≤ c := by
    rw [abs_div, abs_of_pos hb1, div_le_iff₀ hb1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ => hT (p.1, u) q).trans (le_of_eq ?_))
    have h2 : univ.filter (fun u : Fin b => u ≠ p.2) = univ.erase p.2 := by ext u; simp
    rw [h2, Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  unfold center
  exact (abs_sub _ _).trans (by linarith [hT p q])

/-- The transpose of a block has the same operator norm. -/
theorem transpose_bound {M : Pt K b → Pt K b → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (k : Fin K)
    (h : ∀ w : Pt K b → ℝ, ∑ v : Fin b, (∑ j, w j * M (k, v) j) ^ 2 ≤ τ * ∑ j, w j ^ 2) (z : Fin b → ℝ) :
    ∑ j, (∑ v : Fin b, z v * M (k, v) j) ^ 2 ≤ τ * ∑ v, z v ^ 2 := by
  have hz : 0 ≤ ∑ v, z v ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine sum_sq_le_of_dual _ (mul_nonneg hτ hz) fun c => ?_
  have e : ∑ j, c j * ∑ v : Fin b, z v * M (k, v) j = ∑ v : Fin b, z v * ∑ j, c j * M (k, v) j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  calc _ ≤ (∑ v, z v ^ 2) * (τ * ∑ j, c j ^ 2) := mul_le_mul_of_nonneg_left (h c) hz
    _ = _ := by ring

variable {M N : Pt K b → Pt K b → ℝ} {m F τ δ : ℝ}

theorem sum_const_pt (c : ℝ) : ∑ _p : Pt K b, c = (K : ℝ) * b * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Pt, Fintype.card_prod]

/-- Products of two entries, for the difference of two tables. -/
theorem sum_prod_sub_sq_le (hM : ∀ i j, M i j ^ 2 ≤ m) (hN : ∀ i j, N i j ^ 2 ≤ m)
    (hδ : ∑ i, ∑ j, (M i j - N i j) ^ 2 ≤ δ) (hm : 0 ≤ m) :
    ∑ i, ∑ j, (M i j * M j i - N i j * N j i) ^ 2 ≤ 4 * m * δ := by
  have h1 : ∀ i j, (M i j * M j i - N i j * N j i) ^ 2 ≤ 2 * m * (M i j - N i j) ^ 2 + 2 * m * (M j i - N j i) ^ 2 := by
    intro i j
    have e : M i j * M j i - N i j * N j i = (M i j - N i j) * M j i + N i j * (M j i - N j i) := by ring
    have h2 : ((M i j - N i j) * M j i) ^ 2 ≤ m * (M i j - N i j) ^ 2 := by
      rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (hM j i) (sq_nonneg _)
    have h3 : (N i j * (M j i - N j i)) ^ 2 ≤ m * (M j i - N j i) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hN i j) (sq_nonneg _)
    rw [e]
    nlinarith [sq_nonneg ((M i j - N i j) * M j i - N i j * (M j i - N j i))]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j).trans ?_
  have h4 : ∑ i, ∑ j, (M j i - N j i) ^ 2 = ∑ i, ∑ j, (M i j - N i j) ^ 2 := Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h4]
  nlinarith

/-- Triple sum, for the difference of two tables. -/
theorem sum_triple_sub_sq_le (hM : ∀ i j, M i j ^ 2 ≤ m) (hN : ∀ i j, N i j ^ 2 ≤ m)
    (hδ : ∑ i, ∑ j, (M i j - N i j) ^ 2 ≤ δ) (hm : 0 ≤ m) :
    ∑ j, ∑ j', ∑ k : Fin K, ∑ v : Fin b, (M (k, v) j * M j' (k, v) - N (k, v) j * N j' (k, v)) ^ 2
      ≤ 4 * m * ((K : ℝ) * b) * δ := by
  have h1 : ∀ (i j j' : Pt K b), (M i j * M j' i - N i j * N j' i) ^ 2
      ≤ 2 * m * (M i j - N i j) ^ 2 + 2 * m * (M j' i - N j' i) ^ 2 := by
    intro i j j'
    have e : M i j * M j' i - N i j * N j' i = (M i j - N i j) * M j' i + N i j * (M j' i - N j' i) := by ring
    have h2 : ((M i j - N i j) * M j' i) ^ 2 ≤ m * (M i j - N i j) ^ 2 := by
      rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (hM j' i) (sq_nonneg _)
    have h3 : (N i j * (M j' i - N j' i)) ^ 2 ≤ m * (M j' i - N j' i) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hN i j) (sq_nonneg _)
    rw [e]
    nlinarith [sq_nonneg ((M i j - N i j) * M j' i - N i j * (M j' i - N j' i))]
  have e0 : ∀ f : Pt K b → ℝ, ∑ k : Fin K, ∑ v : Fin b, f (k, v) = ∑ i : Pt K b, f i := fun f =>
    (Fintype.sum_prod_type f).symm
  calc _ ≤ ∑ j : Pt K b, ∑ j' : Pt K b, ∑ i : Pt K b, (2 * m * (M i j - N i j) ^ 2 + 2 * m * (M j' i - N j' i) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
        rw [e0 fun i => (M i j * M j' i - N i j * N j' i) ^ 2]
        exact Finset.sum_le_sum fun i _ => h1 i j j'
    _ = 4 * m * ((K : ℝ) * b) * ∑ i, ∑ j, (M i j - N i j) ^ 2 := by
        have a1 : ∑ j : Pt K b, ∑ _j' : Pt K b, ∑ i : Pt K b, 2 * m * (M i j - N i j) ^ 2
            = 2 * m * ((K : ℝ) * b) * ∑ i, ∑ j, (M i j - N i j) ^ 2 := by
          simp only [sum_const_pt, ← Finset.mul_sum]
          rw [Finset.sum_comm]; ring
        have a2 : ∑ _j : Pt K b, ∑ j' : Pt K b, ∑ i : Pt K b, 2 * m * (M j' i - N j' i) ^ 2
            = 2 * m * ((K : ℝ) * b) * ∑ i, ∑ j, (M i j - N i j) ^ 2 := by
          simp only [sum_const_pt, ← Finset.mul_sum]; ring
        simp only [Finset.sum_add_distrib]
        rw [a1, a2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hδ (by positivity)

/-- Squared inner sums, for the difference of two tables. Only the operator norm of `M` is used. -/
theorem sum_inner_sub_sq_le (hτ : 0 ≤ τ)
    (hop : ∀ (k : Fin K) (w : Pt K b → ℝ), ∑ v : Fin b, (∑ j, w j * M (k, v) j) ^ 2 ≤ τ * ∑ j, w j ^ 2)
    (hδ : ∑ i, ∑ j, (M i j - N i j) ^ 2 ≤ δ) :
    ∑ j, ∑ j', ∑ k : Fin K, (∑ v : Fin b, (M (k, v) j * M j' (k, v) - N (k, v) j * N j' (k, v))) ^ 2
      ≤ 3 * (K * τ + τ + δ) * δ := by
  set D : Pt K b → Pt K b → ℝ := fun i j => M i j - N i j with hD
  set d := ∑ i, ∑ j, D i j ^ 2 with hd
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e0 : ∀ f : Pt K b → ℝ, ∑ k : Fin K, ∑ v : Fin b, f (k, v) = ∑ i : Pt K b, f i := fun f =>
    (Fintype.sum_prod_type f).symm
  -- first part
  have hα : ∑ j, ∑ j', ∑ k : Fin K, (∑ v : Fin b, D (k, v) j * M j' (k, v)) ^ 2 ≤ K * τ * d := by
    have h1 : ∀ (j : Pt K b) (k : Fin K), ∑ j', (∑ v : Fin b, D (k, v) j * M j' (k, v)) ^ 2
        ≤ K * τ * ∑ v : Fin b, D (k, v) j ^ 2 := by
      intro j k
      let w : Pt K b → ℝ := fun q => if q.1 = k then D q j else 0
      have e1 : ∀ j', ∑ v : Fin b, D (k, v) j * M j' (k, v) = ∑ q, w q * M j' q := by
        intro j'
        rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
        · simp [w]
        · intro l _ hl; exact Finset.sum_eq_zero fun v _ => by simp [w, hl]
        · intro h; exact absurd (mem_univ k) h
      have e2 : ∑ q, w q ^ 2 = ∑ v : Fin b, D (k, v) j ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
        · simp [w]
        · intro l _ hl; exact Finset.sum_eq_zero fun v _ => by simp [w, hl]
        · intro h; exact absurd (mem_univ k) h
      simp only [e1]
      rw [← e0 fun j' => (∑ q, w q * M j' q) ^ 2, ← e2]
      refine (Finset.sum_le_sum fun l _ => hop l w).trans (le_of_eq ?_)
      simp; ring
    calc _ = ∑ j, ∑ k : Fin K, ∑ j', (∑ v : Fin b, D (k, v) j * M j' (k, v)) ^ 2 :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ ≤ ∑ j, ∑ k : Fin K, K * τ * ∑ v : Fin b, D (k, v) j ^ 2 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => h1 j k
      _ = K * τ * ∑ j, ∑ i, D i j ^ 2 := by
          simp only [← Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => e0 fun i => D i j ^ 2
      _ = _ := by rw [Finset.sum_comm]
  -- second part
  have hβ : ∑ j, ∑ j', ∑ k : Fin K, (∑ v : Fin b, D j' (k, v) * M (k, v) j) ^ 2 ≤ τ * d := by
    calc _ = ∑ j', ∑ k : Fin K, ∑ j, (∑ v : Fin b, D j' (k, v) * M (k, v) j) ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j' _ => Finset.sum_comm
      _ ≤ ∑ j', ∑ k : Fin K, τ * ∑ v : Fin b, D j' (k, v) ^ 2 :=
          Finset.sum_le_sum fun j' _ => Finset.sum_le_sum fun k _ => transpose_bound hτ k (hop k) fun v => D j' (k, v)
      _ = τ * ∑ j', ∑ i, D j' i ^ 2 := by
          simp only [← Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j' _ => e0 fun i => D j' i ^ 2
  -- third part
  have hγ : ∑ j, ∑ j', ∑ k : Fin K, (∑ v : Fin b, D (k, v) j * D j' (k, v)) ^ 2 ≤ d * d := by
    calc _ ≤ ∑ j, ∑ j', ∑ k : Fin K, (∑ v : Fin b, D (k, v) j ^ 2) * ∑ v : Fin b, D j' (k, v) ^ 2 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => Finset.sum_le_sum fun k _ =>
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ∑ j, ∑ j', ∑ k : Fin K, (∑ v : Fin b, D (k, v) j ^ 2) * ∑ i, D j' i ^ 2 := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => Finset.sum_le_sum fun k _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [← e0 fun i => D j' i ^ 2]
          exact Finset.single_le_sum (f := fun k : Fin K => ∑ v : Fin b, D j' (k, v) ^ 2)
            (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ k)
      _ = ∑ j, ∑ j', (∑ i, D i j ^ 2) * ∑ i, D j' i ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [← Finset.sum_mul, e0 fun i => D i j ^ 2]
      _ = (∑ j, ∑ i, D i j ^ 2) * ∑ j', ∑ i, D j' i ^ 2 := by rw [Finset.sum_mul_sum]
      _ = _ := by rw [Finset.sum_comm]
  have hpt : ∀ (j j' : Pt K b) (k : Fin K), (∑ v : Fin b, (M (k, v) j * M j' (k, v) - N (k, v) j * N j' (k, v))) ^ 2
      ≤ 3 * (∑ v : Fin b, D (k, v) j * M j' (k, v)) ^ 2 + 3 * (∑ v : Fin b, D j' (k, v) * M (k, v) j) ^ 2
        + 3 * (∑ v : Fin b, D (k, v) j * D j' (k, v)) ^ 2 := by
    intro j j' k
    have e : ∑ v : Fin b, (M (k, v) j * M j' (k, v) - N (k, v) j * N j' (k, v))
        = ∑ v : Fin b, D (k, v) j * M j' (k, v) + ∑ v : Fin b, D j' (k, v) * M (k, v) j
          - ∑ v : Fin b, D (k, v) j * D j' (k, v) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [hD]; ring
    rw [e]
    set p := ∑ v : Fin b, D (k, v) j * M j' (k, v)
    set q := ∑ v : Fin b, D j' (k, v) * M (k, v) j
    set s := ∑ v : Fin b, D (k, v) j * D j' (k, v)
    nlinarith [sq_nonneg (p - q), sq_nonneg (p + s), sq_nonneg (q + s)]
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => Finset.sum_le_sum fun k _ => hpt j j' k).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hdδ : d ≤ δ := hδ
  have hδ0 : 0 ≤ δ := hd0.trans hdδ
  calc _ ≤ 3 * (K * τ * d) + 3 * (τ * d) + 3 * (d * d) := by linarith
    _ = 3 * (K * τ + τ + d) * d := by ring
    _ ≤ _ := by gcongr

/-- The same three sums for a single table. -/
theorem sum_single_le (hM : ∀ i j, M i j ^ 2 ≤ m) (hF : ∑ i, ∑ j, M i j ^ 2 ≤ F) (hm : 0 ≤ m) (hτ : 0 ≤ τ)
    (hop : ∀ (k : Fin K) (w : Pt K b → ℝ), ∑ v : Fin b, (∑ j, w j * M (k, v) j) ^ 2 ≤ τ * ∑ j, w j ^ 2) :
    ∑ i, ∑ j, (M i j * M j i) ^ 2 ≤ m * F ∧
    ∑ j, ∑ j', ∑ k : Fin K, (∑ v : Fin b, M (k, v) j * M j' (k, v)) ^ 2 ≤ τ * F ∧
    ∑ j, ∑ j', ∑ k : Fin K, ∑ v : Fin b, (M (k, v) j * M j' (k, v)) ^ 2 ≤ m * ((K : ℝ) * b) * F := by
  have e0 : ∀ f : Pt K b → ℝ, ∑ k : Fin K, ∑ v : Fin b, f (k, v) = ∑ i : Pt K b, f i := fun f =>
    (Fintype.sum_prod_type f).symm
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ ∑ i, ∑ j, m * M i j ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (hM j i) (sq_nonneg _)
      _ = m * ∑ i, ∑ j, M i j ^ 2 := by simp only [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hF hm
  · calc _ = ∑ j', ∑ k : Fin K, ∑ j, (∑ v : Fin b, M j' (k, v) * M (k, v) j) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      _ ≤ ∑ j', ∑ k : Fin K, τ * ∑ v : Fin b, M j' (k, v) ^ 2 :=
          Finset.sum_le_sum fun j' _ => Finset.sum_le_sum fun k _ => transpose_bound hτ k (hop k) fun v => M j' (k, v)
      _ = τ * ∑ j', ∑ i, M j' i ^ 2 := by
          simp only [← Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j' _ => e0 fun i => M j' i ^ 2
      _ ≤ _ := mul_le_mul_of_nonneg_left hF hτ
  · calc _ ≤ ∑ j : Pt K b, ∑ _j' : Pt K b, ∑ i : Pt K b, m * M i j ^ 2 := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
          rw [e0 fun i => (M i j * M j' i) ^ 2]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (hM j' i) (sq_nonneg _)
      _ = m * ((K : ℝ) * b) * ∑ i, ∑ j, M i j ^ 2 := by
          simp only [sum_const_pt, ← Finset.mul_sum]
          rw [Finset.sum_comm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)

end Tables

/-- Constant for the conditional variance of one reading. -/
noncomputable def noiseConst (K : ℕ) : ℝ := 256 + (6 + 3 * K) * (768 + 192 * (7 + 4 * K))

theorem noiseConst_nonneg (K : ℕ) : 0 ≤ noiseConst K := by unfold noiseConst; positivity

namespace CVArray.DeletionTables
open MeasureTheory
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ)
include T

theorem abs_delTable_le_good (_hK : 2 ≤ K) (_hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.good) (p q : Pt K b) :
    |A.delTable x p q| ≤ ℓ / √((K : ℝ) * b) := by
  have h0 : 0 ≤ ℓ / √((K : ℝ) * b) := div_nonneg (zero_le_one.trans T.one_le) (Real.sqrt_nonneg _)
  by_cases h : p.1 = q.1
  · rw [A.delTable_same x h, abs_zero]; exact h0
  · have h1 := T.entry x hx p q ∅ h (by simp)
    simpa [CVArray.delTable, h] using h1

theorem abs_tableDel_le_good (_hK : 2 ≤ K) (_hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.good) (r p q : Pt K b) :
    |A.tableDel x r p q| ≤ ℓ / √((K : ℝ) * b) := by
  have h0 : 0 ≤ ℓ / √((K : ℝ) * b) := div_nonneg (zero_le_one.trans T.one_le) (Real.sqrt_nonneg _)
  unfold CVArray.tableDel
  by_cases h : p.1 = q.1 ∨ p = r ∨ q = r
  · rw [ite_eq_left h, abs_zero]; exact h0
  · rw [ite_eq_right h]
    push Not at h
    exact T.entry x hx p q {r} h.1 (by simp)

/-- Operator norm of the blocks of the centred table. -/
theorem center_block_le (_hK : 2 ≤ K) (hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.good) (k : Fin K) (w : Pt K b → ℝ) :
    ∑ v : Fin b, (∑ j, w j * center (A.delTable x) (k, v) j) ^ 2 ≤ 4 * ℓ ^ 2 * ∑ j, w j ^ 2 := by
  let z : Fin b → ℝ := fun v => ∑ j, w j * A.delTable x (k, v) j
  have e1 : ∀ v, ∑ j, w j * center (A.delTable x) (k, v) j
      = z v - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ v), z u) / ((b : ℝ) - 1) := by
    intro v
    simp only [z, center, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  simp only [e1]
  refine (center_col_sq_le hb z).trans ?_
  have e2 : ∀ v, z v = ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), w r * (A.loss x (k, v) ∅ - A.loss x (k, v) {r}) := by
    intro v
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r.1 = k
    · have h1 : A.delTable x (k, v) r = 0 := A.delTable_same x (p := (k, v)) hr.symm
      simp [hr, h1]
    · have h1 : ¬ k = r.1 := fun h => hr h.symm
      simp [CVArray.delTable, hr, h1]
  simp only [e2]
  have h3 := T.first x hx k w
  have h4 : ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), w r ^ 2 ≤ ∑ j, w j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg ℓ))
  linarith

/-- Entries, Frobenius norms and changes of the centred table on the good event. -/
theorem center_facts (hK : 2 ≤ K) (hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.good) :
    (∀ p q, center (A.delTable x) p q ^ 2 ≤ 4 * ℓ ^ 2 / ((K : ℝ) * b)) ∧
    (∀ r p q, center (A.tableDel x r) p q ^ 2 ≤ 4 * ℓ ^ 2 / ((K : ℝ) * b)) ∧
    (∑ p, ∑ q, center (A.delTable x) p q ^ 2 ≤ 4 * ℓ ^ 2 * ((K : ℝ) * b)) ∧
    (∀ r, ∑ p, ∑ q, (center (A.delTable x) p q - center (A.tableDel x r) p q) ^ 2 ≤ 4 * (6 * ℓ ^ 2 + 3 * K * ℓ ^ 2)) := by
  have hn := T.size_pos hK hb
  have hsq : ∀ u : ℝ, |u| ≤ 2 * (ℓ / √((K : ℝ) * b)) → u ^ 2 ≤ 4 * ℓ ^ 2 / ((K : ℝ) * b) := by
    intro u hu
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt hn.le] at h1
    refine h1.trans (le_of_eq ?_); ring
  have e0 : ∀ f : Pt K b × Pt K b → ℝ, ∑ p, ∑ q, f (p, q) = ∑ s, f s := fun f => (Fintype.sum_prod_type f).symm
  refine ⟨fun p q => hsq _ (abs_center_entry_le hb (T.abs_delTable_le_good hK hb hx) p q),
    fun r p q => hsq _ (abs_center_entry_le hb (T.abs_tableDel_le_good hK hb hx r) p q), ?_, fun r => ?_⟩
  · have h1 := tableCenter_sq_le hb fun s : Pt K b × Pt K b => A.delTable x s.1 s.2
    simp only [tableCenter_eq fun p q h => A.delTable_same x (p := p) (q := q) h] at h1
    rw [e0 fun s => center (A.delTable x) s.1 s.2 ^ 2]
    refine h1.trans ?_
    linarith [T.sum_delTable_sq_le hK hb hx]
  · have h1 := tableCenter_sq_le hb fun s : Pt K b × Pt K b => A.delTable x s.1 s.2 - A.tableDel x r s.1 s.2
    have h2 : ∀ s : Pt K b × Pt K b, tableCenter (fun s => A.delTable x s.1 s.2 - A.tableDel x r s.1 s.2) s
        = center (A.delTable x) s.1 s.2 - center (A.tableDel x r) s.1 s.2 := by
      intro s
      have e1 : (fun s : Pt K b × Pt K b => A.delTable x s.1 s.2 - A.tableDel x r s.1 s.2)
          = (fun s : Pt K b × Pt K b => A.delTable x s.1 s.2) - fun s : Pt K b × Pt K b => A.tableDel x r s.1 s.2 := rfl
      rw [e1, map_sub, Pi.sub_apply, tableCenter_eq fun p q h => A.delTable_same x (p := p) (q := q) h,
        tableCenter_eq fun p q h => A.tableDel_same x r (p := p) (q := q) h]
    simp only [h2] at h1
    rw [e0 fun s => (center (A.delTable x) s.1 s.2 - center (A.tableDel x r) s.1 s.2) ^ 2]
    refine h1.trans ?_
    have h3 := sum_sq_single (D := fun (r : Pt K b) (s : Pt K b × Pt K b) => A.delTable x s.1 s.2 - A.tableDel x r s.1 s.2)
      (T.table_comb_le hK hb hx) r
    linarith

/-- **Conditional variance of one reading.** -/
theorem reading_noise (signed : Bool) (hK : 2 ≤ K) (hb : 2 ≤ b) {h : ℕ} (hh : 1 ≤ h) (hhb : h ≤ b) {x : Pt K b → Z}
    (hx : x ∈ T.good) :
    srcMean h (fun a => signMean fun e =>
        (sampledForm signed h (center (A.delTable x)) a e - Qform (center (A.delTable x))) ^ 2)
      ≤ noiseConst K * ℓ ^ 4 / h := by
  obtain ⟨f1, f2, f3, f4⟩ := T.center_facts hK hb hx
  have hn := T.size_pos hK hb
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hhb' : (h : ℝ) ≤ b := by exact_mod_cast hhb
  have hM := center_same fun p q h => A.delTable_same x (p := p) (q := q) h
  obtain ⟨g1, g2, g3⟩ := sum_single_le f1 f3 (by positivity) (by positivity) (T.center_block_le hK hb hx)
  have h1 := mean_sq_sampledForm_sub signed hh hhb (by omega : 1 ≤ K) (M := center (A.delTable x))
    (N := fun _ _ => 0) (fun i j hij => hM i j hij) (fun _ _ _ => rfl)
  have e1 : ∀ a e, sampledForm signed h (fun _ _ : Pt K b => (0 : ℝ)) a e = 0 := by
    intro a e; unfold sampledForm; cases signed <;> simp
  have e2 : Qform (fun _ _ : Pt K b => (0 : ℝ)) = 0 := by unfold Qform; simp
  simp only [e1, e2, sub_zero, mul_zero] at h1
  refine h1.trans ?_
  set n : ℝ := (K : ℝ) * b with hnd
  have a1 : 8 / (h : ℝ) * ∑ i, ∑ j, (center (A.delTable x) i j * center (A.delTable x) j i) ^ 2 ≤ 128 * ℓ ^ 4 / h := by
    refine (mul_le_mul_of_nonneg_left g1 (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have a2 : 4 * K / n ^ 2 * ((∑ j, ∑ j', ∑ k : Fin K, (∑ v : Fin b, center (A.delTable x) (k, v) j * center (A.delTable x) j' (k, v)) ^ 2)
        + (b : ℝ) / h * ∑ j, ∑ j', ∑ k : Fin K, ∑ v : Fin b, (center (A.delTable x) (k, v) j * center (A.delTable x) j' (k, v)) ^ 2)
      ≤ 64 * ℓ ^ 4 * (K / n) + 64 * ℓ ^ 4 / h := by
    refine (mul_le_mul_of_nonneg_left (add_le_add g2 (mul_le_mul_of_nonneg_left g3 (by positivity))) (by positivity)).trans (le_of_eq ?_)
    rw [hnd]; field_simp; ring
  have a3 : (K : ℝ) / n ≤ 1 / h := by
    rw [div_le_div_iff₀ hn hh0, one_mul, hnd]; exact mul_le_mul_of_nonneg_left hhb' hK0.le
  have a4 : 64 * ℓ ^ 4 * ((K : ℝ) / n) ≤ 64 * ℓ ^ 4 * (1 / h) := mul_le_mul_of_nonneg_left a3 (by positivity)
  have a5 : (256 : ℝ) ≤ noiseConst K := by
    unfold noiseConst
    have : 0 ≤ (6 + 3 * (K : ℝ)) * (768 + 192 * (7 + 4 * K)) := by positivity
    linarith
  calc _ ≤ 128 * ℓ ^ 4 / h + (64 * ℓ ^ 4 * (1 / h) + 64 * ℓ ^ 4 / h) := by linarith
    _ = 256 * ℓ ^ 4 / h := by ring
    _ ≤ _ := by gcongr

/-- **Conditional variance of the change of one reading, summed over the removed point.** -/
theorem reading_noise_stable (signed : Bool) (hK : 2 ≤ K) (hb : 2 ≤ b) {h : ℕ} (hh : 1 ≤ h) (hhb : h ≤ b) {x : Pt K b → Z}
    (hx : x ∈ T.good) :
    ∑ r, srcMean h (fun a => signMean fun e =>
        (sampledForm signed h (center (A.delTable x)) a e - sampledForm signed h (center (A.tableDel x r)) a e
          - (Qform (center (A.delTable x)) - Qform (center (A.tableDel x r)))) ^ 2)
      ≤ noiseConst K * ℓ ^ 4 / h := by
  obtain ⟨f1, f2, f3, f4⟩ := T.center_facts hK hb hx
  have hn := T.size_pos hK hb
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hhb' : (h : ℝ) ≤ b := by exact_mod_cast hhb
  have hM := center_same fun p q h => A.delTable_same x (p := p) (q := q) h
  set n : ℝ := (K : ℝ) * b with hnd
  set Δ : ℝ := 4 * (6 * ℓ ^ 2 + 3 * K * ℓ ^ 2) with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have hm0 : 0 ≤ 4 * ℓ ^ 2 / n := by positivity
  have hone : ∀ r, srcMean h (fun a => signMean fun e =>
        (sampledForm signed h (center (A.delTable x)) a e - sampledForm signed h (center (A.tableDel x r)) a e
          - (Qform (center (A.delTable x)) - Qform (center (A.tableDel x r)))) ^ 2)
      ≤ 8 / h * (4 * (4 * ℓ ^ 2 / n) * Δ) + 4 * K / n ^ 2 * (3 * (K * (4 * ℓ ^ 2) + 4 * ℓ ^ 2 + Δ) * Δ
          + (b : ℝ) / h * (4 * (4 * ℓ ^ 2 / n) * n * Δ)) := by
    intro r
    have hN := center_same fun p q h => A.tableDel_same x r (p := p) (q := q) h
    refine (mean_sq_sampledForm_sub signed hh hhb (by omega : 1 ≤ K) (fun i j hij => hM i j hij)
      fun i j hij => hN i j hij).trans ?_
    have g1 := sum_prod_sub_sq_le f1 (f2 r) (f4 r) hm0
    have g2 := sum_inner_sub_sq_le (by positivity) (T.center_block_le hK hb hx) (f4 r)
    have g3 := sum_triple_sub_sq_le f1 (f2 r) (f4 r) hm0
    exact add_le_add (mul_le_mul_of_nonneg_left g1 (by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add g2 (mul_le_mul_of_nonneg_left g3 (by positivity))) (by positivity))
  refine (Finset.sum_le_sum fun r _ => hone r).trans ?_
  rw [sum_const_pt, ← hnd]
  have a3 : (K : ℝ) / n ≤ 1 / h := by
    rw [div_le_div_iff₀ hn hh0, one_mul, hnd]; exact mul_le_mul_of_nonneg_left hhb' hK0.le
  have e1 : n * (8 / h * (4 * (4 * ℓ ^ 2 / n) * Δ) + 4 * K / n ^ 2 * (3 * (K * (4 * ℓ ^ 2) + 4 * ℓ ^ 2 + Δ) * Δ
          + (b : ℝ) / h * (4 * (4 * ℓ ^ 2 / n) * n * Δ)))
      = 192 * ℓ ^ 2 * Δ / h + 12 * (K * (4 * ℓ ^ 2) + 4 * ℓ ^ 2 + Δ) * Δ * (K / n) := by
    have hbK : (b : ℝ) = n / K := by rw [hnd]; field_simp
    rw [hbK]; field_simp; ring
  rw [e1]
  have a4 : 12 * (K * (4 * ℓ ^ 2) + 4 * ℓ ^ 2 + Δ) * Δ * (K / n) ≤ 12 * (K * (4 * ℓ ^ 2) + 4 * ℓ ^ 2 + Δ) * Δ * (1 / h) :=
    mul_le_mul_of_nonneg_left a3 (by positivity)
  have e2 : 192 * ℓ ^ 2 * Δ / h + 12 * (K * (4 * ℓ ^ 2) + 4 * ℓ ^ 2 + Δ) * Δ * (1 / h)
      = (noiseConst K - 256) * ℓ ^ 4 / h := by
    unfold noiseConst; rw [hΔ]; ring
  calc _ ≤ (noiseConst K - 256) * ℓ ^ 4 / h := by linarith
    _ ≤ _ := by
        have : (noiseConst K - 256) ≤ noiseConst K := by linarith
        gcongr

end CVArray.DeletionTables

end CVNet
