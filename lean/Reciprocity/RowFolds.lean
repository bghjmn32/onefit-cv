import Reciprocity.RowCurve
import Reciprocity.OwnFolds
/-! # Cross-validation with randomness attached to rows

The variance is a within part and a cross part, the cross part is at most `L` increments of the curve, and one more fit reads at least
the drop of the curve. -/

open MeasureTheory ProbabilityTheory Finset
open Ladder (put avgOver diag Free Pt dataLaw)
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Split
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K b : ℕ}

/-- The variance of an average over folds: a within part that may differ between the folds, and a cross part. -/
theorem var_split (hK : 1 ≤ K) (hb : 1 ≤ b) {J : Fin K × Fin b → X → ℝ} (h2 : ∀ p, MemLp (J p) 2 μ) (h0 : ∀ p, ∫ x, J p x ∂μ = 0)
    {D : Fin K → ℝ} (hd : ∀ p, ∫ x, J p x ^ 2 ∂μ = D p.1) (hs : ∀ p q, q.1 = p.1 → q ≠ p → ∫ x, J p x * J q x ∂μ = 0) :
    Var[fun x => √((K : ℝ) * b) * ((∑ p, J p x) / (K * b)); μ]
      = (∑ k, D k) / K + (∑ p, ∑ q with q.1 ≠ p.1, ∫ x, J p x * J q x ∂μ) / (K * b) := by
  have hn : (0 : ℝ) < K * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have m2 : MemLp (fun x => ∑ p, J p x) 2 μ := memLp_finsetSum _ fun p _ => h2 p
  have e1 : ∫ x, (∑ p, J p x) ^ 2 ∂μ = ∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, ∫ x, J p x * J q x ∂μ := by
    simp only [sq]; exact Ladder.integral_sum_mul_sum univ univ (fun p _ => h2 p) fun p _ => h2 p
  have e2 : ∀ p : Fin K × Fin b, ∑ q : Fin K × Fin b, ∫ x, J p x * J q x ∂μ
      = ∑ q with q.1 ≠ p.1, ∫ x, J p x * J q x ∂μ + D p.1 := fun p => by
    rw [← Finset.sum_filter_add_sum_filter_not univ fun q : Fin K × Fin b => q.1 ≠ p.1,
      Finset.sum_eq_single_of_mem (s := univ.filter fun q : Fin K × Fin b => ¬ q.1 ≠ p.1) p (by simp)
        fun q hq hne => hs p q (not_not.1 (Finset.mem_filter.1 hq).2) hne, ← hd p]
    simp only [sq]
  have e3 : ∑ p : Fin K × Fin b, D p.1 = b * ∑ k, D k := by
    rw [Fintype.sum_prod_type (f := fun p : Fin K × Fin b => D p.1)]
    simp [Finset.mul_sum]
  have m1 : ∫ x, ∑ p, J p x ∂μ = 0 := by
    rw [integral_finsetSum _ fun p _ => (h2 p).integrable one_le_two]; exact Finset.sum_eq_zero fun p _ => h0 p
  have e4 : (fun x => √((K : ℝ) * b) * ((∑ p, J p x) / (K * b))) = fun x => (√((K : ℝ) * b) / (K * b)) * ∑ p, J p x := by
    funext x; ring
  rw [e4, variance_const_mul, variance_eq_sub m2, m1, div_pow, Real.sq_sqrt hn.le]
  show K * b / ((K : ℝ) * b) ^ 2 * (∫ x, (∑ p, J p x) ^ 2 ∂μ - 0 ^ 2) = _
  rw [e1, Finset.sum_congr rfl fun p _ => e2 p, Finset.sum_add_distrib, e3]
  field_simp
  ring

end Split

section Curve
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {K b n n' : ℕ} {P : Measure Z} [IsProbabilityMeasure P] {ν : Measure 𝒰}
  [IsProbabilityMeasure ν] {loss loss' : 𝒰 → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ} {R : ℕ → ℝ} {S S' B : Finset (Pt K b)}

/-- `R` is the second moment of the mean centred loss given some of the training rows, as a function of their number. -/
def IsCurve (loss : 𝒰 → Finset (Pt K b) → (Pt K b → Z) → Z → ℝ) (P : Measure Z) (ν : Measure 𝒰) (n : ℕ) (R : ℕ → ℝ) : Prop :=
  ∀ S B : Finset (Pt K b), S.card = n → B ⊆ S → avg2 P (ν.prod P) (univ \ B) (cl loss P S) = R B.card

lemma IsCurve.convex (h : RowFit loss P ν n) (hR : IsCurve loss P ν n R) (hn : n ≤ K * b) {c : ℕ} (hc : c + 2 ≤ n) :
    R (c + 1) - R c ≤ R (c + 2) - R (c + 1) := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Pt K b))) (n := n) (by simpa using hn)
  obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq (s := S) (n := c + 2) (by omega)
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < B.card by omega)
  have ci : (B.erase i).card = c + 1 := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < (B.erase i).card by omega)
  have hjB := Finset.mem_of_mem_erase hj
  have hji := Finset.ne_of_mem_erase hj
  have cj : (B.erase j).card = c + 1 := by rw [Finset.card_erase_of_mem hjB]; omega
  have cij : ((B.erase i).erase j).card = c := by rw [Finset.card_erase_of_mem hj]; omega
  have s1 : (univ \ B ∪ {i} : Finset (Pt K b)) = univ \ B.erase i := by
    ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_erase]
    by_cases hp : p = i
    · simp [hp]
    · simp [hp]
  have s2 : (univ \ B ∪ {j} : Finset (Pt K b)) = univ \ B.erase j := by
    ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_erase]
    by_cases hp : p = j
    · simp [hp]
    · simp [hp]
  have s3 : (univ \ B ∪ {i} ∪ {j} : Finset (Pt K b)) = univ \ (B.erase i).erase j := by
    ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_erase]
    by_cases hp : p = i
    · simp [hp]
    · by_cases hq : p = j
      · simp [hq]
      · simp [hp, hq]
  have x := avg2_convex (h.l2 hS) (univ \ B) i j
  rw [s3, s1, s2, hR S _ hS ((Finset.erase_subset _ _).trans hBS), hR S _ hS ((Finset.erase_subset _ _).trans hBS), hR S _ hS hBS,
    hR S _ hS (((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hBS), ci, cj, cij, hB] at x
  linarith

lemma IsCurve.step (h : RowFit loss P ν n) (hR : IsCurve loss P ν n R) (hn : n ≤ K * b) {m c : ℕ} (hmc : m ≤ c) :
    c + 1 ≤ n → R (m + 1) - R m ≤ R (c + 1) - R c := by
  induction c, hmc using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ c _ ih => exact fun hc => (ih (by omega)).trans (hR.convex h hn (by omega))

/-- One increment at `m` is at most the mean increment over any later stretch of the curve. -/
lemma IsCurve.chord (h : RowFit loss P ν n) (hR : IsCurve loss P ν n R) (hn : n ≤ K * b) {m a : ℕ} (hma : m ≤ a) (k : ℕ) :
    a + k ≤ n → k * (R (m + 1) - R m) ≤ R (a + k) - R a := by
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hR.step h hn (show m ≤ a + k by omega) (by omega)
    push_cast
    rw [show a + (k + 1) = a + k + 1 by omega]
    linarith

omit [IsProbabilityMeasure ν] in
lemma IsCurve.full (h : RowFit loss P ν n) (hR : IsCurve loss P ν n R) (hS : S.card = n) :
    ∫ q, cl loss P S q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) = R n := by
  rw [(cl_ignores h.loc S).avg2_self, hR S S hS le_rfl, hS]

/-- A second fit on as many rows, `c` of them shared. -/
theorem fit_gap (h : RowFit loss P ν n) (hR : IsCurve loss P ν n R) (hS : S.card = n) (hS' : S'.card = n) {c : ℕ} (hc : (S ∩ S').card = c) :
    2 * (R n - R c) ≤ ∫ q, (cl loss P S q - cl loss P S' q) ^ 2 ∂(dataLaw K b P).prod (ν.prod P) := by
  have a := h.l2 hS
  have a' := h.l2 hS'
  have x := mul_le_shared a a' (cl_ignores h.loc S) (cl_ignores h.loc S')
  rw [hR S _ hS Finset.inter_subset_left, hR S' _ hS' Finset.inter_subset_right, hc] at x
  have e : ∀ q, (cl loss P S q - cl loss P S' q) ^ 2 = cl loss P S q ^ 2 + cl loss P S' q ^ 2 + (-2) * (cl loss P S q * cl loss P S' q) :=
    fun q => by ring
  simp only [e]
  rw [Ladder.integral_comb3 a.sq.integrable_sq a'.sq.integrable_sq ((a.mul a').const_mul _), integral_const_mul, hR.full h hS, hR.full h hS']
  linarith

/-- A further fit, by any rule, on some of the rows. -/
theorem fit_drop (h : RowFit loss P ν n) (h' : RowFit loss' P ν n') (hR : IsCurve loss P ν n R) (hS : S.card = n) (hS' : S'.card = n')
    (hs : S' ⊆ S) : R n - R n' ≤ ∫ q, (cl loss P S q - cl loss' P S' q) ^ 2 ∂(dataLaw K b P).prod (ν.prod P) := by
  have x := drop_le (h.l2 hS) (h'.l2 hS') (cl_ignores h'.loc S')
  rwa [hR.full h hS, hR S S' hS hs, hS'] at x

/-- Two held-out losses in different folds. -/
theorem fold_pair (h : RowFit loss P ν ((K - 1) * b)) (hR : IsCurve loss P ν ((K - 1) * b) R) {p q : Pt K b} (hpq : q.1 ≠ p.1) :
    |∫ w, diag p (cl loss P (outFold K b p.1)) w * diag q (cl loss P (outFold K b q.1)) w ∂(dataLaw K b P).prod ν|
      ≤ R ((K - 2) * b + 1) - R ((K - 2) * b) := by
  have hp : p ∉ outFold K b p.1 := fun h => mem_outFold.1 h rfl
  have hq : q ∉ outFold K b q.1 := fun h => mem_outFold.1 h rfl
  have hp' : p ∈ outFold K b q.1 := mem_outFold.2 hpq.symm
  have hq' : q ∈ outFold K b p.1 := mem_outFold.2 hpq
  have c := card_out_inter (b := b) hpq.symm
  have x := cross_le (h.l2 (card_outFold p.1)) (h.l2 (card_outFold q.1)) (cl_ignores h.loc _) (cl_ignores h.loc _) hp hq hp' hq'
    (cl_mean _) (cl_mean _)
  rw [hR _ _ (card_outFold p.1) (Finset.insert_subset hq' Finset.inter_subset_left), hR _ _ (card_outFold p.1) Finset.inter_subset_left,
    hR _ _ (card_outFold q.1) (Finset.insert_subset hp' Finset.inter_subset_right), hR _ _ (card_outFold q.1) Finset.inter_subset_right,
    Finset.card_insert_of_notMem fun h => hq (Finset.mem_inter.1 h).2, Finset.card_insert_of_notMem fun h => hp (Finset.mem_inter.1 h).1, c] at x
  linarith

/-- `L` increments at `m` are covered by the mean increment over the last `t ≤ b` steps. -/
theorem slope_le (h : RowFit loss P ν ((K - 1) * b)) (hR : IsCurve loss P ν ((K - 1) * b) R) (hK : 2 ≤ K) {t : ℕ} (ht : 1 ≤ t) (htb : t ≤ b) :
    ((K - 1) * b : ℕ) * (R ((K - 2) * b + 1) - R ((K - 2) * b)) ≤ ((K - 1) * b : ℕ) / t * (R ((K - 1) * b) - R ((K - 1) * b - t)) := by
  have hm : (K - 2) * b + b = (K - 1) * b := PriceOfTable.m0_add hK b
  have x := hR.chord h (Nat.mul_le_mul_right b (Nat.sub_le K 1)) (m := (K - 2) * b) (a := (K - 1) * b - t) (by omega) t (by omega)
  rw [show (K - 1) * b - t + t = (K - 1) * b by omega] at x
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  calc (((K - 1) * b : ℕ) : ℝ) * (R ((K - 2) * b + 1) - R ((K - 2) * b))
      = ((K - 1) * b : ℕ) / t * (t * (R ((K - 2) * b + 1) - R ((K - 2) * b))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left x (div_nonneg (Nat.cast_nonneg _) ht0.le)

end Curve

end Reciprocity
