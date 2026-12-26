import CVNet.AnyLearner.Interface
import CVNet.AnyLearner.QuadraticStability
/-! # The variance estimate with one point removed

`VhatDel x r` is `V̂` computed from the losses and from the deletion table of the models trained
without `r`, with all cells that involve `r` set to zero. It does not depend on `x r`. On the good event
`∑ r, (V̂ - V̂^{[r]})² ≤ C ℓ⁴ / n`. This is the only place where the second-order table is used. -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b)

/-- The held-out losses with `r` removed. -/
def lossDel (x : Pt K b → Z) (r p : Pt K b) : ℝ := if p = r then 0 else A.loss x p {r}

/-- The deletion table with `r` removed. -/
def tableDel (x : Pt K b → Z) (r p q : Pt K b) : ℝ :=
  if p.1 = q.1 ∨ p = r ∨ q = r then 0 else A.loss x p {r} - A.loss x p {q, r}

/-- `V̂` with `r` removed. -/
noncomputable def VhatDel (r : Pt K b) (x : Pt K b → Z) : ℝ :=
  withinForm (A.lossDel x r) + Qform (center (A.tableDel x r))

theorem Dhat_eq_withinForm (x : Pt K b → Z) : A.Dhat x = withinForm fun p => A.loss x p ∅ := rfl

theorem loss_update (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) (j : Pt K b) (z : Z) (hjp : j ≠ p)
    (h : j.1 = p.1 ∨ j ∈ B) : A.loss (Function.update x j z) p B = A.loss x p B := by
  unfold loss
  rw [A.phi_update x p.1 B j z h, Function.update_of_ne (Ne.symm hjp)]

theorem phi_insert_same (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (j : Pt K b) (h : j.1 = k) :
    A.φ x k (insert j B) = A.φ x k B := by
  refine A.reads k _ _ _ _ (fun q hq => ?_) fun _ _ _ => rfl
  rw [Finset.mem_insert]
  constructor
  · rintro (rfl | hqB)
    · exact absurd h hq
    · exact hqB
  · exact Or.inr

theorem loss_insert_same (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) (j : Pt K b) (h : j.1 = p.1) :
    A.loss x p (insert j B) = A.loss x p B := by
  unfold loss
  rw [A.phi_insert_same x p.1 B j h]

theorem lossDel_update (x : Pt K b → Z) (r p : Pt K b) (z : Z) :
    A.lossDel (Function.update x r z) r p = A.lossDel x r p := by
  unfold lossDel
  by_cases h : p = r
  · simp [h]
  · simp only [h, ite_false]
    exact A.loss_update x p {r} r z (Ne.symm h) (Or.inr (mem_singleton_self r))

theorem tableDel_update (x : Pt K b → Z) (r p q : Pt K b) (z : Z) :
    A.tableDel (Function.update x r z) r p q = A.tableDel x r p q := by
  unfold tableDel
  by_cases h : p.1 = q.1 ∨ p = r ∨ q = r
  · simp [h]
  · simp only [h, ite_false]
    push Not at h
    rw [A.loss_update x p {r} r z (Ne.symm h.2.1) (Or.inr (mem_singleton_self r)),
      A.loss_update x p {q, r} r z (Ne.symm h.2.1) (Or.inr (by simp))]

theorem VhatDel_update (r : Pt K b) (x : Pt K b → Z) (z : Z) :
    A.VhatDel r (Function.update x r z) = A.VhatDel r x := by
  have h1 : A.lossDel (Function.update x r z) r = A.lossDel x r := funext fun p => A.lossDel_update x r p z
  have h2 : A.tableDel (Function.update x r z) r = A.tableDel x r :=
    funext fun p => funext fun q => A.tableDel_update x r p q z
  unfold VhatDel
  rw [h1, h2]

/-! ### Linear combinations of the changes -/

theorem sum_lossDel (x : Pt K b → Z) (c : Pt K b → ℝ) (p : Pt K b) :
    ∑ r, c r * (A.loss x p ∅ - A.lossDel x r p) = c p * A.loss x p ∅
      + ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ p.1), c r * (A.loss x p ∅ - A.loss x p {r}) := by
  rw [← Finset.add_sum_erase _ _ (mem_univ p)]
  congr 1
  · simp [lossDel]
  · symm
    refine Finset.sum_subset_zero_on_sdiff (fun r hr => ?_) (fun r hr => ?_) fun r hr => ?_
    · simp only [mem_filter, mem_univ, true_and] at hr
      simp only [mem_erase, mem_univ, and_true]
      rintro rfl; exact hr rfl
    · simp only [mem_sdiff, mem_erase, mem_univ, and_true, mem_filter, true_and, not_not] at hr
      have h1 : A.loss x p {r} = A.loss x p ∅ := A.loss_insert_same x p ∅ r hr.2
      simp [lossDel, Ne.symm hr.1, h1]
    · simp only [mem_filter, mem_univ, true_and] at hr
      have h1 : ¬ p = r := fun h => hr (h ▸ rfl)
      simp [lossDel, h1]

theorem sum_tableDel (x : Pt K b → Z) (c : Pt K b → ℝ) {p q : Pt K b} (h : p.1 ≠ q.1) :
    ∑ r, c r * (A.delTable x p q - A.tableDel x r p q) = (c p + c q) * A.delTable x p q
      + ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ p.1 ∧ r ≠ q), c r * A.del2 x p q r := by
  have hpq : p ≠ q := fun e => h (congrArg Prod.fst e)
  rw [← Finset.add_sum_erase _ _ (mem_univ p), ← Finset.add_sum_erase (univ.erase p) _
    (Finset.mem_erase.mpr ⟨hpq.symm, mem_univ q⟩), ← add_assoc]
  congr 1
  · simp [tableDel]; ring
  · symm
    refine Finset.sum_subset_zero_on_sdiff (fun r hr => ?_) (fun r hr => ?_) fun r hr => ?_
    · simp only [mem_filter, mem_univ, true_and] at hr
      simp only [mem_erase, mem_univ, and_true]
      exact ⟨hr.2, fun e => hr.1 (e ▸ rfl)⟩
    · simp only [mem_sdiff, mem_erase, mem_univ, and_true, mem_filter, true_and, not_and, not_not] at hr
      have h0 : r.1 = p.1 := by
        by_contra hne
        exact hr.1.1 (hr.2 hne)
      have h1 : A.loss x p {r} = A.loss x p ∅ := A.loss_insert_same x p ∅ r h0
      have h2 : A.loss x p {q, r} = A.loss x p {q} := by
        rw [Finset.pair_comm]; exact A.loss_insert_same x p {q} r h0
      have h3 : ¬ (p.1 = q.1 ∨ p = r ∨ q = r) := by
        push Not; exact ⟨h, Ne.symm hr.1.2, Ne.symm hr.1.1⟩
      rw [tableDel, ite_eq_right h3, delTable, ite_eq_right h, h1, h2, sub_self, mul_zero]
    · simp only [mem_filter, mem_univ, true_and] at hr
      have h3 : ¬ (p.1 = q.1 ∨ p = r ∨ q = r) := by
        push Not; exact ⟨h, fun e => hr.1 (e ▸ rfl), Ne.symm hr.2⟩
      rw [tableDel, ite_eq_right h3, delTable, ite_eq_right h, del2, Finset.pair_comm q r]
      ring

theorem tableDel_same (x : Pt K b → Z) (r : Pt K b) {p q : Pt K b} (h : p.1 = q.1) :
    A.tableDel x r p q = 0 := by simp [tableDel, h]

theorem delTable_same (x : Pt K b → Z) {p q : Pt K b} (h : p.1 = q.1) : A.delTable x p q = 0 := by
  simp [delTable, h]

end CVArray

namespace CVArray.DeletionTables
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ)
include T

theorem size_pos (hK : 2 ≤ K) (hb : 2 ≤ b) : (0 : ℝ) < (K : ℝ) * b := by
  linarith [four_le_size hK hb]

/-- Each cell of the deletion table on the good event. -/
theorem delTable_sq_le (hK : 2 ≤ K) (hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.good) (p q : Pt K b) :
    A.delTable x p q ^ 2 ≤ ℓ ^ 2 / ((K : ℝ) * b) := by
  have hn := T.size_pos hK hb
  by_cases h : p.1 = q.1
  · rw [A.delTable_same x h, zero_pow two_ne_zero]; positivity
  · have h1 := T.entry x hx p q ∅ h (by simp)
    have e : A.delTable x p q = A.loss x p ∅ - A.loss x p (insert q ∅) := by
      simp [CVArray.delTable, h]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, div_pow, Real.sq_sqrt hn.le] at h2
    rw [e]; exact h2

theorem sum_delTable_sq_le (hK : 2 ≤ K) (hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.good) :
    ∑ s : Pt K b × Pt K b, A.delTable x s.1 s.2 ^ 2 ≤ ℓ ^ 2 * ((K : ℝ) * b) := by
  have hn := T.size_pos hK hb
  refine (Finset.sum_le_sum fun s _ => T.delTable_sq_le hK hb hx s.1 s.2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
  simp only [Pt, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp

theorem loss_comb_le (_hK : 2 ≤ K) {x : Pt K b → Z} (hx : x ∈ T.good) (c : Pt K b → ℝ) :
    ∑ p, (∑ r, c r * (A.loss x p ∅ - A.lossDel x r p)) ^ 2 ≤ (2 * A₀ ^ 2 + 2 * K * ℓ ^ 2) * ∑ r, c r ^ 2 := by
  have h1 : ∀ p, (∑ r, c r * (A.loss x p ∅ - A.lossDel x r p)) ^ 2 ≤ 2 * A₀ ^ 2 * c p ^ 2
      + 2 * (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ p.1), c r * (A.loss x p ∅ - A.loss x p {r})) ^ 2 := by
    intro p
    rw [A.sum_lossDel x c p]
    have h2 : A.loss x p ∅ ^ 2 ≤ A₀ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (T.abs_loss_le x p ∅) 2
    have h3 : (c p * A.loss x p ∅) ^ 2 ≤ A₀ ^ 2 * c p ^ 2 := by
      rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    set u := c p * A.loss x p ∅
    set v := ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ p.1), c r * (A.loss x p ∅ - A.loss x p {r})
    nlinarith [sq_nonneg (u - v)]
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h4 : ∑ p : Pt K b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ p.1),
      c r * (A.loss x p ∅ - A.loss x p {r})) ^ 2 ≤ K * (ℓ ^ 2 * ∑ r, c r ^ 2) := by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _k : Fin K, ℓ ^ 2 * ∑ r, c r ^ 2 := by
          refine Finset.sum_le_sum fun k _ => (T.first x hx k c).trans ?_
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by simp
  nlinarith [h4]

theorem table_comb_le (hK : 2 ≤ K) (hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.good) (c : Pt K b → ℝ) :
    ∑ s : Pt K b × Pt K b, (∑ r, c r * (A.delTable x s.1 s.2 - A.tableDel x r s.1 s.2)) ^ 2
      ≤ (6 * ℓ ^ 2 + 3 * K * ℓ ^ 2) * ∑ r, c r ^ 2 := by
  have hn := T.size_pos hK hb
  let R : Pt K b → Pt K b → ℝ := fun p q =>
    ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ p.1 ∧ r ≠ q), c r * A.del2 x p q r
  have h1 : ∀ p q, (∑ r, c r * (A.delTable x p q - A.tableDel x r p q)) ^ 2
      ≤ 3 * (ℓ ^ 2 / ((K : ℝ) * b)) * c p ^ 2 + 3 * (ℓ ^ 2 / ((K : ℝ) * b)) * c q ^ 2
        + 3 * (if q.1 ≠ p.1 then R p q ^ 2 else 0) := by
    intro p q
    have hq : 0 ≤ ℓ ^ 2 / ((K : ℝ) * b) := by positivity
    by_cases h : p.1 = q.1
    · have e : ∑ r, c r * (A.delTable x p q - A.tableDel x r p q) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [A.delTable_same x h, A.tableDel_same x r h, sub_self, mul_zero]
      rw [e, zero_pow two_ne_zero, ite_eq_right (not_not.mpr h.symm)]
      positivity
    · rw [A.sum_tableDel x c h, ite_eq_left (Ne.symm h)]
      have h2 := T.delTable_sq_le hK hb hx p q
      have h3 : (c p * A.delTable x p q) ^ 2 ≤ ℓ ^ 2 / ((K : ℝ) * b) * c p ^ 2 := by
        rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      have h4 : (c q * A.delTable x p q) ^ 2 ≤ ℓ ^ 2 / ((K : ℝ) * b) * c q ^ 2 := by
        rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      change ((c p + c q) * A.delTable x p q + R p q) ^ 2 ≤ _
      rw [add_mul]
      set u := c p * A.delTable x p q
      set v := c q * A.delTable x p q
      nlinarith [sq_nonneg (u - v), sq_nonneg (u - R p q), sq_nonneg (v - R p q)]
  rw [Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b)]
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h1 p q).trans ?_
  have hcard : ((univ : Finset (Pt K b)).card : ℝ) = (K : ℝ) * b := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have e1 : ∑ p : Pt K b, ∑ _q : Pt K b, 3 * (ℓ ^ 2 / ((K : ℝ) * b)) * c p ^ 2 = 3 * ℓ ^ 2 * ∑ r, c r ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, hcard]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by field_simp
  have e2 : ∑ _p : Pt K b, ∑ q : Pt K b, 3 * (ℓ ^ 2 / ((K : ℝ) * b)) * c q ^ 2 = 3 * ℓ ^ 2 * ∑ r, c r ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
    field_simp
  have e3 : ∑ p : Pt K b, ∑ q : Pt K b, 3 * (if q.1 ≠ p.1 then R p q ^ 2 else 0)
      ≤ 3 * (K * (ℓ ^ 2 * ∑ r, c r ^ 2)) := by
    simp only [← Finset.mul_sum, ← Finset.sum_filter]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _k : Fin K, ℓ ^ 2 * ∑ r, c r ^ 2 := by
          refine Finset.sum_le_sum fun k _ => (T.second x hx k c).trans ?_
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by simp
  simp only [Finset.sum_add_distrib]
  rw [e1, e2]
  linarith [e3]

/-- **Stability of the variance estimate on the good event**, separately for its two parts. -/
theorem stable_parts (hK : 2 ≤ K) (hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.good) :
    ∑ r, (A.Dhat x - withinForm (A.lossDel x r)) ^ 2
        ≤ 4 * (2 * A₀ ^ 2 + 2 * K * ℓ ^ 2) * (6 * A₀ ^ 2 + 3 * (2 * A₀ ^ 2 + 2 * K * ℓ ^ 2)) / ((K : ℝ) * b) ∧
    ∑ r, (Qform (center (A.delTable x)) - Qform (center (A.tableDel x r))) ^ 2
        ≤ 16 * (6 * ℓ ^ 2 + 3 * K * ℓ ^ 2) * (6 * ℓ ^ 2 + 3 * (6 * ℓ ^ 2 + 3 * K * ℓ ^ 2)) / ((K : ℝ) * b) := by
  have hn := T.size_pos hK hb
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hcard : (Fintype.card (Pt K b) : ℝ) = (K : ℝ) * b := by simp [Pt, Fintype.card_prod]
  set n : ℝ := (K : ℝ) * b with hnd
  constructor
  · set U : ℝ := 2 * A₀ ^ 2 + 2 * K * ℓ ^ 2 with hU
    have hU0 : 0 ≤ U := by positivity
    have h := form_stability foldCenter foldCenter zero_le_one (foldCenter_sq_le hb) (foldCenter_sq_le hb)
      (fun p => A.loss x p ∅) (A.lossDel x) hU0 (T.loss_comb_le hK hx)
    have hs : ∑ p : Pt K b, A.loss x p ∅ ^ 2 ≤ n * A₀ ^ 2 := by
      calc _ ≤ ∑ _p : Pt K b, A₀ ^ 2 := Finset.sum_le_sum fun p _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (T.abs_loss_le x p ∅) 2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hd : (0 : ℝ) < ((b : ℝ) - 1) * K := by nlinarith
    have hd2 : n ≤ 2 * (((b : ℝ) - 1) * K) := by rw [hnd]; nlinarith
    simp only [A.Dhat_eq_withinForm, withinForm_eq, ← sub_div, div_pow]
    rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) hn]
    rw [one_pow, one_mul, hcard] at h
    have h1 : ∑ r, (∑ p, foldCenter (fun p => A.loss x p ∅) p * foldCenter (fun p => A.loss x p ∅) p
        - ∑ p, foldCenter (A.lossDel x r) p * foldCenter (A.lossDel x r) p) ^ 2 ≤ U * (n * (6 * A₀ ^ 2 + 3 * U)) := by
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hU0)
      nlinarith
    have h2 : n ^ 2 ≤ 4 * (((b : ℝ) - 1) * K) ^ 2 := by nlinarith
    calc _ ≤ U * (n * (6 * A₀ ^ 2 + 3 * U)) * n := mul_le_mul_of_nonneg_right h1 hn.le
      _ = U * (6 * A₀ ^ 2 + 3 * U) * n ^ 2 := by ring
      _ ≤ U * (6 * A₀ ^ 2 + 3 * U) * (4 * (((b : ℝ) - 1) * K) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  · set U : ℝ := 6 * ℓ ^ 2 + 3 * K * ℓ ^ 2 with hU
    have hU0 : 0 ≤ U := by positivity
    have h := form_stability tableCenter tableCenterT (by norm_num : (0 : ℝ) ≤ 4) (tableCenter_sq_le hb)
      (tableCenterT_sq_le hb) (fun s => A.delTable x s.1 s.2) (fun r s => A.tableDel x r s.1 s.2) hU0
      (T.table_comb_le hK hb hx)
    have hs := T.sum_delTable_sq_le hK hb hx
    simp only [Qform_center_eq, ← sub_div, div_pow]
    rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) hn, ← hnd]
    rw [hcard] at h
    have h1 : ∑ r, (∑ s, tableCenter (fun s => A.delTable x s.1 s.2) s * tableCenterT (fun s => A.delTable x s.1 s.2) s
        - ∑ s, tableCenter (fun s => A.tableDel x r s.1 s.2) s * tableCenterT (fun s => A.tableDel x r s.1 s.2) s) ^ 2
        ≤ 4 ^ 2 * U * (n * (6 * ℓ ^ 2 + 3 * U)) := by
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      nlinarith
    calc _ ≤ 4 ^ 2 * U * (n * (6 * ℓ ^ 2 + 3 * U)) * n := mul_le_mul_of_nonneg_right h1 hn.le
      _ = _ := by ring

end CVArray.DeletionTables

end CVNet
