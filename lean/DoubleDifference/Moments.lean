import DoubleDifference.Table
/-! # Readings from the mean products of the centred losses

`J r i` is a loss minus the risk of the same model. Only its mean products enter: a row with itself in one round and in two rounds, two rows in one
round and in two rounds. The risks of the models cancel in every reading. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (svar svar_shift svar_mean)

namespace DoubleDifference

section Products
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K R a n : ℕ} {f : Fin R → Fin n → Fin K}

/-- The mean products of the centred losses of repeated cross-validation with the folds `f`. -/
structure Products (μ : Measure Ω) (f : Fin R → Fin n → Fin K) (J : Fin R → Fin n → Ω → ℝ) (X Y γ γ₂ : ℝ) : Prop where
  memLp : ∀ r i, MemLp (J r i) 2 μ
  zero : ∀ r i, ∫ ω, J r i ω ∂μ = 0
  own : ∀ r i, ∫ ω, J r i ω * J r i ω ∂μ = X
  row : ∀ r s i, r ≠ s → ∫ ω, J r i ω * J s i ω ∂μ = Y
  same : ∀ r i j, i ≠ j → ∫ ω, J r i ω * J r j ω ∂μ = γ₂ * apart f i j r
  cross : ∀ r s i j, r ≠ s → i ≠ j → ∫ ω, J r i ω * J s j ω ∂μ = γ * (apart f i j r * apart f i j s)

variable {J : Fin R → Fin n → Ω → ℝ} {X Y γ γ₂ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- The sum of the mean products over all pairs of rows. -/
lemma Products.sum_rows (h : Products μ f J X Y γ γ₂) (hf : Balanced f a) (hR : 2 ≤ R) (r s : Fin R) :
    ∑ i, ∑ j, ∫ ω, J r i ω * J s j ω ∂μ = if r = s then (K : ℝ) * (K * a) * (X + ((K - 1) * (K * a) : ℕ) * γ₂)
      else (K : ℝ) * (K * a) * (Y + ((K - 1) * (K * a) - (K * a - a) : ℕ) * γ) := by
  have cι : (n : ℝ) = (K : ℝ) * (K * a) := by
    have := hf.card_rows hR
    rw [Fintype.card_fin] at this
    rw [this]; push_cast; ring
  have a0 : ∀ r (i : Fin n), apart f i i r = 0 := fun r i => by unfold apart; rw [ite_eq_left rfl]
  have s1 : ∀ r (i : Fin n), ∑ j, apart f i j r = (((K - 1) * (K * a) : ℕ) : ℝ) := fun r i => by
    rw [← hf.tr_card hR r (f r i)]
    unfold tr apart
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun j _ => by
      by_cases e : f r i = f r j
      · rw [ite_eq_left e, ite_eq_right (not_not.2 e.symm)]
      · rw [ite_eq_right e, ite_eq_left (Ne.symm e)]
  have s2 : ∀ r s (i : Fin n), r ≠ s → ∑ j, apart f i j r * apart f i j s = (((K - 1) * (K * a) - (K * a - a) : ℕ) : ℝ) := fun r s i hrs => by
    rw [← hf.shared hR hrs (f r i) (f s i)]
    have e : tr f r (f r i) ∩ tr f s (f s i) = univ.filter fun j => f r j ≠ f r i ∧ f s j ≠ f s i := by
      ext j; simp only [Finset.mem_inter, mem_tr, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold apart
    by_cases e1 : f r i = f r j
    · rw [ite_eq_left e1, zero_mul, ite_eq_right fun h => h.1 e1.symm]
    · by_cases e2 : f s i = f s j
      · rw [ite_eq_left e2, mul_zero, ite_eq_right fun h => h.2 e2.symm]
      · rw [ite_eq_right e1, ite_eq_right e2, one_mul, ite_eq_left ⟨Ne.symm e1, Ne.symm e2⟩]
  split_ifs with hrs
  · subst hrs
    have e : ∀ i j, ∫ ω, J r i ω * J r j ω ∂μ = (if i = j then X else 0) + γ₂ * apart f i j r := fun i j => by
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, h.own, a0, mul_zero, add_zero]
      · rw [ite_eq_right hij, h.same r i j hij, zero_add]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, s1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, cι]
    ring
  · have e : ∀ i j, ∫ ω, J r i ω * J s j ω ∂μ = (if i = j then Y else 0) + γ * (apart f i j r * apart f i j s) := fun i j => by
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, h.row r s i hrs, a0, zero_mul, mul_zero, add_zero]
      · rw [ite_eq_right hij, h.cross r s i j hrs hij, zero_add]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, s2 r s _ hrs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, cι]
    ring

/-- The variance of the mean of all centred losses. -/
theorem Products.var (h : Products μ f J X Y γ γ₂) (hf : Balanced f a) (hR : 2 ≤ R) (hK : 1 ≤ K) (ha : 1 ≤ a) :
    Var[fun ω => √((K : ℝ) * (K * a)) * ((∑ r, ∑ i, J r i ω) / (R * (K * (K * a)))); μ]
      = (X + ((K - 1) * (K * a) : ℕ) * γ₂) / R + (1 - 1 / R) * (Y + ((K - 1) * (K * a) - (K * a - a) : ℕ) * γ) := by
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have hn : (0 : ℝ) < K * (K * a) := by
    have : 0 < K * (K * a) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    exact_mod_cast this
  have h2s : ∀ r ∈ (univ : Finset (Fin R)), MemLp (fun ω => ∑ i, J r i ω) 2 μ := fun r _ => memLp_finsetSum _ fun i _ => h.memLp r i
  have m2 := memLp_finsetSum _ h2s
  have e : (fun ω => √((K : ℝ) * (K * a)) * ((∑ r, ∑ i, J r i ω) / (R * (K * (K * a)))))
      = fun ω => √((K : ℝ) * (K * a)) / (R * (K * (K * a))) * ∑ r, ∑ i, J r i ω := by funext ω; ring
  have z : ∫ ω, ∑ r, ∑ i, J r i ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun r hr => (h2s r hr).integrable one_le_two]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [integral_finsetSum _ fun i _ => (h.memLp r i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => h.zero r i
  rw [e, variance_of_integral_eq_zero (m2.aestronglyMeasurable.aemeasurable.const_mul _) (by rw [integral_const_mul, z, mul_zero])]
  simp only [mul_pow]
  rw [integral_const_mul]
  simp only [sq (∑ r, ∑ i, J r i _)]
  rw [Ladder.integral_sum_mul_sum univ univ h2s h2s]
  have e3 : ∀ r s : Fin R, ∫ ω, (∑ i, J r i ω) * (∑ j, J s j ω) ∂μ = ∑ i, ∑ j, ∫ ω, J r i ω * J s j ω ∂μ := fun r s =>
    Ladder.integral_sum_mul_sum univ univ (fun i _ => h.memLp r i) fun j _ => h.memLp s j
  simp only [e3, h.sum_rows hf hR]
  have e4 : ∀ X Y : ℝ, ∑ r : Fin R, ∑ s : Fin R, (if r = s then X else Y) = R * X + R * (R - 1) * Y := fun X Y => by
    have : ∀ r s : Fin R, (if r = s then X else Y) = Y + if r = s then X - Y else 0 := fun r s => by split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [e4, div_pow, Real.sq_sqrt hn.le]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = K * (K * a) := ⟨_, rfl⟩
  rw [← hN] at hn ⊢
  have hN0 : N ≠ 0 := hn.ne'
  field_simp

omit [IsProbabilityMeasure μ] in
/-- The mean products of the differences of two rounds. -/
lemma Products.diff (h : Products μ f J X Y γ γ₂) {r s : Fin R} (hrs : r ≠ s) (i j : Fin n) :
    Integrable (fun ω => (J r i ω - J s i ω) * (J r j ω - J s j ω)) μ ∧
    (i = j → ∫ ω, (J r i ω - J s i ω) * (J r j ω - J s j ω) ∂μ = 2 * (X - Y)) ∧
    (i ≠ j → ∫ ω, (J r i ω - J s i ω) * (J r j ω - J s j ω) ∂μ
      = 0 + γ₂ * (apart f i j r + apart f i j s) - 2 * γ * (apart f i j r * apart f i j s)) := by
  have i1 := fun r s => Ladder.int_mul (h.memLp r i) (h.memLp s j)
  have e : ∀ ω, (J r i ω - J s i ω) * (J r j ω - J s j ω)
      = J r i ω * J r j ω - J r i ω * J s j ω - J s i ω * J r j ω + J s i ω * J s j ω := fun ω => by ring
  refine ⟨Ladder.int_mul ((h.memLp r i).sub (h.memLp s i)) ((h.memLp r j).sub (h.memLp s j)), fun hij => ?_, fun hij => ?_⟩
  · subst hij
    simp only [e]
    rw [Ladder.integral_comb4 (i1 r r) (i1 r s) (i1 s r) (i1 s s), h.own, h.own, h.row r s i hrs, h.row s r i hrs.symm]; ring
  · simp only [e]
    rw [Ladder.integral_comb4 (i1 r r) (i1 r s) (i1 s r) (i1 s s), h.same r i j hij, h.same s i j hij, h.cross r s i j hrs hij,
      h.cross s r i j hrs.symm hij]; ring

variable {e : Fin R → Fin n → Ω → ℝ} {ρ : Fin R → Fin K → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The average within-fold sample variance of the losses. -/
theorem Products.dhat (h : Products μ f J X Y γ γ₂) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hf : Balanced f a) (hR : 2 ≤ R) (hK : 1 ≤ K)
    (ha : 2 ≤ a) : Integrable (fun ω => (∑ r, ∑ k, svar (te f r k) fun p => e r p ω) / (R * K)) μ ∧
    ∫ ω, (∑ r, ∑ k, svar (te f r k) fun p => e r p ω) / (R * K) ∂μ = X := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have c2 : ∀ r k, 2 ≤ (te f r k).card := fun r k => by rw [hf.te_card hR]; exact ha.trans (Nat.le_mul_of_pos_left a (by omega))
  have q := fun (r : Fin R) (k : Fin K) => svar_mean (μ := μ) (B := te f r k) (c2 r k) (D := J r) (fun p _ => h.memLp r p) (V := X)
    (fun p _ => by simp only [sq]; exact h.own r p)
    fun p hp p' hp' hpp => by rw [h.same r p p' hpp, apart, ite_eq_left ((mem_te.1 hp).trans (mem_te.1 hp').symm), mul_zero]
  have e1 : ∀ r k ω, svar (te f r k) (fun p => e r p ω) = svar (te f r k) fun p => J r p ω := fun r k ω =>
    svar_shift (one_le_two.trans (c2 r k)) (ρ r k ω) fun p hp => by rw [he, mem_te.1 hp]
  simp only [e1]
  have i1 : ∀ r ∈ (univ : Finset (Fin R)), Integrable (fun ω => ∑ k, svar (te f r k) fun p => J r p ω) μ := fun r _ =>
    integrable_finsetSum _ fun k _ => (q r k).1
  refine ⟨(integrable_finsetSum _ i1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ i1, Finset.sum_congr rfl fun r _ => by
    rw [integral_finsetSum _ fun k _ => (q r k).1, Finset.sum_congr rfl fun k _ => (q r k).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul], Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

omit [IsProbabilityMeasure μ] in
/-- An average over ordered pairs of different rounds. -/
lemma rounds_avg {W : Fin R → Fin R → Ω → ℝ} {g : ℝ} (hR : 2 ≤ R) (w : ∀ r s, r ≠ s → Integrable (W r s) μ ∧ ∫ ω, W r s ω ∂μ = g) :
    Integrable (fun ω => (∑ r, ∑ s with s ≠ r, W r s ω) / (R * (R - 1))) μ ∧ ∫ ω, (∑ r, ∑ s with s ≠ r, W r s ω) / (R * (R - 1)) ∂μ = g := by
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  have hR1 : (R : ℝ) - 1 ≠ 0 := by linarith
  have i2 : ∀ r ∈ (univ : Finset (Fin R)), Integrable (fun ω => ∑ s with s ≠ r, W r s ω) μ :=
    fun r _ => integrable_finsetSum _ fun s hs => (w r s (Ne.symm (Finset.mem_filter.1 hs).2)).1
  have cR : ∀ r : Fin R, ((univ.filter fun s => s ≠ r).card : ℝ) = R - 1 := fun r => by
    rw [Finset.filter_ne' univ r, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨(integrable_finsetSum _ i2).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ i2, Finset.sum_congr rfl fun r _ => by
    rw [integral_finsetSum _ fun s hs => (w r s (Ne.symm (Finset.mem_filter.1 hs).2)).1,
      Finset.sum_congr rfl fun s hs => (w r s (Ne.symm (Finset.mem_filter.1 hs).2)).2, Finset.sum_const, nsmul_eq_mul, cR]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

omit [IsProbabilityMeasure μ] in
/-- Half the mean square within the cells for two rounds. -/
theorem Products.cells (h : Products μ f J X Y γ γ₂) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hf : Balanced f a) (ha : 2 ≤ a) (hK : 1 ≤ K)
    {r s : Fin R} (hrs : r ≠ s) : Integrable (fun ω => (∑ k, ∑ l, svar (cell f r s k l) (fun p => e r p ω - e s p ω) / 2) / K ^ 2) μ ∧
    ∫ ω, (∑ k, ∑ l, svar (cell f r s k l) (fun p => e r p ω - e s p ω) / 2) / K ^ 2 ∂μ = X - Y := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have q := fun (k l : Fin K) => svar_mean (μ := μ) (B := cell f r s k l) (by rw [hf r s hrs]; exact ha) (D := fun p ω => J r p ω - J s p ω)
    (fun p _ => (h.memLp r p).sub (h.memLp s p)) (V := 2 * (X - Y)) (fun p _ => by simp only [sq]; exact (h.diff hrs p p).2.1 rfl)
    fun p hp p' hp' hpp => by
      have a1 : apart f p p' r = 0 := ite_eq_left ((mem_cell.1 hp).1.trans (mem_cell.1 hp').1.symm)
      have a2 : apart f p p' s = 0 := ite_eq_left ((mem_cell.1 hp).2.trans (mem_cell.1 hp').2.symm)
      rw [(h.diff hrs p p').2.2 hpp, a1, a2]; ring
  have e1 : ∀ k l ω, svar (cell f r s k l) (fun p => e r p ω - e s p ω) = svar (cell f r s k l) fun p => J r p ω - J s p ω := fun k l ω =>
    svar_shift (by rw [hf r s hrs]; omega) (ρ r k ω - ρ s l ω) fun p hp => by rw [he, he, (mem_cell.1 hp).1, (mem_cell.1 hp).2]; ring
  simp only [e1]
  have i0 : ∀ k ∈ (univ : Finset (Fin K)), Integrable (fun ω => ∑ l, svar (cell f r s k l) (fun p => J r p ω - J s p ω) / 2) μ :=
    fun k _ => integrable_finsetSum _ fun l _ => (q k l).1.div_const _
  refine ⟨(integrable_finsetSum _ i0).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ i0, Finset.sum_congr rfl fun k _ => by
    rw [integral_finsetSum _ fun l _ => (q k l).1.div_const _, Finset.sum_congr rfl fun l _ => by rw [integral_div, (q k l).2]]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

omit [IsProbabilityMeasure μ] in
/-- The mean square within the cells minus the mean square of the interaction for two rounds. -/
theorem Products.table (h : Products μ f J X Y γ γ₂) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hf : Balanced f a) (hK : 2 ≤ K) (ha : 2 ≤ a)
    {r s : Fin R} (hrs : r ≠ s) {c : Ω → Fin K → Fin K → ℝ} (hc : ∀ ω k l, c ω k l = (∑ i with f r i = k ∧ f s i = l, (e r i ω - e s i ω)) / a)
    {W : Ω → ℝ} (hW : ∀ ω, W ω = ((K : ℝ) - 1) ^ 2
      * ((∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e r i ω - e s i ω - c ω k l) ^ 2) / (a - 1) / 2) / K ^ 2
        - a * (∑ k, ∑ l, (c ω k l - (∑ l', c ω k l') / K - (∑ k', c ω k' l) / K + (∑ k', ∑ l', c ω k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2)) :
    Integrable W μ ∧ ∫ ω, W ω ∂μ = ((K - 1) * (K * a) - (K * a - a) : ℕ) * γ := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hc2 : ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a := hf r s hrs
  let c' : Ω → Fin K → Fin K → ℝ := fun ω k l => (∑ i with f r i = k ∧ f s i = l, (J r i ω - J s i ω)) / a
  have t := fun ω => table_shift hK0 ha0 hc2 (d := fun i => e r i ω - e s i ω) (D := fun i => J r i ω - J s i ω) (fun k => ρ r k ω)
    (fun l => -ρ s l ω) (fun i => by rw [he, he]; ring) (hc ω) (c' := c' ω) fun k l => rfl
  refine table_mean_of hK ha hc2 (d := fun i ω => J r i ω - J s i ω) (A := 0) (B := γ₂) (γ := γ)
    (fun i j hij => ⟨(h.diff hrs i j).1, (h.diff hrs i j).2.2 hij⟩) (c := c') (fun ω k l => rfl) fun ω => ?_
  rw [hW]
  simp only [(t ω).1, (t ω).2]

omit [IsProbabilityMeasure μ] in
/-- The part of one round that lies between different folds. -/
lemma Products.cross_sum (h : Products μ f J X Y γ γ₂) (hf : Balanced f a) (hR : 2 ≤ R) (r : Fin R) :
    ∑ i, ∑ j with f r j ≠ f r i, ∫ ω, J r i ω * J r j ω ∂μ = n * (((K - 1) * (K * a) : ℕ) * γ₂) := by
  have e : ∀ i, ∑ j with f r j ≠ f r i, ∫ ω, J r i ω * J r j ω ∂μ = ((K - 1) * (K * a) : ℕ) * γ₂ := fun i => by
    rw [Finset.sum_congr rfl fun j hj => show _ = γ₂ by
      have hj' : f r j ≠ f r i := (Finset.mem_filter.1 hj).2
      rw [h.same r i j fun e => hj' (e ▸ rfl), apart, ite_eq_right (Ne.symm hj'), mul_one], Finset.sum_const, nsmul_eq_mul]
    congr 2
    exact hf.tr_card hR r (f r i)
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [MeasurableSpace Ω] in
lemma svar_te (hf : Balanced f a) (hR : 2 ≤ R) (r : Fin R) (k : Fin K) (d : Fin n → ℝ) :
    svar (te f r k) d = (∑ i with f r i = k, (d i - (∑ j with f r j = k, d j) / (K * a : ℕ)) ^ 2) / ((K * a : ℕ) - 1) := by
  have := hf.te_card hR r k
  unfold svar
  rw [this]
  unfold te
  rfl

omit [MeasurableSpace Ω] in
lemma svar_cell (hf : Balanced f a) {r s : Fin R} (hrs : r ≠ s) (k l : Fin K) (d : Fin n → ℝ) :
    svar (cell f r s k l) d = (∑ i with f r i = k ∧ f s i = l, (d i - (∑ j with f r j = k ∧ f s j = l, d j) / a) ^ 2) / (a - 1) := by
  have := hf r s hrs k l
  unfold svar
  rw [this]
  unfold cell
  rfl

omit [IsProbabilityMeasure μ] in
/-- The usual variance estimate in plain form. -/
lemma Products.dhat_total (h : Products μ f J X Y γ γ₂) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hf : Balanced f a) (hR : 2 ≤ R)
    (hK : 1 ≤ K) (ha : 2 ≤ a) {Dhat : Ω → ℝ}
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e r i ω - (∑ j with f r j = k, e r j ω) / (K * a : ℕ)) ^ 2) / ((K * a : ℕ) - 1))
      / (R * K)) : Integrable Dhat μ ∧ ∫ ω, Dhat ω ∂μ = X := by
  have eD : Dhat = fun ω => (∑ r, ∑ k, svar (te f r k) fun p => e r p ω) / (R * K) := funext fun ω => by
    rw [hDhat]
    refine congrArg (· / ((R : ℝ) * K)) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_)
    exact (svar_te hf hR r k fun p => e r p ω).symm
  rw [eD]
  exact h.dhat he hf hR hK ha

omit [IsProbabilityMeasure μ] in
/-- Half the mean square within the cells in plain form, averaged over the pairs of rounds. -/
lemma Products.ghat_total (h : Products μ f J X Y γ γ₂) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hf : Balanced f a) (hR : 2 ≤ R)
    (hK : 1 ≤ K) (ha : 2 ≤ a) {c : Ω → Fin R → Fin R → Fin K → Fin K → ℝ}
    (hc : ∀ ω r s k l, c ω r s k l = (∑ i with f r i = k ∧ f s i = l, (e r i ω - e s i ω)) / a) {Ghat : Ω → ℝ}
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e r i ω - e s i ω - c ω r s k l) ^ 2) / (a - 1) / 2)
      / (R * (R - 1) * K ^ 2)) : Integrable Ghat μ ∧ ∫ ω, Ghat ω ∂μ = X - Y := by
  have t : ∀ ω r s k l, s ≠ r → (∑ i with f r i = k ∧ f s i = l, (e r i ω - e s i ω - c ω r s k l) ^ 2) / (a - 1)
      = svar (cell f r s k l) fun p => e r p ω - e s p ω := fun ω r s k l hs => by
    rw [hc]
    exact (svar_cell hf (Ne.symm hs) k l fun p => e r p ω - e s p ω).symm
  have eG : Ghat = fun ω => (∑ r, ∑ s with s ≠ r, (∑ k, ∑ l, svar (cell f r s k l) (fun p => e r p ω - e s p ω) / 2) / K ^ 2) / (R * (R - 1)) :=
    funext fun ω => by
      have t1 : ∀ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e r i ω - e s i ω - c ω r s k l) ^ 2) / (a - 1) / 2
          = ∑ s with s ≠ r, ∑ k, ∑ l, svar (cell f r s k l) (fun p => e r p ω - e s p ω) / 2 := fun r =>
        Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
          rw [t ω r s k l (Finset.mem_filter.1 hs).2]
      rw [hGhat, Finset.sum_congr rfl fun r _ => t1 r, mul_comm ((R : ℝ) * (R - 1)) (K ^ 2 : ℝ), ← div_div, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun r _ => Finset.sum_div _ _ _
  rw [eG]
  exact rounds_avg (W := fun r s ω => (∑ k, ∑ l, svar (cell f r s k l) (fun p => e r p ω - e s p ω) / 2) / K ^ 2) hR
    fun r s hrs => h.cells he hf ha hK hrs

omit [IsProbabilityMeasure μ] in
/-- The two-way tables in plain form, averaged over the pairs of rounds. -/
lemma Products.table_total (h : Products μ f J X Y γ γ₂) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hf : Balanced f a) (hK : 2 ≤ K)
    (hR : 2 ≤ R) (ha : 2 ≤ a) {c : Ω → Fin R → Fin R → Fin K → Fin K → ℝ}
    (hc : ∀ ω r s k l, c ω r s k l = (∑ i with f r i = k ∧ f s i = l, (e r i ω - e s i ω)) / a) {Ghat Hhat : Ω → ℝ}
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e r i ω - e s i ω - c ω r s k l) ^ 2) / (a - 1) / 2)
      / (R * (R - 1) * K ^ 2))
    (hHhat : ∀ ω, Hhat ω = (∑ r, ∑ s with s ≠ r, a * (∑ k, ∑ l, (c ω r s k l - (∑ l', c ω r s k l') / K - (∑ k', c ω r s k' l) / K
        + (∑ k', ∑ l', c ω r s k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2) / (R * (R - 1))) :
    Integrable (fun ω => ((K : ℝ) - 1) ^ 2 * (Ghat ω - Hhat ω)) μ ∧
    ∫ ω, ((K : ℝ) - 1) ^ 2 * (Ghat ω - Hhat ω) ∂μ = ((K - 1) * (K * a) - (K * a - a) : ℕ) * γ := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  have hR1 : (R : ℝ) - 1 ≠ 0 := by linarith
  let W : Fin R → Fin R → Ω → ℝ := fun r s ω => ((K : ℝ) - 1) ^ 2
      * ((∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e r i ω - e s i ω - c ω r s k l) ^ 2) / (a - 1) / 2) / K ^ 2
        - a * (∑ k, ∑ l, (c ω r s k l - (∑ l', c ω r s k l') / K - (∑ k', c ω r s k' l) / K + (∑ k', ∑ l', c ω r s k' l') / K ^ 2) ^ 2)
          / (K - 1) ^ 2 / 2)
  have eM : (fun ω => ((K : ℝ) - 1) ^ 2 * (Ghat ω - Hhat ω)) = fun ω => (∑ r, ∑ s with s ≠ r, W r s ω) / (R * (R - 1)) := funext fun ω => by
    have : ∑ r, ∑ s with s ≠ r, W r s ω = ((K : ℝ) - 1) ^ 2 * (R * (R - 1) * Ghat ω - R * (R - 1) * Hhat ω) := by
      rw [hGhat, hHhat, mul_div_cancel₀ _ (mul_ne_zero hR0 hR1)]
      simp only [W, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
      field_simp
    rw [this]; field_simp
  rw [eM]
  exact rounds_avg (W := W) hR fun r s hrs => h.table he hf hK ha hrs (c := fun ω => c ω r s) (fun ω k l => hc ω r s k l) (W := W r s) fun ω => rfl

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
/-- The mean score minus the mean risk is the mean of the centred losses. -/
lemma mean_dev (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hf : Balanced f a) (hK : 1 ≤ K) (hR : 2 ≤ R) (ha : 1 ≤ a)
    (hn : (n : ℝ) = K * (K * a)) (ω : Ω) :
    (∑ r, ∑ i, e r i ω) / (R * n) - (∑ r, ∑ k, ρ r k ω) / (R * K) = (∑ r, ∑ i, J r i ω) / (R * (K * (K * a))) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have s1 : ∀ r, ∑ i, ρ r (f r i) ω = (K * a) * ∑ k, ρ r k ω := fun r => by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f r) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul]
    congr 1
    have := hf.te_card hR r k
    unfold te at this
    rw [this]; push_cast; ring
  simp only [he, Finset.sum_add_distrib, s1, ← Finset.mul_sum, hn]
  field_simp
  ring

/-- **The readings put together.** Only the mean products of the centred losses are used. -/
theorem Products.total (h : Products μ f J X Y γ γ₂) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hf : Balanced f a) (hK : 2 ≤ K)
    (hR : 2 ≤ R) (ha : 2 ≤ a) (hn : (n : ℝ) = K * (K * a)) (hC : ((K - 1) * (K * a) : ℕ) * γ₂ ≤ K * (X - Y)) {Rhat Rbar Dhat Ghat Hhat Vhat : Ω → ℝ}
    (hRhat : ∀ ω, Rhat ω = (∑ r, ∑ i, e r i ω) / (R * n)) (hRbar : ∀ ω, Rbar ω = (∑ r, ∑ k, ρ r k ω) / (R * K))
    (hDhat : ∀ ω, Dhat ω = (∑ r, ∑ k, (∑ i with f r i = k, (e r i ω - (∑ j with f r j = k, e r j ω) / (K * a : ℕ)) ^ 2) / ((K * a : ℕ) - 1))
      / (R * K))
    {c : Ω → Fin R → Fin R → Fin K → Fin K → ℝ} (hc : ∀ ω r s k l, c ω r s k l = (∑ i with f r i = k ∧ f s i = l, (e r i ω - e s i ω)) / a)
    (hGhat : ∀ ω, Ghat ω = (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, (∑ i with f r i = k ∧ f s i = l, (e r i ω - e s i ω - c ω r s k l) ^ 2) / (a - 1) / 2)
      / (R * (R - 1) * K ^ 2))
    (hHhat : ∀ ω, Hhat ω = (∑ r, ∑ s with s ≠ r, a * (∑ k, ∑ l, (c ω r s k l - (∑ l', c ω r s k l') / K - (∑ k', c ω r s k' l) / K
        + (∑ k', ∑ l', c ω r s k' l') / K ^ 2) ^ 2) / (K - 1) ^ 2 / 2) / (R * (R - 1)))
    (hVhat : ∀ ω, Vhat ω = Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * ((K - 1) ^ 2 * (Ghat ω - Hhat ω))) :
    Integrable Vhat μ ∧ ∫ ω, ((K : ℝ) - 1) ^ 2 * (Ghat ω - Hhat ω) ∂μ = ((K - 1) * (K * a) - (K * a - a) : ℕ) * γ ∧
    ∫ ω, Vhat ω ∂μ = Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ] + (K * ∫ ω, Ghat ω ∂μ - ((K - 1) * (K * a) : ℕ) * γ₂) / R ∧
    0 ≤ (K * ∫ ω, Ghat ω ∂μ - ((K - 1) * (K * a) : ℕ) * γ₂) / R ∧
    Var[fun ω => √(n : ℝ) * (Rhat ω - Rbar ω); μ]
      ≤ ∫ ω, (Dhat ω + ((K + 1) / R - 1) * Ghat ω + (1 - 1 / R) * max ((K - 1) ^ 2 * (Ghat ω - Hhat ω)) 0) ∂μ := by
  obtain ⟨d1, d2⟩ := h.dhat_total he hf hR (by omega) ha hDhat
  obtain ⟨g1, g2⟩ := h.ghat_total he hf hR (by omega) ha hc hGhat
  obtain ⟨m1, m2⟩ := h.table_total he hf hK hR ha hc hGhat hHhat
  have v := h.var hf hR (by omega) (by omega)
  have eF : (fun ω => √(n : ℝ) * (Rhat ω - Rbar ω)) = fun ω => √((K : ℝ) * (K * a)) * ((∑ r, ∑ i, J r i ω) / (R * (K * (K * a)))) :=
    funext fun ω => by rw [hRhat, hRbar, mean_dev he hf (by omega) hR (by omega) hn, hn]
  rw [← eF] at v
  obtain ⟨M, hM⟩ : ∃ M : Ω → ℝ, M = fun ω => ((K : ℝ) - 1) ^ 2 * (Ghat ω - Hhat ω) := ⟨_, rfl⟩
  have hM' : ∀ ω, ((K : ℝ) - 1) ^ 2 * (Ghat ω - Hhat ω) = M ω := fun ω => (congrFun hM ω).symm
  simp only [hM'] at m1 m2 hVhat ⊢
  obtain ⟨t1, t2, t3, t4⟩ := DoubleDifference.total (V := Vhat) (Q := 1) (k := (K : ℝ)) (r := (R : ℝ)) (by exact_mod_cast hR) d1 g1 m1 d2 g2 m2
    (v.trans (by rw [one_mul])) hC (fun ω => by rw [hVhat, one_mul])
  have t5 := t4 inferInstance
  simp only [one_mul] at t5
  exact ⟨t1, m2, t2, t3, t5⟩

end Products

end DoubleDifference
