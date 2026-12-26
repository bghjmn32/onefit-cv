import DoubleDifference.UnevenTable
/-! # The error bar for a plan that need not be balanced -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAtL IsMean ov recip ownD svar svar_shift svar_mean)

namespace DoubleDifference

section Pieces
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K R b n : ℕ} {f : Fin R → Fin n → Fin K} {J : Fin R → Fin n → Ω → ℝ} {X : ℝ} {Y γ : ℕ → ℝ}
  {e : Fin R → Fin n → Ω → ℝ} {ρ : Fin R → Fin K → Ω → ℝ}

/-- The variance of the mean of all centred losses. -/
lemma mean_var [IsProbabilityMeasure μ] (h2 : ∀ r i, MemLp (J r i) 2 μ) (h0 : ∀ r i, ∫ ω, J r i ω ∂μ = 0) (hn : (0 : ℝ) < n) (hR : (R : ℝ) ≠ 0) :
    Var[fun ω => √(n : ℝ) * ((∑ r, ∑ i, J r i ω) / (R * n)); μ] = (∑ r, ∑ s, (∑ i, ∑ j, ∫ ω, J r i ω * J s j ω ∂μ) / n) / R ^ 2 := by
  have hn0 := hn.ne'
  have h2s : ∀ r ∈ (univ : Finset (Fin R)), MemLp (fun ω => ∑ i, J r i ω) 2 μ := fun r _ => memLp_finsetSum _ fun i _ => h2 r i
  have m2 := memLp_finsetSum _ h2s
  have e : (fun ω => √(n : ℝ) * ((∑ r, ∑ i, J r i ω) / (R * n))) = fun ω => √(n : ℝ) / (R * n) * ∑ r, ∑ i, J r i ω := by funext ω; ring
  have z : ∫ ω, ∑ r, ∑ i, J r i ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun r hr => (h2s r hr).integrable one_le_two]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [integral_finsetSum _ fun i _ => (h2 r i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => h0 r i
  rw [e, variance_of_integral_eq_zero (m2.aestronglyMeasurable.aemeasurable.const_mul _) (by rw [integral_const_mul, z, mul_zero])]
  simp only [mul_pow]
  rw [integral_const_mul]
  simp only [sq (∑ r, ∑ i, J r i _)]
  rw [Ladder.integral_sum_mul_sum univ univ h2s h2s]
  have e3 : ∀ r s : Fin R, ∫ ω, (∑ i, J r i ω) * (∑ j, J s j ω) ∂μ = ∑ i, ∑ j, ∫ ω, J r i ω * J s j ω ∂μ := fun r s =>
    Ladder.integral_sum_mul_sum univ univ (fun i _ => h2 r i) fun j _ => h2 s j
  simp only [e3, ← Finset.sum_div]
  rw [div_pow, Real.sq_sqrt hn.le]
  field_simp

lemma apart_self (f : Fin R → Fin n → Fin K) (i : Fin n) (r : Fin R) : apart f i i r = 0 := by unfold apart; rw [ite_eq_left rfl]

/-- What two rounds have in common. -/
lemma PlanProducts.pair_sum (h : PlanProducts μ f J X Y γ) (hf : FoldSize f b) {r s : Fin R} (hrs : r ≠ s) :
    ∑ i, ∑ j, ∫ ω, J r i ω * J s j ω ∂μ = ∑ k, ∑ l, (cell f r s k l).card * Y (cell f r s k l).card
      + ∑ k, ∑ l, (b - (cell f r s k l).card : ℝ) ^ 2 * γ (cell f r s k l).card := by
  have e : ∀ i j, ∫ ω, J r i ω * J s j ω ∂μ = (if i = j then Y (cell f r s (f r i) (f s i)).card else 0)
      + γ (cell f r s (f r i) (f s j)).card * (apart f i j r * apart f i j s) := fun i j => by
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, h.row r s i hrs, apart_self, zero_mul, mul_zero, add_zero]
    · rw [ite_eq_right hij, h.cross r s i j hrs hij, zero_add]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_cells f r s fun k l => Y (cell f r s k l).card, hf.sum_apart r s fun k l => γ (cell f r s k l).card]

/-- The covariance of two rounds over the pairs of rows that both rounds separate. -/
lemma PlanProducts.apart_sum (h : PlanProducts μ f J X Y γ) (hf : FoldSize f b) {r s : Fin R} (hrs : r ≠ s) :
    ∑ i, ∑ j with f r i ≠ f r j ∧ f s i ≠ f s j, ∫ ω, J r i ω * J s j ω ∂μ
      = ∑ k, ∑ l, (b - (cell f r s k l).card : ℝ) ^ 2 * γ (cell f r s k l).card := by
  rw [← hf.sum_apart r s fun k l => γ (cell f r s k l).card]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : f r i ≠ f r j ∧ f s i ≠ f s j
  · rw [ite_eq_left h1, h.cross r s i j hrs fun hij => h1.1 (by rw [hij])]
  · rw [ite_eq_right h1]
    unfold apart
    by_cases h2 : f r i = f r j
    · rw [ite_eq_left h2, zero_mul, mul_zero]
    · have h3 : f s i = f s j := by by_contra h3; exact h1 ⟨h2, h3⟩
      rw [ite_eq_left h3, mul_zero, mul_zero]

/-- The part of one round that lies between different folds. -/
lemma PlanProducts.cross_sum (h : PlanProducts μ f J X Y γ) (hf : FoldSize f b) (r : Fin R) :
    ∑ i, ∑ j with f r j ≠ f r i, ∫ ω, J r i ω * J r j ω ∂μ = n * (((K - 1) * b : ℕ) * γ 0) := by
  have e : ∀ i, ∑ j with f r j ≠ f r i, ∫ ω, J r i ω * J r j ω ∂μ = ((K - 1) * b : ℕ) * γ 0 := fun i => by
    rw [Finset.sum_congr rfl fun j hj => show _ = γ 0 by
      have hj' : f r j ≠ f r i := (Finset.mem_filter.1 hj).2
      rw [h.same r i j fun e => hj' (e ▸ rfl), apart, ite_eq_right (Ne.symm hj'), mul_one], Finset.sum_const, nsmul_eq_mul]
    congr 2
    exact hf.tr_card r (f r i)
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- One round. -/
lemma PlanProducts.own_sum (h : PlanProducts μ f J X Y γ) (hf : FoldSize f b) (r : Fin R) :
    ∑ i, ∑ j, ∫ ω, J r i ω * J r j ω ∂μ = n * (X + ((K - 1) * b : ℕ) * γ 0) := by
  have e : ∀ i, ∑ j, ∫ ω, J r i ω * J r j ω ∂μ = X + ∑ j with f r j ≠ f r i, ∫ ω, J r i ω * J r j ω ∂μ := fun i => by
    have e1 : ∀ j, ∫ ω, J r i ω * J r j ω ∂μ = (if i = j then X else 0) + if f r j ≠ f r i then ∫ ω, J r i ω * J r j ω ∂μ else 0 := fun j => by
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_right (not_not.2 rfl), h.own, add_zero]
      · rw [ite_eq_right hij, zero_add]
        by_cases h1 : f r j = f r i
        · rw [ite_eq_right (not_not.2 h1), h.same r i j hij, apart, ite_eq_left h1.symm, mul_zero]
        · rw [ite_eq_left h1]
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Finset.sum_filter]
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h.cross_sum hf r]; ring

/-- The average within-fold sample variance of the losses. -/
lemma PlanProducts.dhat (h : PlanProducts μ f J X Y γ) (he : ∀ r i ω, e r i ω = J r i ω + ρ r (f r i) ω) (hf : FoldSize f b) (hR : (R : ℝ) ≠ 0)
    (hK : (K : ℝ) ≠ 0) (hb : 2 ≤ b) : Integrable (fun ω => (∑ r, ∑ k, svar (te f r k) fun p => e r p ω) / (R * K)) μ ∧
    ∫ ω, (∑ r, ∑ k, svar (te f r k) fun p => e r p ω) / (R * K) ∂μ = X := by
  have c2 : ∀ r k, 2 ≤ (te f r k).card := fun r k => by rw [hf r k]; exact hb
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

/-- A sum over the ordered pairs of rounds. -/
lemma pairs_sum {W : Fin R → Fin R → Ω → ℝ} {g : Fin R → Fin R → ℝ} (w : ∀ r s, r ≠ s → Integrable (W r s) μ ∧ ∫ ω, W r s ω ∂μ = g r s) (c : ℝ) :
    Integrable (fun ω => (∑ r, ∑ s with s ≠ r, W r s ω) / c) μ ∧
    ∫ ω, (∑ r, ∑ s with s ≠ r, W r s ω) / c ∂μ = (∑ r, ∑ s with s ≠ r, g r s) / c := by
  have i2 : ∀ r ∈ (univ : Finset (Fin R)), Integrable (fun ω => ∑ s with s ≠ r, W r s ω) μ :=
    fun r _ => integrable_finsetSum _ fun s hs => (w r s (Ne.symm (Finset.mem_filter.1 hs).2)).1
  refine ⟨(integrable_finsetSum _ i2).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ i2]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun s hs => (w r s (Ne.symm (Finset.mem_filter.1 hs).2)).1]
  exact Finset.sum_congr rfl fun s hs => (w r s (Ne.symm (Finset.mem_filter.1 hs).2)).2

omit [MeasurableSpace Ω] in
lemma pairs_const (hR : 1 ≤ R) (c : ℝ) : ∑ r : Fin R, ∑ s with s ≠ r, c = R * (R - 1) * c := by
  have cR : ∀ r : Fin R, ((univ.filter fun s => s ≠ r).card : ℝ) = R - 1 := fun r => by
    rw [Finset.filter_ne' univ r, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.cast_sub hR, Nat.cast_one]
  simp only [Finset.sum_const, nsmul_eq_mul, cR, Finset.card_univ, Fintype.card_fin]
  ring

/-- The parts of the error bar put together. -/
lemma total_any [IsFiniteMeasure μ] {D G B M V : Ω → ℝ} {x y g A C r : ℝ} (hr : 2 ≤ r) (iD : Integrable D μ) (iG : Integrable G μ)
    (iB : Integrable B μ) (iM : Integrable M μ) (vD : ∫ ω, D ω ∂μ = x) (vG : ∫ ω, G ω ∂μ = x - y) (vM : ∫ ω, M ω ∂μ = g)
    (hA : A = (x + C) / r + (1 - 1 / r) * (y + g)) (hC : C ≤ ∫ ω, B ω ∂μ)
    (hV : ∀ ω, V ω = D ω - (1 - 1 / r) * G ω + B ω / r + (1 - 1 / r) * M ω) :
    Integrable V μ ∧ ∫ ω, V ω ∂μ = A + (∫ ω, B ω ∂μ - C) / r ∧ 0 ≤ (∫ ω, B ω ∂μ - C) / r ∧
    A ≤ ∫ ω, (D ω - (1 - 1 / r) * G ω + B ω / r + (1 - 1 / r) * max (M ω) 0) ∂μ := by
  have hr0 : (0 : ℝ) < r := by linarith
  have i2 : Integrable (fun ω => D ω - (1 - 1 / r) * G ω) μ := iD.sub (iG.const_mul _)
  have i3 : Integrable (fun ω => D ω - (1 - 1 / r) * G ω + B ω / r) μ := i2.add (iB.div_const _)
  have eV : V = fun ω => D ω - (1 - 1 / r) * G ω + B ω / r + (1 - 1 / r) * M ω := funext hV
  have iV : Integrable V μ := by rw [eV]; exact i3.add (iM.const_mul _)
  have vV : ∫ ω, V ω ∂μ = x - (1 - 1 / r) * (x - y) + (∫ ω, B ω ∂μ) / r + (1 - 1 / r) * g := by
    rw [eV, integral_add i3 (iM.const_mul _), integral_add i2 (iB.div_const _), integral_sub iD (iG.const_mul _), integral_const_mul,
      integral_const_mul, integral_div, vD, vG, vM]
  have exc : 0 ≤ (∫ ω, B ω ∂μ - C) / r := div_nonneg (sub_nonneg.2 hC) hr0.le
  have main : ∫ ω, V ω ∂μ = A + (∫ ω, B ω ∂μ - C) / r := by rw [vV, hA]; field_simp; ring
  refine ⟨iV, main, exc, ?_⟩
  have i4 : Integrable (fun ω => max (M ω) 0) μ := iM.sup (integrable_zero _ _ _)
  have hr3 : 0 ≤ 1 - 1 / r := by rw [sub_nonneg, div_le_one hr0]; linarith
  calc A ≤ ∫ ω, V ω ∂μ := by rw [main]; linarith
    _ ≤ _ := integral_mono iV (i3.add (i4.const_mul _)) fun ω => by
      show V ω ≤ D ω - (1 - 1 / r) * G ω + B ω / r + (1 - 1 / r) * max (M ω) 0
      rw [hV]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) hr3)

end Pieces

end DoubleDifference
