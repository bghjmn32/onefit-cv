import Reciprocity.Mix
import DoubleDifference.Perm
import DoubleDifference.Plan
/-! # Repeated cross-validation with a balanced plan: the variance

`L = (K - 1) (K a)` rows are used for training, two models of different rounds share `L - (K a - a)` rows, two models of one round share
`(K - 2) (K a)`. The mean product of two centred losses is known for every pair of rows and every pair of rounds. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl ov recip)

namespace DoubleDifference

section Rounds
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {K R a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Fin R → ι → Fin K}
  {r s : Fin R}

/-- Two rounds. -/
lemma two_rounds (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) (hrs : r ≠ s) (i j : ι) :
    ∫ ω, held T P (tr f r (f r i)) i ω * held T P (tr f s (f s j)) j ω ∂(Measure.pi fun _ => P).prod ν
      = (if i = j then ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) else 0)
        + if j ∈ tr f r (f r i) ∩ tr f s (f s i) then recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_right fun hm => notMem_tr (Finset.mem_inter.1 hm).1, add_zero,
      Reciprocity.same_row h h (hf.tr_card hR _ _) (hf.tr_card hR _ _) notMem_tr notMem_tr]
    exact Reciprocity.ov_sets h (hf.tr_card hR _ _) (hf.tr_card hR _ _) (hf.shared hR hrs _ _)
  · rw [ite_eq_right hij, zero_add]
    by_cases h1 : f r j = f r i
    · rw [ite_eq_right fun hm => mem_tr.1 (Finset.mem_inter.1 hm).1 h1]
      have := Reciprocity.zero_row (i := j) (j := i) h h (hf.tr_card hR s (f s j)) (hf.tr_card hR r (f r i)) notMem_tr
        (fun hm => mem_tr.1 hm h1) notMem_tr hij
      simp only [mul_comm (held T P (tr f r (f r i)) i _), this]
    · by_cases h2 : f s j = f s i
      · rw [ite_eq_right fun hm => mem_tr.1 (Finset.mem_inter.1 hm).2 h2]
        exact Reciprocity.zero_row h h (hf.tr_card hR _ _) (hf.tr_card hR _ _) notMem_tr (fun hm => mem_tr.1 hm h2.symm) notMem_tr
          (Ne.symm hij)
      · rw [ite_eq_left (Finset.mem_inter.2 ⟨mem_tr.2 h1, mem_tr.2 h2⟩)]
        exact Reciprocity.pair_eq h (hf.tr_card hR _ _) (hf.tr_card hR _ _) notMem_tr notMem_tr (mem_tr.2 h1) (mem_tr.2 (Ne.symm h2))
          (hf.shared hR hrs _ _)

/-- One round. -/
lemma one_round (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) (r : Fin R) (i j : ι) :
    ∫ ω, held T P (tr f r (f r i)) i ω * held T P (tr f r (f r j)) j ω ∂(Measure.pi fun _ => P).prod ν
      = (if i = j then ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a)) else 0)
        + if j ∈ tr f r (f r i) then recip T P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)) else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_right notMem_tr, add_zero]
    simp only [← sq]
    exact Reciprocity.held_sq h (hf.tr_card hR _ _) notMem_tr
  · rw [ite_eq_right hij, zero_add]
    by_cases h1 : f r j = f r i
    · rw [ite_eq_right fun hm => mem_tr.1 hm h1]
      exact Reciprocity.zero_row h h (hf.tr_card hR _ _) (hf.tr_card hR _ _) notMem_tr (fun hm => mem_tr.1 hm h1.symm) notMem_tr
        (Ne.symm hij)
    · rw [ite_eq_left (mem_tr.2 h1)]
      exact Reciprocity.pair_eq h (hf.tr_card hR _ _) (hf.tr_card hR _ _) notMem_tr notMem_tr (mem_tr.2 h1) (mem_tr.2 (Ne.symm h1))
        (hf.shared_own hR (Ne.symm h1))

/-- The sum over all pairs of rows, for two given rounds. -/
lemma sum_rows (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) (r s : Fin R) :
    ∑ i, ∑ j, ∫ ω, held T P (tr f r (f r i)) i ω * held T P (tr f s (f s j)) j ω ∂(Measure.pi fun _ => P).prod ν
      = if r = s then (K : ℝ) * (K * a) * (ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a))
            + ((K - 1) * (K * a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)))
        else (K : ℝ) * (K * a) * (ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a))
            + ((K - 1) * (K * a) - (K * a - a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a))) := by
  have cι : (Fintype.card ι : ℝ) = (K : ℝ) * (K * a) := by rw [hf.card_rows hR]; push_cast; ring
  split_ifs with hrs
  · subst hrs
    have e : ∀ i : ι, ∑ j, ∫ ω, held T P (tr f r (f r i)) i ω * held T P (tr f r (f r j)) j ω ∂(Measure.pi fun _ => P).prod ν
        = ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a))
            + ((K - 1) * (K * a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)) := fun i => by
      simp only [one_round h hf hR, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hf.tr_card hR]
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cι]
  · have e : ∀ i : ι, ∑ j, ∫ ω, held T P (tr f r (f r i)) i ω * held T P (tr f s (f s j)) j ω ∂(Measure.pi fun _ => P).prod ν
        = ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a))
            + ((K - 1) * (K * a) - (K * a - a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) := fun i => by
      simp only [two_rounds h hf hR hrs, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hf.shared hR hrs]
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cι]

/-- The part of one round that lies between different folds. -/
lemma cross_rows (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) (r : Fin R) :
    ∑ i, ∑ j with f r j ≠ f r i,
        ∫ ω, held T P (tr f r (f r i)) i ω * held T P (tr f r (f r j)) j ω ∂(Measure.pi fun _ => P).prod ν
      = (K : ℝ) * (K * a) * (((K - 1) * (K * a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 2) * (K * a))) := by
  have cι : (Fintype.card ι : ℝ) = (K : ℝ) * (K * a) := by rw [hf.card_rows hR]; push_cast; ring
  have e : ∀ i : ι, ∑ j with f r j ≠ f r i, ∫ ω, held T P (tr f r (f r i)) i ω * held T P (tr f r (f r j)) j ω ∂(Measure.pi fun _ => P).prod ν
      = ((K - 1) * (K * a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)) := fun i => by
    rw [Finset.sum_congr rfl fun j hj => show _ = recip T P ν ((K - 1) * (K * a)) ((K - 2) * (K * a)) by
      have hj' : f r j ≠ f r i := (Finset.mem_filter.1 hj).2
      rw [one_round h hf hR, ite_eq_right fun e : i = j => hj' (e ▸ rfl), ite_eq_left (mem_tr.2 hj'), zero_add], Finset.sum_const, nsmul_eq_mul]
    congr 2
    exact hf.tr_card hR r (f r i)
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cι]

omit [MeasurableSpace 𝒰] [IsProbabilityMeasure P] in
omit [DecidableEq ι] in
/-- The mean score of all rounds minus the mean risk of all models. -/
lemma rounds_dev (hf : Balanced f a) (hR : 2 ≤ R) (hK : 1 ≤ K) (ha : 1 ≤ a) (ω : (ι → Z) × 𝒰) :
    (∑ r, ∑ i, T ω.2 ((tr f r (f r i)).val.map ω.1) (ω.1 i)) / (R * (K * (K * a))) - (∑ r, ∑ k, rk T P (tr f r k) ω) / (R * K)
      = (∑ r, ∑ i, held T P (tr f r (f r i)) i ω) / (R * (K * (K * a))) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have e : ∀ r, ∑ i, held T P (tr f r (f r i)) i ω
      = ∑ i, T ω.2 ((tr f r (f r i)).val.map ω.1) (ω.1 i) - (K * a) * ∑ k, rk T P (tr f r k) ω := fun r => by
    have e1 : ∑ i, rk T P (tr f r (f r i)) ω = (K * a) * ∑ k, rk T P (tr f r k) ω := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f r) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul]
      congr 1
      have := hf.te_card hR r k
      unfold te at this
      rw [this]; push_cast; ring
    rw [← e1, ← Finset.sum_sub_distrib]
    rfl
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp

/-- **The variance of `R` rounds.** -/
theorem rounds_var (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) (hK : 1 ≤ K) (ha : 1 ≤ a) :
    Var[fun ω : (ι → Z) × 𝒰 => √((K : ℝ) * (K * a)) * ((∑ r, ∑ i, T ω.2 ((tr f r (f r i)).val.map ω.1) (ω.1 i)) / (R * (K * (K * a)))
        - (∑ r, ∑ k, rk T P (tr f r k) ω) / (R * K)); (Measure.pi fun _ => P).prod ν]
      = (ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a))
            + ((K - 1) * (K * a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 2) * (K * a))) / R
        + (1 - 1 / R) * (ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a))
            + ((K - 1) * (K * a) - (K * a - a) : ℕ) * recip T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a))) := by
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have hn : (0 : ℝ) < K * (K * a) := by
    have : 0 < K * (K * a) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    exact_mod_cast this
  have h2 : ∀ r i, MemLp (held T P (tr f r (f r i)) i) 2 ((Measure.pi fun _ : ι => P).prod ν) := fun r i =>
    (h.held (hf.tr_card hR _ _) notMem_tr).2
  have h2s : ∀ r ∈ (univ : Finset (Fin R)), MemLp (fun ω => ∑ i, held T P (tr f r (f r i)) i ω) 2 ((Measure.pi fun _ : ι => P).prod ν) :=
    fun r _ => memLp_finsetSum _ fun i _ => h2 r i
  have m2 := memLp_finsetSum _ h2s
  have e : (fun ω : (ι → Z) × 𝒰 => √((K : ℝ) * (K * a)) * ((∑ r, ∑ i, T ω.2 ((tr f r (f r i)).val.map ω.1) (ω.1 i)) / (R * (K * (K * a)))
        - (∑ r, ∑ k, rk T P (tr f r k) ω) / (R * K)))
      = fun ω => √((K : ℝ) * (K * a)) / (R * (K * (K * a))) * ∑ r, ∑ i, held T P (tr f r (f r i)) i ω := by
    funext ω; rw [rounds_dev hf hR hK ha]; ring
  have z : ∫ ω, ∑ r, ∑ i, held T P (tr f r (f r i)) i ω ∂(Measure.pi fun _ : ι => P).prod ν = 0 := by
    rw [integral_finsetSum _ fun r hr => (h2s r hr).integrable one_le_two]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [integral_finsetSum _ fun i _ => (h2 r i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ => Reciprocity.held_mean h (hf.tr_card hR _ _) notMem_tr
  rw [e, variance_of_integral_eq_zero (m2.aestronglyMeasurable.aemeasurable.const_mul _) (by rw [integral_const_mul, z, mul_zero])]
  simp only [mul_pow]
  rw [integral_const_mul]
  simp only [sq (∑ r, ∑ i, held T P (tr f r (f r i)) i _)]
  rw [Ladder.integral_sum_mul_sum univ univ h2s h2s]
  have e3 : ∀ r s : Fin R, ∫ ω, (∑ i, held T P (tr f r (f r i)) i ω) * (∑ j, held T P (tr f s (f s j)) j ω) ∂(Measure.pi fun _ : ι => P).prod ν
      = ∑ i, ∑ j, ∫ ω, held T P (tr f r (f r i)) i ω * held T P (tr f s (f s j)) j ω ∂(Measure.pi fun _ => P).prod ν := fun r s =>
    Ladder.integral_sum_mul_sum univ univ (fun i _ => h2 r i) fun j _ => h2 s j
  simp only [e3, sum_rows h hf hR]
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

/-- The within-fold sample variance, averaged over folds and rounds, is unbiased. -/
theorem rounds_dhat (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) (hK : 1 ≤ K) (ha : 2 ≤ a) :
    Integrable (fun ω : (ι → Z) × 𝒰 => (∑ r, ∑ k, Reciprocity.svar (te f r k) fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p)) / (R * K))
      ((Measure.pi fun _ => P).prod ν) ∧
    ∫ ω : (ι → Z) × 𝒰, (∑ r, ∑ k, Reciprocity.svar (te f r k) fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p)) / (R * K)
      ∂(Measure.pi fun _ => P).prod ν = ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a)) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have q := fun (r : Fin R) (k : Fin K) => Reciprocity.one_reading (B := te f r k) h (hf.tr_card hR r k)
    (by rw [hf.te_card hR]; exact ha.trans (Nat.le_mul_of_pos_left a (by omega))) fun p hp hp' => mem_tr.1 hp' (mem_te.1 hp)
  have i1 : ∀ r ∈ (univ : Finset (Fin R)), Integrable (fun ω : (ι → Z) × 𝒰 => ∑ k, Reciprocity.svar (te f r k)
      fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p)) ((Measure.pi fun _ => P).prod ν) := fun r _ => integrable_finsetSum _ fun k _ => (q r k).1
  refine ⟨(integrable_finsetSum _ i1).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ i1, Finset.sum_congr rfl fun r _ => by
    rw [integral_finsetSum _ fun k _ => (q r k).1, Finset.sum_congr rfl fun k _ => (q r k).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul], Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Half the sample variance of the difference of two given rounds, summed over the `K²` common cells. -/
theorem cells_mean (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) (ha : 2 ≤ a) (hs : s ≠ r) :
    Integrable (fun ω : (ι → Z) × 𝒰 => ∑ k, ∑ l, Reciprocity.svar (cell f r s k l)
      (fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p) - T ω.2 ((tr f s l).val.map ω.1) (ω.1 p)) / 2) ((Measure.pi fun _ => P).prod ν) ∧
    ∫ ω : (ι → Z) × 𝒰, ∑ k, ∑ l, Reciprocity.svar (cell f r s k l)
      (fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p) - T ω.2 ((tr f s l).val.map ω.1) (ω.1 p)) / 2 ∂(Measure.pi fun _ => P).prod ν
      = (K : ℝ) ^ 2 * (ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a)) - ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a))) := by
  have q := fun (k l : Fin K) => Reciprocity.two_reading (B := cell f r s k l) h h (hf.tr_card hR r k) (hf.tr_card hR s l)
    (by rw [hf r s hs.symm]; exact ha) (fun p hp hp' => mem_tr.1 hp' (mem_cell.1 hp).1) fun p hp hp' => mem_tr.1 hp' (mem_cell.1 hp).2
  have v := fun (k l : Fin K) => (q k l).2.trans (Reciprocity.diff_sq h (hf.tr_card hR r k) (hf.tr_card hR s l) (hf.shared hR hs.symm k l))
  have i0 : ∀ k, Integrable (fun ω : (ι → Z) × 𝒰 => ∑ l, Reciprocity.svar (cell f r s k l)
      (fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p) - T ω.2 ((tr f s l).val.map ω.1) (ω.1 p)) / 2) ((Measure.pi fun _ => P).prod ν) :=
    fun k => integrable_finsetSum _ fun l _ => (q k l).1.div_const _
  refine ⟨integrable_finsetSum _ fun k _ => i0 k, ?_⟩
  rw [integral_finsetSum _ fun k _ => i0 k, Finset.sum_congr rfl fun k _ => by
    rw [integral_finsetSum _ fun l _ => (q k l).1.div_const _, Finset.sum_congr rfl fun l _ => by rw [integral_div, v k l]]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Half the sample variance of the difference of two rounds over a common cell, averaged over cells and pairs of rounds. -/
theorem rounds_ghat (h : SqAt T P ν ((K - 1) * (K * a))) (hf : Balanced f a) (hR : 2 ≤ R) (hK : 1 ≤ K) (ha : 2 ≤ a) :
    Integrable (fun ω : (ι → Z) × 𝒰 => (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, Reciprocity.svar (cell f r s k l)
      (fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p) - T ω.2 ((tr f s l).val.map ω.1) (ω.1 p)) / 2) / (R * (R - 1) * K ^ 2))
      ((Measure.pi fun _ => P).prod ν) ∧
    ∫ ω : (ι → Z) × 𝒰, (∑ r, ∑ s with s ≠ r, ∑ k, ∑ l, Reciprocity.svar (cell f r s k l)
      (fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p) - T ω.2 ((tr f s l).val.map ω.1) (ω.1 p)) / 2) / (R * (R - 1) * K ^ 2)
      ∂(Measure.pi fun _ => P).prod ν
      = ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a)) - ov T P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  have hR1 : (R : ℝ) - 1 ≠ 0 := by linarith
  have w := fun (r s : Fin R) (hs : s ≠ r) => cells_mean h hf hR ha hs
  have i2 : ∀ r ∈ (univ : Finset (Fin R)), Integrable (fun ω : (ι → Z) × 𝒰 => ∑ s with s ≠ r, ∑ k, ∑ l, Reciprocity.svar (cell f r s k l)
      (fun p => T ω.2 ((tr f r k).val.map ω.1) (ω.1 p) - T ω.2 ((tr f s l).val.map ω.1) (ω.1 p)) / 2) ((Measure.pi fun _ => P).prod ν) :=
    fun r _ => integrable_finsetSum _ fun s hs => (w r s (Finset.mem_filter.1 hs).2).1
  have cR : ∀ r : Fin R, ((univ.filter fun s => s ≠ r).card : ℝ) = R - 1 := fun r => by
    rw [Finset.filter_ne' univ r, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨(integrable_finsetSum _ i2).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ i2, Finset.sum_congr rfl fun r _ => by
    rw [integral_finsetSum _ fun s hs => (w r s (Finset.mem_filter.1 hs).2).1, Finset.sum_congr rfl fun s hs => (w r s (Finset.mem_filter.1 hs).2).2,
      Finset.sum_const, nsmul_eq_mul, cR]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Rounds

end DoubleDifference
