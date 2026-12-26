import Ladder.AnySharp
/-! # The second half of the envelope is attained by a learner that sees the folds

The bound `|C| ≤ (K-1) D` cannot be improved for learners in general: a learner that is told which training observation belongs to which
fold can make the cross-fold part `(K-1) δ` times the within-fold part, for every `δ ∈ [0,1]`, with losses in `[0,1]`. Observations are
fair coins; the model scored on fold `k` multiplies the sums of the other folds. The bound `(K-1)/2 · disagreement` is attained as well.

* `prod_folds`: moments of a product of fold sums;
* `envelope_sharp_folds`: the statement. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Ladder
section
variable {K b : ℕ}

lemma sum_foldSet (l : Fin K) (x : Pt K b → Bool) : ∑ p ∈ foldSet K b l, sgn (x p) = inSum l x := by
  unfold foldSet inSum
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single l (fun n _ hn => by simp [hn])
    fun h => absurd (Finset.mem_univ _) h]
  simp

lemma card_foldSet (l : Fin K) : ((foldSet K b l).card : ℝ) = b := by
  have h : ((foldSet K b l).card : ℝ) = ∑ p : Pt K b, if p.1 = l then (1 : ℝ) else 0 := by
    unfold foldSet; rw [Finset.card_filter]; push_cast; rfl
  rw [h, Fintype.sum_prod_type, Finset.sum_eq_single l (fun n _ hn => by simp [hn]) fun h => absurd (Finset.mem_univ _) h]
  simp

lemma abs_inSum_le (l : Fin K) (x : Pt K b → Bool) : |inSum l x| ≤ b := by
  unfold inSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_sgn]

lemma inSum_put_same (l : Fin K) (x y : Pt K b → Bool) : inSum l (put (foldSet K b l) x y) = inSum l y := by
  unfold inSum
  exact Finset.sum_congr rfl fun i _ => by rw [put_mem (p := (l, i)) (mem_foldSet.2 rfl)]

lemma inSum_put_other {k l : Fin K} (h : k ≠ l) (x y : Pt K b → Bool) : inSum k (put (foldSet K b l) x y) = inSum k x := by
  unfold inSum
  exact Finset.sum_congr rfl fun i _ => by rw [put_not_mem (p := (k, i)) fun e => h (mem_foldSet.1 e)]

/-- Product of the sums of the folds in `s`. -/
noncomputable def prodIn (s : Finset (Fin K)) (x : Pt K b → Bool) : ℝ := ∏ m ∈ s, inSum m x

lemma prodIn_put {s : Finset (Fin K)} {l : Fin K} (h : l ∉ s) (x y : Pt K b → Bool) : prodIn s (put (foldSet K b l) x y) = prodIn s x := by
  unfold prodIn
  exact Finset.prod_congr rfl fun m hm => inSum_put_other (fun e : m = l => h (by rw [← e]; exact hm)) x y

/-- A fold sum is independent of the product over other folds. -/
lemma fold_indep {s : Finset (Fin K)} {l : Fin K} (h : l ∉ s) (f g : ℝ → ℝ) :
    ∫ x, f (inSum l x) * g (prodIn s x) ∂dataLaw K b coin
      = (∫ x, f (inSum l x) ∂dataLaw K b coin) * ∫ x, g (prodIn s x) ∂dataLaw K b coin := by
  have hp := mp_put (K := K) (b := b) coin (foldSet K b l)
  rw [← mp_integral (f := fun x => f (inSum l x) * g (prodIn s x)) hp (measurable_of_finite _).aestronglyMeasurable]
  have e : ∀ q : (Pt K b → Bool) × (Pt K b → Bool), f (inSum l (put (foldSet K b l) q.1 q.2)) * g (prodIn s (put (foldSet K b l) q.1 q.2))
      = g (prodIn s q.1) * f (inSum l q.2) := fun q => by rw [inSum_put_same, prodIn_put h, mul_comm]
  simp only [e]
  rw [integral_prod_mul (fun x => g (prodIn s x)) fun y => f (inSum l y), mul_comm]

lemma mean_inSum (l : Fin K) : ∫ x, inSum l x ∂dataLaw K b coin = 0 := by
  have h := mean_sum_sgn (foldSet K b l)
  simpa only [sum_foldSet] using h

lemma sq_inSum (l : Fin K) : ∫ x, inSum l x ^ 2 ∂dataLaw K b coin = b := by
  have h := sq_sum_sgn (foldSet K b l) fun _ => 1
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sum_foldSet, card_foldSet] at h
  exact h

/-- **Moments of a product of fold sums**: mean zero as soon as there is a factor, second moment `b` to the number of factors. -/
lemma prod_folds (s : Finset (Fin K)) : ∫ x, prodIn s x ^ 2 ∂dataLaw K b coin = (b : ℝ) ^ s.card ∧
    (s.Nonempty → ∫ x, prodIn s x ∂dataLaw K b coin = 0) := by
  constructor
  · induction s using Finset.induction_on with
    | empty => simp [prodIn]
    | insert a s ha ih =>
      have e : ∀ x : Pt K b → Bool, prodIn (insert a s) x ^ 2 = inSum a x ^ 2 * prodIn s x ^ 2 := fun x => by
        unfold prodIn; rw [Finset.prod_insert ha, mul_pow]
      simp only [e]
      rw [fold_indep ha (fun u => u ^ 2) fun u => u ^ 2, sq_inSum, ih, Finset.card_insert_of_notMem ha, pow_succ, mul_comm]
  · rintro ⟨a, ha⟩
    have e : ∀ x : Pt K b → Bool, prodIn s x = inSum a x * prodIn (s.erase a) x := fun x => by
      unfold prodIn; exact (Finset.mul_prod_erase s _ ha).symm
    simp only [e]
    rw [fold_indep (Finset.notMem_erase a s) (fun u => u) fun u => u, mean_inSum, zero_mul]

lemma abs_prodIn_le (s : Finset (Fin K)) (x : Pt K b → Bool) : |prodIn s x| ≤ (b : ℝ) ^ s.card := by
  unfold prodIn
  rw [Finset.abs_prod]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm]
    exact mul_le_mul ih (abs_inSum_le a x) (abs_nonneg _) (by positivity)

/-! ### The learner -/

/-- The folds outside `k`. -/
def rest (k : Fin K) : Finset (Fin K) := univ.erase k
lemma card_rest (k : Fin K) : (rest k).card = K - 1 := by simp [rest]

/-- Scale. -/
noncomputable def foldEps (K b : ℕ) : ℝ := (2 * (1 + (b : ℝ) ^ (K - 1)))⁻¹
lemma foldEps_pos : 0 < foldEps K b := by unfold foldEps; positivity

/-- Coefficient of the product. -/
noncomputable def foldCo (δ : ℝ) (K b : ℕ) : ℝ := √(δ / (b : ℝ) ^ (K - 1))

/-- **The learner that sees the folds**: the model scored on fold `k` has the loss `½ + ε·sgn z·(√(1-δ) + √(δ/b^{K-1}) ∏_{l ≠ k} S_l)`,
`S_l` the sum of the signs of fold `l`. -/
noncomputable def foldLearner (δ : ℝ) (K b : ℕ) : KFold Bool Unit K b where
  loss k x _ z := 1 / 2 + sgn z * (foldEps K b * (√(1 - δ) + foldCo δ K b * prodIn (rest k) x))
  meas k := measurable_of_finite _
  blind k x x' _ h := by
    funext z
    have e : prodIn (rest k) x = prodIn (rest k) x' := by
      unfold prodIn
      refine Finset.prod_congr rfl fun m hm => ?_
      unfold inSum
      exact Finset.sum_congr rfl fun i _ => by rw [h (m, i) (Finset.ne_of_mem_erase hm)]
    rw [e]

variable {δ : ℝ}

lemma foldLearner_mem (hb : 1 ≤ b) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (k : Fin K) (x : Pt K b → Bool) (ω : Unit) (z : Bool) :
    (foldLearner δ K b).loss k x ω z ∈ Set.Icc (0 : ℝ) 1 := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ (K - 1) := one_le_pow₀ (by exact_mod_cast hb)
  obtain ⟨B, hB⟩ : ∃ B, B = (b : ℝ) ^ (K - 1) := ⟨_, rfl⟩
  rw [← hB] at hb1
  have a1 : |√(1 - δ)| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (by linarith)
  have a2 : |foldCo δ K b * prodIn (rest k) x| ≤ B := by
    have c1 : |foldCo δ K b| ≤ 1 := by
      unfold foldCo
      rw [abs_of_nonneg (Real.sqrt_nonneg _), ← hB]
      exact Real.sqrt_le_one.2 ((div_le_one (by linarith)).2 (by linarith))
    have c2 := abs_prodIn_le (rest k) x
    rw [card_rest, ← hB] at c2
    rw [abs_mul]
    calc |foldCo δ K b| * |prodIn (rest k) x| ≤ 1 * B := mul_le_mul c1 c2 (abs_nonneg _) zero_le_one
      _ = B := one_mul _
  have a3 : |sgn z * (foldEps K b * (√(1 - δ) + foldCo δ K b * prodIn (rest k) x))| ≤ 1 / 2 := by
    rw [abs_mul, abs_sgn, one_mul, abs_mul, abs_of_pos foldEps_pos]
    unfold foldEps
    rw [← hB, inv_mul_le_iff₀ (by linarith)]
    linarith [abs_add_le (√(1 - δ)) (foldCo δ K b * prodIn (rest k) x)]
  have a4 := abs_le.1 a3
  show 1 / 2 + sgn z * (foldEps K b * (√(1 - δ) + foldCo δ K b * prodIn (rest k) x)) ∈ Set.Icc (0 : ℝ) 1
  constructor <;> linarith [a4.1, a4.2]

lemma foldLearner_cent (k : Fin K) (x : Pt K b → Bool) (ω : Unit) (z : Bool) :
    (foldLearner δ K b).cent coin k x ω z = sgn z * (foldEps K b * (√(1 - δ) + foldCo δ K b * prodIn (rest k) x)) := by
  show (1 / 2 + sgn z * (foldEps K b * (√(1 - δ) + foldCo δ K b * prodIn (rest k) x)))
    - ∫ y, (1 / 2 + sgn y * (foldEps K b * (√(1 - δ) + foldCo δ K b * prodIn (rest k) x))) ∂coin = _
  rw [integral_coin]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma foldLearner_sqInt : (foldLearner δ K b).SqInt coin (Measure.dirac ()) := fun _ => Integrable.of_finite

lemma foldCo_sq (h0 : 0 ≤ δ) : foldCo δ K b ^ 2 = δ / (b : ℝ) ^ (K - 1) := Real.sq_sqrt (div_nonneg h0 (by positivity))

/-- After averaging over the other fold nothing of what was learned is left. -/
lemma foldLearner_smooth {k l : Fin K} (h : k ≠ l) (x : Pt K b → Bool) (ω : Unit) (z : Bool) :
    (foldLearner δ K b).smooth coin k l x ω z = sgn z * (foldEps K b * √(1 - δ)) := by
  unfold KFold.smooth
  simp only [foldLearner_cent]
  have hl : l ∈ rest k := Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ _⟩
  have e : ∀ y : Pt K b → Bool, sgn z * (foldEps K b * (√(1 - δ) + foldCo δ K b * prodIn (rest k) (put (foldSet K b l) x y)))
      = sgn z * (foldEps K b * √(1 - δ)) + sgn z * (foldEps K b * (foldCo δ K b * prodIn ((rest k).erase l) x)) * inSum l y := fun y => by
    have e1 : prodIn (rest k) (put (foldSet K b l) x y) = inSum l y * prodIn ((rest k).erase l) x := by
      rw [← inSum_put_same l x y, ← prodIn_put (Finset.notMem_erase l (rest k)) x y]
      exact (Finset.mul_prod_erase (rest k) _ hl).symm
    rw [e1]; ring
  simp only [e]
  rw [integral_add (integrable_const _) (((memLp_fin _).integrable one_le_two).const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, mean_inSum, mul_zero, add_zero]

lemma foldLearner_common {k l : Fin K} (h : k ≠ l) : (foldLearner δ K b).common coin (Measure.dirac ()) k l = 0 := by
  unfold KFold.common
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
  show ((foldLearner δ K b).smooth coin k l q.1 q.2.1 q.2.2 - (foldLearner δ K b).smooth coin l k q.1 q.2.1 q.2.2) ^ 2 = 0
  rw [foldLearner_smooth h, foldLearner_smooth h.symm]; ring

/-- The effect of fold `l` on the held-out total of fold `k` is the product of all fold sums: the same in both directions. -/
lemma foldLearner_infl {k l : Fin K} (h : k ≠ l) (x : Pt K b → Bool) (ω : Unit) :
    (foldLearner δ K b).infl coin k l x ω = foldEps K b * foldCo δ K b * prodIn univ x := by
  unfold KFold.infl
  have e : ∀ i : Fin b, (foldLearner δ K b).J coin x ω (k, i) - (foldLearner δ K b).smooth coin k l x ω (x (k, i))
      = sgn (x (k, i)) * (foldEps K b * foldCo δ K b * prodIn (rest k) x) := fun i => by
    show (foldLearner δ K b).cent coin k x ω (x (k, i)) - _ = _
    rw [foldLearner_cent, foldLearner_smooth h]; ring
  simp only [e, ← Finset.sum_mul]
  have e2 : prodIn univ x = inSum k x * prodIn (rest k) x := (Finset.mul_prod_erase univ _ (Finset.mem_univ k)).symm
  rw [e2]
  change inSum k x * _ = _
  ring

lemma foldLearner_asym {k l : Fin K} (h : k ≠ l) : (foldLearner δ K b).asym coin (Measure.dirac ()) k l = 0 := by
  unfold KFold.asym
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
  show ((foldLearner δ K b).infl coin k l s.1 s.2 - (foldLearner δ K b).infl coin l k s.1 s.2) ^ 2 = 0
  rw [foldLearner_infl h, foldLearner_infl h.symm]; ring

lemma foldLearner_D (hK : 2 ≤ K) (hb : 1 ≤ b) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (foldLearner δ K b).D coin (Measure.dirac ()) = foldEps K b ^ 2 := by
  have hK0 : (K : ℝ) ≠ 0 := by have : K ≠ 0 := by omega
                               exact_mod_cast this
  have hB : (b : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ (by have : b ≠ 0 := by omega
                                                       exact_mod_cast this)
  have e : ∀ k : Fin K, ∫ q, (foldLearner δ K b).cent coin k q.1 q.2.1 q.2.2 ^ 2 ∂(dataLaw K b coin).prod ((Measure.dirac ()).prod coin)
      = foldEps K b ^ 2 := fun k => by
    simp only [foldLearner_cent]
    rw [integral_sgn_mul_sq fun x => foldEps K b * (√(1 - δ) + foldCo δ K b * prodIn (rest k) x)]
    have e1 : ∀ x : Pt K b → Bool, (foldEps K b * (√(1 - δ) + foldCo δ K b * prodIn (rest k) x)) ^ 2
        = foldEps K b ^ 2 * (1 - δ) + (foldEps K b ^ 2 * (2 * √(1 - δ) * foldCo δ K b)) * prodIn (rest k) x
          + (foldEps K b ^ 2 * (δ / (b : ℝ) ^ (K - 1))) * prodIn (rest k) x ^ 2 := fun x => by
      have s1 : √(1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
      rw [← foldCo_sq h0]
      calc _ = foldEps K b ^ 2 * (√(1 - δ) ^ 2 + 2 * √(1 - δ) * foldCo δ K b * prodIn (rest k) x
            + foldCo δ K b ^ 2 * prodIn (rest k) x ^ 2) := by ring
        _ = _ := by rw [s1]; ring
    simp only [e1]
    obtain ⟨m2, m1⟩ := prod_folds (K := K) (b := b) (rest k)
    have hne : (rest k).Nonempty := Finset.card_pos.1 (by rw [card_rest]; omega)
    rw [card_rest] at m2
    rw [integral_comb3 (integrable_const _) (((memLp_fin _).integrable one_le_two).const_mul _)
      ((memLp_fin (prodIn (rest k))).integrable_sq.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, m1 hne, m2]
    field_simp
    ring
  unfold KFold.D
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **The bound `(K-1) D` is attained by learners that see the folds**, for every `K ≥ 2`, `b ≥ 1` and `δ ∈ [0,1]`, with losses in `[0,1]`:
the cross-fold part is `(K-1) δ` times the within-fold part, which is positive, and it equals `(K-1)/2` times the mean disagreement. -/
theorem envelope_sharp_folds {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ A : KFold Bool Unit K b, (∀ k x ω z, A.loss k x ω z ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < A.D coin (Measure.dirac ()) ∧
      A.C coin (Measure.dirac ()) = ((K : ℝ) - 1) * δ * A.D coin (Measure.dirac ()) ∧
      A.C coin (Measure.dirac ()) = ((K : ℝ) - 1) / 2 * A.meanGap coin (Measure.dirac ()) := by
  have hK0 : (K : ℝ) ≠ 0 := by have : K ≠ 0 := by omega
                               exact_mod_cast this
  have hb0 : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  have hD := foldLearner_D (K := K) (b := b) hK hb h0 h1
  refine ⟨foldLearner δ K b, fun k x ω z => foldLearner_mem hb h0 h1 k x ω z, by rw [hD]; exact pow_pos foldEps_pos 2, ?_, ?_⟩
  · rw [hD, (foldLearner δ K b).C_eq_folds]
    have e : ∀ k l : Fin K, (if k = l then (0 : ℝ) else ∑ i : Fin b, ∑ j : Fin b, ∫ s, (foldLearner δ K b).J coin s.1 s.2 (k, i)
          * (foldLearner δ K b).J coin s.1 s.2 (l, j) ∂(dataLaw K b coin).prod (Measure.dirac ()))
        = foldEps K b ^ 2 * δ * b - if k = l then foldEps K b ^ 2 * δ * b else 0 := fun k l => by
      by_cases h : k = l
      · simp [h]
      · simp only [h, ite_false, sub_zero]
        rw [(foldLearner δ K b).fold_cross foldLearner_sqInt h]
        have e1 : ∀ s : (Pt K b → Bool) × Unit, (foldLearner δ K b).infl coin k l s.1 s.2 * (foldLearner δ K b).infl coin l k s.1 s.2
            = foldEps K b ^ 2 * (δ / (b : ℝ) ^ (K - 1)) * prodIn univ s.1 ^ 2 := fun s => by
          rw [foldLearner_infl h, foldLearner_infl (Ne.symm h), ← foldCo_sq h0]; ring
        simp only [e1]
        rw [mp_integral (f := fun x => foldEps K b ^ 2 * (δ / (b : ℝ) ^ (K - 1)) * prodIn univ x ^ 2)
          (measurePreserving_fst (μ := dataLaw K b coin) (ν := Measure.dirac ())) (measurable_of_finite _).aestronglyMeasurable,
          integral_const_mul, (prod_folds (K := K) (b := b) univ).1, Finset.card_univ, Fintype.card_fin]
        have h2 : (b : ℝ) ^ K = (b : ℝ) ^ (K - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        have h3 : (b : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ hb0
        rw [h2]; field_simp
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    field_simp
  · rw [(foldLearner δ K b).C_identity foldLearner_sqInt hK hb]
    have z : ∀ k l : Fin K, (if k = l then (0 : ℝ) else
        ((foldLearner δ K b).common coin (Measure.dirac ()) k l + (foldLearner δ K b).asym coin (Measure.dirac ()) k l / b)) = 0 := fun k l => by
      by_cases h : k = l
      · simp [h]
      · simp [h, foldLearner_common h, foldLearner_asym h]
    simp only [z, Finset.sum_const_zero, zero_div, sub_zero]
end
end Ladder
