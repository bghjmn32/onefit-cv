import Ladder.AnyEnvelope
/-! # The envelope is attained by a symmetric learner with losses in `[0,1]`

Observations are fair coins. The rule adds up the training coins and scores a fresh coin by the product of its sign with that sum.
It only looks at the multiset of training observations. For every `δ ∈ [0,1]` the cross-fold part equals `(K-1)/2` times the mean
disagreement, and equals `δ` times the within-fold part, which is positive. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Ladder

/-- The multiset of observations outside fold `k`. -/
def trainBag {Z : Type*} {K b : ℕ} (x : Pt K b → Z) (k : Fin K) : Multiset Z := ((univ.filter fun p : Pt K b => p.1 ≠ k).val).map x

lemma trainBag_congr {Z : Type*} {K b : ℕ} {x x' : Pt K b → Z} {k : Fin K} (h : ∀ p : Pt K b, p.1 ≠ k → x p = x' p) :
    trainBag x k = trainBag x' k := Multiset.map_congr rfl fun p hp => h p (Finset.mem_filter.1 hp).2

/-- `K`-fold cross-validation of a symmetric learning rule: `ℓ S z` is the loss at `z` after training on the multiset `S`. -/
def KFold.ofRule {Z : Type*} [MeasurableSpace Z] (K b : ℕ) (ℓ : Multiset Z → Z → ℝ)
    (hℓ : ∀ k : Fin K, Measurable fun q : (Pt K b → Z) × (Unit × Z) => ℓ (trainBag q.1 k) q.2.2) : KFold Z Unit K b where
  loss k x _ z := ℓ (trainBag x k) z
  meas := hℓ
  blind k x x' _ h := by funext z; rw [trainBag_congr h]

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two⟩

/-- `+1` for heads and `-1` for tails. -/
def sgn (z : Bool) : ℝ := if z then 1 else -1

lemma sgn_sq (z : Bool) : sgn z ^ 2 = 1 := by cases z <;> simp [sgn]
lemma abs_sgn (z : Bool) : |sgn z| = 1 := by cases z <;> simp [sgn]

lemma integral_coin (f : Bool → ℝ) : ∫ z, f z ∂coin = (f true + f false) / 2 := by
  have hf : ∀ z : Bool, Integrable f (Measure.dirac z) := fun z => integrable_dirac (by simp)
  have h2 : (2 : ENNReal)⁻¹ ≠ ⊤ := by simp
  unfold coin
  rw [integral_add_measure ((hf true).smul_measure h2) ((hf false).smul_measure h2), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

lemma integral_sgn : ∫ z, sgn z ∂coin = 0 := by rw [integral_coin]; simp [sgn]

/-- The symmetric rule `½ + ε·sgn z·(√(1-δ) + √(δ/|S|) ∑_{s ∈ S} sgn s)` with `ε = 1/(2(1+√|S|))`. -/
noncomputable def sumRule (δ : ℝ) (S : Multiset Bool) (z : Bool) : ℝ :=
  1 / 2 + (2 * (1 + √(Multiset.card S)))⁻¹ * (sgn z * (√(1 - δ) + √(δ / Multiset.card S) * (S.map sgn).sum))

lemma abs_sum_sgn_le (S : Multiset Bool) : |(S.map sgn).sum| ≤ Multiset.card S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have := abs_add_le (sgn a) (S.map sgn).sum
    rw [abs_sgn] at this
    linarith

/-- The losses lie in `[0,1]`, whatever the training multiset. -/
lemma sumRule_mem {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (S : Multiset Bool) (z : Bool) : sumRule δ S z ∈ Set.Icc (0 : ℝ) 1 := by
  set L : ℝ := (Multiset.card S : ℝ) with hL
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have a1 : |√(1 - δ)| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 (by linarith)
  have a2 : |√(δ / L) * (S.map sgn).sum| ≤ √L := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc √(δ / L) * |(S.map sgn).sum| ≤ √(δ / L) * L := mul_le_mul_of_nonneg_left (abs_sum_sgn_le S) (Real.sqrt_nonneg _)
      _ ≤ √L := by
        rcases hL0.eq_or_lt with h | h
        · rw [← h]; simp
        · rw [Real.sqrt_div h0, div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.2 h), Real.mul_self_sqrt hL0]
          have : √δ ≤ 1 := Real.sqrt_le_one.2 h1
          nlinarith
  have a3 : |sgn z * (√(1 - δ) + √(δ / L) * (S.map sgn).sum)| ≤ 1 + √L := by
    rw [abs_mul, abs_sgn, one_mul]
    exact (abs_add_le _ _).trans (add_le_add a1 a2)
  have a4 : 0 < 1 + √L := by have := Real.sqrt_nonneg L; linarith
  have a5 : |(2 * (1 + √L))⁻¹ * (sgn z * (√(1 - δ) + √(δ / L) * (S.map sgn).sum))| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  have a6 := abs_le.1 a5
  unfold sumRule
  constructor <;> linarith [a6.1, a6.2]

section
variable {K b : ℕ}

lemma measurable_any {β : Type*} [MeasurableSpace β] (f : (Pt K b → Bool) × (Unit × Bool) → β) : Measurable f := measurable_of_finite f

/-- `K`-fold cross-validation of the rule. -/
noncomputable def sumFold (δ : ℝ) (K b : ℕ) : KFold Bool Unit K b := KFold.ofRule K b (sumRule δ) fun _ => measurable_any _

/-- Sum of the signs outside fold `k`. -/
noncomputable def outSum (k : Fin K) (x : Pt K b → Bool) : ℝ := ∑ p ∈ univ.filter (fun p : Pt K b => p.1 ≠ k), sgn (x p)

lemma card_out (k : Fin K) : (univ.filter fun p : Pt K b => p.1 ≠ k).card = (K - 1) * b := by
  have h1 : (univ.filter fun p : Pt K b => p.1 ≠ k) = (univ.erase k) ×ˢ (univ : Finset (Fin b)) := by
    ext p; simp [Finset.mem_product]
  rw [h1, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp

/-- Scale and the two coefficients of the rule at training size `L = (K-1)b`. -/
noncomputable def sharpEps (K b : ℕ) : ℝ := (2 * (1 + √(((K - 1) * b : ℕ) : ℝ)))⁻¹
lemma sharpEps_pos : 0 < sharpEps K b := by unfold sharpEps; have := Real.sqrt_nonneg (((K - 1) * b : ℕ) : ℝ); positivity

lemma sumFold_loss (δ : ℝ) (k : Fin K) (x : Pt K b → Bool) (ω : Unit) (z : Bool) : (sumFold δ K b).loss k x ω z
    = 1 / 2 + sgn z * (sharpEps K b * (√(1 - δ) + √(δ / ((K - 1) * b : ℕ)) * outSum k x)) := by
  have h1 : Multiset.card (trainBag x k) = (K - 1) * b := by
    unfold trainBag; rw [Multiset.card_map]; exact card_out k
  have h2 : ((trainBag x k).map sgn).sum = outSum k x := by
    unfold trainBag outSum; rw [Multiset.map_map]; rfl
  show sumRule δ (trainBag x k) z = _
  unfold sumRule sharpEps
  rw [h1, h2]; ring

lemma sumFold_cent (δ : ℝ) (k : Fin K) (x : Pt K b → Bool) (ω : Unit) (z : Bool) : (sumFold δ K b).cent coin k x ω z
    = sgn z * (sharpEps K b * (√(1 - δ) + √(δ / ((K - 1) * b : ℕ)) * outSum k x)) := by
  unfold KFold.cent KFold.risk
  simp only [sumFold_loss]
  rw [integral_coin]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma sumFold_sqInt (δ : ℝ) : (sumFold δ K b).SqInt coin (Measure.dirac ()) := fun k => by
  refine Integrable.of_finite

/-! ### Second moments of signed sums -/

lemma memLp_fin {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ) :
    MemLp f 2 μ := by
  have hf : Measurable f := measurable_of_finite f
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact Integrable.of_finite

lemma integral_sgn_at (p : Pt K b) (f : Bool → ℝ) : ∫ x, f (x p) ∂dataLaw K b coin = ∫ z, f z ∂coin := by
  have h := measurePreserving_eval (fun _ : Pt K b => coin) p
  exact mp_integral h (measurable_of_finite f).aestronglyMeasurable

lemma sgn_orth {p q : Pt K b} (h : p ≠ q) : ∫ x, sgn (x p) * sgn (x q) ∂dataLaw K b coin = 0 := by
  have hm := mp_update coin p
  have hI : Integrable (fun x : Pt K b → Bool => sgn (x p) * sgn (x q)) (dataLaw K b coin) := by
    exact int_mul (memLp_fin _) (memLp_fin _)
  have hI' : Integrable (fun a : (Pt K b → Bool) × Bool => sgn (Function.update a.1 p a.2 p) * sgn (Function.update a.1 p a.2 q))
      ((dataLaw K b coin).prod coin) := hm.integrable_comp_of_integrable hI
  rw [← mp_integral hm hI.aestronglyMeasurable, integral_prod _ hI']
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.update_self, Function.update_of_ne (Ne.symm h), Pi.zero_apply]
  rw [integral_mul_const, integral_sgn, zero_mul]

/-- Second moment of a weighted sum of signs. -/
lemma sq_sum_sgn (s : Finset (Pt K b)) (c : Pt K b → ℝ) :
    ∫ x, (∑ p ∈ s, c p * sgn (x p)) ^ 2 ∂dataLaw K b coin = ∑ p ∈ s, c p ^ 2 := by
  rw [integral_sq_sum_orth s (fun p _ => memLp_fin _) fun p _ q _ hpq => ?_]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [mul_pow, sgn_sq, mul_one, integral_const, probReal_univ, one_smul]
  · have : ∀ x : Pt K b → Bool, c p * sgn (x p) * (c q * sgn (x q)) = c p * c q * (sgn (x p) * sgn (x q)) := fun x => by ring
    simp only [this]
    rw [integral_const_mul, sgn_orth hpq, mul_zero]

lemma mean_sum_sgn (s : Finset (Pt K b)) : ∫ x, ∑ p ∈ s, sgn (x p) ∂dataLaw K b coin = 0 := by
  rw [integral_finsetSum _ fun p _ => (memLp_fin _).integrable one_le_two]
  exact Finset.sum_eq_zero fun p _ => (integral_sgn_at p sgn).trans integral_sgn

/-- Data, the trivial randomness and a fresh coin: a square with the sign of the fresh coin factored out. -/
lemma integral_sgn_mul_sq (g : (Pt K b → Bool) → ℝ) :
    ∫ q : (Pt K b → Bool) × (Unit × Bool), (sgn q.2.2 * g q.1) ^ 2 ∂(dataLaw K b coin).prod ((Measure.dirac ()).prod coin)
      = ∫ x, g x ^ 2 ∂dataLaw K b coin := by
  simp only [mul_pow, sgn_sq, one_mul]
  exact mp_integral (f := fun x => g x ^ 2) (measurePreserving_fst (μ := dataLaw K b coin) (ν := (Measure.dirac ()).prod coin))
    (measurable_of_finite _).aestronglyMeasurable

/-! ### The two moments and the two dropped terms -/

lemma sumFold_D {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    (sumFold δ K b).D coin (Measure.dirac ()) = sharpEps K b ^ 2 := by
  have hL : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
  have hL' : (0 : ℝ) < ((K - 1) * b : ℕ) := by exact_mod_cast hL
  have hK0 : (K : ℝ) ≠ 0 := by have : K ≠ 0 := by omega
                               exact_mod_cast this
  have e : ∀ k : Fin K, ∫ q, (sumFold δ K b).cent coin k q.1 q.2.1 q.2.2 ^ 2 ∂(dataLaw K b coin).prod ((Measure.dirac ()).prod coin)
      = sharpEps K b ^ 2 := fun k => by
    simp only [sumFold_cent]
    rw [integral_sgn_mul_sq fun x => sharpEps K b * (√(1 - δ) + √(δ / ((K - 1) * b : ℕ)) * outSum k x)]
    have e1 : ∀ x : Pt K b → Bool, (sharpEps K b * (√(1 - δ) + √(δ / ((K - 1) * b : ℕ)) * outSum k x)) ^ 2
        = sharpEps K b ^ 2 * (1 - δ) + (sharpEps K b ^ 2 * (2 * √(1 - δ) * √(δ / ((K - 1) * b : ℕ)))) * outSum k x
          + (sharpEps K b ^ 2 * (δ / ((K - 1) * b : ℕ))) * outSum k x ^ 2 := fun x => by
      have s1 : √(1 - δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
      have s2 : √(δ / ((K - 1) * b : ℕ)) ^ 2 = δ / ((K - 1) * b : ℕ) := Real.sq_sqrt (div_nonneg h0 hL'.le)
      calc _ = sharpEps K b ^ 2 * (√(1 - δ) ^ 2 + 2 * √(1 - δ) * √(δ / ((K - 1) * b : ℕ)) * outSum k x
            + √(δ / ((K - 1) * b : ℕ)) ^ 2 * outSum k x ^ 2) := by ring
        _ = _ := by rw [s1, s2]; ring
    simp only [e1]
    have m1 : ∫ x, outSum k x ∂dataLaw K b coin = 0 := mean_sum_sgn _
    have m2 : ∫ x, outSum k x ^ 2 ∂dataLaw K b coin = ((K - 1) * b : ℕ) := by
      have := sq_sum_sgn (univ.filter fun p : Pt K b => p.1 ≠ k) fun _ => 1
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, card_out] at this
      exact this
    rw [integral_comb3 (integrable_const _) (((memLp_fin _).integrable one_le_two).const_mul _)
      ((memLp_fin (outSum k)).integrable_sq.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, m1, m2]
    field_simp
    ring
  unfold KFold.D
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Sum of the signs of fold `k`. -/
noncomputable def inSum (k : Fin K) (x : Pt K b → Bool) : ℝ := ∑ i : Fin b, sgn (x (k, i))

lemma outSum_eq (k : Fin K) (x : Pt K b → Bool) : outSum k x = (∑ p, sgn (x p)) - inSum k x := by
  have h := Finset.sum_filter_add_sum_filter_not (univ : Finset (Pt K b)) (fun p => p.1 ≠ k) fun p => sgn (x p)
  have h2 : ∑ p ∈ univ.filter (fun p : Pt K b => ¬ p.1 ≠ k), sgn (x p) = inSum k x := by
    unfold inSum
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k (fun m _ hm => by simp [hm]) fun h => absurd (Finset.mem_univ _) h]
    simp
  unfold outSum
  rw [← h, h2]; ring

lemma sumFold_gap {δ : ℝ} (h0 : 0 ≤ δ) {k l : Fin K} (hkl : k ≠ l) :
    (sumFold δ K b).gap coin (Measure.dirac ()) k l = sharpEps K b ^ 2 * (δ / ((K - 1) * b : ℕ)) * (2 * b) := by
  have hL' : (0 : ℝ) ≤ ((K - 1) * b : ℕ) := Nat.cast_nonneg _
  unfold KFold.gap
  have e : ∀ q : (Pt K b → Bool) × (Unit × Bool),
      ((sumFold δ K b).cent coin k q.1 q.2.1 q.2.2 - (sumFold δ K b).cent coin l q.1 q.2.1 q.2.2) ^ 2
      = (sgn q.2.2 * (sharpEps K b * √(δ / ((K - 1) * b : ℕ)) * (inSum l q.1 - inSum k q.1))) ^ 2 := fun q => by
    rw [sumFold_cent, sumFold_cent, outSum_eq, outSum_eq]; ring
  simp only [e]
  rw [integral_sgn_mul_sq fun x => sharpEps K b * √(δ / ((K - 1) * b : ℕ)) * (inSum l x - inSum k x)]
  have e2 : ∀ x : Pt K b → Bool, (sharpEps K b * √(δ / ((K - 1) * b : ℕ)) * (inSum l x - inSum k x)) ^ 2
      = sharpEps K b ^ 2 * (δ / ((K - 1) * b : ℕ)) *
        (∑ p ∈ (univ : Finset (Pt K b)), (if p.1 = l then 1 else if p.1 = k then -1 else 0) * sgn (x p)) ^ 2 := fun x => by
    have s2 : √(δ / ((K - 1) * b : ℕ)) ^ 2 = δ / ((K - 1) * b : ℕ) := Real.sq_sqrt (div_nonneg h0 hL')
    have s3 : ∑ p ∈ (univ : Finset (Pt K b)), (if p.1 = l then (1 : ℝ) else if p.1 = k then -1 else 0) * sgn (x p)
        = inSum l x - inSum k x := by
      have t : ∀ p : Pt K b, (if p.1 = l then (1 : ℝ) else if p.1 = k then -1 else 0) * sgn (x p)
          = (if p.1 = l then sgn (x p) else 0) - if p.1 = k then sgn (x p) else 0 := fun p => by
        by_cases h1 : p.1 = l
        · have h2 : p.1 ≠ k := fun h => hkl (h.symm.trans h1)
          simp only [h1, h2, ite_true, ite_false]
          have h3 : l ≠ k := Ne.symm hkl
          simp only [h3, ite_false]; ring
        · by_cases h2 : p.1 = k
          · simp only [h1, h2, ite_true, ite_false]
            simp only [hkl, ite_false]; ring
          · simp only [h1, h2, ite_false]; ring
      simp only [t, Finset.sum_sub_distrib]
      have u : ∀ m : Fin K, ∑ p : Pt K b, (if p.1 = m then sgn (x p) else 0) = inSum m x := fun m => by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single m (fun n _ hn => by simp [hn]) fun h => absurd (Finset.mem_univ _) h]
        simp [inSum]
      rw [u, u]
    rw [s3, mul_pow, mul_pow, s2]
  simp only [e2]
  rw [integral_const_mul, sq_sum_sgn]
  congr 1
  have t : ∀ p : Pt K b, (if p.1 = l then (1 : ℝ) else if p.1 = k then -1 else 0) ^ 2
      = (if p.1 = l then 1 else 0) + if p.1 = k then 1 else 0 := fun p => by
    by_cases h1 : p.1 = l
    · have h2 : p.1 ≠ k := fun h => hkl (h.symm.trans h1)
      have h3 : l ≠ k := Ne.symm hkl
      simp only [h1, h3, ite_true, ite_false]; ring
    · by_cases h2 : p.1 = k
      · simp only [h1, h2, ite_true, ite_false]
        simp only [hkl, ite_false]; ring
      · simp only [h1, h2, ite_false]; ring
  simp only [t, Finset.sum_add_distrib]
  have u : ∀ m : Fin K, ∑ p : Pt K b, (if p.1 = m then (1 : ℝ) else 0) = b := fun m => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m (fun n _ hn => by simp [hn]) fun h => absurd (Finset.mem_univ _) h]
    simp
  rw [u, u]; ring

/-- After averaging over the other fold, the two models agree. -/
lemma sumFold_smooth (δ : ℝ) {k l : Fin K} (hkl : k ≠ l) (x : Pt K b → Bool) (ω : Unit) (z : Bool) :
    (sumFold δ K b).smooth coin k l x ω z
      = sgn z * (sharpEps K b * (√(1 - δ) + √(δ / ((K - 1) * b : ℕ)) * ((∑ p, sgn (x p)) - inSum k x - inSum l x))) := by
  unfold KFold.smooth
  simp only [sumFold_cent]
  have e : ∀ y : Pt K b → Bool, outSum k (put (foldSet K b l) x y) = ((∑ p, sgn (x p)) - inSum k x - inSum l x)
      + ∑ p ∈ foldSet K b l, sgn (y p) := fun y => by
    have a1 : inSum k (put (foldSet K b l) x y) = inSum k x := by
      unfold inSum
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [put_not_mem fun h => hkl (mem_foldSet.1 h)]
    have a2 : ∀ w : Pt K b → Bool, ∑ p, sgn (w p) = ∑ p ∈ univ.filter (fun p : Pt K b => p.1 ≠ l), sgn (w p)
        + ∑ p ∈ foldSet K b l, sgn (w p) := fun w => by
      have h := Finset.sum_filter_add_sum_filter_not (univ : Finset (Pt K b)) (fun p => p.1 ≠ l) fun p => sgn (w p)
      have h' : univ.filter (fun p : Pt K b => ¬ p.1 ≠ l) = foldSet K b l := by ext p; simp [foldSet]
      rw [h'] at h
      exact h.symm
    have a3 : ∑ p ∈ foldSet K b l, sgn (x p) = inSum l x := by
      unfold foldSet inSum
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single l (fun n _ hn => by simp [hn])
        fun h => absurd (Finset.mem_univ _) h]
      simp
    have a4 : ∑ p ∈ univ.filter (fun p : Pt K b => p.1 ≠ l), sgn (put (foldSet K b l) x y p)
        = ∑ p ∈ univ.filter (fun p : Pt K b => p.1 ≠ l), sgn (x p) :=
      Finset.sum_congr rfl fun p hp => by rw [put_not_mem fun h => (Finset.mem_filter.1 hp).2 (mem_foldSet.1 h)]
    have a5 : ∑ p ∈ foldSet K b l, sgn (put (foldSet K b l) x y p) = ∑ p ∈ foldSet K b l, sgn (y p) :=
      Finset.sum_congr rfl fun p hp => by rw [put_mem hp]
    rw [outSum_eq, a1, a2 (put _ x y), a4, a5, a2 x, a3]
    ring
  simp only [e]
  have e2 : ∀ y : Pt K b → Bool, sgn z * (sharpEps K b * (√(1 - δ) + √(δ / ((K - 1) * b : ℕ)) *
        (((∑ p, sgn (x p)) - inSum k x - inSum l x) + ∑ p ∈ foldSet K b l, sgn (y p))))
      = sgn z * (sharpEps K b * (√(1 - δ) + √(δ / ((K - 1) * b : ℕ)) * ((∑ p, sgn (x p)) - inSum k x - inSum l x)))
        + sgn z * (sharpEps K b * √(δ / ((K - 1) * b : ℕ))) * ∑ p ∈ foldSet K b l, sgn (y p) := fun y => by ring
  simp only [e2]
  rw [integral_add (integrable_const _) (((memLp_fin _).integrable one_le_two).const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, mean_sum_sgn, mul_zero, add_zero]

lemma sumFold_common (δ : ℝ) {k l : Fin K} (hkl : k ≠ l) : (sumFold δ K b).common coin (Measure.dirac ()) k l = 0 := by
  unfold KFold.common
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
  show ((sumFold δ K b).smooth coin k l q.1 q.2.1 q.2.2 - (sumFold δ K b).smooth coin l k q.1 q.2.1 q.2.2) ^ 2 = 0
  rw [sumFold_smooth δ hkl, sumFold_smooth δ hkl.symm]; ring

lemma sumFold_infl (δ : ℝ) {k l : Fin K} (hkl : k ≠ l) (x : Pt K b → Bool) (ω : Unit) :
    (sumFold δ K b).infl coin k l x ω = sharpEps K b * √(δ / ((K - 1) * b : ℕ)) * (inSum k x * inSum l x) := by
  unfold KFold.infl
  have e : ∀ i : Fin b, (sumFold δ K b).J coin x ω (k, i) - (sumFold δ K b).smooth coin k l x ω (x (k, i))
      = sgn (x (k, i)) * (sharpEps K b * √(δ / ((K - 1) * b : ℕ)) * inSum l x) := fun i => by
    show (sumFold δ K b).cent coin k x ω (x (k, i)) - _ = _
    rw [sumFold_cent, sumFold_smooth δ hkl, outSum_eq]; ring
  simp only [e, ← Finset.sum_mul]
  change inSum k x * _ = _
  ring

lemma sumFold_asym (δ : ℝ) {k l : Fin K} (hkl : k ≠ l) : (sumFold δ K b).asym coin (Measure.dirac ()) k l = 0 := by
  unfold KFold.asym
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s => ?_)
  show ((sumFold δ K b).infl coin k l s.1 s.2 - (sumFold δ K b).infl coin l k s.1 s.2) ^ 2 = 0
  rw [sumFold_infl δ hkl, sumFold_infl δ hkl.symm]; ring

/-- **The constant `(K-1)/2` of the envelope is attained**, for every `K ≥ 2`, `b ≥ 1` and every `δ ∈ [0,1]`, by a symmetric learning
rule with losses in `[0,1]`: the cross-fold part is exactly `(K-1)/2` times the mean disagreement, and it is the fraction `δ` of the
within-fold part, which is positive. -/
theorem envelope_sharp {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ (ℓ : Multiset Bool → Bool → ℝ) (hℓ : ∀ k : Fin K, Measurable fun q : (Pt K b → Bool) × (Unit × Bool) => ℓ (trainBag q.1 k) q.2.2),
      (∀ S z, ℓ S z ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < (KFold.ofRule K b ℓ hℓ).D coin (Measure.dirac ()) ∧
      (KFold.ofRule K b ℓ hℓ).C coin (Measure.dirac ()) = ((K : ℝ) - 1) / 2 * (KFold.ofRule K b ℓ hℓ).meanGap coin (Measure.dirac ()) ∧
      (KFold.ofRule K b ℓ hℓ).C coin (Measure.dirac ()) = δ * (KFold.ofRule K b ℓ hℓ).D coin (Measure.dirac ()) := by
  refine ⟨sumRule δ, fun _ => measurable_any _, fun S z => sumRule_mem h0 h1 S z, ?_⟩
  change 0 < (sumFold δ K b).D coin (Measure.dirac ()) ∧ (sumFold δ K b).C coin (Measure.dirac ())
      = ((K : ℝ) - 1) / 2 * (sumFold δ K b).meanGap coin (Measure.dirac ()) ∧
    (sumFold δ K b).C coin (Measure.dirac ()) = δ * (sumFold δ K b).D coin (Measure.dirac ())
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hb0 : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  have hC : (sumFold δ K b).C coin (Measure.dirac ()) = ((K : ℝ) - 1) / 2 * (sumFold δ K b).meanGap coin (Measure.dirac ()) := by
    rw [(sumFold δ K b).C_identity (sumFold_sqInt δ) hK hb]
    have z : ∀ k l : Fin K, (if k = l then (0 : ℝ) else
        ((sumFold δ K b).common coin (Measure.dirac ()) k l + (sumFold δ K b).asym coin (Measure.dirac ()) k l / b)) = 0 := fun k l => by
      by_cases h : k = l
      · simp [h]
      · simp [h, sumFold_common δ h, sumFold_asym δ h]
    simp only [z, Finset.sum_const_zero, zero_div, sub_zero]
  have hD := sumFold_D (K := K) (b := b) h0 h1 hK hb
  refine ⟨by rw [hD]; exact pow_pos sharpEps_pos 2, hC, ?_⟩
  rw [hC, hD]
  have hG : (sumFold δ K b).meanGap coin (Measure.dirac ()) = sharpEps K b ^ 2 * (δ / ((K - 1) * b : ℕ)) * (2 * b) := by
    unfold KFold.meanGap
    have e : ∀ k l : Fin K, (if k = l then (0 : ℝ) else (sumFold δ K b).gap coin (Measure.dirac ()) k l)
        = sharpEps K b ^ 2 * (δ / ((K - 1) * b : ℕ)) * (2 * b)
          - if k = l then sharpEps K b ^ 2 * (δ / ((K - 1) * b : ℕ)) * (2 * b) else 0 := fun k l => by
      by_cases h : k = l
      · simp [h]
      · simp only [h, ite_false, sub_zero]; exact sumFold_gap h0 h
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    field_simp
  rw [hG]
  have hL : (((K - 1) * b : ℕ) : ℝ) = ((K : ℝ) - 1) * b := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hL]
  field_simp
end
end Ladder
