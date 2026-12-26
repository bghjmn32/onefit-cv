import CVNet.Estimable.Learner
import Mathlib.Probability.Distributions.Bernoulli
/-! # Which cross-model covariances can be estimated without bias

`c(S,S') = E J_S(Z_i) J_{S'}(Z_j)` has an unbiased estimator from `n` observations if and only if
`|S ∪ S'| + 2 ≤ n`: together, the two training sets have to leave out two observations.

* If: `Learner.pairStat`, four held-out losses of the two models. One formula for all measurable
  spaces, all symmetric learners with bounded loss and all populations.
* Only if: one classifier which is known to the statistic (`allOnes`), 0-1 loss, Bernoulli labels
  with an unknown success probability from any infinite set. The statistic may use the data in any
  way, retrain any number of times, and randomise. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

/-- `T` is an unbiased estimator of the number `θ` from the i.i.d. observations `(Z_v)`, `v : ι`, with law `P`,
and an independent random seed with law `ν`. -/
def UnbiasedAt {Z : Type u} [MeasurableSpace Z] {ι : Type v} [Fintype ι] {𝒰 : Type w} [MeasurableSpace 𝒰]
    (P : Measure Z) (ν : Measure 𝒰) (T : (ι → Z) × 𝒰 → ℝ) (θ : ℝ) : Prop :=
  Integrable T ((Measure.pi fun _ : ι => P).prod ν) ∧ ∫ q, T q ∂(Measure.pi fun _ : ι => P).prod ν = θ

/-! ## Two free observations are enough -/

namespace Learner
variable {Z : Type u} [MeasurableSpace Z] (A : Learner Z) (P : Measure Z) {ι : Type v}

/-- `{ℓ_S(Z_i) - ℓ_S(Z_a)} · {ℓ_{S'}(Z_j) - ℓ_{S'}(Z_b)}`: four losses of two models. It is computed from the
learner and the data; the population does not occur in it. -/
def pairStat (S S' : Finset ι) (i j a b : ι) (x : ι → Z) : ℝ :=
  (A.fit x S (x i) - A.fit x S (x a)) * (A.fit x S' (x j) - A.fit x S' (x b))

theorem bm_pairStat (S S' : Finset ι) (i j a b : ι) : BM (A.pairStat S S' i j a b) :=
  ((A.bm_fit S i).sub (A.bm_fit S a)).mul ((A.bm_fit S' j).sub (A.bm_fit S' b))

/-- If `a ≠ b` are used by neither model, `pairStat` has expectation exactly `c(S,S')`. -/
theorem integral_pairStat [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {S S' : Finset ι} {i j a b : ι}
    (hi : i ∈ S') (hj : j ∈ S) (ha : a ∉ S ∪ S') (hb : b ∉ S ∪ S') (hab : a ≠ b) :
    ∫ x, A.pairStat S S' i j a b x ∂Measure.pi (fun _ : ι => P) = A.crossCov P S S' i j := by
  simp only [Finset.mem_union, not_or] at ha hb
  have hia : i ≠ a := by rintro rfl; exact ha.2 hi
  have hib : i ≠ b := by rintro rfl; exact hb.2 hi
  have hja : j ≠ a := by rintro rfl; exact ha.1 hj
  have hjb : j ≠ b := by rintro rfl; exact hb.1 hj
  -- integrate out `Z_a`
  have s1 : ∀ x : ι → Z, ∫ z, A.pairStat S S' i j a b (Function.update x a z) ∂P
      = A.J P x S (x i) * (A.fit x S' (x j) - A.fit x S' (x b)) := fun x => by
    have e : ∀ z, A.pairStat S S' i j a b (Function.update x a z)
        = (A.fit x S (x i) - A.fit x S z) * (A.fit x S' (x j) - A.fit x S' (x b)) := fun z => by
      unfold pairStat
      rw [A.fit_update ha.1, A.fit_update ha.2, Function.update_self, Function.update_of_ne hia,
        Function.update_of_ne hja, Function.update_of_ne hab.symm]
    simp only [e]
    rw [integral_mul_const, integral_sub (BM.const _).integrable (A.bm_fit_right S x).integrable]
    simp [J, risk]
  -- integrate out `Z_b`
  have s2 : ∀ x : ι → Z, ∫ z, (A.J P (Function.update x b z) S (Function.update x b z i)
        * (A.fit (Function.update x b z) S' (Function.update x b z j)
          - A.fit (Function.update x b z) S' (Function.update x b z b))) ∂P
      = A.J P x S (x i) * A.J P x S' (x j) := fun x => by
    have e : ∀ z, A.J P (Function.update x b z) S (Function.update x b z i)
        * (A.fit (Function.update x b z) S' (Function.update x b z j)
          - A.fit (Function.update x b z) S' (Function.update x b z b))
        = A.J P x S (x i) * (A.fit x S' (x j) - A.fit x S' z) := fun z => by
      rw [A.fit_update hb.2, A.J_update P hb.1, Function.update_self, Function.update_of_ne hib,
        Function.update_of_ne hjb]
    simp only [e]
    rw [integral_const_mul, integral_sub (BM.const _).integrable (A.bm_fit_right S' x).integrable]
    simp [J, risk]
  rw [integral_resample P a (A.bm_pairStat S S' i j a b)]
  simp only [s1]
  rw [integral_resample P b ((A.bm_J P S i).mul ((A.bm_fit S' j).sub (A.bm_fit S' b)))]
  simp only [s2]
  rfl

end Learner

/-- **If two observations are left out by both training sets, the covariance has an unbiased
estimator.** The training sets `U`, `V`, the test points `k`, `l` and the two free points `a`, `b` are
chosen once; the same formula is then bounded and unbiased for every measurable space, every
symmetric learner with bounded loss and every population. -/
theorem crossCov_estimable {ι : Type v} [Fintype ι] [DecidableEq ι] {S S' : Finset ι} {i j : ι}
    (hi : i ∈ S' \ S) (hj : j ∈ S \ S') {n : ℕ} (hn : (S ∪ S').card + 2 ≤ n) :
    ∃ (U V : Finset (Fin n)) (k l a b : Fin n), a ≠ b ∧ a ∉ U ∪ V ∧ b ∉ U ∪ V ∧
      ∀ (Z : Type u) [MeasurableSpace Z] (A : Learner Z), BM (A.pairStat U V k l a b) ∧
        ∀ (P : Measure Z) [IsProbabilityMeasure P],
          ∫ x, A.pairStat U V k l a b x ∂Measure.pi (fun _ : Fin n => P) = A.crossCov P S S' i j := by
  have hi' := (Finset.mem_sdiff.1 hi).1
  have hj' := (Finset.mem_sdiff.1 hj).1
  obtain ⟨g, g1, g2, g3⟩ : ∃ g : ι → Fin n, Set.InjOn g ↑(S ∪ S') ∧ (∀ v ∈ S ∪ S', g v ∈
      (univ.filter fun y : Fin n => (y : ℕ) < (S ∪ S').card)) ∧ ∀ y ∈
      (univ.filter fun y : Fin n => (y : ℕ) < (S ∪ S').card), ∃ v ∈ S ∪ S', g v = y := by
    refine Learner.exists_block' ?_ (⟨0, by omega⟩ : Fin n)
    have : (univ.filter fun y : Fin n => (y : ℕ) < (S ∪ S').card).card = (S ∪ S').card := by
      rw [Fin.card_filter_val_lt]; omega
    exact this.symm
  let a : Fin n := ⟨(S ∪ S').card, by omega⟩
  let b : Fin n := ⟨(S ∪ S').card + 1, by omega⟩
  have hU : S.image g ∪ S'.image g = (S ∪ S').image g := (Finset.image_union _ _).symm
  have hlt : ∀ y ∈ S.image g ∪ S'.image g, (y : ℕ) < (S ∪ S').card := fun y hy => by
    rw [hU] at hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 (g2 v hv)).2
  have ha : a ∉ S.image g ∪ S'.image g := fun h => lt_irrefl _ (hlt a h)
  have hb : b ∉ S.image g ∪ S'.image g := fun h => by
    have := hlt b h
    simp only [b] at this
    omega
  have hab : a ≠ b := fun h => by
    have := congrArg Fin.val h
    simp only [a, b] at this
    omega
  refine ⟨S.image g, S'.image g, g i, g j, a, b, hab, ha, hb, fun Z _ A => ⟨A.bm_pairStat _ _ _ _ _ _, fun P _ => ?_⟩⟩
  rw [A.integral_pairStat P (Finset.mem_image_of_mem g hi') (Finset.mem_image_of_mem g hj') ha hb hab]
  exact A.crossCov_image P hi' hj' g1

/-! ## One classifier rules out everything beyond that -/

/-- The Bernoulli law of a label: `true` with probability `p` (Mathlib's `bernoulliMeasure`). -/
noncomputable abbrev biasedCoin (p : unitInterval) : Measure Bool := bernoulliMeasure true false p

/-- A classifier without features: predict `true` if all training labels are `true`, and `false`
otherwise. -/
def allOnesPred (S : Multiset Bool) : Bool := decide (∀ y ∈ S, y = true)

/-- The classifier `allOnesPred` under 0-1 loss. -/
def allOnes : Learner Bool where
  loss S z := if allOnesPred S = z then 0 else 1
  meas _ := measurable_of_countable _
  bdd _ := ⟨1, fun S _ z => by split_ifs <;> simp⟩

/-- A label as a number. -/
def labelVal (z : Bool) : ℝ := if z then 1 else 0

/-- The product of the labels in `S`. -/
def prodLabels {ι : Type v} (x : ι → Bool) (S : Finset ι) : ℝ := ∏ v ∈ S, labelVal (x v)

theorem prodLabels_eq {ι : Type v} (x : ι → Bool) (S : Finset ι) :
    prodLabels x S = if ∀ v ∈ S, x v = true then 1 else 0 := by
  unfold prodLabels labelVal
  exact Finset.prod_boole

theorem prodLabels_mul {ι : Type v} [DecidableEq ι] (x : ι → Bool) (S S' : Finset ι) :
    prodLabels x S * prodLabels x S' = prodLabels x (S ∪ S') := by
  have e : (∀ v ∈ S ∪ S', x v = true) ↔ (∀ v ∈ S, x v = true) ∧ ∀ v ∈ S', x v = true := by
    simp only [Finset.mem_union, or_imp, forall_and]
  rw [prodLabels_eq, prodLabels_eq, prodLabels_eq]
  by_cases h : ∀ v ∈ S, x v = true
  · by_cases h' : ∀ v ∈ S', x v = true
    · rw [ite_eq_left h, ite_eq_left h', ite_eq_left (e.2 ⟨h, h'⟩), mul_one]
    · rw [ite_eq_right h', ite_eq_right fun a => h' (e.1 a).2, mul_zero]
  · rw [ite_eq_right h, ite_eq_right fun a => h (e.1 a).1, zero_mul]

theorem allOnes_fit {ι : Type v} (x : ι → Bool) (S : Finset ι) (z : Bool) :
    allOnes.fit x S z = prodLabels x S + labelVal z - 2 * labelVal z * prodLabels x S := by
  have h : allOnesPred (S.val.map x) = decide (∀ v ∈ S, x v = true) := by
    unfold allOnesPred
    congr 1
    simp
  show (if allOnesPred (S.val.map x) = z then (0 : ℝ) else 1) = _
  rw [h, prodLabels_eq]
  by_cases h1 : ∀ v ∈ S, x v = true
  · rw [ite_eq_left h1, decide_eq_true h1]; cases z <;> simp [labelVal]; norm_num
  · rw [ite_eq_right h1, decide_eq_false h1]; cases z <;> simp [labelVal]

/-- The centred loss of the classifier: `J_S(z) = (z - p)(1 - 2 ∏_{v ∈ S} Z_v)`. -/
theorem allOnes_J {ι : Type v} (p : unitInterval) (x : ι → Bool) (S : Finset ι) (z : Bool) :
    allOnes.J (biasedCoin p) x S z = (labelVal z - p) * (1 - 2 * prodLabels x S) := by
  unfold Learner.J Learner.risk
  rw [integral_bernoulliMeasure]
  simp only [allOnes_fit, smul_eq_mul]
  cases z <;> simp [labelVal] <;> ring

/-- Mixed moments of independent labels. -/
theorem coin_moment {ι : Type v} [Fintype ι] [DecidableEq ι] (p : unitInterval) {i j : ι} (hij : i ≠ j) (V : Finset ι) :
    ∫ x, (labelVal (x i) - p) * (labelVal (x j) - p) * prodLabels x V ∂Measure.pi (fun _ : ι => biasedCoin p)
      = (if i ∈ V then 1 - (p : ℝ) else 0) * (if j ∈ V then 1 - (p : ℝ) else 0) * (p : ℝ) ^ V.card := by
  let g : ι → Bool → ℝ := fun v z => (if v ∈ ({i, j} : Finset ι) then labelVal z - p else 1) * (if v ∈ V then labelVal z else 1)
  have h1 : ∀ x : ι → Bool, (labelVal (x i) - p) * (labelVal (x j) - p) * prodLabels x V = ∏ v, g v (x v) := fun x => by
    simp only [g]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter,
      Finset.prod_pair hij]
    rfl
  have h2 : ∀ v, ∫ z, g v z ∂biasedCoin p = (if v ∈ ({i, j} : Finset ι) then (if v ∈ V then 1 - (p : ℝ) else 0) else 1)
      * (if v ∈ V then (p : ℝ) else 1) := fun v => by
    rw [integral_bernoulliMeasure]
    simp only [g, smul_eq_mul]
    by_cases a : v ∈ ({i, j} : Finset ι) <;> by_cases b : v ∈ V <;> simp only [a, b, ite_true, ite_false, labelVal] <;>
      simp <;> ring
  simp only [h1]
  rw [integral_fintype_prod_eq_prod]
  simp only [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter,
    Finset.prod_pair hij, Finset.prod_const]

/-- For the classifier, `c(S,S') = 4 p^{|S ∪ S'|} (1-p)²`: a polynomial of degree `|S ∪ S'| + 2`. -/
theorem crossCov_allOnes {ι : Type v} [Fintype ι] [DecidableEq ι] {S S' : Finset ι} {i j : ι}
    (hi : i ∈ S' \ S) (hj : j ∈ S \ S') (p : unitInterval) :
    allOnes.crossCov (biasedCoin p) S S' i j = 4 * (p : ℝ) ^ (S ∪ S').card * (1 - p) ^ 2 := by
  simp only [Finset.mem_sdiff] at hi hj
  have hij : i ≠ j := by rintro rfl; exact hi.2 hj.1
  have e : ∀ x : ι → Bool, allOnes.J (biasedCoin p) x S (x i) * allOnes.J (biasedCoin p) x S' (x j)
      = (labelVal (x i) - p) * (labelVal (x j) - p) * prodLabels x ∅ - 2 * ((labelVal (x i) - p) * (labelVal (x j) - p) * prodLabels x S)
        - 2 * ((labelVal (x i) - p) * (labelVal (x j) - p) * prodLabels x S')
        + 4 * ((labelVal (x i) - p) * (labelVal (x j) - p) * prodLabels x (S ∪ S')) := fun x => by
    rw [allOnes_J, allOnes_J, ← prodLabels_mul]
    simp only [prodLabels, Finset.prod_empty]
    ring
  have hint : ∀ f : (ι → Bool) → ℝ, Integrable f (Measure.pi fun _ : ι => biasedCoin p) := fun f => Integrable.of_finite
  unfold Learner.crossCov
  simp only [e]
  rw [integral_add (hint _) (hint _), integral_sub (hint _) (hint _), integral_sub (hint _) (hint _),
    integral_const_mul, integral_const_mul, integral_const_mul, coin_moment p hij, coin_moment p hij,
    coin_moment p hij, coin_moment p hij]
  simp only [Finset.mem_union, hi.1, hi.2, hj.1, hj.2, Finset.notMem_empty, or_true, true_or, ite_true, ite_false]
  ring

/-- The expectation of any function of `n` labels is a polynomial in `p` of degree at most `n`. -/
theorem coin_expectation {ι : Type v} [Fintype ι] (a : (ι → Bool) → ℝ) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ Fintype.card ι ∧
      ∀ p : unitInterval, ∫ x, a x ∂Measure.pi (fun _ : ι => biasedCoin p) = q.eval (p : ℝ) := by
  classical
  refine ⟨∑ x : ι → Bool, Polynomial.C (a x) * ∏ v, (if x v then Polynomial.X else 1 - Polynomial.X), ?_, fun p => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans (by simp)
    split_ifs
    · exact Polynomial.natDegree_X_le
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · rw [integral_fintype Integrable.of_finite, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, smul_eq_mul, mul_comm]
    congr 1
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    have h : ∀ z : Bool, ((biasedCoin p) {z}).toReal = Polynomial.eval (p : ℝ) (if z then Polynomial.X else 1 - Polynomial.X) := by
      intro z
      cases z
      · simp
      · simp
    exact h (x v)

/-- No statistic of the labels `(Z_v)`, `v : ι`, randomised or not, is unbiased for a polynomial in `p` of degree
larger than the number of labels, even if this is only asked for infinitely many `p`. -/
theorem no_unbiased_of_degree {ι : Type v} [Fintype ι] {q : Polynomial ℝ} (hq : Fintype.card ι < q.natDegree)
    {I : Set unitInterval} (hI : I.Infinite) {𝒰 : Type w} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [SFinite ν]
    (T : (ι → Bool) × 𝒰 → ℝ) : ¬ ∀ p ∈ I, UnbiasedAt (biasedCoin p) ν T (q.eval (p : ℝ)) := by
  intro h
  obtain ⟨r, hr, hr'⟩ := coin_expectation fun x : ι → Bool => ∫ t, T (x, t) ∂ν
  have key : ∀ p ∈ I, r.eval (p : ℝ) = q.eval (p : ℝ) := fun p hp => by
    obtain ⟨h1, h2⟩ := h p hp
    rw [← hr', ← h2, integral_prod T h1]
  have hrq : r = q := by
    refine Polynomial.eq_of_infinite_eval_eq r q ((hI.image (Subtype.val_injective.injOn)).mono ?_)
    rintro _ ⟨p, hp, rfl⟩
    exact key p hp
  rw [hrq] at hr
  exact absurd hr (not_le.2 hq)

/-- `4 p^u (1-p)²` as a polynomial, and its degree. -/
theorem natDegree_cov {c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    (Polynomial.C c * Polynomial.X ^ m * (1 - Polynomial.X) ^ 2 : Polynomial ℝ).natDegree = m + 2 := by
  have h : (Polynomial.C c * Polynomial.X ^ m * (1 - Polynomial.X) ^ 2 : Polynomial ℝ)
      = Polynomial.C c * Polynomial.X ^ m * (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [Polynomial.C_1]; ring
  rw [h, Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.2 hc) (pow_ne_zero _ Polynomial.X_ne_zero))
    (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)), Polynomial.natDegree_C_mul_X_pow m c hc,
    Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]

/-- **If the training sets do not leave out two observations, no statistic is unbiased.** The learner is one
fixed classifier under 0-1 loss, known to the statistic; the labels are Bernoulli with success
probability in an arbitrary infinite set `I`; `T` is any integrable function of the `n` labels and of a
random seed, so it may retrain as often as it likes. -/
theorem crossCov_not_estimable {ι : Type v} [Fintype ι] [DecidableEq ι] {S S' : Finset ι} {i j : ι}
    (hi : i ∈ S' \ S) (hj : j ∈ S \ S') {n : ℕ} (hn : n < (S ∪ S').card + 2)
    {I : Set unitInterval} (hI : I.Infinite) {𝒰 : Type w} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (T : (Fin n → Bool) × 𝒰 → ℝ) :
    ¬ ∀ p ∈ I, UnbiasedAt (biasedCoin p) ν T (allOnes.crossCov (biasedCoin p) S S' i j) := by
  have h := no_unbiased_of_degree (ι := Fin n) (q := Polynomial.C 4 * Polynomial.X ^ (S ∪ S').card * (1 - Polynomial.X) ^ 2)
    (by rw [natDegree_cov (by norm_num), Fintype.card_fin]; exact hn) hI ν T
  intro h'
  refine h fun p hp => ?_
  have := h' p hp
  rw [crossCov_allOnes hi hj p] at this
  simpa using this

/-- The same for statistics that are not randomised. -/
theorem crossCov_not_estimable' {ι : Type v} [Fintype ι] [DecidableEq ι] {S S' : Finset ι} {i j : ι}
    (hi : i ∈ S' \ S) (hj : j ∈ S \ S') {n : ℕ} (hn : n < (S ∪ S').card + 2)
    {I : Set unitInterval} (hI : I.Infinite) (T : (Fin n → Bool) → ℝ) :
    ¬ ∀ p ∈ I, ∫ x, T x ∂Measure.pi (fun _ : Fin n => biasedCoin p) = allOnes.crossCov (biasedCoin p) S S' i j := by
  intro h
  refine crossCov_not_estimable hi hj hn hI (Measure.dirac ()) (fun q => T q.1) fun p hp => ?_
  refine ⟨(Integrable.of_finite (f := T)).comp_fst _, ?_⟩
  rw [integral_fun_fst, h p hp]
  simp

/-! ## The boundary -/

/-- The number `θ A P` has an unbiased estimator from `n` observations: for every learner `A` there is a
statistic, which may be chosen with full knowledge of `A` and may be randomised, that is unbiased for
every population `P`. -/
def Estimable (Z : Type) [MeasurableSpace Z] (n : ℕ) (θ : Learner Z → Measure Z → ℝ) : Prop :=
  ∀ A : Learner Z, ∃ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (_ : IsProbabilityMeasure ν)
    (T : (Fin n → Z) × 𝒰 → ℝ), ∀ (P : Measure Z) [IsProbabilityMeasure P], UnbiasedAt P ν T (θ A P)

/-- **The boundary.** Let `S`, `S'` be training sets with `i ∈ S' \ S` and `j ∈ S \ S'`. For `n` observations the
following are equivalent.
1. For every measurable space there is one construction `T`, a function of the learner and of the data,
   that is bounded and unbiased for `c(S,S')`, for all learners and all populations.
2. For labels in `{false, true}` and every learner separately there is a statistic, possibly randomised,
   that is unbiased for every population.
3. For the one classifier `allOnes` under 0-1 loss there is a statistic, possibly randomised, that is unbiased
   for infinitely many success probabilities.
4. Together, the two training sets leave out at least two of `n` observations: `|S ∪ S'| + 2 ≤ n`. -/
theorem crossCov_estimable_tfae {ι : Type v} [Fintype ι] [DecidableEq ι] {S S' : Finset ι} {i j : ι}
    (hi : i ∈ S' \ S) (hj : j ∈ S \ S') (n : ℕ) :
    List.TFAE [
      ∀ (Z : Type) [MeasurableSpace Z], ∃ T : Learner Z → (Fin n → Z) → ℝ, ∀ A : Learner Z, BM (T A) ∧
        ∀ (P : Measure Z) [IsProbabilityMeasure P],
          ∫ x, T A x ∂Measure.pi (fun _ : Fin n => P) = A.crossCov P S S' i j,
      Estimable Bool n fun A P => A.crossCov P S S' i j,
      ∃ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (_ : IsProbabilityMeasure ν)
        (T : (Fin n → Bool) × 𝒰 → ℝ) (I : Set unitInterval), I.Infinite ∧
          ∀ p ∈ I, UnbiasedAt (biasedCoin p) ν T (allOnes.crossCov (biasedCoin p) S S' i j),
      (S ∪ S').card + 2 ≤ n] := by
  tfae_have 1 → 2 := fun h A => by
    obtain ⟨T, hT⟩ := h Bool
    refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun q => T A q.1, fun P _ => ⟨?_, ?_⟩⟩
    · exact ((hT A).1.integrable).comp_fst _
    · rw [integral_fun_fst, (hT A).2 P]; simp
  tfae_have 2 → 3 := fun h => by
    obtain ⟨𝒰, m, ν, hν, T, hT⟩ := h allOnes
    exact ⟨𝒰, m, ν, hν, T, Set.univ,
      Set.infinite_univ_iff.2 (Set.infinite_coe_iff.2 (Set.Icc_infinite zero_lt_one)), fun p _ => hT (biasedCoin p)⟩
  tfae_have 3 → 4 := by
    rintro ⟨𝒰, m, ν, hν, T, I, hI, hT⟩
    by_contra hn
    exact crossCov_not_estimable hi hj (not_le.1 hn) hI ν T hT
  tfae_have 4 → 1 := fun hn Z _ => by
    obtain ⟨U, V, k, l, a, b, -, -, -, h⟩ := crossCov_estimable.{0} hi hj hn
    exact ⟨fun A => A.pairStat U V k l a b, fun A => h Z A⟩
  tfae_finish

/-- **`c(S,S')` has an unbiased estimator from `n` observations if and only if `|S ∪ S'| + 2 ≤ n`.** -/
theorem crossCov_estimable_iff {ι : Type v} [Fintype ι] [DecidableEq ι] {S S' : Finset ι} {i j : ι}
    (hi : i ∈ S' \ S) (hj : j ∈ S \ S') (n : ℕ) :
    (∀ (Z : Type) [MeasurableSpace Z], Estimable Z n fun A P => A.crossCov P S S' i j) ↔
      (S ∪ S').card + 2 ≤ n := by
  refine ⟨fun h => ((crossCov_estimable_tfae hi hj n).out 2 4).1 (h Bool), fun hn Z _ A => ?_⟩
  have h1 := ((crossCov_estimable_tfae hi hj n).out 4 1).1 hn
  obtain ⟨T, hT⟩ := h1 Z
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun q => T A q.1, fun P _ => ⟨?_, ?_⟩⟩
  · exact ((hT A).1.integrable).comp_fst _
  · rw [integral_fun_fst, (hT A).2 P]; simp

/-- From the sample itself: an unbiased estimator exists if and only if at least two observations are in neither training
set. -/
theorem crossCov_estimable_self_iff {ι : Type v} [Fintype ι] [DecidableEq ι] {S S' : Finset ι} {i j : ι}
    (hi : i ∈ S' \ S) (hj : j ∈ S \ S') :
    (∀ (Z : Type) [MeasurableSpace Z], Estimable Z (Fintype.card ι) fun A P => A.crossCov P S S' i j) ↔
      2 ≤ (S ∪ S')ᶜ.card := by
  have hc := Finset.card_compl_add_card (S ∪ S')
  exact (crossCov_estimable_iff hi hj _).trans ⟨fun h => by omega, fun h => by omega⟩

/-- The condition in terms of the sizes `s = |S|`, `t = |S'|`, `m = |S ∩ S'|`: `s + t - m + 2 ≤ n`. -/
theorem card_union_iff {ι : Type v} [DecidableEq ι] (S S' : Finset ι) (n : ℕ) :
    (S ∪ S').card + 2 ≤ n ↔ S.card + S'.card + 2 ≤ n + (S ∩ S').card := by
  have := Finset.card_union_add_card_inter S S'
  omega

end CVNet
