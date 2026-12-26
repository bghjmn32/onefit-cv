import CVNet.Estimable.Boundary
/-! # `K`-fold cross-validation is two observations short

One run of `K`-fold cross-validation on `n = K b` observations. Any two training sets together contain all
observations, so the cross-fold covariance `C` has no unbiased estimator from these observations,
whatever is stored and however often models are retrained (`kfold_not_estimable`); the same holds for
`s² = n E(R̂ - R̄)²`, the variance an error bar needs. Exactly two observations are missing:
`C` has an unbiased estimator from `N` observations if and only if `K b + 2 ≤ N`
(`kfold_cov_estimable_iff`). In the example the missing term is not small (`allOnes_missing_term`). -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

namespace Learner
variable {Z : Type u} [MeasurableSpace Z] (A : Learner Z) (P : Measure Z) {K b : ℕ}

/-- The `K`-fold procedure of a symmetric learner: the model of fold `k`, after deletion of the points in `B`, is
the learner applied to the observations outside fold `k` and outside `B`. -/
noncomputable def kfold (A : Learner Z) (K b : ℕ) : CVArray Z K b where
  φ x k B ζ := A.fit x (GDSpec.trainPts k B) ζ
  reads k B B' x x' hB hx := by
    have e : GDSpec.trainPts k B = GDSpec.trainPts k B' := by
      ext p
      simp only [GDSpec.trainPts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun h => not_congr (hB p h)
    funext ζ
    unfold fit
    rw [← e]
    refine congrArg (fun S => A.loss S ζ) (Multiset.map_congr rfl fun p hp => ?_)
    have := (Finset.mem_filter.1 hp).2
    exact hx p this.1 this.2
  meas k B := A.measurable_fit _

/-- The fold models are the learner applied to the multiset of their training points. -/
theorem kfold_φ (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z) :
    (A.kfold K b).φ x k B ζ = A.loss ((GDSpec.trainPts k B).val.map x) ζ := rfl

theorem kfold_J (x : Pt K b → Z) (p : Pt K b) (B : Finset (Pt K b)) :
    (A.kfold K b).J P x p B = A.J P x (GDSpec.trainPts p.1 B) (x p) := rfl

theorem kfold_bdd : ∃ M : ℝ, ∀ (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z),
    |(A.kfold K b).φ x k B ζ| ≤ M := by
  obtain ⟨M, hM⟩ := A.bdd_fit_all (ι := Pt K b)
  exact ⟨M, fun x k B ζ => hM x _ ζ⟩

end Learner

/-! ## The training sets of `K`-fold cross-validation -/

section Sets
variable {K b : ℕ}

theorem mem_trainPts {k : Fin K} {B : Finset (Pt K b)} {p : Pt K b} :
    p ∈ GDSpec.trainPts k B ↔ p.1 ≠ k ∧ p ∉ B := by
  simp [GDSpec.trainPts]

theorem card_trainPts (k : Fin K) : (GDSpec.trainPts (b := b) k ∅).card = (K - 1) * b := by
  have : GDSpec.trainPts (b := b) k ∅ = (univ.erase k) ×ˢ (univ : Finset (Fin b)) := by
    ext p; simp [mem_trainPts]
  rw [this, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ k)]
  simp

theorem card_trainPts_del {k : Fin K} {q : Pt K b} (h : q.1 ≠ k) :
    (GDSpec.trainPts k {q}).card = (K - 1) * b - 1 := by
  have : GDSpec.trainPts k {q} = (GDSpec.trainPts k ∅).erase q := by
    ext p; simp [mem_trainPts, and_comm]
  rw [this, Finset.card_erase_of_mem (mem_trainPts.2 ⟨h, Finset.notMem_empty _⟩), card_trainPts]

/-- Deleting points of the other fold does not change the common training points. -/
theorem card_inter_trainPts {k l : Fin K} (hkl : k ≠ l) {B B' : Finset (Pt K b)} (hB : ∀ r ∈ B, r.1 = l)
    (hB' : ∀ r ∈ B', r.1 = k) : (GDSpec.trainPts k B ∩ GDSpec.trainPts l B').card = (K - 2) * b := by
  have : GDSpec.trainPts k B ∩ GDSpec.trainPts l B' = ((univ.erase k).erase l) ×ˢ (univ : Finset (Fin b)) := by
    ext p
    simp only [Finset.mem_inter, mem_trainPts, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨⟨h1, fun h => h2 (hB p h)⟩, h2, fun h => h1 (hB' p h)⟩
  rw [this, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hkl.symm, Finset.mem_univ l⟩),
    Finset.card_erase_of_mem (Finset.mem_univ k)]
  simp [Nat.sub_sub]

/-- Two training sets of one run contain all observations. -/
theorem union_trainPts {k l : Fin K} (hkl : k ≠ l) :
    GDSpec.trainPts (b := b) k ∅ ∪ GDSpec.trainPts l ∅ = univ := by
  ext p
  simp only [Finset.mem_union, mem_trainPts, Finset.notMem_empty, not_false_iff, and_true, Finset.mem_univ, iff_true]
  by_contra h
  push Not at h
  exact hkl (h.1.symm.trans h.2)

theorem card_points : (univ : Finset (Pt K b)).card = K * b := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem sum_offFold (c : ℝ) (p : Pt K b) :
    ∑ q : Pt K b, (if p.1 = q.1 then 0 else c) = ((K : ℝ) - 1) * b * c := by
  have h : ∀ q : Pt K b, (if p.1 = q.1 then 0 else c) = c - (if p.1 = q.1 then c else 0) := fun q => by
    split_ifs <;> simp
  have h2 : ∑ q : Pt K b, (if p.1 = q.1 then c else 0) = b * c := by
    rw [Fintype.sum_prod_type]
    change ∑ x : Fin K, ∑ _y : Fin b, (if p.1 = x then c else 0) = _
    simp
  simp only [h, Finset.sum_sub_distrib]
  rw [h2]
  simp only [Finset.sum_const, card_points, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem testPoint_mem {k l : Fin K} (hkl : k ≠ l) {i : Fin b} {B B' : Finset (Pt K b)} (h : (k, i) ∉ B') :
    ((k, i) : Pt K b) ∈ GDSpec.trainPts l B' \ GDSpec.trainPts k B := by
  simp only [Finset.mem_sdiff, mem_trainPts]
  exact ⟨⟨hkl, h⟩, fun a => a.1 rfl⟩

end Sets

/-! ## The cross-fold term of a symmetric learner -/

namespace Learner
variable {Z : Type u} [MeasurableSpace Z] (A : Learner Z) (P : Measure Z) [IsProbabilityMeasure P] {K b : ℕ}

theorem Cn_kfold_sum : (A.kfold K b).Cn P = (∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else
    A.crossCov P (GDSpec.trainPts p.1 ∅) (GDSpec.trainPts q.1 ∅) p q) / ((K : ℝ) * b) := by
  obtain ⟨M, hM⟩ := A.kfold_bdd (K := K) (b := b)
  rw [(A.kfold K b).Cn_eq P hM]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.1 = q.1
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ← (A.kfold K b).integral_J_mul_diff P hM h]
    rfl

/-- For a symmetric learner the cross-fold term is one covariance, `C = L · c(S_k, S_l)` with `L = (K-1) b`:
all pairs of points in different folds contribute the same. -/
theorem Cn_kfold (k l : Fin K) (hkl : k ≠ l) (i j : Fin b) :
    (A.kfold K b).Cn P
      = ((K : ℝ) - 1) * b * A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l ∅) (k, i) (l, j) := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := k.2; omega)
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := i.2; omega)
  set c := A.crossCov P (GDSpec.trainPts k ∅) (GDSpec.trainPts l ∅) (k, i) (l, j) with hc
  have h : ∀ p q : Pt K b, (if p.1 = q.1 then 0 else
      A.crossCov P (GDSpec.trainPts p.1 ∅) (GDSpec.trainPts q.1 ∅) p q) = if p.1 = q.1 then 0 else c := fun p q => by
    by_cases h : p.1 = q.1
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      exact A.crossCov_eq_of_card P (testPoint_mem h (Finset.notMem_empty _)) (testPoint_mem (Ne.symm h) (Finset.notMem_empty _))
        (testPoint_mem hkl (Finset.notMem_empty _)) (testPoint_mem hkl.symm (Finset.notMem_empty _))
        (by rw [card_trainPts, card_trainPts]) (by rw [card_trainPts, card_trainPts])
        (by rw [card_inter_trainPts h (by simp) (by simp), card_inter_trainPts hkl (by simp) (by simp)])
  rw [A.Cn_kfold_sum P]
  simp only [h, sum_offFold, Finset.sum_const, card_points, nsmul_eq_mul, Nat.cast_mul]
  field_simp

end Learner

/-! ## No unbiased estimator from the data of the run -/

section Coin
variable {K b : ℕ}

theorem Cn_allOnes (hK : 2 ≤ K) (hb : 1 ≤ b) (p : unitInterval) :
    (allOnes.kfold K b).Cn (biasedCoin p) = 4 * (((K : ℝ) - 1) * b) * (p : ℝ) ^ (K * b) * (1 - p) ^ 2 := by
  have hkl : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := by simp
  rw [allOnes.Cn_kfold (biasedCoin p) ⟨0, by omega⟩ ⟨1, by omega⟩ hkl ⟨0, by omega⟩ ⟨0, by omega⟩,
    crossCov_allOnes (testPoint_mem hkl (Finset.notMem_empty _)) (testPoint_mem hkl.symm (Finset.notMem_empty _)),
    union_trainPts hkl, card_points]
  ring

/-- The loss variance of the classifier is `p (1-p)`, whatever it predicts. -/
theorem Dn_allOnes (hK : 2 ≤ K) (p : unitInterval) :
    (allOnes.kfold K b).Dn (biasedCoin p) = (p : ℝ) * (1 - p) := by
  have h : ∀ (x : Pt K b → Bool) (k : Fin K), (allOnes.kfold K b).condVar (biasedCoin p) x k ∅ = (p : ℝ) * (1 - p) := by
    intro x k
    have e : (allOnes.kfold K b).condVar (biasedCoin p) x k ∅
        = ∫ z, (allOnes.J (biasedCoin p) x (GDSpec.trainPts k ∅) z) ^ 2 ∂biasedCoin p := rfl
    rw [e]
    simp only [allOnes_J]
    rw [integral_bernoulliMeasure, prodLabels_eq]
    split_ifs <;> simp [labelVal] <;> ring
  unfold CVArray.Dn
  simp only [h]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [hK']

theorem s2_allOnes (hK : 2 ≤ K) (hb : 1 ≤ b) (p : unitInterval) :
    (allOnes.kfold K b).s2 (biasedCoin p)
      = (p : ℝ) * (1 - p) + 4 * (((K : ℝ) - 1) * b) * (p : ℝ) ^ (K * b) * (1 - p) ^ 2 := by
  obtain ⟨M, hM⟩ := allOnes.kfold_bdd (K := K) (b := b)
  rw [(s2_decomp hK hb (biasedCoin p) (allOnes.kfold K b) hM).1, Dn_allOnes hK, Cn_allOnes hK hb]

/-- For the classifier, `C` and `s²` are polynomials in `p` of degree `K b + 2`. -/
theorem allOnes_poly (hK : 2 ≤ K) (hb : 1 ≤ b) : ∃ q r : Polynomial ℝ, q.natDegree = K * b + 2 ∧ r.natDegree = K * b + 2 ∧
    ∀ p : unitInterval, (allOnes.kfold K b).Cn (biasedCoin p) = q.eval (p : ℝ) ∧
      (allOnes.kfold K b).s2 (biasedCoin p) = r.eval (p : ℝ) := by
  have hc : (4 * (((K : ℝ) - 1) * b)) ≠ 0 := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have : 0 < ((K : ℝ) - 1) * b := mul_pos (by linarith) (by linarith)
    positivity
  have hn : 2 ≤ K * b := hK.trans (Nat.le_mul_of_pos_right K hb)
  have d1 := natDegree_cov hc (K * b)
  have d2 : (Polynomial.X * (1 - Polynomial.X) : Polynomial ℝ).natDegree ≤ 2 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have a : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have b : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := Polynomial.natDegree_X_le
    omega
  refine ⟨Polynomial.C (4 * (((K : ℝ) - 1) * b)) * Polynomial.X ^ (K * b) * (1 - Polynomial.X) ^ 2,
    Polynomial.X * (1 - Polynomial.X)
      + Polynomial.C (4 * (((K : ℝ) - 1) * b)) * Polynomial.X ^ (K * b) * (1 - Polynomial.X) ^ 2, d1, ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [d1]; omega), d1]
  · rw [Cn_allOnes hK hb]; simp
  · rw [s2_allOnes hK hb]; simp

/-- **The missing term is not small in this example.** At the success probability `p = 1 - 1/n`, `n = K b`, the cross-fold
covariance `C` of the classifier is at least `4 (K-1) / (e K)` times its within-fold variance `D > 0`, for every fold
size: more than `1.17` times for five folds, and more than `1.32` times for ten. -/
theorem allOnes_missing_term (hK : 2 ≤ K) (hb : 1 ≤ b) : ∃ p : unitInterval,
    0 < (allOnes.kfold K b).Dn (biasedCoin p) ∧
      4 * ((K : ℝ) - 1) / (Real.exp 1 * K) * (allOnes.kfold K b).Dn (biasedCoin p) ≤ (allOnes.kfold K b).Cn (biasedCoin p) := by
  have hn : 2 ≤ K * b := hK.trans (Nat.le_mul_of_pos_right K (by omega))
  obtain ⟨m, hm⟩ : ∃ m, K * b = m + 1 := ⟨K * b - 1, by omega⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hn' : ((K : ℝ) * b) = m + 1 := by exact_mod_cast hm
  let q : ℝ := m / (m + 1)
  have q0 : 0 < q := by positivity
  have q1 : 1 - q = 1 / (m + 1) := by simp only [q]; field_simp; ring
  have q2 : q ≤ 1 := by have : 0 < 1 - q := by rw [q1]; positivity
                        linarith
  -- `(1 - 1/n)^(n-1) ≥ 1/e`
  have key : (Real.exp 1)⁻¹ ≤ q ^ m := by
    have h1 : 1 - q⁻¹ ≤ Real.log q := Real.one_sub_inv_le_log_of_pos q0
    have h2 : 1 - q⁻¹ = -(1 / m) := by simp only [q]; field_simp; ring
    have h3 : -1 ≤ m * Real.log q := by
      have := mul_le_mul_of_nonneg_left (h2 ▸ h1) (by linarith : (0 : ℝ) ≤ m)
      have h4 : (m : ℝ) * -(1 / m) = -1 := by field_simp
      linarith
    calc (Real.exp 1)⁻¹ = Real.exp (-1) := (Real.exp_neg 1).symm
      _ ≤ Real.exp (m * Real.log q) := Real.exp_le_exp.2 h3
      _ = q ^ m := by rw [← Real.log_pow, Real.exp_log (pow_pos q0 m)]
  refine ⟨⟨q, q0.le, q2⟩, ?_, ?_⟩
  · rw [Dn_allOnes hK]
    exact mul_pos q0 (by show 0 < 1 - q; rw [q1]; positivity)
  · rw [Dn_allOnes hK, Cn_allOnes hK hb, hm]
    show 4 * ((K : ℝ) - 1) / (Real.exp 1 * K) * (q * (1 - q)) ≤ 4 * (((K : ℝ) - 1) * b) * q ^ (m + 1) * (1 - q) ^ 2
    have h5 : (b : ℝ) * (1 - q) = 1 / K := by
      rw [q1, ← hn']; have : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp
    have e1 : 4 * (((K : ℝ) - 1) * b) * q ^ (m + 1) * (1 - q) ^ 2
        = 4 * ((K : ℝ) - 1) / K * (q * (1 - q)) * q ^ m := by
      calc 4 * (((K : ℝ) - 1) * b) * q ^ (m + 1) * (1 - q) ^ 2
          = 4 * ((K : ℝ) - 1) * (b * (1 - q)) * (q * (1 - q)) * q ^ m := by ring
        _ = _ := by rw [h5]; ring
    have e2 : 4 * ((K : ℝ) - 1) / (Real.exp 1 * K) * (q * (1 - q))
        = 4 * ((K : ℝ) - 1) / K * (q * (1 - q)) * (Real.exp 1)⁻¹ := by field_simp
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left key (mul_nonneg (div_nonneg (by linarith) (by linarith)) (mul_nonneg q0.le (by linarith)))

/-- **One run of `K`-fold cross-validation gives no unbiased estimator of its own missing term.** For
every `K ≥ 2` and `b ≥ 1` there is one classifier under 0-1 loss (`allOnes`: no features, predict `true` if all
training labels are `true`), known to the statistic, such that no function `T` of all `n = K b` labels and
of a random seed is unbiased for the cross-fold covariance `C`, and none is unbiased for
`s² = n E(R̂ - R̄)²`, even if this is only asked for infinitely many success probabilities. `T` may retrain the
classifier on any subsets as often as it likes. -/
theorem kfold_not_estimable (hK : 2 ≤ K) (hb : 1 ≤ b) {I : Set unitInterval} (hI : I.Infinite)
    {𝒰 : Type w} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (T : (Pt K b → Bool) × 𝒰 → ℝ) :
    (¬ ∀ p ∈ I, UnbiasedAt (biasedCoin p) ν T ((allOnes.kfold K b).Cn (biasedCoin p))) ∧
      ¬ ∀ p ∈ I, UnbiasedAt (biasedCoin p) ν T ((allOnes.kfold K b).s2 (biasedCoin p)) := by
  obtain ⟨q, r, dq, dr, h⟩ := allOnes_poly (K := K) (b := b) hK hb
  have hcard : Fintype.card (Pt K b) = K * b := by rw [← Finset.card_univ, card_points]
  exact ⟨fun h' => no_unbiased_of_degree (ι := Pt K b) (by rw [dq, hcard]; omega) hI ν T fun p hp => (h p).1 ▸ h' p hp,
    fun h' => no_unbiased_of_degree (ι := Pt K b) (by rw [dr, hcard]; omega) hI ν T fun p hp => (h p).2 ▸ h' p hp⟩

/-- The same as an existence statement: a symmetric `K`-fold procedure with values in `{0, 1}`. -/
theorem exists_kfold_not_estimable (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ∃ A : CVArray Bool K b,
      (∃ ℓ : Multiset Bool → Bool → ℝ, (∀ S z, ℓ S z = 0 ∨ ℓ S z = 1) ∧
        ∀ x k B z, A.φ x k B z = ℓ ((GDSpec.trainPts k B).val.map x) z) ∧
      ∀ (I : Set unitInterval), I.Infinite → ∀ (𝒰 : Type w) [MeasurableSpace 𝒰] (ν : Measure 𝒰)
        [IsProbabilityMeasure ν] (T : (Pt K b → Bool) × 𝒰 → ℝ),
        (¬ ∀ p ∈ I, UnbiasedAt (biasedCoin p) ν T (A.Cn (biasedCoin p))) ∧ ¬ ∀ p ∈ I, UnbiasedAt (biasedCoin p) ν T (A.s2 (biasedCoin p)) :=
  ⟨allOnes.kfold K b, ⟨allOnes.loss, fun S z => by unfold allOnes; dsimp only; split_ifs <;> simp, fun _ _ _ _ => rfl⟩,
    fun _ hI _ _ ν _ T => kfold_not_estimable hK hb hI ν T⟩

end Coin

/-! ## Exactly two observations are missing -/

theorem UnbiasedAt.const_mul {Z : Type u} [MeasurableSpace Z] {ι : Type v} [Fintype ι] {𝒰 : Type w} [MeasurableSpace 𝒰]
    {P : Measure Z} {ν : Measure 𝒰} {T : (ι → Z) × 𝒰 → ℝ} {θ : ℝ} (h : UnbiasedAt P ν T θ) (c : ℝ) :
    UnbiasedAt P ν (fun q => c * T q) (c * θ) :=
  ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

/-- A nonzero public factor does not matter. -/
theorem Estimable.of_scale {Z : Type} [MeasurableSpace Z] {n : ℕ} {θ θ' : Learner Z → Measure Z → ℝ} (c : ℝ)
    (h : Estimable Z n θ) (e : ∀ (A : Learner Z) (P : Measure Z) [IsProbabilityMeasure P], θ' A P = c * θ A P) :
    Estimable Z n θ' := fun A => by
  obtain ⟨𝒰, m, ν, hν, T, hT⟩ := h A
  exact ⟨𝒰, m, ν, hν, fun q => c * T q, fun P _ => by rw [e]; exact (hT P).const_mul c⟩

/-- **`K`-fold cross-validation is exactly two observations short.** The cross-fold covariance `C` of a run on
`K b` observations has an unbiased estimator from `N` observations, for all symmetric learners with
bounded loss and all populations, if and only if `K b + 2 ≤ N`. -/
theorem kfold_cov_estimable_iff {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (N : ℕ) :
    (∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P => (A.kfold K b).Cn P) ↔ K * b + 2 ≤ N := by
  let k : Fin K := ⟨0, by omega⟩
  let l : Fin K := ⟨1, by omega⟩
  let i : Fin b := ⟨0, by omega⟩
  have hkl : k ≠ l := by simp [k, l]
  have hc : ((K : ℝ) - 1) * b ≠ 0 := by
    have h1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    exact (mul_pos (by linarith) (by linarith)).ne'
  have key := crossCov_estimable_iff (testPoint_mem (b := b) hkl (i := i) (B := ∅) (Finset.notMem_empty _))
    (testPoint_mem (b := b) hkl.symm (i := i) (B := ∅) (Finset.notMem_empty _)) N
  rw [union_trainPts hkl, card_points] at key
  rw [← key]
  constructor
  · intro h Z _
    refine (h Z).of_scale (((K : ℝ) - 1) * b)⁻¹ fun A P _ => ?_
    rw [A.Cn_kfold P k l hkl i i, inv_mul_cancel_left₀ hc]
  · intro h Z _
    exact (h Z).of_scale (((K : ℝ) - 1) * b) fun A P _ => A.Cn_kfold P k l hkl i i

end CVNet
