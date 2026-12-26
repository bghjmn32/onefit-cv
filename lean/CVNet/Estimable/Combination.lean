import CVNet.Estimable.Boundary
/-! # Combinations of covariances do not help

A weighted sum of finitely many covariances `c(S_h,S'_h)` of different type has an unbiased estimator from
`n` observations if and only if every single one has (`combination_estimable_iff`). In particular, a covariance
beyond the boundary cannot be obtained without bias by extrapolation from covariances that can be estimated.
With positive weights the types need not be different (`positive_combination_estimable_iff`); applied to all
pairs of folds of two partitions of one sample this gives `second_partition_iff`. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

namespace Learner
variable {Z : Type u} [MeasurableSpace Z] (A : Learner Z) (P : Measure Z)

/-- The learner whose loss is multiplied by a factor which depends on the training size. -/
def scaleBySize (a : ℕ → ℝ) : Learner Z where
  loss S z := a S.card * A.loss S z
  meas s := by
    have h : (fun q : (Fin s → Z) × Z => a (univ.val.map q.1).card * A.loss (univ.val.map q.1) q.2)
        = fun q => a s * A.loss (univ.val.map q.1) q.2 := by
      funext q; rw [Multiset.card_map]; simp
    rw [h]
    exact (A.meas s).const_mul _
  bdd s := by
    obtain ⟨M, hM⟩ := A.bdd s
    refine ⟨|a s| * M, fun S hS z => ?_⟩
    rw [abs_mul, hS]
    exact mul_le_mul_of_nonneg_left (hM S hS z) (abs_nonneg _)

theorem scaleBySize_J (a : ℕ → ℝ) {ι : Type v} (x : ι → Z) (S : Finset ι) (z : Z) :
    (A.scaleBySize a).J P x S z = a S.card * A.J P x S z := by
  have h : ∀ z, (A.scaleBySize a).fit x S z = a S.card * A.fit x S z := fun z => by
    show a (S.val.map x).card * A.loss (S.val.map x) z = _
    rw [Multiset.card_map]; rfl
  unfold J risk
  simp only [h]
  rw [integral_const_mul]; ring

theorem scaleBySize_crossCov (a : ℕ → ℝ) {ι : Type v} [Fintype ι] (S S' : Finset ι) (i j : ι) :
    (A.scaleBySize a).crossCov P S S' i j = a S.card * a S'.card * A.crossCov P S S' i j := by
  unfold crossCov
  simp only [scaleBySize_J]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show _ * _ * (_ * _) = _ * _ * (_ * _)
  ring

end Learner

/-! ## The two halves -/

section Halves
variable {H : Type w} [Fintype H] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- If every covariance can be estimated, so can every weighted sum. -/
theorem combination_estimable {S S' : H → Finset ι} {i j : H → ι} (hi : ∀ h, i h ∈ S' h \ S h)
    (hj : ∀ h, j h ∈ S h \ S' h) (c : H → ℝ) {n : ℕ} (hn : ∀ h, (S h ∪ S' h).card + 2 ≤ n)
    (Z : Type) [MeasurableSpace Z] :
    Estimable Z n fun A P => ∑ h, c h * A.crossCov P (S h) (S' h) (i h) (j h) := fun A => by
  have h1 : ∀ h, ∃ T : (Fin n → Z) → ℝ, BM T ∧ ∀ (P : Measure Z) [IsProbabilityMeasure P],
      ∫ x, T x ∂Measure.pi (fun _ : Fin n => P) = A.crossCov P (S h) (S' h) (i h) (j h) := fun h => by
    obtain ⟨V, V', k, l, a, b, -, -, -, hT⟩ := crossCov_estimable.{0} (hi h) (hj h) (hn h)
    exact ⟨_, hT Z A⟩
  choose T hT1 hT2 using h1
  have hbm : BM fun x : Fin n → Z => ∑ h, c h * T h x := BM.sum _ fun h _ => (hT1 h).const_mul _
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, fun q => ∑ h, c h * T h q.1, fun P _ => ⟨?_, ?_⟩⟩
  · exact (hbm.integrable (μ := Measure.pi fun _ : Fin n => P)).comp_fst _
  · rw [integral_fun_fst (fun x : Fin n → Z => ∑ h, c h * T h x),
      integral_finsetSum _ fun h _ => ((hT1 h).const_mul _).integrable]
    simp only [integral_const_mul, hT2]
    simp

omit [Fintype ι] [DecidableEq ι] in
/-- A sum `∑ d_h · 4 p^{u_h} (1-p)²` whose leading powers do not cancel has no unbiased estimator from fewer than
`U + 2` labels, `U` the largest exponent. -/
theorem no_unbiased_sum (u : H → ℕ) (d : H → ℝ) {U n : ℕ} (hmax : ∀ h, u h ≤ U) (hn : n < U + 2)
    (hne : ∑ h, (if u h = U then d h else 0) ≠ 0) {𝒰 : Type} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [SFinite ν]
    (T : (Fin n → Bool) × 𝒰 → ℝ) :
    ¬ ∀ p : unitInterval, UnbiasedAt (biasedCoin p) ν T (∑ h, d h * (4 * (p : ℝ) ^ u h * (1 - p) ^ 2)) := by
  intro hT
  let r : Polynomial ℝ := ∑ h, Polynomial.C (d h) * Polynomial.X ^ u h
  have r1 : r.natDegree ≤ U := Polynomial.natDegree_sum_le_of_forall_le _ _ fun h _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hmax h)
  have r2 : r.coeff U = ∑ h, if u h = U then d h else 0 := by
    simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, eq_comm (a := U)]
  have r3 : r ≠ 0 := fun h => hne (by rw [← r2, h, Polynomial.coeff_zero])
  have r4 : r.natDegree = U := le_antisymm r1 (Polynomial.le_natDegree_of_ne_zero (by rw [r2]; exact hne))
  have r5 : (r * (Polynomial.C 4 * Polynomial.X ^ 0 * (1 - Polynomial.X) ^ 2)).natDegree = U + 2 := by
    have h4 := natDegree_cov (c := 4) (by norm_num) 0
    have h5 : (Polynomial.C 4 * Polynomial.X ^ 0 * (1 - Polynomial.X) ^ 2 : Polynomial ℝ) ≠ 0 := fun h => by
      rw [h] at h4; simp at h4
    rw [Polynomial.natDegree_mul r3 h5, r4, h4]
  refine no_unbiased_of_degree (ι := Fin n) (by rw [r5, Fintype.card_fin]; exact hn)
    (Set.infinite_univ_iff.2 (Set.infinite_coe_iff.2 (Set.Icc_infinite (zero_lt_one' ℝ)))) ν T fun p _ => ?_
  have e : ∑ h, d h * (4 * (p : ℝ) ^ u h * (1 - p) ^ 2)
      = (r * (Polynomial.C 4 * Polynomial.X ^ 0 * (1 - Polynomial.X) ^ 2)).eval (p : ℝ) := by
    rw [Polynomial.eval_mul, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp
    ring
  rw [← e]
  exact hT p

end Halves

/-- **Combinations do not help.** `c(S_h,S'_h)`, `h : H`, are finitely many covariances, no two of the same type: two different `h`
differ in the unordered pair of sizes `{|S_h|, |S'_h|}` or in `|S_h ∩ S'_h|`. A sum with nonzero weights `c_h` has an unbiased
estimator from `n` observations if and only if every pair leaves out two of them. -/
theorem combination_estimable_iff {H : Type w} [Fintype H] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {S S' : H → Finset ι} {i j : H → ι} (hi : ∀ h, i h ∈ S' h \ S h) (hj : ∀ h, j h ∈ S h \ S' h)
    {c : H → ℝ} (hc : ∀ h, c h ≠ 0)
    (diff : ∀ h h', h ≠ h' → (S h ∩ S' h).card = (S h' ∩ S' h').card →
      ¬ ((S h).card = (S h').card ∧ (S' h).card = (S' h').card) ∧
        ¬ ((S h).card = (S' h').card ∧ (S' h).card = (S h').card)) (n : ℕ) :
    (∀ (Z : Type) [MeasurableSpace Z], Estimable Z n fun A P =>
        ∑ h, c h * A.crossCov P (S h) (S' h) (i h) (j h)) ↔ ∀ h, (S h ∪ S' h).card + 2 ≤ n := by
  classical
  refine ⟨fun hE => ?_, fun hn Z _ => combination_estimable hi hj c hn Z⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h₁, hh₁⟩ := hcon
  -- a pair with the largest union
  obtain ⟨h₀, -, hmax⟩ := Finset.exists_max_image univ (fun h => (S h ∪ S' h).card) ⟨h₁, Finset.mem_univ _⟩
  set U := (S h₀ ∪ S' h₀).card with hU
  have hn : n < U + 2 := hh₁.trans_le (Nat.add_le_add_right (hmax h₁ (Finset.mem_univ _)) 2)
  -- the coefficient of the leading power vanishes for every choice of factors
  let W : (ℕ → ℝ) → ℝ := fun a => ∑ h, if (S h ∪ S' h).card = U then c h * (a (S h).card * a (S' h).card) else 0
  have hW : ∀ a, W a = 0 := fun a => by
    by_contra hne
    obtain ⟨𝒰, m, ν, hν, T, hT⟩ := hE Bool (allOnes.scaleBySize a)
    refine no_unbiased_sum (fun h => (S h ∪ S' h).card) (fun h => c h * (a (S h).card * a (S' h).card))
      (fun h => hmax h (Finset.mem_univ _)) hn hne ν T fun p => ?_
    have e : ∑ h, c h * (a (S h).card * a (S' h).card) * (4 * (p : ℝ) ^ (S h ∪ S' h).card * (1 - p) ^ 2)
        = ∑ h, c h * (allOnes.scaleBySize a).crossCov (biasedCoin p) (S h) (S' h) (i h) (j h) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Learner.scaleBySize_crossCov, crossCov_allOnes (hi h) (hj h)]
      ring
    rw [e]
    exact hT (biasedCoin p)
  -- polarise at the two sizes of the largest pair
  let a : ℕ → ℝ := fun s => if s = (S h₀).card then 1 else 0
  let b : ℕ → ℝ := fun s => if s = (S' h₀).card then 1 else 0
  have pol : W (fun s => a s + b s) - W a - W b = ∑ h, if (S h ∪ S' h).card = U then
      c h * (a (S h).card * b (S' h).card + b (S h).card * a (S' h).card) else 0 := by
    simp only [W, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs <;> ring
  rw [hW (fun s => a s + b s), hW a, hW b, Finset.sum_eq_single h₀] at pol
  · rw [ite_eq_left hU.symm] at pol
    have h1 : 0 < a (S h₀).card * b (S' h₀).card + b (S h₀).card * a (S' h₀).card := by
      have : 0 ≤ b (S h₀).card * a (S' h₀).card := mul_nonneg (by simp only [b]; split_ifs <;> simp)
        (by simp only [a]; split_ifs <;> simp)
      have h2 : a (S h₀).card * b (S' h₀).card = 1 := by simp [a, b]
      linarith
    have h3 := mul_ne_zero (hc h₀) h1.ne'
    exact h3 (by linarith)
  · intro h _ hne
    by_cases hu : (S h ∪ S' h).card = U
    · rw [ite_eq_left hu]
      have k1 := Finset.card_union_add_card_inter (S h) (S' h)
      have k0 := Finset.card_union_add_card_inter (S h₀) (S' h₀)
      have t1 : a (S h).card * b (S' h).card = 0 := by
        by_cases q1 : (S h).card = (S h₀).card
        · by_cases q2 : (S' h).card = (S' h₀).card
          · exact absurd ⟨q1, q2⟩ (diff h h₀ hne (by omega)).1
          · simp [b, q2]
        · simp [a, q1]
      have t2 : b (S h).card * a (S' h).card = 0 := by
        by_cases q1 : (S h).card = (S' h₀).card
        · by_cases q2 : (S' h).card = (S h₀).card
          · exact absurd ⟨q1, q2⟩ (diff h h₀ hne (by omega)).2
          · simp [a, q2]
        · simp [b, q1]
      rw [t1, t2]; ring
    · rw [ite_eq_right hu]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- With positive weights nothing can cancel, and the pairs may be of the same type: the sum has an unbiased estimator
from `n` observations if and only if every pair leaves out two of them. -/
theorem positive_combination_estimable_iff {H : Type w} [Fintype H] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {S S' : H → Finset ι} {i j : H → ι} (hi : ∀ h, i h ∈ S' h \ S h) (hj : ∀ h, j h ∈ S h \ S' h)
    {c : H → ℝ} (hc : ∀ h, 0 < c h) (n : ℕ) :
    (∀ (Z : Type) [MeasurableSpace Z], Estimable Z n fun A P =>
        ∑ h, c h * A.crossCov P (S h) (S' h) (i h) (j h)) ↔ ∀ h, (S h ∪ S' h).card + 2 ≤ n := by
  classical
  refine ⟨fun hE => ?_, fun hn Z _ => combination_estimable hi hj c hn Z⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h₁, hh₁⟩ := hcon
  obtain ⟨h₀, -, hmax⟩ := Finset.exists_max_image univ (fun h => (S h ∪ S' h).card) ⟨h₁, Finset.mem_univ _⟩
  have hn : n < (S h₀ ∪ S' h₀).card + 2 := hh₁.trans_le (Nat.add_le_add_right (hmax h₁ (Finset.mem_univ _)) 2)
  obtain ⟨𝒰, m, ν, hν, T, hT⟩ := hE Bool allOnes
  refine no_unbiased_sum (fun h => (S h ∪ S' h).card) c (fun h => hmax h (Finset.mem_univ _)) hn (ne_of_gt ?_) ν T
    fun p => ?_
  · refine Finset.sum_pos' (fun h _ => by split_ifs; exacts [(hc h).le, le_rfl]) ⟨h₀, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left rfl]; exact hc h₀
  · have e : ∑ h, c h * (4 * (p : ℝ) ^ (S h ∪ S' h).card * (1 - p) ^ 2)
        = ∑ h, c h * allOnes.crossCov (biasedCoin p) (S h) (S' h) (i h) (j h) :=
      Finset.sum_congr rfl fun h _ => by rw [crossCov_allOnes (hi h) (hj h)]
    rw [e]
    exact hT (biasedCoin p)

/-- **A second partition of the same sample.** `f₁ v` and `f₂ v` are the folds of the observation `v` in a first and in a second
partition; the model of fold `k` (of fold `p`) is trained on the observations outside this fold. The sum over all pairs of folds of the
covariances, with positive weights, has an unbiased estimator from the sample itself if and only if every
fold of the first partition has at least two observations in common with every fold of the second one. -/
theorem second_partition_iff {ι : Type v} [Fintype ι] [DecidableEq ι] {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] (f₁ : ι → κ₁) (f₂ : ι → κ₂) (i j : κ₁ × κ₂ → ι)
    (hi : ∀ h, f₁ (i h) = h.1 ∧ f₂ (i h) ≠ h.2) (hj : ∀ h, f₂ (j h) = h.2 ∧ f₁ (j h) ≠ h.1)
    {c : κ₁ × κ₂ → ℝ} (hc : ∀ h, 0 < c h) :
    (∀ (Z : Type) [MeasurableSpace Z], Estimable Z (Fintype.card ι) fun A P => ∑ h : κ₁ × κ₂, c h *
        A.crossCov P (univ.filter fun v => f₁ v ≠ h.1) (univ.filter fun v => f₂ v ≠ h.2) (i h) (j h)) ↔
      ∀ (k : κ₁) (p : κ₂), 2 ≤ (univ.filter fun v => f₁ v = k ∧ f₂ v = p).card := by
  have key := positive_combination_estimable_iff (S := fun h : κ₁ × κ₂ => univ.filter fun v => f₁ v ≠ h.1)
    (S' := fun h => univ.filter fun v => f₂ v ≠ h.2) (i := i) (j := j)
    (fun h => by simp [(hi h).1, (hi h).2]) (fun h => by simp [(hj h).1, (hj h).2]) hc (Fintype.card ι)
  refine key.trans ?_
  have hcard : ∀ h : κ₁ × κ₂, ((univ.filter fun v => f₁ v ≠ h.1) ∪ univ.filter fun v => f₂ v ≠ h.2).card
      + (univ.filter fun v => f₁ v = h.1 ∧ f₂ v = h.2).card = Fintype.card ι := fun h => by
    have e : ((univ.filter fun v => f₁ v ≠ h.1) ∪ univ.filter fun v => f₂ v ≠ h.2)
        = (univ.filter fun v => f₁ v = h.1 ∧ f₂ v = h.2)ᶜ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      tauto
    rw [e, Finset.card_compl_add_card]
  constructor
  · intro h k p
    have h1 := h (k, p)
    have h2 := hcard (k, p)
    dsimp only at h1 h2
    omega
  · intro h q
    have h1 := h q.1 q.2
    have h2 := hcard q
    omega

end CVNet
