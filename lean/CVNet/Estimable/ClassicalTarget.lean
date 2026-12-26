import CVNet.Estimable.Variance
/-! # The variance of the cross-validation estimate around its mean is much further away

`Var(R̂)`, the variance of the cross-validation estimate around its own mean, has an unbiased estimator from `N`
observations if and only if `N ≥ 2 L + 2`, where `L = (K-1) b` is the size of a training set
(`kfold_varRhat_estimable_iff`): two models with separate training and test data are needed. This is `(K-2) b + 2` more
than the `K b` observations of the run. For the variance `s² = n E(R̂ - R̄)²` around the average risk of the fold models,
two observations are missing, for every `K` and `b` (`observations_missing`). That `Var(R̂)` has no unbiased estimator
from the run itself is a known result. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u v w

namespace Learner
variable {Z : Type u} [MeasurableSpace Z] (A : Learner Z) (P : Measure Z) {K b : ℕ}

/-- Expected held-out loss: training set `S`, test point `i`. -/
noncomputable def meanLoss {ι : Type v} [Fintype ι] (S : Finset ι) (i : ι) : ℝ :=
  ∫ x, A.fit x S (x i) ∂Measure.pi fun _ : ι => P

section Relabel
variable [IsProbabilityMeasure P]

theorem meanLoss_map {α : Type v} {β : Type w} [Fintype α] [Fintype β] (f : α ↪ β) (S : Finset α) (i : α) :
    A.meanLoss P (S.map f) (f i) = A.meanLoss P S i := by
  have hm : Measurable fun (x : β → Z) (a : α) => x (f a) := Measurable.of_eval fun a => measurable_pi_apply _
  unfold meanLoss
  rw [← map_comp_pi P f, integral_map hm.aemeasurable (A.bm_fit S i).1.aestronglyMeasurable]
  simp only [A.fit_map]

/-- The expected held-out loss depends only on the size of the training set. -/
theorem meanLoss_eq_of_card {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ] {S : Finset ι} {R : Finset κ} {i : ι}
    {r : κ} (hi : i ∉ S) (hr : r ∉ R) (h : S.card = R.card) : A.meanLoss P S i = A.meanLoss P R r := by
  classical
  let e : S ≃ R := Finset.equivOfCardEq h
  let f₁ : Option S ↪ ι := (Function.Embedding.subtype (· ∈ S)).optionElim i (by simpa using hi)
  let f₂ : Option S ↪ κ := (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))).optionElim r (by
    rintro ⟨a, ha⟩
    exact hr (ha ▸ (e a).2))
  let T : Finset (Option S) := (univ : Finset S).map Function.Embedding.some
  have h1 : T.map f₁ = S := by
    ext v
    simp [T, f₁]
  have h2 : T.map f₂ = R := by
    ext v
    simp only [T, f₂, Finset.map_map, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ (e a).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
  have k1 : A.meanLoss P S i = A.meanLoss P T none := by
    have := A.meanLoss_map P f₁ T none
    rwa [h1] at this
  have k2 : A.meanLoss P R r = A.meanLoss P T none := by
    have := A.meanLoss_map P f₂ T none
    rwa [h2] at this
  rw [k1, k2]

/-- The mean of the cross-validation estimate is the expected held-out loss at training size `L = (K-1) b`. -/
theorem integral_Rhat (hK : 1 ≤ K) (hb : 1 ≤ b) {κ : Type w} [Fintype κ] {R : Finset κ} {r : κ} (hr : r ∉ R)
    (hR : R.card = (K - 1) * b) : ∫ x, (A.kfold K b).Rhat x ∂sampleLaw K b P = A.meanLoss P R r := by
  have hn : ((K : ℝ) * b) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (Nat.cast_ne_zero.2 (by omega))
  have h : ∀ p : Pt K b, ∫ x, (A.kfold K b).loss x p ∅ ∂sampleLaw K b P = A.meanLoss P R r := fun p =>
    (show _ = A.meanLoss P (GDSpec.trainPts (b := b) p.1 ∅) p from rfl).trans
      (A.meanLoss_eq_of_card P (by simp [mem_trainPts]) hr (by rw [card_trainPts, hR]))
  unfold CVArray.Rhat
  rw [integral_div, integral_finsetSum _ fun p _ => (show BM fun x => (A.kfold K b).loss x p ∅ from
    A.bm_fit (GDSpec.trainPts (b := b) p.1 ∅) p).integrable]
  simp only [h, Finset.sum_const, card_points, nsmul_eq_mul, Nat.cast_mul]
  field_simp

end Relabel

theorem bm_Rhat : BM fun x => (A.kfold K b).Rhat x :=
  (BM.sum _ fun p _ => (show BM fun x => (A.kfold K b).loss x p ∅ from
    A.bm_fit (GDSpec.trainPts (b := b) p.1 ∅) p)).div_const _

/-- `Var(R̂) = E R̂² - (E R̂)²`. -/
theorem variance_Rhat [IsProbabilityMeasure P] : Var[fun x => (A.kfold K b).Rhat x; sampleLaw K b P]
    = ∫ x, (A.kfold K b).Rhat x ^ 2 ∂sampleLaw K b P - (∫ x, (A.kfold K b).Rhat x ∂sampleLaw K b P) ^ 2 := by
  obtain ⟨hm, M, hM⟩ := A.bm_Rhat (K := K) (b := b)
  exact variance_eq_sub (MemLp.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hM))

/-- From `2 L + 2` observations the squared mean of a held-out loss can be estimated: multiply the held-out losses of two
models with separate training and test data. -/
theorem exists_sq_meanLoss {L N : ℕ} (hN : 2 * L + 2 ≤ N) : ∃ T : (Fin N → Z) → ℝ, BM T ∧
    ∀ (P : Measure Z) [IsProbabilityMeasure P], ∫ x, T x ∂Measure.pi (fun _ : Fin N => P)
      = A.meanLoss P (univ.erase (0 : Fin (L + 1))) 0 ^ 2 := by
  obtain ⟨g⟩ : Nonempty ((Fin (L + 1) ⊕ Fin (L + 1)) ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let S : Finset (Fin (L + 1)) := univ.erase 0
  let g₁ : Fin (L + 1) ↪ Fin N := Function.Embedding.inl.trans g
  let g₂ : Fin (L + 1) ↪ Fin N := Function.Embedding.inr.trans g
  refine ⟨fun x => A.fit x (S.map g₁) (x (g₁ 0)) * A.fit x (S.map g₂) (x (g₂ 0)),
    (A.bm_fit _ _).mul (A.bm_fit _ _), fun P _ => ?_⟩
  let F : (Fin (L + 1) → Z) → ℝ := fun y => A.fit y S (y 0)
  have hF : BM F := A.bm_fit S 0
  have hm : Measurable fun (x : Fin N → Z) (a : Fin (L + 1) ⊕ Fin (L + 1)) => x (g a) :=
    Measurable.of_eval fun a => measurable_pi_apply _
  have hG : Measurable fun y : Fin (L + 1) ⊕ Fin (L + 1) → Z => F (fun a => y (Sum.inl a)) * F (fun a => y (Sum.inr a)) :=
    (hF.1.comp (Measurable.of_eval fun a => measurable_pi_apply _)).mul
      (hF.1.comp (Measurable.of_eval fun a => measurable_pi_apply _))
  calc ∫ x, A.fit x (S.map g₁) (x (g₁ 0)) * A.fit x (S.map g₂) (x (g₂ 0)) ∂Measure.pi (fun _ : Fin N => P)
      = ∫ x, (fun y : Fin (L + 1) ⊕ Fin (L + 1) → Z => F (fun a => y (Sum.inl a)) * F (fun a => y (Sum.inr a)))
          (fun a => x (g a)) ∂Measure.pi (fun _ : Fin N => P) := by
        simp only [A.fit_map]; rfl
    _ = ∫ y, F (fun a => y (Sum.inl a)) * F (fun a => y (Sum.inr a))
          ∂Measure.pi (fun _ : Fin (L + 1) ⊕ Fin (L + 1) => P) := by
        rw [← map_comp_pi P g, integral_map hm.aemeasurable hG.aestronglyMeasurable]
    _ = ∫ q, F q.1 * F q.2 ∂(Measure.pi fun _ : Fin (L + 1) => P).prod (Measure.pi fun _ : Fin (L + 1) => P) :=
        (measurePreserving_sumPiEquivProdPi (X := fun _ : Fin (L + 1) ⊕ Fin (L + 1) => Z) fun _ => P).integral_comp'
          (fun q : (Fin (L + 1) → Z) × (Fin (L + 1) → Z) => F q.1 * F q.2)
    _ = A.meanLoss P S 0 ^ 2 := by rw [integral_prod_mul, sq]; rfl

end Learner

/-! ## The classifier `allOnes` -/

theorem integral_prodLabels {ι : Type v} [Fintype ι] [DecidableEq ι] (p : unitInterval) (V : Finset ι) :
    ∫ x, prodLabels x V ∂Measure.pi (fun _ : ι => biasedCoin p) = (p : ℝ) ^ V.card := by
  let g : ι → Bool → ℝ := fun v z => if v ∈ V then labelVal z else 1
  have h1 : ∀ x : ι → Bool, prodLabels x V = ∏ v, g v (x v) := fun x => by
    simp only [g]
    rw [Finset.prod_ite_mem, Finset.univ_inter]; rfl
  have h2 : ∀ v, ∫ z, g v z ∂biasedCoin p = if v ∈ V then (p : ℝ) else 1 := fun v => by
    rw [integral_bernoulliMeasure]
    by_cases h : v ∈ V <;> simp [g, h, labelVal]
  simp only [h1]
  rw [integral_fintype_prod_eq_prod]
  simp only [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Its expected 0-1 loss at training size `L` is `p^L + p - 2 p^{L+1}`. -/
theorem meanLoss_allOnes {ι : Type v} [Fintype ι] [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∉ S) (p : unitInterval) :
    allOnes.meanLoss (biasedCoin p) S i = (p : ℝ) ^ S.card + p - 2 * (p : ℝ) ^ (S.card + 1) := by
  have e : ∀ x : ι → Bool, allOnes.fit x S (x i) = prodLabels x S + prodLabels x {i} - 2 * prodLabels x (insert i S) :=
    fun x => by
      rw [allOnes_fit]
      unfold prodLabels
      rw [Finset.prod_insert hi, Finset.prod_singleton]; ring
  have hint : ∀ f : (ι → Bool) → ℝ, Integrable f (Measure.pi fun _ : ι => biasedCoin p) := fun f => Integrable.of_finite
  unfold Learner.meanLoss
  simp only [e]
  rw [integral_sub (hint _) (hint _), integral_add (hint _) (hint _), integral_const_mul, integral_prodLabels,
    integral_prodLabels, integral_prodLabels, Finset.card_singleton, Finset.card_insert_of_notMem hi, pow_one]

/-- **The textbook variance.** `Var(R̂)` of a run of `K`-fold cross-validation on `K b` observations has an unbiased estimator
from `N` observations, for all symmetric learners with bounded loss and all populations, if and only if `N ≥ 2 L + 2`,
`L = (K-1) b`. -/
theorem kfold_varRhat_estimable_iff {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (N : ℕ) :
    (∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P => Var[fun x => (A.kfold K b).Rhat x; sampleLaw K b P]) ↔
      2 * ((K - 1) * b) + 2 ≤ N := by
  obtain ⟨L, hL⟩ : ∃ L, L = (K - 1) * b := ⟨_, rfl⟩
  have hKb : K * b = L + b := by
    obtain ⟨c, rfl⟩ : ∃ c, K = c + 1 := ⟨K - 1, by omega⟩
    rw [hL]; simp only [Nat.add_sub_cancel]; ring
  have hbL : b ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h0 : (0 : Fin (L + 1)) ∉ (univ.erase 0 : Finset (Fin (L + 1))) := Finset.notMem_erase _ _
  have hc : (univ.erase 0 : Finset (Fin (L + 1))).card = L := by simp
  rw [← hL]
  constructor
  · intro h
    by_contra hn
    obtain ⟨𝒰, m, ν, hν, T, hT⟩ := h Bool allOnes
    obtain ⟨q, hq, hq'⟩ := coin_expectation fun x : Pt K b → Bool => (allOnes.kfold K b).Rhat x ^ 2
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hq
    let r : Polynomial ℝ := Polynomial.C (-2) * Polynomial.X ^ (L + 1) + (Polynomial.X ^ L + Polynomial.X)
    have r1 : (Polynomial.C (-2) * Polynomial.X ^ (L + 1) : Polynomial ℝ).natDegree = L + 1 :=
      Polynomial.natDegree_C_mul_X_pow _ _ (by norm_num)
    have r2 : r.natDegree = L + 1 := by
      rw [← r1]
      refine Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_
      rw [r1]
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · rw [Polynomial.natDegree_X_pow]; omega
      · rw [Polynomial.natDegree_X]; omega
    have r3 : (r ^ 2).natDegree = 2 * L + 2 := by rw [Polynomial.natDegree_pow, r2]; ring
    have r4 : (q - r ^ 2).natDegree = 2 * L + 2 := by
      rw [← r3]
      refine Polynomial.natDegree_sub_eq_right_of_natDegree_lt ?_
      rw [r3]; omega
    refine no_unbiased_of_degree (ι := Fin N) (by rw [r4, Fintype.card_fin]; omega)
      (Set.infinite_univ_iff.2 (Set.infinite_coe_iff.2 (Set.Icc_infinite (zero_lt_one' ℝ)))) ν T fun p _ => ?_
    have e : Var[fun x => (allOnes.kfold K b).Rhat x; sampleLaw K b (biasedCoin p)] = (q - r ^ 2).eval (p : ℝ) := by
      rw [allOnes.variance_Rhat, allOnes.integral_Rhat (biasedCoin p) (by omega) hb h0 (by rw [hc, hL]),
        meanLoss_allOnes h0, hc, Polynomial.eval_sub, Polynomial.eval_pow, ← hq' p]
      have : r.eval (p : ℝ) = (p : ℝ) ^ L + p - 2 * (p : ℝ) ^ (L + 1) := by
        simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
      rw [this]; rfl
    rw [← e]
    exact hT (biasedCoin p)
  · intro hN Z _ A
    obtain ⟨T, hT, hT'⟩ := A.exists_sq_meanLoss hN
    obtain ⟨g⟩ : Nonempty (Pt K b ↪ Fin N) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega)
    have hm : Measurable fun (x : Fin N → Z) (a : Pt K b) => x (g a) := Measurable.of_eval fun a => measurable_pi_apply _
    have hR := (A.bm_Rhat (K := K) (b := b)).pow 2
    have hR' : BM fun x : Fin N → Z => (A.kfold K b).Rhat (fun a => x (g a)) ^ 2 :=
      ⟨hR.1.comp hm, hR.2.imp fun M hM x => hM _⟩
    refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance,
      fun q => (A.kfold K b).Rhat (fun a => q.1 (g a)) ^ 2 - T q.1, fun P _ => ⟨?_, ?_⟩⟩
    · exact ((hR'.sub hT).integrable (μ := Measure.pi fun _ : Fin N => P)).comp_fst _
    · show _ = Var[fun x => (A.kfold K b).Rhat x; sampleLaw K b P]
      rw [integral_fun_fst (fun x : Fin N → Z => (A.kfold K b).Rhat (fun a => x (g a)) ^ 2 - T x),
        integral_sub hR'.integrable hT.integrable, hT' P, A.variance_Rhat P,
        A.integral_Rhat P (by omega) hb h0 (by rw [hc, hL])]
      have k : ∫ x, (A.kfold K b).Rhat (fun a => x (g a)) ^ 2 ∂Measure.pi (fun _ : Fin N => P)
          = ∫ x, (A.kfold K b).Rhat x ^ 2 ∂sampleLaw K b P := by
        unfold sampleLaw
        rw [← Learner.map_comp_pi P g, integral_map hm.aemeasurable hR.1.aestronglyMeasurable]
      rw [k]; simp

/-- **How many observations are missing.** A run on `n = K b` observations is two observations short of an unbiased
estimator of `s² = n E(R̂ - R̄)²`, and `(K-2) b + 2` observations short of one for `Var(R̂)`. -/
theorem observations_missing {K b : ℕ} (hK : 2 ≤ K) (hb : 1 ≤ b) (N : ℕ) :
    ((∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P => (A.kfold K b).s2 P) ↔ K * b + 2 ≤ N) ∧
    ((∀ (Z : Type) [MeasurableSpace Z], Estimable Z N fun A P =>
        Var[fun x => (A.kfold K b).Rhat x; sampleLaw K b P]) ↔ K * b + ((K - 2) * b + 2) ≤ N) := by
  refine ⟨kfold_s2_estimable_iff hK hb N, (kfold_varRhat_estimable_iff hK hb N).trans ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, K = c + 2 := ⟨K - 2, by omega⟩
  have e : 2 * ((c + 2 - 1) * b) + 2 = (c + 2) * b + ((c + 2 - 2) * b + 2) := by
    simp only [Nat.add_sub_cancel, show c + 2 - 1 = c + 1 by omega]; ring
  rw [e]

end CVNet
