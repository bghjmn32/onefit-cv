import PriceLean.AttainLow
/-! # The upper end `C = μ_{K,b} D` is attained -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {Z : Type*} {K b : ℕ}

lemma abs_multiset_prod_le {S : Multiset ℝ} (h : ∀ t ∈ S, |t| ≤ 1) : |S.prod| ≤ 1 := by
  induction S using Multiset.induction with
  | empty => simp
  | cons x S ih =>
    rw [Multiset.prod_cons, abs_mul]
    exact (mul_le_mul (h x (Multiset.mem_cons_self x S)) (ih fun t ht => h t (Multiset.mem_cons_of_mem ht))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma abs_esymm_le {S : Multiset ℝ} (h : ∀ t ∈ S, |t| ≤ 1) (n : ℕ) :
    |S.esymm n| ≤ ((Multiset.card S).choose n : ℝ) := by
  have key : ∀ M : Multiset (Multiset ℝ), (∀ T ∈ M, |T.prod| ≤ 1) →
      |(M.map Multiset.prod).sum| ≤ Multiset.card M := by
    intro M
    induction M using Multiset.induction with
    | empty => simp
    | cons T M ih =>
      intro hM
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      push_cast
      calc |T.prod + (M.map Multiset.prod).sum| ≤ |T.prod| + |(M.map Multiset.prod).sum| := abs_add_le _ _
        _ ≤ 1 + Multiset.card M := add_le_add (hM T (Multiset.mem_cons_self T M))
            (ih fun T' hT' => hM T' (Multiset.mem_cons_of_mem hT'))
        _ = Multiset.card M + 1 := by ring
  have := key (S.powersetCard n) fun T hT =>
    abs_multiset_prod_le fun t ht => h t (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hT).1 ht)
  rwa [Multiset.card_powersetCard] at this

/-- The extremal rule `ψ(z)·e_{K-1}(ψ(S))`, rescaled into `[0,1]`. -/
noncomputable def topRule (K : ℕ) (ψ : Z → ℝ) : Rule Z := fun S z =>
  1 / 2 + ψ z * (S.map ψ).esymm (K - 1) / (2 * ((Multiset.card S).choose (K - 1) : ℝ))

lemma topRule_mem {ψ : Z → ℝ} (h : ∀ z, |ψ z| ≤ 1) (S : Multiset Z) (z : Z) : topRule K ψ S z ∈ Icc (0 : ℝ) 1 := by
  have h1 := abs_esymm_le (S := S.map ψ) (fun t ht => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ht; exact h y) (K - 1)
  rw [Multiset.card_map] at h1
  have h2 : |ψ z * (S.map ψ).esymm (K - 1)| ≤ ((Multiset.card S).choose (K - 1) : ℝ) := by
    rw [abs_mul]
    calc |ψ z| * |(S.map ψ).esymm (K - 1)| ≤ 1 * ((Multiset.card S).choose (K - 1) : ℝ) :=
          mul_le_mul (h z) h1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h3 : |ψ z * (S.map ψ).esymm (K - 1) / (2 * ((Multiset.card S).choose (K - 1) : ℝ))| ≤ 1 / 2 := by
    rcases Nat.eq_zero_or_pos ((Multiset.card S).choose (K - 1)) with hc | hc
    · rw [hc]; simp
    · have hc' : (0 : ℝ) < (Multiset.card S).choose (K - 1) := by exact_mod_cast hc
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((Multiset.card S).choose (K - 1) : ℝ)),
        div_le_iff₀ (by positivity)]
      linarith
  have := abs_le.1 h3
  unfold topRule
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma topRule_train (ψ : Z → ℝ) (x : Pt K b → Z) (k : Fin K) (z : Z) : topRule K ψ (trainSet x k) z
    = 1 / 2 + ψ z * (∑ E ∈ (outFold K b k).powersetCard (K - 1), ∏ i ∈ E, ψ (x i))
        / (2 * (((K - 1) * b).choose (K - 1) : ℝ)) := by
  unfold topRule trainSet
  rw [Multiset.map_map, Multiset.card_map]
  have h1 : Multiset.card (outFold K b k).val = (K - 1) * b := card_outFold k
  have h2 : ((outFold K b k).val.map (ψ ∘ x)).esymm (K - 1)
      = ∑ E ∈ (outFold K b k).powersetCard (K - 1), ∏ i ∈ E, ψ (x i) :=
    Finset.esymm_map_val (fun i => ψ (x i)) (outFold K b k) (K - 1)
  rw [h1, h2]

variable [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]

lemma topRule_risk {ψ : Z → ℝ} (i0 : Integrable ψ P) (h0 : ∫ z, ψ z ∂P = 0) (x : Pt K b → Z) (k : Fin K) :
    foldRisk (topRule K ψ) P x k = 1 / 2 := by
  have e0 : ∀ c d : ℝ, ∫ z, ψ z * c / d ∂P = 0 := fun c d => by
    rw [integral_div, integral_mul_const, h0]; simp
  unfold foldRisk
  simp only [topRule_train]
  rw [integral_add (integrable_const _) ((i0.mul_const _).div_const _), e0]
  simp

lemma topRule_resid {ψ : Z → ℝ} (i0 : Integrable ψ P) (h0 : ∫ z, ψ z ∂P = 0) (x : Pt K b → Z) (p : Pt K b) :
    resid (topRule K ψ) P x p = (2 * (((K - 1) * b).choose (K - 1) : ℝ))⁻¹
      * ∑ E ∈ (outFold K b p.1).powersetCard (K - 1), ∏ i ∈ insert p E, ψ (x i) := by
  unfold resid lossTable
  rw [topRule_risk i0 h0, topRule_train, add_sub_cancel_left]
  have : ∑ E ∈ (outFold K b p.1).powersetCard (K - 1), ∏ i ∈ insert p E, ψ (x i)
      = ψ (x p) * ∑ E ∈ (outFold K b p.1).powersetCard (K - 1), ∏ i ∈ E, ψ (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [Finset.prod_insert fun h => notMem_outFold p ((Finset.mem_powersetCard.1 hE).1 h)]
  rw [this]; ring

lemma int_prod_psi {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : Z → ℝ} (h0 : ∫ z, ψ z ∂P = 0) (G₁ G₂ : Finset ι) :
    ∫ x : ι → Z, (∏ i ∈ G₁, ψ (x i)) * ∏ i ∈ G₂, ψ (x i) ∂(Measure.pi fun _ => P)
      = if G₁ = G₂ then (∫ z, ψ z ^ 2 ∂P) ^ G₁.card else 0 := by
  let f : ι → Z → ℝ := fun i z => (if i ∈ G₁ then ψ z else 1) * (if i ∈ G₂ then ψ z else 1)
  have e : ∀ x : ι → Z, (∏ i ∈ G₁, ψ (x i)) * ∏ i ∈ G₂, ψ (x i) = ∏ i, f i (x i) := fun x => by
    simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_mem]
  simp only [e]
  rw [integral_fintype_prod_eq_prod]
  split_ifs with h
  · subst h
    have : ∀ i, ∫ z, f i z ∂P = if i ∈ G₁ then ∫ z, ψ z ^ 2 ∂P else 1 := fun i => by
      by_cases hi : i ∈ G₁ <;> simp [f, hi, pow_two]
    simp only [this, Fintype.prod_ite_mem, Finset.prod_const]
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ G₁ ↔ i ∈ G₂) := by
      by_contra hh
      exact h (Finset.ext fun i => by_contra fun hi => hh ⟨i, hi⟩)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases h1 : i ∈ G₁ <;> by_cases h2 : i ∈ G₂
    · exact absurd (iff_of_true h1 h2) hi
    · simp [f, h1, h2, h0]
    · simp [f, h1, h2, h0]
    · exact absurd (iff_of_false h1 h2) hi

lemma integrable_prod_psi {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : Z → ℝ} (mψ : Measurable ψ)
    (bψ : ∀ z, |ψ z| ≤ 1) (G₁ G₂ : Finset ι) :
    Integrable (fun x : ι → Z => (∏ i ∈ G₁, ψ (x i)) * ∏ i ∈ G₂, ψ (x i)) (Measure.pi fun _ => P) := by
  have m : Measurable fun x : ι → Z => (∏ i ∈ G₁, ψ (x i)) * ∏ i ∈ G₂, ψ (x i) := by fun_prop
  have hb : ∀ (G : Finset ι) (x : ι → Z), |∏ i ∈ G, ψ (x i)| ≤ 1 := fun G x => by
    rw [Finset.abs_prod]; exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => bψ _
  refine Integrable.of_bound m.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (hb G₁ x) (hb G₂ x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma top_cov (hK : 2 ≤ K) {ψ : Z → ℝ} (mψ : Measurable ψ) (bψ : ∀ z, |ψ z| ≤ 1) (i0 : Integrable ψ P)
    (h0 : ∫ z, ψ z ∂P = 0) (p q : Pt K b) :
    ∫ x, resid (topRule K ψ) P x p * resid (topRule K ψ) P x q ∂sampleLaw K b P
      = ((2 * (((K - 1) * b).choose (K - 1) : ℝ))⁻¹ ^ 2 * (∫ z, ψ z ^ 2 ∂P) ^ K)
        * (if p = q then (((K - 1) * b).choose (K - 1) : ℝ)
            else if p.1 = q.1 then 0 else (((K - 2) * b).choose (K - 2) : ℝ)) := by
  set κ := (2 * (((K - 1) * b).choose (K - 1) : ℝ))⁻¹ with hκ
  set v := ∫ z, ψ z ^ 2 ∂P with hv
  have e : ∀ x : Pt K b → Z, resid (topRule K ψ) P x p * resid (topRule K ψ) P x q
      = κ ^ 2 * ∑ G ∈ (outFold K b p.1).powersetCard (K - 1), ∑ G' ∈ (outFold K b q.1).powersetCard (K - 1),
          (∏ i ∈ insert p G, ψ (x i)) * ∏ i ∈ insert q G', ψ (x i) := fun x => by
    rw [topRule_resid i0 h0, topRule_resid i0 h0, ← Finset.sum_mul_sum]; ring
  simp only [e]
  unfold sampleLaw
  rw [integral_const_mul, integral_finsetSum _ fun G _ => integrable_finsetSum _ fun G' _ =>
    integrable_prod_psi mψ bψ _ _]
  have e1 : ∀ G ∈ (outFold K b p.1).powersetCard (K - 1),
      ∫ x : Pt K b → Z, ∑ G' ∈ (outFold K b q.1).powersetCard (K - 1),
        (∏ i ∈ insert p G, ψ (x i)) * ∏ i ∈ insert q G', ψ (x i) ∂(Measure.pi fun _ => P)
      = v ^ K * ∑ G' ∈ (outFold K b q.1).powersetCard (K - 1), (if insert p G = insert q G' then (1 : ℝ) else 0) :=
    fun G hG => by
      rw [integral_finsetSum _ fun G' _ => integrable_prod_psi mψ bψ _ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G' _ => ?_
      rw [int_prod_psi h0, card_insert_of_powersetCard hK hG]
      split_ifs <;> simp [hv]
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, count_shared hK p q]
  ring

theorem upper_attained (hK : 2 ≤ K) (hb : 1 ≤ b) {A : Set Z} (hA : MeasurableSet A) (h0 : 0 < P.real A)
    (h1 : P.real A < 1) :
    ∃ ℓ : Rule Z, (∀ S z, ℓ S z ∈ Icc (0 : ℝ) 1) ∧ Measurable (lossTable (K := K) (b := b) ℓ) ∧
      0 < Dn K b ℓ P ∧ Cn K b ℓ P = mu K b * Dn K b ℓ P := by
  set ψ := cInd A (P.real A) with hψ
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  have mψ : Measurable ψ := measurable_cInd hA _
  have bψ : ∀ z, |ψ z| ≤ 1 := abs_cInd_le h0.le h1.le
  have iψ : Integrable ψ P := Integrable.of_bound mψ.aestronglyMeasurable 1 (ae_of_all _ bψ)
  have ψ0 : ∫ z, ψ z ∂P = 0 := integral_cInd hA
  have cpos : (0 : ℝ) < ((K - 1) * b).choose (K - 1) := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right _ hb)
  have vpos : 0 < ∫ z, ψ z ^ 2 ∂P := by
    have hne : ∀ z, ψ z ≠ 0 := fun z => by
      by_cases hz : z ∈ A
      · rw [hψ, cInd_mem hz]; linarith
      · rw [hψ, cInd_notMem hz]; linarith
    rw [integral_pos_iff_support_of_nonneg (fun z => sq_nonneg _)
      (Integrable.of_bound (mψ.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (bψ z)))]
    have : Function.support (fun z => ψ z ^ 2) = univ := by
      ext z; simp [hne z]
    rw [this, measure_univ]; exact one_pos
  have hm : Measurable (lossTable (K := K) (b := b) (topRule K ψ)) := by
    refine Measurable.of_eval fun p => ?_
    have e : (fun x : Pt K b → Z => lossTable (topRule K ψ) x p) = fun x =>
        1 / 2 + ψ (x p) * (∑ E ∈ (outFold K b p.1).powersetCard (K - 1), ∏ i ∈ E, ψ (x i))
          / (2 * (((K - 1) * b).choose (K - 1) : ℝ)) := funext fun x => topRule_train ψ x p.1 (x p)
    rw [e]
    fun_prop
  set s := (2 * (((K - 1) * b).choose (K - 1) : ℝ))⁻¹ ^ 2 * (∫ z, ψ z ^ 2 ∂P) ^ K with hs
  have spos : 0 < s := by positivity
  have hD : Dn K b (topRule K ψ) P = s * (((K - 1) * b).choose (K - 1) : ℝ) := by
    unfold Dn
    have e : ∀ p : Pt K b, ∫ x, resid (topRule K ψ) P x p ^ 2 ∂sampleLaw K b P
        = s * (((K - 1) * b).choose (K - 1) : ℝ) := fun p => by
      have := top_cov (P := P) hK mψ bψ iψ ψ0 p p
      rw [ite_eq_left rfl] at this
      exact (integral_congr_ae (ae_of_all _ fun x => pow_two _)).trans this
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hC : Cn K b (topRule K ψ) P = s * (((K - 2) * b).choose (K - 2) : ℝ) * (((K - 1) * b : ℕ) : ℝ) := by
    unfold Cn
    have e : ∀ p q : Pt K b, (if p.1 = q.1 then 0 else
        ∫ x, resid (topRule K ψ) P x p * resid (topRule K ψ) P x q ∂sampleLaw K b P)
        = if p.1 = q.1 then 0 else s * (((K - 2) * b).choose (K - 2) : ℝ) := fun p q => by
      by_cases hf : p.1 = q.1
      · simp [hf]
      · have hpq : p ≠ q := fun h => hf (by rw [h])
        rw [ite_eq_right hf, ite_eq_right hf, top_cov hK mψ bψ iψ ψ0 p q, ite_eq_right hpq, ite_eq_right hf]
    have e' : ∀ p : Pt K b, (∑ q : Pt K b, if p.1 = q.1 then 0 else s * (((K - 2) * b).choose (K - 2) : ℝ))
        = (((K - 1) * b : ℕ) : ℝ) * (s * (((K - 2) * b).choose (K - 2) : ℝ)) := fun p => by
      rw [← card_outFold (b := b) p.1, ← nsmul_eq_mul, ← Finset.sum_const]
      unfold outFold
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hf : p.1 = q.1
      · simp [hf]
      · simp [hf, Ne.symm hf]
    simp only [e, e', Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  refine ⟨topRule K ψ, topRule_mem bψ, hm, by rw [hD]; positivity, ?_⟩
  rw [hC, hD, mu_eq_count hK hb]
  field_simp

end PriceOfTable
