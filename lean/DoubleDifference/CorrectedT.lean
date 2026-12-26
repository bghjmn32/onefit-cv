import DoubleDifference.Uneven
import Reciprocity.Resample
/-! # The corrected t interval of repeated cross-validation

The sum of squares of the `R K` fold means splits into a part inside the rounds and a part between the rounds. If all models have the same risk,
the first part is read off the second moments of one round, and the second part is the sample variance of the round means. Only the sizes of the
folds matter, so the plan may be random as long as it is independent of the rows and the seed. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl ov recip)

namespace DoubleDifference

section OneRound
variable {K R b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Fin R → ι → Fin K}
  {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}

/-- The loss at the held-out row `i` in round `r` minus the risk of the same model. -/
noncomputable def roundDev (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (f : Fin R → ι → Fin K) (r : Fin R) (i : ι) (q : (ι → Z) × 𝒰) : ℝ :=
  held T P (tr f r (f r i)) i q

/-- The mean loss of the fold `k` in round `r` minus the risk of the same model. -/
noncomputable def foldDev (T : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (b : ℕ) (f : Fin R → ι → Fin K) (r : Fin R) (k : Fin K)
    (q : (ι → Z) × 𝒰) : ℝ := (∑ i with f r i = k, roundDev T P f r i q) / b

omit [DecidableEq ι] [MeasurableSpace 𝒰] in
/-- If all models of the plan have the risk `t`, the mean loss of a fold is its deviation plus `t`. -/
lemma fold_mean (hb : (b : ℝ) ≠ 0) (hf : FoldSize f b) {q : (ι → Z) × 𝒰} {t : ℝ} (hq : ∀ r k, rk T P (tr f r k) q = t) (r : Fin R) (k : Fin K) :
    (∑ i with f r i = k, ls T f r i q) / b = foldDev T P b f r k q + t := by
  have e : ∀ i ∈ univ.filter (fun i => f r i = k), ls T f r i q = roundDev T P f r i q + t := fun i _ => by
    rw [← hq r (f r i)]; unfold ls roundDev held gl rk; ring
  have c : ((univ.filter fun i => f r i = k).card : ℝ) = b := by exact_mod_cast hf r k
  unfold foldDev
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, c]
  field_simp

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

omit [DecidableEq ι] in
/-- Almost every sample gives the model of a given training set the common risk. -/
lemma risk_ae {n : ℕ} {t : ℝ} (h : ∀ᵐ q ∂ν.prod (Measure.pi fun _ : Fin n => P), ∫ ζ, T q.1 (univ.val.map q.2) ζ ∂P = t) {A : Finset ι}
    (hA : A.card = n) : ∀ᵐ q ∂(Measure.pi fun _ : ι => P).prod ν, rk T P A q = t := by
  have mp : MeasurePreserving (fun q : (ι → Z) × 𝒰 => (q.2, q.1 ∘ Reciprocity.enum A hA)) ((Measure.pi fun _ : ι => P).prod ν)
      (ν.prod (Measure.pi fun _ : Fin n => P)) :=
    Measure.measurePreserving_swap.comp
      ((PriceOfTable.mp_comp_inj P (Reciprocity.enum_injective A hA)).prod (MeasurePreserving.id ν))
  filter_upwards [mp.quasiMeasurePreserving.ae h] with q hq
  rw [← hq]
  unfold rk
  rw [← Reciprocity.rows_enum A hA q.1]

lemma memLp_roundDev (h : SqAt T P ν ((K - 1) * b)) (hf : FoldSize f b) (r : Fin R) (i : ι) :
    MemLp (roundDev T P f r i) 2 ((Measure.pi fun _ => P).prod ν) := (h.held (hf.tr_card r _) notMem_tr).2

lemma mean_roundDev (h : SqAt T P ν ((K - 1) * b)) (hf : FoldSize f b) (r : Fin R) (i : ι) :
    ∫ q, roundDev T P f r i q ∂(Measure.pi fun _ => P).prod ν = 0 := Reciprocity.held_mean h (hf.tr_card r _) notMem_tr

/-- Two held-out losses of one round. -/
lemma pair_own (h : SqAt T P ν ((K - 1) * b)) (hf : FoldSize f b) (r : Fin R) (i j : ι) :
    ∫ q, roundDev T P f r i q * roundDev T P f r j q ∂(Measure.pi fun _ => P).prod ν
      = (if i = j then ov T P ν ((K - 1) * b) ((K - 1) * b) else 0)
        + if f r j ≠ f r i then recip T P ν ((K - 1) * b) ((K - 1) * b - b) else 0 := by
  unfold roundDev
  rw [Reciprocity.pair_any h (hf.tr_card r _) (hf.tr_card r _) notMem_tr notMem_tr]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right fun h => h rfl, add_zero, Finset.inter_self, hf.tr_card]
  · rw [ite_eq_right hij, ite_eq_right hij, zero_add]
    by_cases h1 : f r j = f r i
    · rw [ite_eq_right fun h => mem_tr.1 h.1 h1, ite_eq_right fun h => h h1]
    · rw [ite_eq_left ⟨mem_tr.2 h1, mem_tr.2 (Ne.symm h1)⟩, ite_eq_left h1, hf.shared, cell_own (Ne.symm h1), Nat.sub_zero]

/-- The second moments of one round: the pairs of rows in different folds, the sum over all rows, and the sums over the folds. -/
theorem fold_moments (h : SqAt T P ν ((K - 1) * b)) (hf : FoldSize f b) (r : Fin R) :
    ∫ q, ∑ i, ∑ j, (if f r j ≠ f r i then roundDev T P f r i q * roundDev T P f r j q else 0) ∂(Measure.pi fun _ => P).prod ν
      = (K * b : ℕ) * (((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 1) * b - b)) ∧
    ∫ q, (∑ i, roundDev T P f r i q) ^ 2 ∂(Measure.pi fun _ => P).prod ν
      = (K * b : ℕ) * (ov T P ν ((K - 1) * b) ((K - 1) * b) + ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 1) * b - b)) ∧
    ∫ q, ∑ k, (∑ i with f r i = k, roundDev T P f r i q) ^ 2 ∂(Measure.pi fun _ => P).prod ν
      = (K * b : ℕ) * ov T P ν ((K - 1) * b) ((K - 1) * b) := by
  have m := fun i => memLp_roundDev h hf r i
  have I1 : ∀ i j, Integrable (fun q => if f r j ≠ f r i then roundDev T P f r i q * roundDev T P f r j q else 0)
      ((Measure.pi fun _ => P).prod ν) := fun i j => by split_ifs; exacts [Ladder.int_mul (m i) (m j), integrable_zero _ _ _]
  have I2 := integrable_finsetSum univ fun i (_ : i ∈ univ) => integrable_finsetSum univ fun j (_ : j ∈ univ) => I1 i j
  have c : ∀ i : ι, ((univ.filter fun j => f r j ≠ f r i).card : ℝ) = ((K - 1) * b : ℕ) := fun i => by
    exact_mod_cast hf.tr_card r (f r i)
  have e1 : ∫ q, ∑ i, ∑ j, (if f r j ≠ f r i then roundDev T P f r i q * roundDev T P f r j q else 0) ∂(Measure.pi fun _ => P).prod ν
      = (K * b : ℕ) * (((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 1) * b - b)) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => I1 i j]
    have : ∀ i, ∫ q, ∑ j, (if f r j ≠ f r i then roundDev T P f r i q * roundDev T P f r j q else 0) ∂(Measure.pi fun _ => P).prod ν
        = ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 1) * b - b) := fun i => by
      rw [integral_finsetSum _ fun j _ => I1 i j, ← c i, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : f r j ≠ f r i
      · simp only [ite_eq_left h1]
        rw [pair_own h hf, ite_eq_left h1, ite_eq_right fun e : i = j => h1 (e ▸ rfl), zero_add]
      · simp only [ite_eq_right h1, integral_zero]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hf.card_rows r]
  have e2 : ∫ q, (∑ i, roundDev T P f r i q) ^ 2 ∂(Measure.pi fun _ => P).prod ν
      = (K * b : ℕ) * (ov T P ν ((K - 1) * b) ((K - 1) * b) + ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 1) * b - b)) := by
    simp only [sq]
    rw [Ladder.integral_sum_mul_sum univ univ (fun i _ => m i) fun i _ => m i]
    simp only [pair_own h hf, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, c, Finset.card_univ, hf.card_rows r]
    ring
  refine ⟨e1, e2, ?_⟩
  have p : ∀ q, ∑ k, (∑ i with f r i = k, roundDev T P f r i q) ^ 2 = (∑ i, roundDev T P f r i q) ^ 2
      - ∑ i, ∑ j, (if f r j ≠ f r i then roundDev T P f r i q * roundDev T P f r j q else 0) := fun q => by
    have a1 : ∀ k, (∑ i with f r i = k, roundDev T P f r i q) ^ 2
        = ∑ i with f r i = k, ∑ j, if f r j = f r i then roundDev T P f r i q * roundDev T P f r j q else 0 := fun k => by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_filter, (Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl fun k _ => a1 k, Finset.sum_fiberwise, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : f r j = f r i <;> simp [h1]
  simp only [p]
  rw [integral_sub (memLp_finsetSum _ fun i _ => m i).integrable_sq I2, e1, e2]
  ring

end OneRound

section Choice
variable {Ω E σ : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace σ] [MeasurableSingletonClass σ] [Fintype σ]
  {μ : Measure Ω} {Q : Measure E} {Y : Ω → E} {N : Ω → σ} {F : σ → E → ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace σ] [MeasurableSingletonClass σ] in
/-- A statistic that is chosen by a finite random variable, as a finite sum. -/
lemma choice_sum (ω : Ω) : F (N ω) (Y ω) = ∑ s, (N ⁻¹' {s}).indicator (fun ω => F s (Y ω)) ω := by
  classical
  simp [Set.indicator_apply]

omit [Fintype σ] in
lemma choice_term {p : ENNReal} (hY : MeasurePreserving Y μ Q) (hN : Measurable N) (hF : ∀ ω, MemLp (F (N ω)) p Q) (s : σ) :
    MemLp ((N ⁻¹' {s}).indicator fun ω => F s (Y ω)) p μ := by
  rcases Set.eq_empty_or_nonempty (N ⁻¹' {s}) with h | ⟨ω, rfl⟩
  · rw [h, Set.indicator_empty]; exact MemLp.zero
  · exact ((hF ω).comp_measurePreserving hY).indicator (hN (measurableSet_singleton _)).nullMeasurableSet

/-- A statistic that is chosen by a finite random variable has the moments that all choices have. -/
lemma choice_memLp {p : ENNReal} (hY : MeasurePreserving Y μ Q) (hN : Measurable N) (hF : ∀ ω, MemLp (F (N ω)) p Q) :
    MemLp (fun ω => F (N ω) (Y ω)) p μ := by
  simp only [choice_sum (F := F)]
  exact memLp_finsetSum _ fun s _ => choice_term hY hN hF s

/-- If the choice is independent of the data and every choice has the mean `c`, the chosen statistic has the mean `c`. -/
theorem choice_const [IsProbabilityMeasure μ] (hY : MeasurePreserving Y μ Q) (hN : Measurable N) (hi : IndepFun Y N μ) {c : ℝ}
    (hF : ∀ ω, Integrable (F (N ω)) Q) (hc : ∀ ω, ∫ y, F (N ω) y ∂Q = c) : ∫ ω, F (N ω) (Y ω) ∂μ = c := by
  classical
  have hF' : ∀ ω, MemLp (F (N ω)) 1 Q := fun ω => memLp_one_iff_integrable.2 (hF ω)
  simp only [choice_sum (F := F)]
  rw [integral_finsetSum _ fun s _ => memLp_one_iff_integrable.1 (choice_term hY hN hF' s)]
  have e : ∀ s, ∫ ω, (N ⁻¹' {s}).indicator (fun ω => F s (Y ω)) ω ∂μ = μ.real (N ⁻¹' {s}) * c := fun s => by
    rcases Set.eq_empty_or_nonempty (N ⁻¹' {s}) with h | ⟨ω₀, h⟩
    · rw [h]; simp
    · have h' : N ω₀ = s := h
      subst h'
      have a : (N ⁻¹' {N ω₀}).indicator (fun ω => F (N ω₀) (Y ω))
          = fun ω => (({N ω₀} : Set σ).indicator (fun _ => (1 : ℝ)) ∘ N) ω * (F (N ω₀) ∘ Y) ω := by
        funext ω; by_cases h1 : N ω = N ω₀ <;> simp [h1]
      have m1 : Measurable (({N ω₀} : Set σ).indicator fun _ => (1 : ℝ)) := measurable_const.indicator (measurableSet_singleton _)
      have m2 : AEMeasurable (F (N ω₀)) (μ.map Y) := by rw [hY.map_eq]; exact (hF ω₀).aestronglyMeasurable.aemeasurable
      have j := hi.symm.comp₀ hN.aemeasurable hY.measurable.aemeasurable m1.aemeasurable m2
      have b1 : ∫ ω, (({N ω₀} : Set σ).indicator (fun _ => (1 : ℝ)) ∘ N) ω ∂μ = μ.real (N ⁻¹' {N ω₀}) := by
        have : ({N ω₀} : Set σ).indicator (fun _ => (1 : ℝ)) ∘ N = (N ⁻¹' {N ω₀}).indicator fun _ => (1 : ℝ) :=
          funext fun ω => (Set.indicator_comp_right N).symm
        rw [this, integral_indicator_const _ (hN (measurableSet_singleton (N ω₀))), smul_eq_mul, mul_one]
      have b2 : ∫ ω, (F (N ω₀) ∘ Y) ω ∂μ = c := (Ladder.mp_integral hY (hF ω₀).aestronglyMeasurable).trans (hc ω₀)
      rw [a, j.integral_fun_mul_eq_mul_integral (m1.comp hN).aestronglyMeasurable
        ((hF ω₀).aestronglyMeasurable.comp_measurePreserving hY), b1, b2]
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.sum_mul, sum_measureReal_preimage_singleton _ fun s _ => hN (measurableSet_singleton s)]
  simp

end Choice

section Plan
variable {K R b n : ℕ} {Z 𝒰 Ω : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace Ω] {T : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z}
  {ν : Measure 𝒰} {μ : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

/-- The deviations of the fold means for a plan that is chosen independently of the rows and the seed. -/
theorem plan_means (h : SqAt T P ν ((K - 1) * b)) (hb : 1 ≤ b) {Y : Ω → (Fin n → Z) × 𝒰}
    (hY : MeasurePreserving Y μ ((Measure.pi fun _ => P).prod ν)) {f : Ω → Fin R → Fin n → Fin K} (hfm : Measurable f)
    (hfi : IndepFun Y f μ) (hf : ∀ ω, FoldSize (f ω) b) :
    (∀ r k, MemLp (fun ω => foldDev T P b (f ω) r k (Y ω)) 2 μ) ∧ (∀ r k, ∫ ω, foldDev T P b (f ω) r k (Y ω) ∂μ = 0) ∧
    (∀ r, (K * b : ℕ) * ∫ ω, ∑ k, foldDev T P b (f ω) r k (Y ω) ^ 2 ∂μ = K ^ 2 * ov T P ν ((K - 1) * b) ((K - 1) * b)) ∧
    ∀ r, (K * b : ℕ) * ∫ ω, (∑ k, foldDev T P b (f ω) r k (Y ω)) ^ 2 ∂μ
      = K ^ 2 * (ov T P ν ((K - 1) * b) ((K - 1) * b) + ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 1) * b - b)) := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have m : ∀ ω r k, MemLp (foldDev T P b (f ω) r k) 2 ((Measure.pi fun _ : Fin n => P).prod ν) := fun ω r k => by
    have e : foldDev T P b (f ω) r k = fun q => (b : ℝ)⁻¹ * ∑ i with f ω r i = k, roundDev T P (f ω) r i q := by
      funext q; unfold foldDev; ring
    rw [e]
    exact (memLp_finsetSum _ fun i _ => memLp_roundDev h (hf ω) r i).const_mul _
  refine ⟨fun r k => choice_memLp (F := fun g q => foldDev T P b g r k q) hY hfm fun ω => m ω r k, fun r k => ?_, fun r => ?_, fun r => ?_⟩
  · refine choice_const (F := fun g q => foldDev T P b g r k q) hY hfm hfi (fun ω => (m ω r k).integrable one_le_two) fun ω => ?_
    unfold foldDev
    rw [integral_div, integral_finsetSum _ fun i _ => (memLp_roundDev h (hf ω) r i).integrable one_le_two,
      Finset.sum_eq_zero fun i _ => mean_roundDev h (hf ω) r i, zero_div]
  · rw [choice_const (F := fun g q => ∑ k, foldDev T P b g r k q ^ 2) (c := (K * b : ℕ) * ov T P ν ((K - 1) * b) ((K - 1) * b) / b ^ 2) hY hfm hfi
      (fun ω => integrable_finsetSum _ fun k _ => (m ω r k).integrable_sq) fun ω => ?_]
    · push_cast; field_simp
    · simp only [foldDev, div_pow, ← Finset.sum_div]
      rw [integral_div, (fold_moments h (hf ω) r).2.2]
  · rw [choice_const (F := fun g q => (∑ k, foldDev T P b g r k q) ^ 2) (c := (K * b : ℕ) * (ov T P ν ((K - 1) * b) ((K - 1) * b)
        + ((K - 1) * b : ℕ) * recip T P ν ((K - 1) * b) ((K - 1) * b - b)) / b ^ 2) hY hfm hfi
      (fun ω => (memLp_finsetSum _ fun k _ => m ω r k).integrable_sq) fun ω => ?_]
    · push_cast; field_simp
    · simp only [foldDev, ← Finset.sum_div, Finset.sum_fiberwise, div_pow]
      rw [integral_div, (fold_moments h (hf ω) r).2.1]

end Plan

section Means
variable {K R : ℕ}

/-- The sum of squares of all means around their mean. -/
lemma split_means (hK : (K : ℝ) ≠ 0) (hR : (R : ℝ) ≠ 0) (y : Fin R → Fin K → ℝ) :
    ∑ r, ∑ k, (y r k - (∑ s, ∑ l, y s l) / (R * K)) ^ 2 = ∑ r, ∑ k, y r k ^ 2 - (∑ s, ∑ l, y s l) ^ 2 / (R * K) := by
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ s, ∑ l, y s l := ⟨_, rfl⟩
  have e : ∀ r k, (y r k - t / (R * K)) ^ 2 = y r k ^ 2 - 2 * (t / (R * K)) * y r k + (t / (R * K)) ^ 2 := fun r k => by ring
  simp only [← ht, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-- The sum of squares of the round means around their mean. -/
lemma split_rounds (hK : (K : ℝ) ≠ 0) (hR : (R : ℝ) ≠ 0) (y : Fin R → Fin K → ℝ) :
    ∑ r, ((∑ k, y r k) / K - (∑ s, ∑ l, y s l) / (R * K)) ^ 2 = (∑ r, (∑ k, y r k) ^ 2 - (∑ s, ∑ l, y s l) ^ 2 / R) / K ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ s, ∑ l, y s l := ⟨_, rfl⟩
  have e : ∀ r, ((∑ k, y r k) / K - t / (R * K)) ^ 2 = (∑ k, y r k) ^ 2 / K ^ 2 - 2 * (t / (R * K)) / K * (∑ k, y r k) + (t / (R * K)) ^ 2 :=
    fun r => by ring
  simp only [← ht, e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- A common shift moves all means by the same amount. -/
lemma shift_means (hK : (K : ℝ) ≠ 0) (hR : (R : ℝ) ≠ 0) {x y : Fin R → Fin K → ℝ} {t : ℝ} (h : ∀ r k, x r k = y r k + t) :
    (∑ r, ∑ k, x r k) / (R * K) = (∑ r, ∑ k, y r k) / (R * K) + t ∧ ∀ r, (∑ k, x r k) / K = (∑ k, y r k) / K + t := by
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨by field_simp, fun r => by field_simp⟩

/-- **The two readings of `R K` means.** `n D` and `n (D + C)` are the second moments of one round, `W` is `n` times the mean sample variance of the
round means. -/
theorem means_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hK : 2 ≤ K) (hR : 1 ≤ R) {y : Ω → Fin R → Fin K → ℝ}
    (hy : ∀ r k, MemLp (fun ω => y ω r k) 2 μ) {n D C W : ℝ} (h1 : ∀ r, n * ∫ ω, ∑ k, y ω r k ^ 2 ∂μ = K ^ 2 * D)
    (h2 : ∀ r, n * ∫ ω, (∑ k, y ω r k) ^ 2 ∂μ = K ^ 2 * (D + C))
    (hW : W = n * ∫ ω, (∑ r, ((∑ k, y ω r k) / K - (∑ s, ∑ l, y ω s l) / (R * K)) ^ 2) / (R - 1) ∂μ) :
    n * ∫ ω, ((∑ r, ∑ k, y ω r k) / (R * K)) ^ 2 ∂μ = D + C - (1 - 1 / R) * W ∧
    Integrable (fun ω => (∑ r, ∑ k, (y ω r k - (∑ s, ∑ l, y ω s l) / (R * K)) ^ 2) / (R * K - 1)) μ ∧
    n * (1 / (R * K) + 1 / (K - 1)) * ∫ ω, (∑ r, ∑ k, (y ω r k - (∑ s, ∑ l, y ω s l) / (R * K)) ^ 2) / (R * K - 1) ∂μ
      = (R * K + K - 1) * (R * ((K - 1) * D - C) + (R - 1) * W) / (R * (K - 1) * (R * K - 1)) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have hRK : (R : ℝ) * K - 1 ≠ 0 := by nlinarith
  have m1 := fun r => memLp_finsetSum univ fun k (_ : k ∈ univ) => hy r k
  have i1 : ∀ r, Integrable (fun ω => ∑ k, y ω r k ^ 2) μ := fun r => integrable_finsetSum _ fun k _ => (hy r k).integrable_sq
  have i2 : ∀ r, Integrable (fun ω => (∑ k, y ω r k) ^ 2) μ := fun r => (m1 r).integrable_sq
  have it : Integrable (fun ω => (∑ r, ∑ k, y ω r k) ^ 2) μ := (memLp_finsetSum univ fun r _ => m1 r).integrable_sq
  obtain ⟨v, hv⟩ : ∃ v, v = n * ∫ ω, (∑ r, ∑ k, y ω r k) ^ 2 ∂μ := ⟨_, rfl⟩
  have a1 : n * ∫ ω, ∑ r, ∑ k, y ω r k ^ 2 ∂μ = R * (K ^ 2 * D) := by
    rw [integral_finsetSum _ fun r _ => i1 r, Finset.mul_sum, Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have a2 : n * ∫ ω, ∑ r, (∑ k, y ω r k) ^ 2 ∂μ = R * (K ^ 2 * (D + C)) := by
    rw [integral_finsetSum _ fun r _ => i2 r, Finset.mul_sum, Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have w : (R - 1) * W = R * (D + C) - v / (R * K ^ 2) := by
    have e : n * ∫ ω, ∑ r, ((∑ k, y ω r k) / K - (∑ s, ∑ l, y ω s l) / (R * K)) ^ 2 ∂μ = R * (D + C) - v / (R * K ^ 2) := by
      simp only [split_rounds hK0 hR0]
      rw [integral_div, integral_sub (integrable_finsetSum _ fun r _ => i2 r) (it.div_const _), integral_div, ← mul_div_assoc, mul_sub, a2,
        ← mul_div_assoc, ← hv]
      field_simp
    rw [← e, hW]
    rcases eq_or_ne (R : ℝ) 1 with h | h
    · have hR' : R = 1 := by exact_mod_cast h
      subst hR'
      simp
    · have h' : (R : ℝ) - 1 ≠ 0 := sub_ne_zero.2 h
      rw [integral_div]; field_simp
  have hv' : v = (R * (D + C) - (R - 1) * W) * (R * K ^ 2) := by rw [w]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [div_pow]
    rw [integral_div, ← mul_div_assoc, ← hv, hv']; field_simp
  · simp only [split_means hK0 hR0]
    exact ((integrable_finsetSum _ fun r _ => i1 r).sub (it.div_const _)).div_const _
  · simp only [split_means hK0 hR0]
    rw [integral_div, integral_sub (integrable_finsetSum _ fun r _ => i1 r) (it.div_const _), integral_div]
    have e : ∀ s t c : ℝ, n * c * ((s - t / (R * K)) / (R * K - 1)) = c * ((n * s - n * t / (R * K)) / (R * K - 1)) := fun s t c => by ring
    rw [e, a1, ← hv, hv']; field_simp; ring

/-- When the corrected estimate is not too small on average. -/
lemma corrected_iff {k r D C W : ℝ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    D + C - (1 - 1 / r) * W ≤ (r * k + k - 1) * (r * ((k - 1) * D - C) + (r - 1) * W) / (r * (k - 1) * (r * k - 1))
      ↔ C ≤ (k - 1) / (r * k) * D + (1 - 1 / r) * W := by
  have h1 : 0 < r * k - 1 := by nlinarith
  have h2 : 0 < k - 1 := by linarith
  have h3 : 0 < r := by linarith
  have h4 : 0 < k := by linarith
  have e : (r * k + k - 1) * (r * ((k - 1) * D - C) + (r - 1) * W) / (r * (k - 1) * (r * k - 1)) - (D + C - (1 - 1 / r) * W)
      = r * k ^ 2 / ((k - 1) * (r * k - 1)) * ((k - 1) / (r * k) * D + (1 - 1 / r) * W - C) := by
    field_simp; ring
  rw [← sub_nonneg, e, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

end Means

end DoubleDifference
