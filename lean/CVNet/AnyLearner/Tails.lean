import CVNet.AnyLearner.MeanSquare
import CVNet.NormalApprox.Coupling
import Mathlib.Probability.Moments.SubGaussian
/-! # The event on which one observation moves the statistic little

Given all points outside fold `k`, the terms of a sum over fold `k` are i.i.d. and bounded, so
Hoeffding's inequality applies conditionally. On an event whose complement has probability at most
`((1 + K) Cω + 4 K) / n⁷`, the statistic is at most `4 A₀ √K ℓ` in absolute value and removing one observation
changes it by at most `(2 A₀ + K (3 + 2 A₀)) ℓ² / √n`. -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section Hoeffding
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (P : Measure Z) [IsProbabilityMeasure P]

/-- One-sided Hoeffding bound for a sum over one fold, fixed function. -/
theorem hoeffding_fold {h : Z → ℝ} (hm : Measurable h) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ ζ, |h ζ| ≤ τ)
    (k : Fin K) {t : ℝ} (ht : 0 ≤ t) :
    (sampleLaw K b P).real {y | t ≤ ∑ v : Fin b, (h (y (k, v)) - ∫ ζ, h ζ ∂P)}
      ≤ Real.exp (-t ^ 2 / (2 * (b * τ ^ 2))) := by
  have hi : iIndepFun (fun (p : Pt K b) (y : Pt K b → Z) => h (y p) - ∫ ζ, h ζ ∂P) (sampleLaw K b P) :=
    iIndepFun_pi (X := fun (_ : Pt K b) (z : Z) => h z - ∫ ζ, h ζ ∂P)
      fun _ => (hm.sub_const _).aemeasurable
  have hj : iIndepFun (fun (v : Fin b) (y : Pt K b → Z) => h (y (k, v)) - ∫ ζ, h ζ ∂P) (sampleLaw K b P) :=
    hi.precomp (g := fun v : Fin b => ((k, v) : Pt K b)) fun v v' e => congrArg Prod.snd e
  have hs : ∀ v ∈ (univ : Finset (Fin b)), HasSubgaussianMGF
      (fun y : Pt K b → Z => h (y (k, v)) - ∫ ζ, h ζ ∂P) ((‖τ - -τ‖₊ / 2) ^ 2) (sampleLaw K b P) := by
    intro v _
    have h1 := hasSubgaussianMGF_of_mem_Icc (μ := sampleLaw K b P) (X := fun y : Pt K b → Z => h (y (k, v)))
      (a := -τ) (b := τ) (hm.comp (measurable_pi_apply _)).aemeasurable
      (ae_of_all _ fun y => ⟨(abs_le.mp (hτ _)).1, (abs_le.mp (hτ _)).2⟩)
    rwa [integral_eval_sample P (k, v) hm] at h1
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hj hs ht).trans (le_of_eq ?_)
  congr 2
  have e : (((‖τ - -τ‖₊ / 2) ^ 2 : NNReal) : ℝ) = τ ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, show τ - -τ = 2 * τ by ring, abs_of_nonneg (by positivity)]
    ring
  push_cast at e ⊢
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e]

/-- Two-sided Hoeffding bound for a sum over one fold, fixed function. -/
theorem hoeffding_fold_abs {h : Z → ℝ} (hm : Measurable h) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ ζ, |h ζ| ≤ τ)
    (k : Fin K) {t : ℝ} (ht : 0 ≤ t) :
    (sampleLaw K b P).real {y | t ≤ |∑ v : Fin b, (h (y (k, v)) - ∫ ζ, h ζ ∂P)|}
      ≤ 2 * Real.exp (-t ^ 2 / (2 * (b * τ ^ 2))) := by
  have h1 := hoeffding_fold (K := K) (b := b) P hm hτ0 hτ k ht
  have h2 := hoeffding_fold (K := K) (b := b) P hm.neg hτ0 (h := fun ζ => -h ζ)
    (fun ζ => by rw [abs_neg]; exact hτ ζ) k ht
  have hsub : {y : Pt K b → Z | t ≤ |∑ v : Fin b, (h (y (k, v)) - ∫ ζ, h ζ ∂P)|}
      ⊆ {y | t ≤ ∑ v : Fin b, (h (y (k, v)) - ∫ ζ, h ζ ∂P)}
        ∪ {y | t ≤ ∑ v : Fin b, (-h (y (k, v)) - ∫ ζ, -h ζ ∂P)} := by
    intro y hy
    rcases le_abs.mp (show t ≤ |_| from hy) with h3 | h3
    · exact Or.inl h3
    · refine Or.inr ?_
      show t ≤ ∑ v : Fin b, (-h (y (k, v)) - ∫ ζ, -h ζ ∂P)
      refine h3.trans (le_of_eq ?_)
      rw [← Finset.sum_neg_distrib, integral_neg]
      exact Finset.sum_congr rfl fun v _ => by ring
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- **Conditional Hoeffding bound.** `H x` depends on `x` only through the points outside fold `k`. -/
theorem hoeffding_refill (k : Fin K) {H : (Pt K b → Z) → Z → ℝ} (hH : BM fun q : (Pt K b → Z) × Z => H q.1 q.2)
    (hup : ∀ x y, H (refill k x y) = H x) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ x ζ, |H x ζ| ≤ τ) {t : ℝ}
    (ht : 0 ≤ t) :
    (sampleLaw K b P).real {x | t ≤ |∑ v : Fin b, (H x (x (k, v)) - ∫ ζ, H x ζ ∂P)|}
      ≤ 2 * Real.exp (-t ^ 2 / (2 * (b * τ ^ 2))) := by
  have b1 : BM fun x : Pt K b → Z => ∑ v : Fin b, (H x (x (k, v)) - ∫ ζ, H x ζ ∂P) :=
    BM.sum _ fun v _ => (hH.comp (measurable_id.prodMk (measurable_pi_apply (k, v)))).sub
      (BM.integral_right hH P)
  have hS : MeasurableSet {x : Pt K b → Z | t ≤ |∑ v : Fin b, (H x (x (k, v)) - ∫ ζ, H x ζ ∂P)|} :=
    measurableSet_le measurable_const b1.abs.1
  set S := {x : Pt K b → Z | t ≤ |∑ v : Fin b, (H x (x (k, v)) - ∫ ζ, H x ζ ∂P)|} with hSd
  rw [← integral_foldProb P hS k]
  have h1 : ∀ x, foldProb P S k x ≤ 2 * Real.exp (-t ^ 2 / (2 * (b * τ ^ 2))) := by
    intro x
    have hm : Measurable (H x) := hH.1.comp (measurable_const.prodMk measurable_id)
    have h2 : (fun y => S.indicator (fun _ => (1 : ℝ)) (refill k x y))
        = {y : Pt K b → Z | t ≤ |∑ v : Fin b, (H x (y (k, v)) - ∫ ζ, H x ζ ∂P)|}.indicator fun _ => (1 : ℝ) := by
      funext y
      have h3 : refill k x y ∈ S ↔ y ∈ {y : Pt K b → Z | t ≤ |∑ v : Fin b, (H x (y (k, v)) - ∫ ζ, H x ζ ∂P)|} := by
        simp only [hSd, Set.mem_ofPred_eq, hup, refill_same]
      by_cases h4 : refill k x y ∈ S
      · rw [Set.indicator_of_mem h4, Set.indicator_of_mem (h3.mp h4)]
      · rw [Set.indicator_of_notMem h4, Set.indicator_of_notMem fun h5 => h4 (h3.mpr h5)]
    have hS' : MeasurableSet {y : Pt K b → Z | t ≤ |∑ v : Fin b, (H x (y (k, v)) - ∫ ζ, H x ζ ∂P)|} := by
      refine measurableSet_le measurable_const (Measurable.abs ?_)
      exact Finset.measurable_sum _ fun v _ => (hm.comp (measurable_pi_apply (k, v))).sub_const _
    unfold foldProb
    rw [h2, integral_indicator_const _ hS', smul_eq_mul, mul_one]
    exact hoeffding_fold_abs P hm hτ0 (hτ x) k ht
  refine (integral_mono (bm_foldProb P hS k).integrable (integrable_const _) h1).trans ?_
  simp

end Hoeffding

/-- Truncation to `[-τ, τ]`. -/
noncomputable def clip (τ u : ℝ) : ℝ := max (-τ) (min τ u)

theorem abs_clip_le {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) : |clip τ u| ≤ τ := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_of_abs_le {τ u : ℝ} (h : |u| ≤ τ) : clip τ u = u := by
  unfold clip
  rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem abs_clip_sub_le {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) : |clip τ u - u| ≤ |u| := by
  unfold clip
  rcases le_total u (-τ) with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total u τ with h2 | h2
    · rw [min_eq_right h2, max_eq_right h, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith

theorem measurable_clip (τ : ℝ) : Measurable (clip τ) :=
  measurable_const.max (measurable_const.min measurable_id)

namespace CVArray.DeletionTables
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ)

/-- Deletion difference of the loss at a new point, truncated at the entrywise bound. -/
noncomputable def cut (_T : A.DeletionTables P A₀ c₀ Cω ℓ) (l : Fin K) (i : Pt K b) (x : Pt K b → Z) (ζ : Z) : ℝ :=
  clip (ℓ / √((K : ℝ) * b)) (A.dphi x l i ∅ ζ)

/-- Centred sum over fold `l` of the truncated differences. -/
noncomputable def cutSum (l : Fin K) (i : Pt K b) (x : Pt K b → Z) : ℝ :=
  ∑ v : Fin b, (T.cut l i x (x (l, v)) - ∫ ζ, T.cut l i x ζ ∂P)

include T

theorem bm_cut (l : Fin K) (i : Pt K b) : BM fun q : (Pt K b → Z) × Z => T.cut l i q.1 q.2 := by
  have h0 : 0 ≤ ℓ / √((K : ℝ) * b) := div_nonneg (zero_le_one.trans T.one_le) (Real.sqrt_nonneg _)
  exact ⟨(measurable_clip _).comp (T.bm_dphi l i ∅).1, _, fun q => abs_clip_le h0 _⟩

theorem bm_cutSum (l : Fin K) (i : Pt K b) : BM (T.cutSum l i) :=
  BM.sum _ fun v _ => ((T.bm_cut l i).comp (measurable_id.prodMk (measurable_pi_apply (l, v)))).sub
    (BM.integral_right (T.bm_cut l i) P)

/-- On the good event the sum over a fold of the centred deletion differences is controlled by the
truncated sum. -/
theorem abs_sum_dJ_le (hK : 2 ≤ K) (hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.good) {l : Fin K} {i : Pt K b}
    (hl : l ≠ i.1) (hπ : foldProb P T.goodᶜ l x ≤ 1 / ((K : ℝ) * b)) {t : ℝ} (ht : |T.cutSum l i x| ≤ t) :
    |∑ v : Fin b, A.dJ P x (l, v) i ∅| ≤ t + 2 * A₀ := by
  have hn := T.size_pos hK hb
  have hA := T.A₀_nonneg hK hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have h0 : 0 ≤ ℓ / √((K : ℝ) * b) := div_nonneg (zero_le_one.trans T.one_le) (Real.sqrt_nonneg _)
  have bd := T.bm_dphi l i ∅
  have bc := T.bm_cut l i
  have hcut : ∀ y ∈ T.good, ∀ v : Fin b, T.cut l i y (y (l, v)) = A.dphi y l i ∅ (y (l, v)) := by
    intro y hy v
    exact clip_of_abs_le (T.entry y hy (l, v) i ∅ hl (by simp))
  have h1 := new_point_le P l (G := fun x ζ => |T.cut l i x ζ - A.dphi x l i ∅ ζ|) (bc.sub bd).abs
    (fun x y => by funext ζ; unfold cut; rw [A.dphi_refill]) T.measurable_good (T := 0) (T' := b * (2 * A₀))
    (by positivity)
    (fun y hy => by
      refine (Finset.sum_eq_zero fun v _ => ?_).le
      rw [hcut y hy v, sub_self, abs_zero])
    (fun y => by
      rw [zero_add]
      calc _ ≤ ∑ _v : Fin b, 2 * A₀ := Finset.sum_le_sum fun v _ =>
            (abs_clip_sub_le h0 _).trans (T.abs_dphi_le y l i ∅ _)
        _ = _ := by simp) x
  rw [zero_add] at h1
  have h2 : b * ∫ ζ, |T.cut l i x ζ - A.dphi x l i ∅ ζ| ∂P ≤ 2 * A₀ := by
    refine h1.trans ?_
    calc b * (2 * A₀) * foldProb P T.goodᶜ l x ≤ b * (2 * A₀) * (1 / ((K : ℝ) * b)) :=
          mul_le_mul_of_nonneg_left hπ (by positivity)
      _ = 2 * A₀ / K := by field_simp
      _ ≤ 2 * A₀ := div_le_self (by positivity) hK1
  have bc' : BM (T.cut l i x) := bc.comp (measurable_const.prodMk measurable_id)
  have bd' : BM (A.dphi x l i ∅) := bd.comp (measurable_const.prodMk measurable_id)
  have h3 : ∑ v : Fin b, A.dJ P x (l, v) i ∅
      = T.cutSum l i x + b * ∫ ζ, (T.cut l i x ζ - A.dphi x l i ∅ ζ) ∂P := by
    rw [integral_sub bc'.integrable bd'.integrable]
    unfold cutSum
    simp only [T.dJ_eq, hcut x hx, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h3]
  refine (abs_add_le _ _).trans (add_le_add ht ?_)
  rw [abs_mul, abs_of_nonneg hb0.le]
  exact (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) hb0.le).trans h2

/-- Tail of the truncated sums. -/
theorem prob_cutSum (hK : 2 ≤ K) (hb : 2 ≤ b) (l : Fin K) (i : Pt K b) :
    (sampleLaw K b P).real {x | 3 * ℓ ^ 2 ≤ |T.cutSum l i x|} ≤ 2 / ((K : ℝ) * b) ^ 8 := by
  have hn4 := four_le_size hK hb
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hl := T.one_le
  have hlog := T.log_le
  have h0 : 0 ≤ ℓ / √((K : ℝ) * b) := div_nonneg (zero_le_one.trans hl) (Real.sqrt_nonneg _)
  have h := hoeffding_refill P l (T.bm_cut l i) (fun x y => by funext ζ; unfold cut; rw [A.dphi_refill])
    h0 (fun x ζ => abs_clip_le h0 _) (t := 3 * ℓ ^ 2) (by positivity)
  refine h.trans ?_
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have e : -(3 * ℓ ^ 2) ^ 2 / (2 * (b * (ℓ / √n) ^ 2)) = -(9 / 2 * K * ℓ ^ 2) := by
    rw [div_pow, Real.sq_sqrt hn0.le, hnd]
    have : ℓ ≠ 0 := by positivity
    field_simp
    ring
  have h8 : 8 * Real.log n ≤ 9 / 2 * K * ℓ ^ 2 := by
    have h1 : Real.log n ≤ ℓ ^ 2 := by
      refine le_trans (Real.log_le_log hn0 ?_) hlog
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have h2 : 0 ≤ ℓ ^ 2 := by positivity
    nlinarith
  have h9 : Real.exp (-(9 / 2 * K * ℓ ^ 2)) ≤ (n ^ 8)⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (n ^ 8)⁻¹), Real.exp_le_exp, Real.log_inv, Real.log_pow]
    push_cast
    linarith
  rw [e, show (2 : ℝ) / n ^ 8 = 2 * (n ^ 8)⁻¹ from div_eq_mul_inv _ _]
  exact mul_le_mul_of_nonneg_left h9 (by norm_num)

/-- Tail of the centred sums over one fold. -/
theorem prob_foldSum (hK : 2 ≤ K) (hb : 2 ≤ b) (hA : 0 < A₀) (k : Fin K) :
    (sampleLaw K b P).real {x | 4 * A₀ * ℓ * √b ≤ |∑ v : Fin b, A.J P x (k, v) ∅|} ≤ 2 / ((K : ℝ) * b) ^ 8 := by
  have hn4 := four_le_size hK hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hl := T.one_le
  have hlog := T.log_le
  have bφ : BM fun q : (Pt K b → Z) × Z => A.φ q.1 k ∅ q.2 := ⟨A.meas k ∅, A₀, fun q => T.bdd _ _ _ _⟩
  have h := hoeffding_refill P k bφ (fun x y => A.phi_refill x y k ∅) hA.le (fun x ζ => T.bdd x k ∅ ζ)
    (t := 4 * A₀ * ℓ * √b) (by positivity)
  refine (show _ ≤ _ from h).trans ?_
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have e : -(4 * A₀ * ℓ * √b) ^ 2 / (2 * (b * A₀ ^ 2)) = -(8 * ℓ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hb0.le]
    field_simp
    ring
  have h1 : Real.log n ≤ ℓ ^ 2 := by
    refine le_trans (Real.log_le_log hn0 ?_) hlog
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have h9 : Real.exp (-(8 * ℓ ^ 2)) ≤ (n ^ 8)⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (n ^ 8)⁻¹), Real.exp_le_exp, Real.log_inv, Real.log_pow]
    push_cast
    linarith
  rw [e, show (2 : ℝ) / n ^ 8 = 2 * (n ^ 8)⁻¹ from div_eq_mul_inv _ _]
  exact mul_le_mul_of_nonneg_left h9 (by norm_num)

/-- The conditional probabilities of the bad event are small with high probability. -/
theorem prob_foldProb (hK : 2 ≤ K) (hb : 2 ≤ b) (k : Fin K) :
    (sampleLaw K b P).real {x | 1 / ((K : ℝ) * b) ≤ foldProb P T.goodᶜ k x} ≤ Cω / ((K : ℝ) * b) ^ 7 := by
  have hn := T.size_pos hK hb
  have h := mul_meas_ge_le_integral_of_nonneg (μ := sampleLaw K b P) (f := foldProb P T.goodᶜ k)
    (ae_of_all _ fun x => foldProb_nonneg P _ k x) (bm_foldProb P T.measurable_good.compl k).integrable
    (1 / ((K : ℝ) * b))
  rw [integral_foldProb P T.measurable_good.compl k] at h
  have h2 := h.trans T.prob
  have h3 := mul_le_mul_of_nonneg_left h2 hn.le
  rw [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at h3
  refine h3.trans (le_of_eq ?_)
  field_simp

/-- The event on which the statistic is moderate and stable. -/
def tame (T : A.DeletionTables P A₀ c₀ Cω ℓ) : Set (Pt K b → Z) :=
  T.good ∩ ((⋂ k : Fin K, {x | 1 / ((K : ℝ) * b) ≤ foldProb P T.goodᶜ k x}ᶜ)
    ∩ ((⋂ q : Fin K × Pt K b, {x | 3 * ℓ ^ 2 ≤ |T.cutSum q.1 q.2 x|}ᶜ)
      ∩ ⋂ k : Fin K, {x | 4 * A₀ * ℓ * √b ≤ |∑ v : Fin b, A.J P x (k, v) ∅|}ᶜ))

theorem tame_subset : T.tame ⊆ T.good := Set.inter_subset_left

theorem measurable_tame : MeasurableSet T.tame := by
  refine T.measurable_good.inter ((MeasurableSet.iInter fun k => ?_).inter
    ((MeasurableSet.iInter fun q => ?_).inter (MeasurableSet.iInter fun k => ?_)))
  · exact (measurableSet_le measurable_const (bm_foldProb P T.measurable_good.compl k).1).compl
  · exact (measurableSet_le measurable_const (T.bm_cutSum q.1 q.2).abs.1).compl
  · exact (measurableSet_le measurable_const
      (BM.sum _ fun v _ => A.bm_J P T.bdd (k, v) ∅ : BM fun x => ∑ v : Fin b, A.J P x (k, v) ∅).abs.1).compl

/-- **The complement of the tame event has probability `O(n⁻⁷)`.** -/
theorem prob_tame (hK : 2 ≤ K) (hb : 2 ≤ b) (hA : 0 < A₀) (hC : 0 ≤ Cω) :
    (sampleLaw K b P).real T.tameᶜ ≤ ((1 + K) * Cω + 4 * K) / ((K : ℝ) * b) ^ 7 := by
  have hn4 := four_le_size hK hb
  have e : T.tameᶜ = T.goodᶜ ∪ ((⋃ k : Fin K, {x | 1 / ((K : ℝ) * b) ≤ foldProb P T.goodᶜ k x})
      ∪ ((⋃ q : Fin K × Pt K b, {x | 3 * ℓ ^ 2 ≤ |T.cutSum q.1 q.2 x|})
        ∪ ⋃ k : Fin K, {x | 4 * A₀ * ℓ * √b ≤ |∑ v : Fin b, A.J P x (k, v) ∅|})) := by
    unfold tame
    simp only [Set.compl_inter, Set.compl_iInter, compl_compl]
  have h1 := T.prob
  have h2 : (sampleLaw K b P).real (⋃ k : Fin K, {x | 1 / ((K : ℝ) * b) ≤ foldProb P T.goodᶜ k x})
      ≤ K * (Cω / ((K : ℝ) * b) ^ 7) := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun k _ => T.prob_foldProb hK hb k).trans ?_)
    simp
  have h3 : (sampleLaw K b P).real (⋃ q : Fin K × Pt K b, {x | 3 * ℓ ^ 2 ≤ |T.cutSum q.1 q.2 x|})
      ≤ K * ((K : ℝ) * b) * (2 / ((K : ℝ) * b) ^ 8) := by
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun q _ => T.prob_cutSum hK hb q.1 q.2).trans (le_of_eq ?_))
    simp [Pt, Fintype.card_prod]
  have h4 : (sampleLaw K b P).real (⋃ k : Fin K, {x | 4 * A₀ * ℓ * √b ≤ |∑ v : Fin b, A.J P x (k, v) ∅|})
      ≤ K * (2 / ((K : ℝ) * b) ^ 8) := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun k _ => T.prob_foldSum hK hb hA k).trans ?_)
    simp
  rw [e]
  refine (measureReal_union_le _ _).trans ((add_le_add h1 ((measureReal_union_le _ _).trans
    (add_le_add h2 ((measureReal_union_le _ _).trans (add_le_add h3 h4))))).trans ?_)
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have a1 : Cω / n ^ 8 ≤ Cω / n ^ 7 :=
    div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have a2 : (K : ℝ) * (2 / n ^ 8) ≤ K * (2 / n ^ 7) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have a3 : K * n * (2 / n ^ 8) = K * (2 / n ^ 7) := by field_simp
  rw [a3]
  calc _ ≤ Cω / n ^ 7 + (K * (Cω / n ^ 7) + (K * (2 / n ^ 7) + K * (2 / n ^ 7))) := by linarith
    _ = _ := by ring

/-- **Size of the statistic on the tame event.** -/
theorem abs_W_le (hK : 2 ≤ K) (hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.tame) :
    |NormalApprox.W A P x| ≤ 4 * A₀ * √K * ℓ := by
  have hn := T.size_pos hK hb
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have h1 : ∀ k : Fin K, |∑ v : Fin b, A.J P x (k, v) ∅| ≤ 4 * A₀ * ℓ * √b := by
    intro k
    have h := Set.mem_iInter.mp hx.2.2.2 k
    exact (not_le.mp h).le
  rw [NormalApprox.W_eq A P hK hb x, abs_mul, abs_of_nonneg (by positivity),
    Fintype.sum_prod_type (γ := ℝ) (α₁ := Fin K) (α₂ := Fin b)]
  have h2 : |∑ k : Fin K, ∑ v : Fin b, A.J P x (k, v) ∅| ≤ K * (4 * A₀ * ℓ * √b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h1 k).trans ?_)
    simp
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  have hsb : √(b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hb0).ne'
  have hsK : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK0).ne'
  rw [Real.sqrt_mul hK0.le]
  field_simp
  rw [Real.sq_sqrt hK0.le]

/-- **Stability of the statistic on the tame event.** -/
theorem abs_W_sub_le (hK : 2 ≤ K) (hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.tame) (i : Pt K b) :
    |NormalApprox.W A P x - NormalApprox.Wd A P i x|
      ≤ (2 * A₀ + K * (3 + 2 * A₀)) * ℓ ^ 2 / √((K : ℝ) * b) := by
  have hn := T.size_pos hK hb
  have hA := T.A₀_nonneg hK hb
  have hl2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
  have h1 : ∀ l : Fin K, |if l = i.1 then 0 else ∑ v : Fin b, A.dJ P x (l, v) i ∅| ≤ 3 * ℓ ^ 2 + 2 * A₀ := by
    intro l
    by_cases hl : l = i.1
    · rw [ite_eq_left hl, abs_zero]; positivity
    · rw [ite_eq_right hl]
      refine T.abs_sum_dJ_le hK hb hx.1 hl ?_ ?_
      · exact (not_le.mp (Set.mem_iInter.mp hx.2.1 l)).le
      · exact (not_le.mp (Set.mem_iInter.mp hx.2.2.1 (l, i))).le
  have h2 : NormalApprox.TT A P i x = ∑ l : Fin K, if l = i.1 then 0 else ∑ v : Fin b, A.dJ P x (l, v) i ∅ := by
    unfold NormalApprox.TT
    rw [Finset.sum_filter, Fintype.sum_prod_type (γ := ℝ) (α₁ := Fin K) (α₂ := Fin b)]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = i.1
    · simp [hl]
    · simp [hl]
  have h3 : |NormalApprox.TT A P i x| ≤ K * (3 * ℓ ^ 2 + 2 * A₀) := by
    rw [h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => h1 l).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [NormalApprox.W_sub_Wd A P hK hb i x, abs_mul, abs_of_nonneg (by positivity), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add (A.abs_J_le P T.bdd x i ∅) h3).trans ?_)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h4 : 2 * A₀ * 1 ≤ 2 * A₀ * ℓ ^ 2 := by gcongr
  have h5 : (K : ℝ) * (2 * A₀ * 1) ≤ K * (2 * A₀ * ℓ ^ 2) := by gcongr
  linarith [h4, h5]

end CVArray.DeletionTables

end CVNet
