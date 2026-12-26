import Ladder.NetBridge
/-! # The disagreement read at fresh points does not fall short

* `onePt`: the squared difference of the losses at one labelled fresh point, averaged over pairs of folds;
* `condGap_le_onePt`: given the data, its mean is at least the disagreement of the centred losses;
* `reading_short`: on average over data and fresh points, the reading `freshGap` falls short of the mean disagreement by at most
  `t + 2 (2M)²/√m`, where `t` bounds how much the disagreement of two fold models varies with the data. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Ladder
open CVNet

/-! ## Averages over pairs of folds -/
section pm
variable {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma integrable_offdiag {g : Fin K → Fin K → X → ℝ} (h : ∀ k l, Integrable (g k l) μ) (k l : Fin K) :
    Integrable (fun x => if k = l then 0 else g k l x) μ := by
  by_cases hkl : k = l
  · simp [hkl]
  · simp only [hkl, ite_false]; exact h k l

lemma integrable_pairMean {g : Fin K → Fin K → X → ℝ} (h : ∀ k l, Integrable (g k l) μ) :
    Integrable (fun x => pairMean fun k l => g k l x) μ := by
  have h1 : ∀ k : Fin K, Integrable (fun x => ∑ l, if k = l then 0 else g k l x) μ := fun k =>
    integrable_finsetSum _ fun l _ => integrable_offdiag h k l
  have h2 : Integrable (fun x => ∑ k, ∑ l, if k = l then 0 else g k l x) μ := integrable_finsetSum _ fun k _ => h1 k
  exact h2.div_const _

lemma integral_pairMean {g : Fin K → Fin K → X → ℝ} (h : ∀ k l, Integrable (g k l) μ) :
    ∫ x, pairMean (fun k l => g k l x) ∂μ = pairMean fun k l => ∫ x, g k l x ∂μ := by
  have h1 := integrable_offdiag h
  have h2 : ∀ k : Fin K, Integrable (fun x => ∑ l, if k = l then 0 else g k l x) μ := fun k =>
    integrable_finsetSum _ fun l _ => h1 k l
  unfold pairMean
  rw [integral_div, integral_finsetSum _ fun k _ => h2 k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => h1 k l]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hkl : k = l
  · simp [hkl]
  · simp only [hkl, ite_false]

lemma pairMean_sub_abs (hK : 2 ≤ K) (g h : Fin K → Fin K → ℝ) : |pairMean g - pairMean h| ≤ pairMean fun k l => |g k l - h k l| := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hp : (0 : ℝ) < (K : ℝ) * ((K : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  unfold pairMean
  rw [← sub_div, abs_div, abs_of_pos hp]
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  by_cases hkl : k = l <;> simp [hkl]

lemma pairMean_abs_le (hK : 2 ≤ K) {g : Fin K → Fin K → ℝ} {B : ℝ} (hB : ∀ k l, |g k l| ≤ B) : |pairMean g| ≤ B := by
  have h1 := pairMean_sub_abs hK g fun _ _ => 0
  rw [pairMean_const hK, sub_zero] at h1
  refine h1.trans ((pairMean_mono hK fun k l _ => ?_).trans (le_of_eq (pairMean_const hK B)))
  rw [sub_zero]; exact hB k l

lemma pairMean_nonneg (hK : 2 ≤ K) {g : Fin K → Fin K → ℝ} (hg : ∀ k l, 0 ≤ g k l) : 0 ≤ pairMean g := by
  have h := pairMean_mono hK (g := fun _ _ => 0) (h := g) fun k l _ => hg k l
  rwa [pairMean_const hK] at h
end pm

/-- An empirical mean of bounded values is unbiased. -/
lemma emp_mean {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q] {m : ℕ} (hm : 1 ≤ m) {g : W → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ w, |g w| ≤ B) :
    ∫ w : Fin m → W, (∑ r, g (w r)) / m ∂(Measure.pi fun _ : Fin m => Q) = ∫ v, g v ∂Q := by
  have hm0 : (m : ℝ) ≠ 0 := by have : 0 < m := hm; positivity
  have me : ∀ r : Fin m, MeasurePreserving (fun w : Fin m → W => w r) (Measure.pi fun _ : Fin m => Q) Q := fun r =>
    measurePreserving_eval (fun _ : Fin m => Q) r
  have h1 : ∀ r ∈ (univ : Finset (Fin m)), Integrable (fun w : Fin m → W => g (w r)) (Measure.pi fun _ : Fin m => Q) := fun r _ =>
    Integrable.of_bound (hg.comp (measurable_pi_apply r)).aestronglyMeasurable B (Filter.Eventually.of_forall fun w => hB (w r))
  have h2 : ∀ r : Fin m, ∫ w : Fin m → W, g (w r) ∂(Measure.pi fun _ : Fin m => Q) = ∫ v, g v ∂Q := fun r =>
    mp_integral (f := g) (me r) hg.aestronglyMeasurable
  rw [integral_div, integral_finsetSum _ h1]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ## The fresh-point reading -/
section reading
variable {Z : Type*} [MeasurableSpace Z] {K b m : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] {M : ℝ}
  (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)

/-- Squared difference of the losses at one labelled fresh point, averaged over pairs of folds. -/
noncomputable def onePt (x : CVNet.Pt K b → Z) (ζ : Z) : ℝ := pairMean fun k l => (A.φ x k ∅ ζ - A.φ x l ∅ ζ) ^ 2

lemma measurable_onePt : Measurable fun q : (CVNet.Pt K b → Z) × Z => onePt A q.1 q.2 := by
  have h0 : ∀ k l : Fin K, Measurable fun q : (CVNet.Pt K b → Z) × Z =>
      if k = l then 0 else (A.φ q.1 k ∅ q.2 - A.φ q.1 l ∅ q.2) ^ 2 := fun k l => by
    by_cases hkl : k = l
    · simp only [hkl, ite_true]; exact measurable_const
    · simp only [hkl, ite_false]; exact ((A.meas k ∅).sub (A.meas l ∅)).pow_const 2
  have h1 : ∀ k : Fin K, Measurable fun q : (CVNet.Pt K b → Z) × Z =>
      ∑ l, if k = l then 0 else (A.φ q.1 k ∅ q.2 - A.φ q.1 l ∅ q.2) ^ 2 := fun k => Finset.measurable_fun_sum _ fun l _ => h0 k l
  have h2 : Measurable fun q : (CVNet.Pt K b → Z) × Z =>
      ∑ k, ∑ l, if k = l then 0 else (A.φ q.1 k ∅ q.2 - A.φ q.1 l ∅ q.2) ^ 2 := Finset.measurable_fun_sum _ fun k _ => h1 k
  exact h2.div_const _

lemma measurable_onePt_fixed (x : CVNet.Pt K b → Z) : Measurable (onePt A x) := by
  have h1 : Measurable fun ζ : Z => (x, ζ) := measurable_prodMk_left
  have h2 := (measurable_onePt A).comp h1
  exact h2

lemma measurable_at_fresh (r : Fin m) : Measurable fun q : (CVNet.Pt K b → Z) × (Fin m → Z) => (q.1, q.2 r) := by
  have h3 : Measurable fun w : Fin m → Z => w r := measurable_pi_apply r
  have h4 : Measurable fun q : (CVNet.Pt K b → Z) × (Fin m → Z) => q.2 r := h3.comp measurable_snd
  exact measurable_fst.prodMk h4

lemma freshGap_eq (x : CVNet.Pt K b → Z) (w : Fin m → Z) : freshGap A x w = (∑ r, onePt A x (w r)) / m := rfl

lemma measurable_freshGap : Measurable fun q : (CVNet.Pt K b → Z) × (Fin m → Z) => freshGap A q.1 q.2 := by
  have h : ∀ r : Fin m, Measurable fun q : (CVNet.Pt K b → Z) × (Fin m → Z) => onePt A q.1 (q.2 r) := fun r => by
    have h5 := (measurable_onePt A).comp (measurable_at_fresh (Z := Z) (K := K) (b := b) r)
    exact h5
  have h2 : Measurable fun q : (CVNet.Pt K b → Z) × (Fin m → Z) => ∑ r, onePt A q.1 (q.2 r) :=
    Finset.measurable_fun_sum _ fun r _ => h r
  simp only [freshGap_eq]
  exact h2.div_const _

lemma freshGap_nonneg (hK : 2 ≤ K) (x : CVNet.Pt K b → Z) (w : Fin m → Z) : 0 ≤ freshGap A x w :=
  div_nonneg (Finset.sum_nonneg fun _ _ => pairMean_nonneg hK fun _ _ => sq_nonneg _) (Nat.cast_nonneg m)

include hM

lemma sqDiff_le (x : CVNet.Pt K b → Z) (k l : Fin K) (ζ : Z) : (A.φ x k ∅ ζ - A.φ x l ∅ ζ) ^ 2 ≤ (2 * M) ^ 2 := by
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
  linarith [hM x k ∅ ζ, hM x l ∅ ζ]

lemma abs_onePt_le (hK : 2 ≤ K) (x : CVNet.Pt K b → Z) (ζ : Z) : |onePt A x ζ| ≤ (2 * M) ^ 2 :=
  pairMean_abs_le hK fun k l => by rw [abs_of_nonneg (sq_nonneg _)]; exact sqDiff_le A hM x k l ζ

lemma abs_freshGap_le (hK : 2 ≤ K) (hm : 1 ≤ m) (x : CVNet.Pt K b → Z) (w : Fin m → Z) : |freshGap A x w| ≤ (2 * M) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  show |(∑ r, onePt A x (w r)) / m| ≤ _
  rw [abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ => abs_onePt_le A hM hK x (w r)).trans (le_of_eq ?_))
  simp [mul_comm]

/-- Given the data, the mean reading is at least the disagreement of the centred losses. -/
lemma condGap_le_onePt (hK : 2 ≤ K) (x : CVNet.Pt K b → Z) :
    pairMean (fun k l => condGap A P k l x) ≤ ∫ ζ, onePt A x ζ ∂P := by
  have h1 : ∀ k l : Fin K, MemLp (fun ζ => A.φ x k ∅ ζ - A.φ x l ∅ ζ) 2 P := fun k l =>
    MemLp.of_bound ((A.bm_phi hM x k ∅).1.sub (A.bm_phi hM x l ∅).1).aestronglyMeasurable (2 * M)
      (Filter.Eventually.of_forall fun ζ => (abs_sub _ _).trans (by linarith [hM x k ∅ ζ, hM x l ∅ ζ]))
  have h2 : ∫ ζ, onePt A x ζ ∂P = pairMean fun k l => ∫ ζ, (A.φ x k ∅ ζ - A.φ x l ∅ ζ) ^ 2 ∂P :=
    integral_pairMean fun k l => (h1 k l).integrable_sq
  rw [h2]
  refine pairMean_mono hK fun k l _ => ?_
  have e : ∀ ζ, (A.φ x k ∅ ζ - A.risk P x k ∅) - (A.φ x l ∅ ζ - A.risk P x l ∅)
      = (A.φ x k ∅ ζ - A.φ x l ∅ ζ) - ∫ ζ, (A.φ x k ∅ ζ - A.φ x l ∅ ζ) ∂P := fun ζ => by
    rw [integral_sub (A.bm_phi hM x k ∅).integrable (A.bm_phi hM x l ∅).integrable]
    unfold CVArray.risk; ring
  unfold condGap
  simp only [e]
  have hv := variance_eq_integral (h1 k l).aestronglyMeasurable.aemeasurable
  rw [← hv, variance_eq_sub (h1 k l)]
  have h4 : (P[(fun ζ => A.φ x k ∅ ζ - A.φ x l ∅ ζ) ^ 2]) = ∫ ζ, (A.φ x k ∅ ζ - A.φ x l ∅ ζ) ^ 2 ∂P := rfl
  rw [h4]
  linarith [sq_nonneg (∫ ζ, (A.φ x k ∅ ζ - A.φ x l ∅ ζ) ∂P)]

omit hM in
lemma measurable_condGap (k l : Fin K) : Measurable (condGap A P k l) := by
  have mφ : ∀ j : Fin K, Measurable fun q : (CVNet.Pt K b → Z) × Z => A.φ q.1 j ∅ q.2 - A.risk P q.1 j ∅ :=
    fun j => (A.meas j ∅).sub ((A.measurable_risk P j ∅).comp measurable_fst)
  have h3 : Measurable fun q : (CVNet.Pt K b → Z) × Z =>
      ((A.φ q.1 k ∅ q.2 - A.risk P q.1 k ∅) - (A.φ q.1 l ∅ q.2 - A.risk P q.1 l ∅)) ^ 2 := ((mφ k).sub (mφ l)).pow_const 2
  exact (h3.stronglyMeasurable.integral_prod_right' (ν := P)).measurable

lemma abs_condGap_le (k l : Fin K) (x : CVNet.Pt K b → Z) : |condGap A P k l x| ≤ (4 * M) ^ 2 := by
  have hr : ∀ k (x : CVNet.Pt K b → Z), |A.risk P x k ∅| ≤ M := fun k x => A.abs_risk_le P hM x k ∅
  have h4 : ∀ ζ, ‖((A.φ x k ∅ ζ - A.risk P x k ∅) - (A.φ x l ∅ ζ - A.risk P x l ∅)) ^ 2‖ ≤ (4 * M) ^ 2 := fun ζ => by
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (abs_sub _ _).trans ?_
    have a1 := (abs_sub (A.φ x k ∅ ζ) (A.risk P x k ∅))
    have a2 := (abs_sub (A.φ x l ∅ ζ) (A.risk P x l ∅))
    linarith [hM x k ∅ ζ, hM x l ∅ ζ, hr k x, hr l x]
  have h5 := norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall h4)
  rwa [probReal_univ, mul_one] at h5

/-- The disagreement of two fold models given the data, as an integrable function of the data. -/
lemma integrable_condGap (k l : Fin K) : Integrable (condGap A P k l) (sampleLaw K b P) :=
  Integrable.of_bound (measurable_condGap A P k l).aestronglyMeasurable ((4 * M) ^ 2)
    (Filter.Eventually.of_forall fun x => abs_condGap_le A P hM k l x)

/-- The mean reading given the data is bounded and measurable. -/
lemma meanRead_meas : Measurable fun x : CVNet.Pt K b → Z => ∫ ζ, onePt A x ζ ∂P :=
  ((measurable_onePt A).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

lemma meanRead_bdd (hK : 2 ≤ K) (x : CVNet.Pt K b → Z) : |∫ ζ, onePt A x ζ ∂P| ≤ (2 * M) ^ 2 := by
  have h4 : ∀ ζ, ‖onePt A x ζ‖ ≤ (2 * M) ^ 2 := fun ζ => abs_onePt_le A hM hK x ζ
  have h5 := norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall h4)
  rwa [probReal_univ, mul_one] at h5

/-- By how much the reading falls short of the mean disagreement, on average over data and fresh points. -/
lemma reading_short (hK : 2 ≤ K) (hm : 1 ≤ m) {t : ℝ}
    (ht : ∀ k l : Fin K, ∫ x, |condGap A P k l x - ∫ y, condGap A P k l y ∂sampleLaw K b P| ∂sampleLaw K b P ≤ t) :
    ∫ q, max (pairMean (fun k l => ∫ y, condGap A P k l y ∂sampleLaw K b P) - freshGap A q.1 q.2) 0
        ∂(sampleLaw K b P).prod (Measure.pi fun _ : Fin m => P) ≤ t + 2 * (2 * M) ^ 2 / √m := by
  set μ := sampleLaw K b P with hμ
  set π : Measure (Fin m → Z) := Measure.pi fun _ : Fin m => P with hπ
  set G0 := pairMean (fun k l => ∫ y, condGap A P k l y ∂μ) with hG0
  have ig : ∀ k l, Integrable (condGap A P k l) μ := integrable_condGap A P hM
  set H : (CVNet.Pt K b → Z) → ℝ := fun x => pairMean (fun k l => condGap A P k l x) with hH
  have iH : Integrable (fun x => |H x - G0|) μ := ((integrable_pairMean ig).sub (integrable_const G0)).abs
  set G : (CVNet.Pt K b → Z) → ℝ := fun x => ∫ ζ, onePt A x ζ ∂P with hG
  have mG : Measurable G := meanRead_meas A P hM
  have hGb : ∀ x, |G x| ≤ (2 * M) ^ 2 := meanRead_bdd A P hM hK
  have mF := measurable_freshGap (m := m) A
  have i1 : Integrable (fun q : (CVNet.Pt K b → Z) × (Fin m → Z) => |H q.1 - G0|) (μ.prod π) :=
    (measurePreserving_fst (μ := μ) (ν := π)).integrable_comp_of_integrable iH
  have m2 : Measurable fun q : (CVNet.Pt K b → Z) × (Fin m → Z) => |freshGap A q.1 q.2 - G q.1| :=
    (mF.sub (mG.comp measurable_fst)).abs
  have i2 : Integrable (fun q : (CVNet.Pt K b → Z) × (Fin m → Z) => |freshGap A q.1 q.2 - G q.1|) (μ.prod π) := by
    refine Integrable.of_bound m2.aestronglyMeasurable (2 * (2 * M) ^ 2) (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith [abs_freshGap_le A hM hK hm q.1 q.2, hGb q.1])
  have m3 : Measurable fun q : (CVNet.Pt K b → Z) × (Fin m → Z) => max (G0 - freshGap A q.1 q.2) 0 :=
    (measurable_const.sub mF).max measurable_const
  have i3 : Integrable (fun q : (CVNet.Pt K b → Z) × (Fin m → Z) => max (G0 - freshGap A q.1 q.2) 0) (μ.prod π) := by
    refine Integrable.of_bound m3.aestronglyMeasurable (|G0| + (2 * M) ^ 2) (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have := abs_freshGap_le A hM hK hm q.1 q.2
    linarith [le_abs_self G0, (abs_le.1 this).1]
  have h1 : ∫ q, max (G0 - freshGap A q.1 q.2) 0 ∂μ.prod π ≤ ∫ q, (|H q.1 - G0| + |freshGap A q.1 q.2 - G q.1|) ∂μ.prod π := by
    refine integral_mono i3 (i1.add i2) fun q => max_le ?_ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have a1 : H q.1 ≤ G q.1 := condGap_le_onePt A P hM hK q.1
    have a2 := neg_abs_le (H q.1 - G0)
    have a3 := neg_abs_le (freshGap A q.1 q.2 - G q.1)
    show G0 - freshGap A q.1 q.2 ≤ |H q.1 - G0| + |freshGap A q.1 q.2 - G q.1|
    linarith
  refine h1.trans ?_
  rw [integral_add i1 i2]
  refine add_le_add ?_ ?_
  · have e1 : ∫ q : (CVNet.Pt K b → Z) × (Fin m → Z), |H q.1 - G0| ∂μ.prod π = ∫ x, |H x - G0| ∂μ :=
      mp_integral (f := fun x => |H x - G0|) (measurePreserving_fst (μ := μ) (ν := π)) iH.aestronglyMeasurable
    rw [e1]
    have ig2 : ∀ k l, Integrable (fun x => |condGap A P k l x - ∫ y, condGap A P k l y ∂μ|) μ := fun k l =>
      ((ig k l).sub (integrable_const _)).abs
    have h3 : ∫ x, |H x - G0| ∂μ ≤ ∫ x, pairMean (fun k l => |condGap A P k l x - ∫ y, condGap A P k l y ∂μ|) ∂μ :=
      integral_mono iH (integrable_pairMean ig2) fun x => pairMean_sub_abs hK _ _
    refine h3.trans ?_
    rw [integral_pairMean ig2]
    exact (pairMean_mono hK fun k l _ => ht k l).trans (le_of_eq (pairMean_const hK t))
  · set c : ℝ := 2 * (2 * M) ^ 2 / √m with hc
    set F : (CVNet.Pt K b → Z) → ℝ := fun x => ∫ w, |freshGap A x w - G x| ∂π with hF
    have h2 : ∀ x, F x ≤ c := fun x =>
      emp_mean_L1 P hm (g := onePt A x) (measurable_onePt_fixed A x) (abs_onePt_le A hM hK x)
    have h3 : ∫ q, |freshGap A q.1 q.2 - G q.1| ∂μ.prod π = ∫ x, F x ∂μ := integral_prod _ i2
    have iF : Integrable F μ := i2.integral_prod_left
    have h4 : ∫ x, F x ∂μ ≤ ∫ _x, c ∂μ := integral_mono iF (integrable_const c) h2
    rw [h3]
    rwa [integral_const, probReal_univ, one_smul] at h4

/-- For fixed data the reading is exactly unbiased. -/
lemma integral_freshGap_fixed (hK : 2 ≤ K) (hm : 1 ≤ m) (x : CVNet.Pt K b → Z) :
    ∫ w, freshGap A x w ∂(Measure.pi fun _ : Fin m => P) = ∫ ζ, onePt A x ζ ∂P := by
  simp only [freshGap_eq]
  exact emp_mean P hm (g := onePt A x) (measurable_onePt_fixed A x) (abs_onePt_le A hM hK x)

/-- The mean of the reading: the raw squared difference of the losses, averaged over pairs of folds. -/
lemma integral_freshGap (hK : 2 ≤ K) (hm : 1 ≤ m) :
    ∫ q, freshGap A q.1 q.2 ∂(sampleLaw K b P).prod (Measure.pi fun _ : Fin m => P) = ∫ x, ∫ ζ, onePt A x ζ ∂P ∂sampleLaw K b P := by
  have iF : Integrable (fun q : (CVNet.Pt K b → Z) × (Fin m → Z) => freshGap A q.1 q.2)
      ((sampleLaw K b P).prod (Measure.pi fun _ : Fin m => P)) :=
    Integrable.of_bound (measurable_freshGap A).aestronglyMeasurable ((2 * M) ^ 2)
      (Filter.Eventually.of_forall fun q => abs_freshGap_le A hM hK hm q.1 q.2)
  have h1 := integral_prod _ iF
  rw [h1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => integral_freshGap_fixed A P hM hK hm x)
end reading
end Ladder
