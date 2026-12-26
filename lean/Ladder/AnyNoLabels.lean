import Ladder.AnyEnvelope
/-! # The disagreement can be read without labels

An observation is a pair `z = (x, y)` of an input and a label; a fold model predicts `pred k x ω u` at the input `u` and is scored by
`ev : prediction → label → ℝ`.

* `rawGap`: the mean squared difference of the raw losses of two fold models at a fresh observation; `gap ≤ rawGap`.
* `envelope_no_labels`: `|C| ≤ (K-1)/2` times the mean over pairs of folds of `E sup_y (ev (f_k(u), y) - ev (f_l(u), y))²`,
  with no assumption on the score beyond measurability and square-integrability. The right-hand side needs only fresh inputs.
* `envelope_zero_one`: for the misclassification loss, with any number of classes, `|C| ≤ (K-1)/2` times the probability that
  two fold models predict differently at a fresh input, averaged over pairs of folds. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Ladder

/-- Mean over ordered pairs of different folds. -/
noncomputable def pairMean {K : ℕ} (g : Fin K → Fin K → ℝ) : ℝ :=
  (∑ k, ∑ l, if k = l then 0 else g k l) / ((K : ℝ) * ((K : ℝ) - 1))

lemma pairMean_mono {K : ℕ} (hK : 2 ≤ K) {g h : Fin K → Fin K → ℝ} (H : ∀ k l, k ≠ l → g k l ≤ h k l) :
    pairMean g ≤ pairMean h := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  unfold pairMean
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_)
    (mul_nonneg (by linarith) (by linarith))
  by_cases h : k = l
  · simp [h]
  · simp only [h, ite_false]; exact H k l h

lemma pairMean_const {K : ℕ} (hK : 2 ≤ K) (c : ℝ) : pairMean (K := K) (fun _ _ => c) = c := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h0 : (K : ℝ) ≠ 0 := by linarith
  have h1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have h : ∀ k l : Fin K, (if k = l then (0 : ℝ) else c) = c - (if k = l then c else 0) := fun k l => by
    by_cases h : k = l <;> simp [h]
  unfold pairMean
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

section Fresh
variable {Z R : Type*} [MeasurableSpace Z] [MeasurableSpace R] {K b : ℕ} (P : Measure Z) [IsProbabilityMeasure P]
  (η : Measure R) [IsProbabilityMeasure η] {f : (Pt K b → Z) × (R × Z) → ℝ}

/-- Integrate the fresh observation first. -/
lemma integral_fresh (hf : Integrable f ((dataLaw K b P).prod (η.prod P))) :
    ∫ q, f q ∂(dataLaw K b P).prod (η.prod P) = ∫ s, ∫ z, f (s.1, (s.2, z)) ∂P ∂(dataLaw K b P).prod η := by
  rw [← mp_integral (mp_assoc (dataLaw K b P) η P) hf.aestronglyMeasurable]
  exact integral_prod _ ((mp_assoc (dataLaw K b P) η P).integrable_comp_of_integrable hf)

lemma fresh_section (hf : Integrable f ((dataLaw K b P).prod (η.prod P))) :
    ∀ᵐ s ∂(dataLaw K b P).prod η, Integrable (fun z => f (s.1, (s.2, z))) P :=
  ((mp_assoc (dataLaw K b P) η P).integrable_comp_of_integrable hf).prod_right_ae

lemma fresh_inner (hf : Integrable f ((dataLaw K b P).prod (η.prod P))) :
    Integrable (fun s : (Pt K b → Z) × R => ∫ z, f (s.1, (s.2, z)) ∂P) ((dataLaw K b P).prod η) :=
  ((mp_assoc (dataLaw K b P) η P).integrable_comp_of_integrable hf).integral_prod_left

end Fresh

namespace KFold
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b : ℕ} (A : KFold Z Ω K b) (P : Measure Z) (ν : Measure Ω)

/-- Mean squared difference of the raw losses of the models of folds `k` and `l` at a fresh observation. -/
noncomputable def rawGap (k l : Fin K) : ℝ :=
  ∫ q, (A.loss k q.1 q.2.1 q.2.2 - A.loss l q.1 q.2.1 q.2.2) ^ 2 ∂(dataLaw K b P).prod (ν.prod P)

lemma meanGap_eq : A.meanGap P ν = pairMean (A.gap P ν) := rfl

variable {P ν} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hA : A.SqInt P ν)
include hA

/-- Centring can only reduce the disagreement. -/
lemma gap_le_rawGap (k l : Fin K) : A.gap P ν k l ≤ A.rawGap P ν k l := by
  have m1 : Integrable (fun q => (A.F P k q - A.F P l q) ^ 2) ((dataLaw K b P).prod (ν.prod P)) :=
    ((A.memLp_F hA k).sub (A.memLp_F hA l)).integrable_sq
  have m2 : Integrable (fun q : (Pt K b → Z) × (Ω × Z) => (A.loss k q.1 q.2.1 q.2.2 - A.loss l q.1 q.2.1 q.2.2) ^ 2)
      ((dataLaw K b P).prod (ν.prod P)) := ((A.memLp_loss hA k).sub (A.memLp_loss hA l)).integrable_sq
  have e1 : A.gap P ν k l = ∫ s, ∫ z, (A.F P k (s.1, (s.2, z)) - A.F P l (s.1, (s.2, z))) ^ 2 ∂P ∂(dataLaw K b P).prod ν :=
    integral_fresh P ν m1
  have e2 : A.rawGap P ν k l = ∫ s, ∫ z, (A.loss k s.1 s.2 z - A.loss l s.1 s.2 z) ^ 2 ∂P ∂(dataLaw K b P).prod ν :=
    integral_fresh P ν m2
  rw [e1, e2]
  refine integral_mono_ae (fresh_inner P ν m1) (fresh_inner P ν m2) ?_
  filter_upwards [A.section_int hA (A.memLp_loss hA k), A.section_int hA (A.memLp_loss hA l), fresh_section P ν m2] with s h1 h2 h3
  have hk : Integrable (A.loss k s.1 s.2) P := h1
  have hl : Integrable (A.loss l s.1 s.2) P := h2
  have hd : Measurable fun z => A.loss k s.1 s.2 z - A.loss l s.1 s.2 z :=
    ((A.meas k).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
      ((A.meas l).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hm : MemLp (fun z => A.loss k s.1 s.2 z - A.loss l s.1 s.2 z) 2 P := (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).2 h3
  have e : ∀ z, A.F P k (s.1, (s.2, z)) - A.F P l (s.1, (s.2, z))
      = (A.loss k s.1 s.2 z - A.loss l s.1 s.2 z) - ∫ w, (A.loss k s.1 s.2 w - A.loss l s.1 s.2 w) ∂P := fun z => by
    rw [integral_sub hk hl]
    show (A.loss k s.1 s.2 z - A.risk P k s.1 s.2) - (A.loss l s.1 s.2 z - A.risk P l s.1 s.2) = _
    unfold risk; ring
  show ∫ z, (A.F P k (s.1, (s.2, z)) - A.F P l (s.1, (s.2, z))) ^ 2 ∂P ≤ ∫ z, (A.loss k s.1 s.2 z - A.loss l s.1 s.2 z) ^ 2 ∂P
  simp only [e]
  have hv := variance_eq_integral hm.aestronglyMeasurable.aemeasurable
  rw [← hv, variance_eq_sub hm]
  have h4 : (P[(fun z => A.loss k s.1 s.2 z - A.loss l s.1 s.2 z) ^ 2]) = ∫ z, (A.loss k s.1 s.2 z - A.loss l s.1 s.2 z) ^ 2 ∂P := rfl
  rw [h4]
  linarith [sq_nonneg (∫ z, (A.loss k s.1 s.2 z - A.loss l s.1 s.2 z) ∂P)]

lemma rawGap_integrable (k l : Fin K) : Integrable (fun q : (Pt K b → Z) × (Ω × Z) =>
    (A.loss k q.1 q.2.1 q.2.2 - A.loss l q.1 q.2.1 q.2.2) ^ 2) ((dataLaw K b P).prod (ν.prod P)) :=
  ((A.memLp_loss hA k).sub (A.memLp_loss hA l)).integrable_sq

/-- The envelope with raw losses: labelled fresh observations suffice. -/
theorem envelope_raw (hK : 2 ≤ K) (hb : 1 ≤ b) : |A.C P ν| ≤ ((K : ℝ) - 1) / 2 * pairMean (A.rawGap P ν) := by
  refine (A.disagreement_envelope hA hK hb).1.trans ?_
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [meanGap_eq]
  exact pairMean_mono hK fun k l _ => A.gap_le_rawGap hA k l

end KFold

/-! ## Models that predict from the input alone -/

/-- A `K`-fold procedure on labelled observations `z = (u, y)`: the model scored on fold `k` predicts `pred k x ω u` at the input `u`,
and a prediction `a` is scored by `ev a y` against the label `y`. Nothing else is assumed about the learner. -/
structure KPred (𝒳 𝒴 𝒜 Ω : Type*) [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒜] [MeasurableSpace Ω] (K b : ℕ) where
  pred : Fin K → (Pt K b → 𝒳 × 𝒴) → Ω → 𝒳 → 𝒜
  ev : 𝒜 → 𝒴 → ℝ
  meas_pred : ∀ k, Measurable fun q : (Pt K b → 𝒳 × 𝒴) × (Ω × 𝒳) => pred k q.1 q.2.1 q.2.2
  meas_ev : Measurable fun q : 𝒜 × 𝒴 => ev q.1 q.2
  blind : ∀ (k : Fin K) (x x' : Pt K b → 𝒳 × 𝒴) (ω : Ω), (∀ p : Pt K b, p.1 ≠ k → x p = x' p) → pred k x ω = pred k x' ω

namespace KPred
variable {𝒳 𝒴 𝒜 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒜] [MeasurableSpace Ω] {K b : ℕ}
  (S : KPred 𝒳 𝒴 𝒜 Ω K b)

/-- The same procedure, seen through its losses. -/
def toKFold : KFold (𝒳 × 𝒴) Ω K b where
  loss k x ω z := S.ev (S.pred k x ω z.1) z.2
  meas k := S.meas_ev.comp (((S.meas_pred k).comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  blind k x x' ω h := by rw [S.blind k x x' ω h]

variable (P : Measure (𝒳 × 𝒴)) (ν : Measure Ω)

/-- `E sup_y (ev (f_k(u), y) - ev (f_l(u), y))²` at a fresh observation; the integrand uses the fresh input only, never its label. -/
noncomputable def supGap (k l : Fin K) : ℝ≥0∞ :=
  ∫⁻ q, ⨆ y : 𝒴, ENNReal.ofReal ((S.ev (S.pred k q.1 q.2.1 q.2.2.1) y - S.ev (S.pred l q.1 q.2.1 q.2.2.1) y) ^ 2)
    ∂(dataLaw K b P).prod (ν.prod P)

variable {P ν} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hS : S.toKFold.SqInt P ν)
include hS

lemma rawGap_le_supGap (k l : Fin K) : ENNReal.ofReal (S.toKFold.rawGap P ν k l) ≤ S.supGap P ν k l := by
  unfold KFold.rawGap supGap
  rw [ofReal_integral_eq_lintegral_ofReal (S.toKFold.rawGap_integrable hS k l) (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact lintegral_mono fun q => le_iSup (fun y : 𝒴 =>
    ENNReal.ofReal ((S.ev (S.pred k q.1 q.2.1 q.2.2.1) y - S.ev (S.pred l q.1 q.2.1 q.2.2.1) y) ^ 2)) q.2.2.2

/-- **No labels are needed.** For every learner and every score, `|C|` is at most `(K-1)/2` times the mean over pairs of folds of
`E sup_y (ev (f_k(u), y) - ev (f_l(u), y))²` at a fresh input `u` (both sides in `[0, ∞]`). -/
theorem envelope_no_labels (hK : 2 ≤ K) (hb : 1 ≤ b) : ENNReal.ofReal |S.toKFold.C P ν|
    ≤ ENNReal.ofReal (((K : ℝ) - 1) / 2)
      * ((∑ k, ∑ l, if k = l then 0 else S.supGap P ν k l) / ENNReal.ofReal ((K : ℝ) * ((K : ℝ) - 1))) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hp : (0 : ℝ) < (K : ℝ) * ((K : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have h0 : ∀ k l, 0 ≤ S.toKFold.rawGap P ν k l := fun k l => integral_nonneg fun _ => sq_nonneg _
  have h1 : ∀ k l, (0 : ℝ) ≤ if k = l then 0 else S.toKFold.rawGap P ν k l := fun k l => by
    by_cases h : k = l
    · simp [h]
    · simp only [h, ite_false]; exact h0 k l
  refine (ENNReal.ofReal_le_ofReal (S.toKFold.envelope_raw hS hK hb)).trans ?_
  rw [ENNReal.ofReal_mul (by linarith)]
  refine mul_le_mul_right ?_ _
  unfold pairMean
  rw [ENNReal.ofReal_div_of_pos hp]
  refine ENNReal.div_le_div_right ?_ _
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun l _ => h1 k l]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun l _ => h1 k l]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases h : k = l
  · simp [h]
  · simp only [h, ite_false]; exact S.rawGap_le_supGap hS k l

/-- `gap` is bounded by any label-free bound on the squared score difference, integrated over a fresh input `u ~ P_X`. -/
lemma gap_le_of_bound (a : 𝒜 → 𝒜 → ℝ) (hle : ∀ v w y, (S.ev v y - S.ev w y) ^ 2 ≤ a v w) (k l : Fin K)
    (hint : Integrable (fun q : (Pt K b → 𝒳 × 𝒴) × (Ω × 𝒳) => a (S.pred k q.1 q.2.1 q.2.2) (S.pred l q.1 q.2.1 q.2.2))
      ((dataLaw K b P).prod (ν.prod P.fst))) :
    S.toKFold.gap P ν k l
      ≤ ∫ q, a (S.pred k q.1 q.2.1 q.2.2) (S.pred l q.1 q.2.1 q.2.2) ∂(dataLaw K b P).prod (ν.prod P.fst) := by
  refine (S.toKFold.gap_le_rawGap hS k l).trans ?_
  have hf : MeasurePreserving (Prod.fst : 𝒳 × 𝒴 → 𝒳) P P.fst := ⟨measurable_fst, rfl⟩
  have hm := (MeasurePreserving.id (dataLaw K b P)).prod ((MeasurePreserving.id ν).prod hf)
  have h := mp_integral hm hint.aestronglyMeasurable
  rw [← h]
  exact integral_mono (S.toKFold.rawGap_integrable hS k l) (hm.integrable_comp_of_integrable hint) fun q => hle _ _ _

end KPred

/-! ## Misclassification loss -/
section ZeroOne
variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω] {K b : ℕ}
  [Countable 𝒴] [MeasurableSingletonClass 𝒴] [DecidableEq 𝒴]

/-- A classifier with labels in any countable set, scored by the misclassification loss. -/
def zeroOne (pred : Fin K → (Pt K b → 𝒳 × 𝒴) → Ω → 𝒳 → 𝒴)
    (meas : ∀ k, Measurable fun q : (Pt K b → 𝒳 × 𝒴) × (Ω × 𝒳) => pred k q.1 q.2.1 q.2.2)
    (blind : ∀ (k : Fin K) (x x' : Pt K b → 𝒳 × 𝒴) (ω : Ω), (∀ p : Pt K b, p.1 ≠ k → x p = x' p) → pred k x ω = pred k x' ω) :
    KPred 𝒳 𝒴 𝒴 Ω K b where
  pred := pred
  ev v y := if v = y then 0 else 1
  meas_pred := meas
  meas_ev := measurable_of_countable _
  blind := blind

variable (pred : Fin K → (Pt K b → 𝒳 × 𝒴) → Ω → 𝒳 → 𝒴)
  (meas : ∀ k, Measurable fun q : (Pt K b → 𝒳 × 𝒴) × (Ω × 𝒳) => pred k q.1 q.2.1 q.2.2)
  (blind : ∀ (k : Fin K) (x x' : Pt K b → 𝒳 × 𝒴) (ω : Ω), (∀ p : Pt K b, p.1 ≠ k → x p = x' p) → pred k x ω = pred k x' ω)
  (P : Measure (𝒳 × 𝒴)) (ν : Measure Ω)

/-- Probability that the models of folds `k` and `l` predict differently at a fresh input. -/
noncomputable def disagree (k l : Fin K) : ℝ :=
  ((dataLaw K b P).prod (ν.prod P.fst)).real {q | pred k q.1 q.2.1 q.2.2 ≠ pred l q.1 q.2.1 q.2.2}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

lemma zeroOne_sqInt : (zeroOne pred meas blind).toKFold.SqInt P ν := fun k => by
  refine Integrable.of_bound (((zeroOne pred meas blind).toKFold.meas k).pow_const 2).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q => ?_)
  show ‖(if pred k q.1 q.2.1 q.2.2.1 = q.2.2.2 then (0 : ℝ) else 1) ^ 2‖ ≤ 1
  by_cases h : pred k q.1 q.2.1 q.2.2.1 = q.2.2.2 <;> simp [h]

include meas in
lemma measurableSet_differ (k l : Fin K) :
    MeasurableSet {q : (Pt K b → 𝒳 × 𝒴) × (Ω × 𝒳) | pred k q.1 q.2.1 q.2.2 ≠ pred l q.1 q.2.1 q.2.2} :=
  (measurableSet_eq_fun (meas k) (meas l)).compl

omit [MeasurableSpace 𝒴] [Countable 𝒴] [MeasurableSingletonClass 𝒴] in
lemma zeroOne_score_le (v w y : 𝒴) :
    ((if v = y then (0 : ℝ) else 1) - (if w = y then 0 else 1)) ^ 2 ≤ if v = w then 0 else 1 := by
  by_cases h1 : v = w
  · simp [h1]
  · rw [ite_eq_right h1]; split_ifs <;> norm_num

omit [Countable 𝒴] [MeasurableSingletonClass 𝒴] in
lemma zeroOne_indicator (k l : Fin K) (q : (Pt K b → 𝒳 × 𝒴) × (Ω × 𝒳)) :
    (if pred k q.1 q.2.1 q.2.2 = pred l q.1 q.2.1 q.2.2 then (0 : ℝ) else 1)
      = Set.indicator {q | pred k q.1 q.2.1 q.2.2 ≠ pred l q.1 q.2.1 q.2.2} (fun _ => (1 : ℝ)) q := by
  by_cases h : pred k q.1 q.2.1 q.2.2 = pred l q.1 q.2.1 q.2.2 <;> simp [Set.indicator, h]

include meas in
lemma zeroOne_indicator_integrable (k l : Fin K) : Integrable (fun q : (Pt K b → 𝒳 × 𝒴) × (Ω × 𝒳) =>
    if pred k q.1 q.2.1 q.2.2 = pred l q.1 q.2.1 q.2.2 then (0 : ℝ) else 1) ((dataLaw K b P).prod (ν.prod P.fst)) := by
  simp only [zeroOne_indicator]
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_differ pred meas k l)

lemma zeroOne_gap_le (k l : Fin K) : (zeroOne pred meas blind).toKFold.gap P ν k l ≤ disagree pred P ν k l := by
  refine ((zeroOne pred meas blind).gap_le_of_bound (zeroOne_sqInt pred meas blind P ν) (fun v w => if v = w then 0 else 1)
    zeroOne_score_le k l (zeroOne_indicator_integrable pred meas P ν k l)).trans (le_of_eq ?_)
  show ∫ q, (if pred k q.1 q.2.1 q.2.2 = pred l q.1 q.2.1 q.2.2 then (0 : ℝ) else 1) ∂(dataLaw K b P).prod (ν.prod P.fst) = _
  simp only [zeroOne_indicator]
  rw [integral_indicator_const _ (measurableSet_differ pred meas k l), smul_eq_mul, mul_one]; rfl

/-- **Misclassification loss, any number of classes, any learner**: `|C|` is at most `(K-1)/2` times the probability that two fold
models predict differently at a fresh input, averaged over pairs of folds. No labels, no retraining. -/
theorem envelope_zero_one (hK : 2 ≤ K) (hb : 1 ≤ b) : |(zeroOne pred meas blind).toKFold.C P ν|
    ≤ ((K : ℝ) - 1) / 2 * pairMean (disagree pred P ν) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  refine ((zeroOne pred meas blind).toKFold.disagreement_envelope (zeroOne_sqInt pred meas blind P ν) hK hb).1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [KFold.meanGap_eq]
  exact pairMean_mono hK fun k l _ => zeroOne_gap_le pred meas blind P ν k l

end ZeroOne
end Ladder
