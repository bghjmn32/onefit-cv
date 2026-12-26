import Ladder.AnyNoLabels
/-! # A finite-sample guarantee for every learner

`Dhat` is computed from the table of held-out losses. `freshMean a x ω w` is the mean over `m` fresh points `w` of a statistic `a` of
two fold models, averaged over pairs of folds. Whatever the learner, the split and the sample size, for `b ≥ 2` and `m ≥ 1`
`E [Dhat + (K-1)/2 · freshMean] ≥ n E(Rhat - Rbar)²` as soon as `a` bounds the squared loss difference:

* `envelope_valid_mean`: labelled fresh points, `a = (ℓ_k(z) - ℓ_l(z))²`;
* `envelope_valid_mean_no_labels`: fresh inputs only, `a` any label-free bound;
* `envelope_valid_mean_zero_one`: misclassification loss, `a = 1{f_k(u) ≠ f_l(u)}`, any number of classes. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false

namespace Ladder

lemma sum_sq_dev {b : ℕ} (hb : 1 ≤ b) (c : Fin b → ℝ) (r : ℝ) :
    ∑ i, (c i - (∑ j, c j) / b) ^ 2 = ∑ i, (c i - r) ^ 2 - (∑ i, (c i - r)) ^ 2 / b := by
  have hb0 : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, c j := ⟨_, rfl⟩
  have h : ∀ t : ℝ, ∑ i, (c i - t) ^ 2 = ∑ i, c i ^ 2 - 2 * t * S + b * t ^ 2 := fun t => by
    have : ∀ i, (c i - t) ^ 2 = c i ^ 2 - 2 * t * c i + t ^ 2 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hS]
  have h2 : ∑ i, (c i - r) = S - b * r := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS]
  rw [← hS, h, h, h2]
  field_simp
  ring

/-- Mean over `m` fresh points of a statistic of two fold models, averaged over pairs of folds. -/
noncomputable def freshMean {Z Ω W : Type*} {K b m : ℕ} (a : Fin K → Fin K → (Pt K b → Z) → Ω → W → ℝ) (x : Pt K b → Z) (ω : Ω)
    (w : Fin m → W) : ℝ := (∑ r, pairMean fun k l => a k l x ω (w r)) / m

namespace KFold
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b : ℕ} (A : KFold Z Ω K b)

/-- `Dhat`: the sample variance of the held-out losses inside each fold, averaged over folds. -/
noncomputable def Dhat (x : Pt K b → Z) (ω : Ω) : ℝ :=
  (∑ k : Fin K, (∑ i : Fin b, (A.loss k x ω (x (k, i)) - (∑ j : Fin b, A.loss k x ω (x (k, j))) / b) ^ 2) / ((b : ℝ) - 1)) / K

variable {P : Measure Z} {ν : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hA : A.SqInt P ν)

lemma Dhat_eq (hb : 1 ≤ b) (P : Measure Z) (x : Pt K b → Z) (ω : Ω) : A.Dhat x ω
    = (∑ k : Fin K, (∑ i : Fin b, A.J P x ω (k, i) ^ 2 - (∑ i : Fin b, A.J P x ω (k, i)) ^ 2 / b) / ((b : ℝ) - 1)) / K := by
  unfold Dhat
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact sum_sq_dev hb (fun i => A.loss k x ω (x (k, i))) (A.risk P k x ω)

include hA

/-- `Dhat` is unbiased for `D`, for every learner. -/
theorem integral_Dhat (hb : 2 ≤ b) : Integrable (fun s : (Pt K b → Z) × Ω => A.Dhat s.1 s.2) ((dataLaw K b P).prod ν) ∧
    ∫ s, A.Dhat s.1 s.2 ∂(dataLaw K b P).prod ν = A.D P ν := by
  have hb1 : 1 ≤ b := by omega
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (b : ℝ) ≠ 0 := by linarith
  have hb3 : (b : ℝ) - 1 ≠ 0 := by linarith
  simp only [A.Dhat_eq hb1 P]
  have i1 : ∀ k : Fin K, Integrable (fun s : (Pt K b → Z) × Ω => ∑ i : Fin b, A.J P s.1 s.2 (k, i) ^ 2) ((dataLaw K b P).prod ν) :=
    fun k => integrable_finsetSum _ fun i _ => (A.memLp_J hA (k, i)).integrable_sq
  have i2 : ∀ k : Fin K, Integrable (fun s : (Pt K b → Z) × Ω => (∑ i : Fin b, A.J P s.1 s.2 (k, i)) ^ 2 / b)
      ((dataLaw K b P).prod ν) := fun k =>
    (memLp_finsetSum (univ : Finset (Fin b)) fun i _ => A.memLp_J hA (k, i)).integrable_sq.div_const _
  have i3 : ∀ k : Fin K, Integrable (fun s : (Pt K b → Z) × Ω =>
      (∑ i : Fin b, A.J P s.1 s.2 (k, i) ^ 2 - (∑ i : Fin b, A.J P s.1 s.2 (k, i)) ^ 2 / b) / ((b : ℝ) - 1))
      ((dataLaw K b P).prod ν) := fun k => ((i1 k).sub (i2 k)).div_const _
  refine ⟨(integrable_finsetSum _ fun k _ => i3 k).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun k _ => i3 k]
  have hD : A.D P ν = (∑ k, ∫ q, A.F P k q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)) / K := rfl
  rw [hD]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∫ s, ∑ i : Fin b, A.J P s.1 s.2 (k, i) ^ 2 ∂(dataLaw K b P).prod ν
      = b * ∫ q, A.F P k q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) := by
    rw [integral_finsetSum _ fun i _ => (A.memLp_J hA (k, i)).integrable_sq]
    have : ∀ i : Fin b, ∫ s, A.J P s.1 s.2 (k, i) ^ 2 ∂(dataLaw K b P).prod ν = ∫ q, A.F P k q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) :=
      fun i => A.J_sq hA (k, i)
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∫ s, (∑ i : Fin b, A.J P s.1 s.2 (k, i)) ^ 2 ∂(dataLaw K b P).prod ν
      = b * ∫ q, A.F P k q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) := by
    have h3 := integral_sq_sum_orth (μ := (dataLaw K b P).prod ν) (univ : Finset (Fin b))
      (f := fun i s => A.J P s.1 s.2 (k, i)) (fun i _ => A.memLp_J hA (k, i))
      (fun i _ j _ hij => A.J_same hA (p := (k, i)) (q := (k, j)) (fun e => hij (congrArg Prod.snd e)) rfl)
    refine h3.trans ?_
    rw [← h1, integral_finsetSum _ fun i _ => (A.memLp_J hA (k, i)).integrable_sq]
  rw [integral_div, integral_sub (i1 k) (i2 k), integral_div, h1, h2]
  field_simp

/-- **General form.** Any statistic `a` of two fold models at a fresh point of law `Q` whose mean is at least their disagreement
gives a variance estimate that is not too small on average. -/
theorem valid_mean_of_bound {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q] {m : ℕ}
    (hK : 2 ≤ K) (hb : 2 ≤ b) (hm : 1 ≤ m) (a : Fin K → Fin K → (Pt K b → Z) → Ω → W → ℝ)
    (ha : ∀ k l, Integrable (fun q : (Pt K b → Z) × (Ω × W) => a k l q.1 q.2.1 q.2.2) ((dataLaw K b P).prod (ν.prod Q)))
    (hgap : ∀ k l, k ≠ l → A.gap P ν k l ≤ ∫ q, a k l q.1 q.2.1 q.2.2 ∂(dataLaw K b P).prod (ν.prod Q)) :
    Integrable (fun q : ((Pt K b → Z) × Ω) × (Fin m → W) => A.Dhat q.1.1 q.1.2 + ((K : ℝ) - 1) / 2 * freshMean a q.1.1 q.1.2 q.2)
        (((dataLaw K b P).prod ν).prod (Measure.pi fun _ => Q)) ∧
      ∫ q, (A.Dhat q.1.1 q.1.2 + ((K : ℝ) - 1) / 2 * freshMean a q.1.1 q.1.2 q.2)
          ∂((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q)
        = A.D P ν + ((K : ℝ) - 1) / 2 * pairMean (fun k l => ∫ q, a k l q.1 q.2.1 q.2.2 ∂(dataLaw K b P).prod (ν.prod Q)) ∧
      A.s2 P ν ≤ ∫ q, (A.Dhat q.1.1 q.1.2 + ((K : ℝ) - 1) / 2 * freshMean a q.1.1 q.1.2 q.2)
          ∂((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q) := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hm0 : (m : ℝ) ≠ 0 := by have : m ≠ 0 := by omega
                               exact_mod_cast this
  have mr : ∀ r : Fin m, MeasurePreserving (fun q : ((Pt K b → Z) × Ω) × (Fin m → W) => (q.1.1, (q.1.2, q.2 r)))
      (((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q)) ((dataLaw K b P).prod (ν.prod Q)) := fun r =>
    (mp_assoc (dataLaw K b P) ν Q).comp
      ((MeasurePreserving.id ((dataLaw K b P).prod ν)).prod (measurePreserving_eval (fun _ : Fin m => Q) r))
  have i1 : ∀ (r : Fin m) k l, Integrable (fun q : ((Pt K b → Z) × Ω) × (Fin m → W) =>
      if k = l then 0 else a k l q.1.1 q.1.2 (q.2 r)) (((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q)) :=
    fun r k l => by
      by_cases h : k = l
      · simp [h]
      · simp only [h, ite_false]; exact (mr r).integrable_comp_of_integrable (ha k l)
  have e1 : ∀ (r : Fin m) k l, ∫ q : ((Pt K b → Z) × Ω) × (Fin m → W), (if k = l then 0 else a k l q.1.1 q.1.2 (q.2 r))
      ∂((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q)
      = if k = l then 0 else ∫ q, a k l q.1 q.2.1 q.2.2 ∂(dataLaw K b P).prod (ν.prod Q) := fun r k l => by
    by_cases h : k = l
    · simp [h]
    · simp only [h, ite_false]; exact mp_integral (mr r) (ha k l).aestronglyMeasurable
  have i2 : ∀ r : Fin m, Integrable (fun q : ((Pt K b → Z) × Ω) × (Fin m → W) => pairMean fun k l => a k l q.1.1 q.1.2 (q.2 r))
      (((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q)) := fun r => by
    unfold pairMean
    exact (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i1 r k l).div_const _
  have e2 : ∀ r : Fin m, ∫ q : ((Pt K b → Z) × Ω) × (Fin m → W), (pairMean fun k l => a k l q.1.1 q.1.2 (q.2 r))
      ∂((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q)
      = pairMean (fun k l => ∫ q, a k l q.1 q.2.1 q.2.2 ∂(dataLaw K b P).prod (ν.prod Q)) := fun r => by
    unfold pairMean
    rw [integral_div, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i1 r k l]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => i1 r k l]
    exact Finset.sum_congr rfl fun l _ => e1 r k l
  have i3 : Integrable (fun q : ((Pt K b → Z) × Ω) × (Fin m → W) => ((K : ℝ) - 1) / 2 * freshMean a q.1.1 q.1.2 q.2)
      (((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q)) := by
    unfold freshMean
    exact ((integrable_finsetSum _ fun r _ => i2 r).div_const _).const_mul _
  have e3 : ∫ q : ((Pt K b → Z) × Ω) × (Fin m → W), ((K : ℝ) - 1) / 2 * freshMean a q.1.1 q.1.2 q.2
      ∂((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q)
      = ((K : ℝ) - 1) / 2 * pairMean (fun k l => ∫ q, a k l q.1 q.2.1 q.2.2 ∂(dataLaw K b P).prod (ν.prod Q)) := by
    unfold freshMean
    rw [integral_const_mul, integral_div, integral_finsetSum _ fun r _ => i2 r]
    simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hm0]
  obtain ⟨d1, d2⟩ := A.integral_Dhat hA hb
  have i4 : Integrable (fun q : ((Pt K b → Z) × Ω) × (Fin m → W) => A.Dhat q.1.1 q.1.2)
      (((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q)) := measurePreserving_fst.integrable_comp_of_integrable d1
  have e4 : ∫ q : ((Pt K b → Z) × Ω) × (Fin m → W), A.Dhat q.1.1 q.1.2
      ∂((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q) = A.D P ν := by
    rw [← d2]; exact mp_integral measurePreserving_fst d1.aestronglyMeasurable
  have e5 : ∫ q : ((Pt K b → Z) × Ω) × (Fin m → W), (A.Dhat q.1.1 q.1.2 + ((K : ℝ) - 1) / 2 * freshMean a q.1.1 q.1.2 q.2)
      ∂((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => Q)
      = A.D P ν + ((K : ℝ) - 1) / 2 * pairMean (fun k l => ∫ q, a k l q.1 q.2.1 q.2.2 ∂(dataLaw K b P).prod (ν.prod Q)) := by
    rw [integral_add i4 i3, e4, e3]
  refine ⟨i4.add i3, e5, ?_⟩
  rw [e5]
  refine (A.s2_le hA hK (by omega)).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) _)
  rw [meanGap_eq]
  exact pairMean_mono hK hgap

/-- **Finite samples, every learner.** For `b ≥ 2` and `m ≥ 1` labelled fresh points, the estimate
`Dhat + (K-1)/2 · mean over pairs of folds and fresh points of (ℓ_k - ℓ_l)²` is on average at least `n E(Rhat - Rbar)²`. -/
theorem envelope_valid_mean {m : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    A.s2 P ν ≤ ∫ q, (A.Dhat q.1.1 q.1.2
        + ((K : ℝ) - 1) / 2 * freshMean (fun k l x ω z => (A.loss k x ω z - A.loss l x ω z) ^ 2) q.1.1 q.1.2 q.2)
      ∂((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => P) :=
  (A.valid_mean_of_bound hA P hK hb hm (fun k l x ω z => (A.loss k x ω z - A.loss l x ω z) ^ 2)
    (fun k l => A.rawGap_integrable hA k l) fun k l _ => A.gap_le_rawGap hA k l).2.2

end KFold

/-- **Finite samples, fresh inputs without labels.** `a` is any bound on the squared difference of the scores of two predictions
that holds for every label. -/
theorem KPred.envelope_valid_mean_no_labels {𝒳 𝒴 𝒜 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒜]
    [MeasurableSpace Ω] {K b : ℕ} (S : KPred 𝒳 𝒴 𝒜 Ω K b) {P : Measure (𝒳 × 𝒴)} {ν : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] (hS : S.toKFold.SqInt P ν) {m : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) (hm : 1 ≤ m)
    (a : 𝒜 → 𝒜 → ℝ) (hle : ∀ v w y, (S.ev v y - S.ev w y) ^ 2 ≤ a v w)
    (hint : ∀ k l, Integrable (fun q : (Pt K b → 𝒳 × 𝒴) × (Ω × 𝒳) => a (S.pred k q.1 q.2.1 q.2.2) (S.pred l q.1 q.2.1 q.2.2))
      ((dataLaw K b P).prod (ν.prod P.fst))) :
    S.toKFold.s2 P ν ≤ ∫ q, (S.toKFold.Dhat q.1.1 q.1.2
        + ((K : ℝ) - 1) / 2 * freshMean (fun k l x ω u => a (S.pred k x ω u) (S.pred l x ω u)) q.1.1 q.1.2 q.2)
      ∂((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => P.fst) :=
  (S.toKFold.valid_mean_of_bound hS P.fst hK hb hm (fun k l x ω u => a (S.pred k x ω u) (S.pred l x ω u)) hint
    fun k l _ => S.gap_le_of_bound hS a hle k l (hint k l)).2.2

/-- **Finite samples, misclassification loss**: count how often two fold models predict differently at `m` fresh inputs. -/
theorem envelope_valid_mean_zero_one {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω] {K b : ℕ}
    [Countable 𝒴] [MeasurableSingletonClass 𝒴] [DecidableEq 𝒴]
    (pred : Fin K → (Pt K b → 𝒳 × 𝒴) → Ω → 𝒳 → 𝒴)
    (meas : ∀ k, Measurable fun q : (Pt K b → 𝒳 × 𝒴) × (Ω × 𝒳) => pred k q.1 q.2.1 q.2.2)
    (blind : ∀ (k : Fin K) (x x' : Pt K b → 𝒳 × 𝒴) (ω : Ω), (∀ p : Pt K b, p.1 ≠ k → x p = x' p) → pred k x ω = pred k x' ω)
    (P : Measure (𝒳 × 𝒴)) (ν : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {m : ℕ}
    (hK : 2 ≤ K) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    (zeroOne pred meas blind).toKFold.s2 P ν ≤ ∫ q, ((zeroOne pred meas blind).toKFold.Dhat q.1.1 q.1.2
        + ((K : ℝ) - 1) / 2 * freshMean (fun k l x ω u => if pred k x ω u = pred l x ω u then 0 else 1) q.1.1 q.1.2 q.2)
      ∂((dataLaw K b P).prod ν).prod (Measure.pi fun _ : Fin m => P.fst) := by
  refine (zeroOne pred meas blind).envelope_valid_mean_no_labels (zeroOne_sqInt pred meas blind P ν) hK hb hm
    (fun v w => if v = w then 0 else 1) (fun v w y => ?_) fun k l => ?_
  · exact zeroOne_score_le v w y
  · exact zeroOne_indicator_integrable pred meas P ν k l

end Ladder
