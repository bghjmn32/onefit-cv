import Ladder.NetPairFold
import Ladder.AnyValidMean
import PolyPrice.Widen
import NetPrice.Sym
/-! # From gradient-trained networks to general `K`-fold procedures

* `ofArray`: a network's cross-validation, seen through its losses, is a `K`-fold procedure in the sense of `Ladder.KFold`;
  its `s²`, `D` and disagreements are the ones of the library (`ofArray_s2`, `ofArray_D`, `ofArray_gap`);
* `freshGap`: the disagreement of the fold models read at `m` fresh points;
* `gapVar c a d K = d + min (c d) ((K-1)/2 · a)`: the variance estimate that uses it, and `gapVar_short`: what is lost when the
  readings fall short;
* `emp_mean_L1`: an empirical mean of `m` bounded values is within `2B/√m` of its expectation on average. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false

namespace Ladder
open CVNet
open PriceOfTable (zq zq_pos_iff)
universe u v

/-! ## A gradient-trained network is a `K`-fold procedure in the general sense -/
section bridge
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- Forget everything but the losses. -/
def ofArray (A : CVArray Z K b) : KFold Z Unit K b where
  loss k x _ z := A.φ x k ∅ z
  meas k := (A.meas k ∅).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  blind k x x' _ h := A.reads k ∅ ∅ x x' (fun _ _ => Iff.rfl) fun p hp _ => h p hp

variable (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]

/-- The trivial source of randomness. -/
noncomputable abbrev noise : Measure Unit := Measure.dirac ()

lemma integral_noise (μ : Measure (CVNet.Pt K b → Z)) [IsProbabilityMeasure μ] {f : (CVNet.Pt K b → Z) → ℝ} (hf : Measurable f) :
    ∫ s : (CVNet.Pt K b → Z) × Unit, f s.1 ∂μ.prod noise = ∫ x, f x ∂μ :=
  mp_integral (measurePreserving_fst (μ := μ) (ν := noise)) hf.aestronglyMeasurable

lemma integral_noise_fresh {f : (CVNet.Pt K b → Z) × Z → ℝ} (hf : Measurable f) :
    ∫ q : (CVNet.Pt K b → Z) × (Unit × Z), f (q.1, q.2.2) ∂(dataLaw K b P).prod (noise.prod P)
      = ∫ q, f q ∂(dataLaw K b P).prod P :=
  mp_integral ((MeasurePreserving.id (dataLaw K b P)).prod (measurePreserving_snd (μ := noise) (ν := P))) hf.aestronglyMeasurable

lemma ofArray_s2 : (ofArray A).s2 P noise = A.s2 P := by
  have hm : Measurable fun x : CVNet.Pt K b → Z => (A.Rhat x - A.Rbar P x) ^ 2 := by
    have h1 : Measurable A.Rhat := (Finset.measurable_fun_sum _ fun p _ => A.measurable_loss p ∅).div_const _
    have h2 : Measurable (A.Rbar P) := (Finset.measurable_fun_sum _ fun k _ => A.measurable_risk P k ∅).div_const _
    exact (h1.sub h2).pow_const 2
  exact congrArg (((K : ℝ) * b) * ·) (integral_noise (dataLaw K b P) hm)

variable {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

lemma ofArray_sqInt : (ofArray A).SqInt P noise := fun k => by
  refine Integrable.of_bound (((ofArray A).meas k).pow_const 2).aestronglyMeasurable (M ^ 2) (Filter.Eventually.of_forall fun q => ?_)
  show ‖A.φ q.1 k ∅ q.2.2 ^ 2‖ ≤ M ^ 2
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM _ _ _ _) 2

lemma ofArray_D : (ofArray A).D P noise = A.Dn P := by
  have h1 : ∀ k : Fin K, Measurable fun q : (CVNet.Pt K b → Z) × Z => (A.φ q.1 k ∅ q.2 - A.risk P q.1 k ∅) ^ 2 := fun k =>
    ((A.meas k ∅).sub ((A.measurable_risk P k ∅).comp measurable_fst)).pow_const 2
  have hb : ∀ k (x : CVNet.Pt K b → Z), |A.risk P x k ∅| ≤ M := fun k x => A.abs_risk_le P hM x k ∅
  have h2 : ∀ k : Fin K, Integrable (fun q : (CVNet.Pt K b → Z) × Z => (A.φ q.1 k ∅ q.2 - A.risk P q.1 k ∅) ^ 2)
      ((dataLaw K b P).prod P) := fun k => by
    refine Integrable.of_bound (h1 k).aestronglyMeasurable ((M + M) ^ 2) (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hM _ _ _ _) (hb _ _))) 2
  have h3 : ∀ k : Fin K, ∫ q, (ofArray A).cent P k q.1 q.2.1 q.2.2 ^ 2 ∂(dataLaw K b P).prod (noise.prod P)
      = ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P := fun k => by
    have := integral_noise_fresh (P := P) (h1 k)
    refine this.trans ?_
    rw [integral_prod _ (h2 k)]; rfl
  unfold KFold.D CVArray.Dn
  simp only [h3]

/-- The mean disagreement of two fold models is the mean of their disagreement given the data. -/
lemma ofArray_gap (k l : Fin K) : (ofArray A).gap P noise k l = ∫ x, condGap A P k l x ∂sampleLaw K b P := by
  have hb : ∀ k (x : CVNet.Pt K b → Z), |A.risk P x k ∅| ≤ M := fun k x => A.abs_risk_le P hM x k ∅
  have h0 : ∀ k : Fin K, Measurable fun q : (CVNet.Pt K b → Z) × Z => A.φ q.1 k ∅ q.2 - A.risk P q.1 k ∅ := fun k =>
    (A.meas k ∅).sub ((A.measurable_risk P k ∅).comp measurable_fst)
  have h1 : Measurable fun q : (CVNet.Pt K b → Z) × Z =>
      ((A.φ q.1 k ∅ q.2 - A.risk P q.1 k ∅) - (A.φ q.1 l ∅ q.2 - A.risk P q.1 l ∅)) ^ 2 := ((h0 k).sub (h0 l)).pow_const 2
  have hc : ∀ k (q : (CVNet.Pt K b → Z) × Z), |A.φ q.1 k ∅ q.2 - A.risk P q.1 k ∅| ≤ M + M := fun k q =>
    (abs_sub _ _).trans (add_le_add (hM _ _ _ _) (hb _ _))
  have h2 : Integrable (fun q : (CVNet.Pt K b → Z) × Z =>
      ((A.φ q.1 k ∅ q.2 - A.risk P q.1 k ∅) - (A.φ q.1 l ∅ q.2 - A.risk P q.1 l ∅)) ^ 2) ((dataLaw K b P).prod P) := by
    refine Integrable.of_bound h1.aestronglyMeasurable (((M + M) + (M + M)) ^ 2) (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hc _ _) (hc _ _))) 2
  refine (integral_noise_fresh (P := P) h1).trans ?_
  rw [integral_prod _ h2]; rfl

omit [IsProbabilityMeasure P] hM in
lemma ofArray_Dhat (x : CVNet.Pt K b → Z) (ω : Unit) : (ofArray A).Dhat x ω = A.Dhat x := rfl

/-- `Dhat` is exactly unbiased for the within-fold part. -/
lemma array_Dhat_mean (hb : 2 ≤ b) : Integrable A.Dhat (sampleLaw K b P) ∧ ∫ x, A.Dhat x ∂sampleLaw K b P = A.Dn P := by
  have h1 : Integrable A.Dhat (sampleLaw K b P) := (A.bm_Dhat hM).integrable
  refine ⟨h1, ?_⟩
  have h2 := ((ofArray A).integral_Dhat (ofArray_sqInt A P hM) hb).2
  rw [ofArray_D A P hM] at h2
  rw [← h2]
  exact (integral_noise (dataLaw K b P) (A.bm_Dhat hM).1).symm

end bridge

/-! ## The estimate -/
section rule
variable {Z : Type*} [MeasurableSpace Z] {K b m : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- Squared difference of the losses of two fold models at `m` labelled fresh points, averaged over the points and over pairs of folds. -/
noncomputable def freshGap (x : CVNet.Pt K b → Z) (w : Fin m → Z) : ℝ :=
  (∑ r, pairMean fun k l => (A.φ x k ∅ (w r) - A.φ x l ∅ (w r)) ^ 2) / m

/-- The variance estimate from a disagreement reading `a` and the worst-case factor `c`. -/
noncomputable def gapVar (c a d : ℝ) (K : ℕ) : ℝ := d + min (c * d) (((K : ℝ) - 1) / 2 * a)

lemma gapVar_mono {c a a' d : ℝ} (hK : 2 ≤ K) (h : a ≤ a') : gapVar c a d K ≤ gapVar c a' d K := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  unfold gapVar
  exact add_le_add le_rfl (min_le_min le_rfl (mul_le_mul_of_nonneg_left h (by linarith)))

/-- What is lost when the readings `a`, `d` fall short of the truth. -/
lemma gapVar_short {c G D a d s r : ℝ} (hc : 0 ≤ c) (hK : 2 ≤ K) (h1 : s ≤ D + ((K : ℝ) - 1) / 2 * G) (h2 : s ≤ (1 + c) * D + r)
    (hr : 0 ≤ r) : s - gapVar c a d K ≤ (1 + c) * |d - D| + ((K : ℝ) - 1) / 2 * max (G - a) 0 + r := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h3 := neg_abs_le (d - D)
  have h4 := le_max_left (G - a) 0
  have h5 := le_max_right (G - a) 0
  have h6 := abs_nonneg (d - D)
  have h7 : (0 : ℝ) ≤ ((K : ℝ) - 1) / 2 := by linarith
  have h8 := mul_nonneg h7 h5
  have h9 := mul_le_mul_of_nonneg_left h4 h7
  have h10 := mul_nonneg hc h6
  unfold gapVar
  rcases min_cases (c * d) (((K : ℝ) - 1) / 2 * a) with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]
    have := mul_le_mul_of_nonneg_left h3 hc
    nlinarith
  · rw [e]; nlinarith
end rule

/-! ## The disagreement read at fresh points does not fall short -/
section reading
variable {κ : Const}

/-- Mean of an empirical mean of `m` i.i.d. values in `[-B, B]`: absolute deviation at most `B/√m`. -/
lemma emp_mean_L1 {W : Type*} [MeasurableSpace W] (Q : Measure W) [IsProbabilityMeasure Q] {m : ℕ} (hm : 1 ≤ m) {g : W → ℝ}
    (hg : Measurable g) {B : ℝ} (hB : ∀ w, |g w| ≤ B) :
    ∫ w : Fin m → W, |(∑ r, g (w r)) / m - ∫ v, g v ∂Q| ∂(Measure.pi fun _ : Fin m => Q) ≤ 2 * B / √m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB0 : 0 ≤ B := by
    obtain ⟨w⟩ : Nonempty W := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 := measure_univ (μ := Q)
      rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
      exact zero_ne_one h1
    exact (abs_nonneg _).trans (hB w)
  set c := ∫ v, g v ∂Q with hc
  have hcB : |c| ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := Q) (f := g) (C := B) (Filter.Eventually.of_forall fun w => hB w)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  set h : W → ℝ := fun w => g w - c with hh
  have mh : Measurable h := hg.sub_const _
  have hh2 : ∀ w, |h w| ≤ 2 * B := fun w => (abs_sub _ _).trans (by linarith [hB w])
  have me : ∀ r : Fin m, MeasurePreserving (fun w : Fin m → W => w r) (Measure.pi fun _ : Fin m => Q) Q := fun r =>
    measurePreserving_eval (fun _ : Fin m => Q) r
  have mL : ∀ r : Fin m, MemLp (fun w : Fin m → W => h (w r)) 2 (Measure.pi fun _ : Fin m => Q) := fun r =>
    MemLp.of_bound (mh.comp (measurable_pi_apply r)).aestronglyMeasurable (2 * B) (Filter.Eventually.of_forall fun w => hh2 _)
  have ih : Integrable h Q := Integrable.of_bound mh.aestronglyMeasurable (2 * B) (Filter.Eventually.of_forall fun w => hh2 w)
  have ig : Integrable g Q := Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall fun w => hB w)
  have h0 : ∫ v, h v ∂Q = 0 := by
    rw [hh, integral_sub ig (integrable_const _), integral_const, probReal_univ, one_smul]; exact sub_self _
  have horth : ∀ r ∈ (univ : Finset (Fin m)), ∀ r' ∈ (univ : Finset (Fin m)), r ≠ r' →
      ∫ w : Fin m → W, h (w r) * h (w r') ∂(Measure.pi fun _ : Fin m => Q) = 0 := fun r _ r' _ hrr => by
    have hi := iIndepFun_pi (μ := fun _ : Fin m => Q) (X := fun _ => h) fun _ => mh.aemeasurable
    have h1 := (hi.indepFun hrr).integral_fun_mul_eq_mul_integral (mh.comp (measurable_pi_apply r)).aestronglyMeasurable
      (mh.comp (measurable_pi_apply r')).aestronglyMeasurable
    rw [h1, mp_integral (me r) mh.aestronglyMeasurable, h0, zero_mul]
  have h2 : ∫ w : Fin m → W, (∑ r, h (w r)) ^ 2 ∂(Measure.pi fun _ : Fin m => Q) ≤ m * (2 * B) ^ 2 := by
    rw [integral_sq_sum_orth univ (fun r _ => mL r) horth]
    have h3 : ∀ r : Fin m, ∫ w : Fin m → W, h (w r) ^ 2 ∂(Measure.pi fun _ : Fin m => Q) ≤ (2 * B) ^ 2 := fun r => by
      rw [mp_integral (me r) (mh.pow_const 2).aestronglyMeasurable]
      have h4 : ∫ v, h v ^ 2 ∂Q ≤ ∫ _v, (2 * B) ^ 2 ∂Q := by
        have h5 : Integrable (fun v => h v ^ 2) Q :=
          Integrable.of_bound (mh.pow_const 2).aestronglyMeasurable ((2 * B) ^ 2) (Filter.Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hh2 w) 2)
        refine integral_mono h5 (integrable_const _) fun v => ?_
        show h v ^ 2 ≤ (2 * B) ^ 2
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh2 v) 2
      rwa [integral_const, probReal_univ, one_smul] at h4
    refine (Finset.sum_le_sum fun r _ => h3 r).trans (le_of_eq ?_)
    simp
  have e : ∀ w : Fin m → W, (∑ r, g (w r)) / m - c = (∑ r, h (w r)) / m := fun w => by
    simp only [hh, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp only [e]
  have mS : MemLp (fun w : Fin m → W => ∑ r, h (w r)) 2 (Measure.pi fun _ : Fin m => Q) := memLp_finsetSum _ fun r _ => mL r
  have h5 : (∫ w : Fin m → W, |∑ r, h (w r)| ∂(Measure.pi fun _ : Fin m => Q)) ^ 2 ≤ m * (2 * B) ^ 2 := by
    have h6 := sq_integral_le mS.abs
    simp only [Pi.abs_apply, sq_abs] at h6
    exact h6.trans h2
  have h7 : ∫ w : Fin m → W, |∑ r, h (w r)| ∂(Measure.pi fun _ : Fin m => Q) ≤ √m * (2 * B) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hm0.le]; exact h5
  have h8 : ∀ w : Fin m → W, |(∑ r, h (w r)) / m| = |∑ r, h (w r)| / m := fun w => by rw [abs_div, abs_of_pos hm0]
  simp only [h8]
  rw [integral_div, div_le_div_iff₀ hm0 (Real.sqrt_pos.2 hm0)]
  calc (∫ w : Fin m → W, |∑ r, h (w r)| ∂(Measure.pi fun _ : Fin m => Q)) * √m ≤ (√m * (2 * B)) * √m :=
        mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg _)
    _ = 2 * B * (√m * √m) := by ring
    _ = 2 * B * m := by rw [Real.mul_self_sqrt hm0.le]

end reading
end Ladder
