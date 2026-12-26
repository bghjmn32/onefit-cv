import Ladder.NetCover
import Ladder.NetWidth
/-! # The interval that keeps the final models: gradient-trained networks

Kept: the `n` held-out losses and the `K` final models. Bought: `m` fresh inputs, labels not needed. No retraining, no training record.
The variance estimate is `V = Dhat + min (c · Dhat) ((K-1)/2 · disagreement of the final models at the fresh points)`, where `c` is the
worst-case factor of the cross-fold part (`c = μ_{K,b}` for training that treats the observations alike).

* `keptLo`, `keptHi`, `keptLo_eq`, `keptHi_eq`: the end points are functions of the loss table and of the losses of the final models at
  the fresh points, and of nothing else;
* `labelFreeGap`: the reading that needs only the inputs of the fresh points; `freshGap_le_labelFreeGap`;
* `gapHalf_bounds`: for every data set the interval is at least as wide as the textbook one, at most `√(1+c)` times and at most
  `√(1 + (K-1)/2 · reading / Dhat)` times;
* `gapWidth_le`: on average at most `√(1 + min c ((K-1)/2 · mean reading / D))` times the textbook width, for every `n` and `m`;
* `envelope_interval`: coverage and widths together, for training with one initial value and full batches, uniformly over the class;
* `envelope_interval_one_step`: the same after one training step, with `c = 1`, whatever the initial values and weights. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Ladder
open CVNet
open PriceOfTable (zq zq_pos_iff)
universe u

/-! ## What is computed, from what -/
section kept
variable {K b m : ℕ}

/-- Left end point, from the loss table `t.1` and the losses `t.2 r k` of the final models `k` at the fresh points `r`. -/
noncomputable def keptLo (z c : ℝ) (t : (CVNet.Pt K b → ℝ) × (Fin m → Fin K → ℝ)) : ℝ :=
  NetPrice.tMean t.1 - z * √(gapVar c ((∑ r, pairMean fun k l => (t.2 r k - t.2 r l) ^ 2) / m) (NetPrice.tVar t.1) K / ((K : ℝ) * b))

/-- Right end point. -/
noncomputable def keptHi (z c : ℝ) (t : (CVNet.Pt K b → ℝ) × (Fin m → Fin K → ℝ)) : ℝ :=
  NetPrice.tMean t.1 + z * √(gapVar c ((∑ r, pairMean fun k l => (t.2 r k - t.2 r l) ^ 2) / m) (NetPrice.tVar t.1) K / ((K : ℝ) * b))
end kept

section labelFree
variable {Z : Type*} [MeasurableSpace Z] {K b m : ℕ} (A : CVArray Z K b) {𝒳 : Type*}

/-- **The label-free reading.** At each fresh input the largest squared difference of the losses of two fold models over all observations
with that input; averaged over fresh inputs and pairs of folds. Only the final models and the inputs `u` enter. -/
noncomputable def labelFreeGap (inp : Z → 𝒳) (x : CVNet.Pt K b → Z) (u : Fin m → 𝒳) : ℝ :=
  (∑ r, pairMean fun k l => ⨆ ζ : {ζ : Z // inp ζ = u r}, (A.φ x k ∅ ζ.1 - A.φ x l ∅ ζ.1) ^ 2) / m

/-- Whatever the labels are, the label-free reading is at least the labelled one. -/
lemma freshGap_le_labelFreeGap {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M) (hK : 2 ≤ K) (inp : Z → 𝒳) (x : CVNet.Pt K b → Z)
    (w : Fin m → Z) : freshGap A x w ≤ labelFreeGap A inp x fun r => inp (w r) := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => pairMean_mono hK fun k l _ => ?_) (Nat.cast_nonneg m)
  have hB : BddAbove (Set.range fun ζ : {ζ : Z // inp ζ = inp (w r)} => (A.φ x k ∅ ζ.1 - A.φ x l ∅ ζ.1) ^ 2) :=
    ⟨(2 * M) ^ 2, by rintro _ ⟨ζ, rfl⟩; exact sqDiff_le A hM x k l ζ.1⟩
  exact le_ciSup hB ⟨w r, rfl⟩
end labelFree

/-! ## The interval -/
section interval
variable {κ : Const} (I : Inst.{u} κ) {m : ℕ} (a : I.Ω → (Fin m → I.Z) → ℝ) (z c : ℝ)

/-- Half-width `z √(V/n)`, `V = Dhat + min (c · Dhat) ((K-1)/2 · a)`, where `a` is a reading of the disagreement at the fresh points. -/
noncomputable def gapHalf (q : I.Ω × (Fin m → I.Z)) : ℝ := z * √(gapVar c (a q.1 q.2) (I.cv.Dhat q.1) κ.K / I.n)

/-- Probability, over the data and the fresh points, that `Rhat ± z √(V/n)` covers the average risk of the fold models. -/
noncomputable def gapCover : ℝ :=
  (I.law.prod (Measure.pi fun _ : Fin m => I.P)).real
    {q | I.cv.Rhat q.1 - gapHalf I a z c q ≤ I.cv.Rbar I.P q.1 ∧ I.cv.Rbar I.P q.1 ≤ I.cv.Rhat q.1 + gapHalf I a z c q}

/-- Mean width of the same interval. -/
noncomputable def gapWidth : ℝ≥0∞ := ∫⁻ q, ENNReal.ofReal (2 * gapHalf I a z c q) ∂I.law.prod (Measure.pi fun _ : Fin m => I.P)

/-- What an experiment keeps and buys on this rung. -/
noncomputable def kept (q : I.Ω × (Fin m → I.Z)) : (CVNet.Pt κ.K I.b → ℝ) × (Fin m → Fin κ.K → ℝ) :=
  (NetPrice.tbl I q.1, fun r k => I.cv.φ q.1 k ∅ (q.2 r))

lemma keptLo_eq (q : I.Ω × (Fin m → I.Z)) : keptLo z c (kept I q) = I.cv.Rhat q.1 - gapHalf I (freshGap I.cv) z c q := rfl
lemma keptHi_eq (q : I.Ω × (Fin m → I.Z)) : keptHi z c (kept I q) = I.cv.Rhat q.1 + gapHalf I (freshGap I.cv) z c q := rfl

lemma Dhat_nonneg (x : I.Ω) : 0 ≤ I.cv.Dhat x := by
  have h2 : (2 : ℝ) ≤ I.b := by exact_mod_cast I.two_le_b
  unfold CVArray.Dhat
  refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (Nat.cast_nonneg _)
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by linarith)

/-- A larger reading covers at least as often. -/
lemma gapCover_mono {a a' : I.Ω → (Fin m → I.Z) → ℝ} {z : ℝ} (hz : 0 ≤ z) (h : ∀ x w, a x w ≤ a' x w) :
    gapCover I a z c ≤ gapCover I a' z c := by
  refine measureReal_mono (fun q hq => ?_) (measure_ne_top _ _)
  have h1 : gapHalf I a z c q ≤ gapHalf I a' z c q :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (gapVar_mono κ.two_le_K (h q.1 q.2)) I.n_pos.le)) hz
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- Coverage in standardized form. -/
lemma gapCover_eq : gapCover I a z c = (I.law.prod (Measure.pi fun _ : Fin m => I.P)).real
    {q | |√(I.n) * (I.cv.Rhat q.1 - I.cv.Rbar I.P q.1)| ≤ z * √(gapVar c (a q.1 q.2) (I.cv.Dhat q.1) κ.K)} := by
  unfold gapCover
  congr 1
  ext q
  exact PolyPrice.cover_iff I.n_pos z _ _ _

variable {a z c}

/-- **Width, data set by data set**: between the textbook width and `√(1+c)` times it, and at most `√(1 + (K-1)/2 · reading / Dhat)`
times it; so the ratio tends to one as the disagreement vanishes. -/
theorem gapHalf_bounds (hz : 0 ≤ z) (hc : 0 ≤ c) (q : I.Ω × (Fin m → I.Z)) (ha : 0 ≤ a q.1 q.2) :
    2 * z * √(I.cv.Dhat q.1 / I.n) ≤ 2 * gapHalf I a z c q ∧
    2 * gapHalf I a z c q ≤ √(1 + c) * (2 * z * √(I.cv.Dhat q.1 / I.n)) ∧
    (0 < I.cv.Dhat q.1 →
      2 * gapHalf I a z c q ≤ √(1 + ((κ.K : ℝ) - 1) / 2 * a q.1 q.2 / I.cv.Dhat q.1) * (2 * z * √(I.cv.Dhat q.1 / I.n))) := by
  have hn := I.n_pos
  have hd := Dhat_nonneg I q.1
  have hK2 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  set d := I.cv.Dhat q.1 with hdd
  set V := gapVar c (a q.1 q.2) d κ.K with hV
  have e : 2 * gapHalf I a z c q = 2 * z * √(V / I.n) := by unfold gapHalf; ring
  have hz2 : 0 ≤ 2 * z := by positivity
  have key : ∀ f : ℝ, 0 ≤ f → V ≤ f * d → 2 * gapHalf I a z c q ≤ √f * (2 * z * √(d / I.n)) := fun f hf hle => by
    have h1 : √(V / I.n) ≤ √f * √(d / I.n) := by
      rw [← Real.sqrt_mul hf]
      refine Real.sqrt_le_sqrt ?_
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hle hn.le
    rw [e]
    calc 2 * z * √(V / I.n) ≤ 2 * z * (√f * √(d / I.n)) := mul_le_mul_of_nonneg_left h1 hz2
      _ = _ := by ring
  refine ⟨?_, key _ (by linarith) (gapVar_le_worst _ _ _ _), fun hd0 => key _ ?_ ?_⟩
  · rw [e]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_gapVar κ.two_le_K hc ha hd) hn.le)) hz2
  · have : 0 ≤ ((κ.K : ℝ) - 1) / 2 * a q.1 q.2 / d := div_nonneg (mul_nonneg (by linarith) ha) hd
    linarith
  · refine (gapVar_le_gap _ _ _ _).trans (le_of_eq ?_)
    rw [add_mul, one_mul, div_mul_cancel₀ _ hd0.ne']

/-- **Mean width**, for every sample size and every number of fresh points. -/
theorem gapWidth_le (hz : 0 ≤ z) (hc : 0 ≤ c) (ha0 : ∀ x w, 0 ≤ a x w)
    (ha : Integrable (fun q : I.Ω × (Fin m → I.Z) => a q.1 q.2) (I.law.prod (Measure.pi fun _ : Fin m => I.P))) (hD : 0 < I.cv.Dn I.P) :
    gapWidth I a z c ≤ ENNReal.ofReal (√(1 + min c (((κ.K : ℝ) - 1) / 2
      * (∫ q : I.Ω × (Fin m → I.Z), a q.1 q.2 ∂I.law.prod (Measure.pi fun _ : Fin m => I.P)) / I.cv.Dn I.P))
        * (2 * z * √(I.cv.Dn I.P / I.n))) := by
  obtain ⟨iD, eD⟩ := array_Dhat_mean I.cv I.P (cond_bdd κ I) I.two_le_b
  set π : Measure (Fin m → I.Z) := Measure.pi fun _ : Fin m => I.P with hπ
  have hp := measurePreserving_fst (μ := I.law) (ν := π)
  have i1 : Integrable (fun q : I.Ω × (Fin m → I.Z) => I.cv.Dhat q.1) (I.law.prod π) := hp.integrable_comp_of_integrable iD
  have e1 : ∫ q : I.Ω × (Fin m → I.Z), I.cv.Dhat q.1 ∂I.law.prod π = I.cv.Dn I.P :=
    (mp_integral (f := I.cv.Dhat) hp iD.aestronglyMeasurable).trans eD
  exact mean_width_le (a := fun q : I.Ω × (Fin m → I.Z) => a q.1 q.2) (d := fun q => I.cv.Dhat q.1) κ.two_le_K hc ha (fun q => ha0 _ _)
    i1 (fun q => Dhat_nonneg I q.1) e1 hD I.n_pos hz

lemma freshGap_integrable (hm : 1 ≤ m) :
    Integrable (fun q : I.Ω × (Fin m → I.Z) => freshGap I.cv q.1 q.2) (I.law.prod (Measure.pi fun _ : Fin m => I.P)) :=
  Integrable.of_bound (measurable_freshGap I.cv).aestronglyMeasurable ((2 * κ.M) ^ 2)
    (Filter.Eventually.of_forall fun q => abs_freshGap_le I.cv (cond_bdd κ I) κ.two_le_K hm q.1 q.2)

lemma Dn_pos {σ : ℝ} (hσ : 0 < σ) (hs : σ ^ 2 ≤ I.cv.s2 I.P) : 0 < I.cv.Dn I.P := by
  have h := (s2_decomp κ.two_le_K (Nat.le_of_succ_le I.two_le_b) I.P I.cv (cond_bdd κ I)).2
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have h1 : 0 < (κ.K : ℝ) * I.cv.Dn I.P := lt_of_lt_of_le (by positivity) (hs.trans h)
  exact (mul_pos_iff_of_pos_left hK0).1 h1
end interval

/-! ## Coverage and width together -/

/-- What the interval delivers with worst-case factor `c` and reading `a`: coverage up to `η`; for every data set at least the textbook
width, at most `√(1+c)` times it, at most `√(1 + (K-1)/2 · a / Dhat)` times it; and the same on average. -/
structure GapInterval {κ : Const} (I : Inst.{u} κ) {m : ℕ} (a : I.Ω → (Fin m → I.Z) → ℝ) (α η c : ℝ) : Prop where
  cover : 1 - α - η ≤ gapCover I a (zq (α / 2)) c
  ge_textbook : ∀ q, 2 * zq (α / 2) * √(I.cv.Dhat q.1 / I.n) ≤ 2 * gapHalf I a (zq (α / 2)) c q
  le_table : ∀ q, 2 * gapHalf I a (zq (α / 2)) c q ≤ √(1 + c) * (2 * zq (α / 2) * √(I.cv.Dhat q.1 / I.n))
  le_gap : ∀ q, 0 < I.cv.Dhat q.1 → 2 * gapHalf I a (zq (α / 2)) c q
    ≤ √(1 + ((κ.K : ℝ) - 1) / 2 * a q.1 q.2 / I.cv.Dhat q.1) * (2 * zq (α / 2) * √(I.cv.Dhat q.1 / I.n))
  mean_width : Integrable (fun q : I.Ω × (Fin m → I.Z) => a q.1 q.2) (I.law.prod (Measure.pi fun _ : Fin m => I.P)) →
    gapWidth I a (zq (α / 2)) c ≤ ENNReal.ofReal (√(1 + min c (((κ.K : ℝ) - 1) / 2
      * (∫ q : I.Ω × (Fin m → I.Z), a q.1 q.2 ∂I.law.prod (Measure.pi fun _ : Fin m => I.P)) / I.cv.Dn I.P))
        * (2 * zq (α / 2) * √(I.cv.Dn I.P / I.n)))

/-- The general form: any factor `c ≤ cb` with `s² ≤ (1+c) D + r`. -/
theorem gapInterval_of (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {cb : ℝ} (hcb : 0 ≤ cb) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → ∀ c, 0 ≤ c → c ≤ cb →
      I.cv.s2 I.P ≤ (1 + c) * I.cv.Dn I.P + r → ∀ m : ℕ, N ≤ m → ∀ a : I.Ω → (Fin m → I.Z) → ℝ,
        (∀ x w, freshGap I.cv x w ≤ a x w) → GapInterval I a α η c := by
  have hz := NetPrice.twoSided_zq h0 h1
  obtain ⟨r, hr, N, H⟩ := disagreement_cover.{u} κ hσ hz hcb hη
  refine ⟨r, hr, N, fun I hb hs c hc hcc hle m hm a ha => ?_⟩
  have ha0 : ∀ x w, 0 ≤ a x w := fun x w => (freshGap_nonneg I.cv κ.two_le_K x w).trans (ha x w)
  refine ⟨?_, fun q => (gapHalf_bounds I hz.1.le hc q (ha0 _ _)).1, fun q => (gapHalf_bounds I hz.1.le hc q (ha0 _ _)).2.1,
    fun q hq => (gapHalf_bounds I hz.1.le hc q (ha0 _ _)).2.2 hq, fun i => gapWidth_le I hz.1.le hc ha0 i (Dn_pos I hσ hs)⟩
  refine le_trans ?_ (gapCover_mono I c hz.1.le ha)
  rw [gapCover_eq]
  exact H I hb hs c hc hcc hle m hm

/-- **The interval that keeps the final models, training that treats the observations alike** (one initial value in all folds, full
batches; any number of steps). Uniformly over the class: whenever the reading `a` at the `m` fresh points is at least the labelled one,
`Rhat ± z_{α/2} √((Dhat + min (μ_{K,b} Dhat) ((K-1)/2 · a))/n)` covers with probability at least `1 - α - η`. It is never wider than
`√(1+μ_{K,b})` times the textbook interval, and its width tends to the textbook width as the disagreement vanishes. -/
theorem envelope_interval (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → NetPrice.Sym I → σ ^ 2 ≤ I.cv.s2 I.P → ∀ m : ℕ, N ≤ m →
      ∀ a : I.Ω → (Fin m → I.Z) → ℝ, (∀ x w, freshGap I.cv x w ≤ a x w) → GapInterval I a α η (PriceOfTable.mu κ.K I.b) := by
  have hK2 : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have hK1 : (0 : ℝ) ≤ (κ.K : ℝ) - 1 := by linarith
  obtain ⟨r, hr, N, H⟩ := gapInterval_of.{u} κ hσ h0 h1 hK1 hη
  refine ⟨N, fun I hb hI hs m hm a ha => ?_⟩
  have hb1 : 1 ≤ I.b := Nat.le_of_succ_le I.two_le_b
  exact H I hb hs _ (PriceOfTable.mu_pos κ.two_le_K hb1).le (NetPrice.mu_le κ.two_le_K hb1) (by linarith [(NetPrice.sym_cn I hI).2]) m hm a ha

/-- Fresh labelled points. -/
theorem envelope_interval_labelled (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → NetPrice.Sym I → σ ^ 2 ≤ I.cv.s2 I.P → ∀ m : ℕ, N ≤ m →
      GapInterval I (m := m) (freshGap I.cv) α η (PriceOfTable.mu κ.K I.b) := by
  obtain ⟨N, H⟩ := envelope_interval.{u} κ hσ h0 h1 hη
  exact ⟨N, fun I hb hI hs m hm => H I hb hI hs m hm _ fun _ _ => le_rfl⟩

/-- **Fresh inputs without labels**: `inp` is what is seen of an observation without its label. -/
theorem envelope_interval_label_free (κ : Const) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → NetPrice.Sym I → σ ^ 2 ≤ I.cv.s2 I.P → ∀ m : ℕ, N ≤ m →
      ∀ (𝒳 : Type*) (inp : I.Z → 𝒳),
        GapInterval I (m := m) (fun x w => labelFreeGap I.cv inp x fun r => inp (w r)) α η (PriceOfTable.mu κ.K I.b) := by
  obtain ⟨N, H⟩ := envelope_interval.{u} κ hσ h0 h1 hη
  exact ⟨N, fun I hb hI hs m hm 𝒳 inp => H I hb hI hs m hm _ fun x w => freshGap_le_labelFreeGap I.cv (cond_bdd κ I) κ.two_le_K inp x w⟩

/-- **One training step**: the factor is `1`, for every instance of the class (initial values and weights may differ between folds). -/
theorem envelope_interval_one_step (κ : Const) (hT : κ.T = 1) {σ : ℝ} (hσ : 0 < σ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P → ∀ m : ℕ, N ≤ m →
      ∀ a : I.Ω → (Fin m → I.Z) → ℝ, (∀ x w, freshGap I.cv x w ≤ a x w) → GapInterval I a α η 1 := by
  obtain ⟨r, hr, N₁, H⟩ := gapInterval_of.{u} κ hσ h0 h1 zero_le_one hη
  obtain ⟨N₂, h2⟩ := NetPrice.s2_one.{u} hT hr
  refine ⟨max N₁ N₂, fun I hb hs m hm a ha => ?_⟩
  exact H I ((le_max_left _ _).trans hb) hs 1 zero_le_one le_rfl (by have := h2 I ((le_max_right _ _).trans hb); linarith) m
    ((le_max_left _ _).trans hm) a ha
end Ladder
