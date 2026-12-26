import Ladder.NetGroups
import PolyPrice.Headline
import CVNet.Main
/-! # The more is kept, the less is paid

Four things an experimenter can keep from one run of `K`-fold cross-validation, and the length of the shortest honest interval for the
average risk of the fold models, in units of the textbook width `2 z_{α/2} √(D/n)`.

1. **Only the held-out losses.** `√(1+c)` is necessary and sufficient, `c = cKT K T`.
2. **Also the `K` final models**, and `m` fresh inputs without labels. At most `√(1 + min c ((K-1)/2 · A/D))`, where `A` is the mean
   squared difference of the losses of two final models at a fresh point; never more than rung 1.
3. **Also a grouped retraining.** `s² = D + n⁻¹ ∑ E (T - T⁻)(T' - T'⁻)` exactly, for every grouping; the exact mean of the version computed
   from held-out losses; with groups of one observation the resulting interval has the right coverage and pays `1`.
4. **The training record**, no retraining. The interval has the right coverage and pays `1`.

* `RungsOnClass`, `ladder_class`: what each rung guarantees for every instance of the class, uniformly;
* `RungsOnPair`, `ladder`: the four rungs on one table of constants and one pair of populations. -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false

namespace Ladder
open CVNet PolyPrice
open PriceOfTable (zq zq_pos_iff)
universe u v

/-! ## The worst-case factor in the limit -/
section factor
variable {κ : Const}

lemma Dn_bounds (I : Inst.{u} κ) : 0 ≤ I.cv.Dn I.P ∧ I.cv.Dn I.P ≤ (2 * κ.M) ^ 2 := by
  have hM := cond_bdd κ I
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have h1 : ∀ (x : I.Ω) k, |I.cv.condVar I.P x k ∅| ≤ (2 * κ.M) ^ 2 := fun x k => by
    have h4 : ∀ ζ, ‖(I.cv.φ x k ∅ ζ - I.cv.risk I.P x k ∅) ^ 2‖ ≤ (2 * κ.M) ^ 2 := fun ζ => by
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
      linarith [hM x k ∅ ζ, I.cv.abs_risk_le I.P hM x k ∅]
    have h5 := norm_integral_le_of_norm_le_const (μ := I.P) (Filter.Eventually.of_forall h4)
    rwa [probReal_univ, mul_one] at h5
  have h2 : ∀ k, ∫ x, I.cv.condVar I.P x k ∅ ∂I.law ≤ (2 * κ.M) ^ 2 := fun k => by
    have h5 := norm_integral_le_of_norm_le_const (μ := I.law) (f := fun x => I.cv.condVar I.P x k ∅)
      (Filter.Eventually.of_forall fun x => h1 x k)
    rw [probReal_univ, mul_one] at h5
    exact (le_abs_self _).trans h5
  have h3 : ∀ k, 0 ≤ ∫ x, I.cv.condVar I.P x k ∅ ∂I.law := fun k => integral_nonneg fun x => integral_nonneg fun ζ => sq_nonneg _
  unfold CVArray.Dn
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => h3 k) hK0.le, ?_⟩
  rw [div_le_iff₀ hK0]
  refine (Finset.sum_le_sum fun k _ => h2 k).trans (le_of_eq ?_)
  simp [mul_comm]

/-- **The limiting factor.** For training that treats the observations alike, `s² ≤ (1 + c) D + r` once `b` is large, `c = cKT K T`:
`1` after one step, `(K-1)((K-2)/(K-1))^{K-2}` in general. -/
theorem s2_le_cKT (κ : Const) {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → NetPrice.Sym I →
    I.cv.s2 I.P ≤ (1 + cKT κ.K κ.T) * I.cv.Dn I.P + r := by
  by_cases hT : κ.T = 1
  · obtain ⟨N, h⟩ := NetPrice.s2_one.{u} hT hr
    refine ⟨N, fun I hb _ => ?_⟩
    have := h I hb
    rw [hT, cKT_one]; linarith
  · have e : cKT κ.K κ.T = PriceOfTable.muLim κ.K := ite_eq_right hT
    have hB : 0 < (2 * κ.M) ^ 2 + 1 := by positivity
    have hev := (PriceOfTable.mu_tendsto κ.two_le_K).eventually
      (gt_mem_nhds (show PriceOfTable.muLim κ.K < PriceOfTable.muLim κ.K + r / ((2 * κ.M) ^ 2 + 1) by linarith [div_pos hr hB]))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun I hb hI => ?_⟩
    obtain ⟨d0, d1⟩ := Dn_bounds I
    have h1 := (NetPrice.sym_cn I hI).2
    have h2 := (hN I.b hb).le
    have h3 : r / ((2 * κ.M) ^ 2 + 1) * I.cv.Dn I.P ≤ r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hB]
      exact mul_le_mul_of_nonneg_left (by linarith) hr.le
    have h4 := mul_le_mul_of_nonneg_right h2 d0
    rw [e]
    nlinarith
end factor

/-! ## Retraining without one observation at a time -/
section leaveOne
variable {κ : Const}

/-- Mean width of `Rhat ± z √(Vhat/n)`, `Vhat = Dhat +` the computable cross-fold term with groups of one observation. -/
noncomputable def retrainWidth (I : Inst.{u} κ) (z : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (2 * (z * √(I.cv.Vhat x / I.n))) ∂I.law

/-- The variance estimate is right on average, uniformly over the class. -/
lemma retrain_err (κ : Const) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b →
    Integrable I.cv.Vhat I.law ∧ ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law ≤ η := by
  obtain ⟨C, hC1, hC⟩ := stab_of_training.{u} κ (ε := 1 / 4) (by norm_num)
  obtain ⟨C', hC'0, hC'⟩ := vhat_L1.{u} κ.K κ.two_le_K κ.M
  obtain ⟨N, hN⟩ := NetPrice.small_n.{u} κ (c := C' * C) (y := 1 / 4) (mul_nonneg hC'0 (by linarith)) (by norm_num) hη
  refine ⟨N, fun I hb => ?_⟩
  have h := hC' I.b I.Z I.P I.cv (C * I.n ^ (1 / 4 : ℝ)) I.two_le_b (hC I)
  refine ⟨h.1, h.2.trans ?_⟩
  refine le_trans (le_of_eq ?_) (hN I hb)
  have hn := I.n_pos
  change C' * (C * I.n ^ (1 / 4 : ℝ)) / √(I.n) = _
  rw [← mul_assoc, mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_sub hn]; norm_num

/-- Mean width from the mean error of the estimate. -/
lemma retrainWidth_le (I : Inst.{u} κ) {z : ℝ} (hz : 0 ≤ z) (hV : Integrable I.cv.Vhat I.law) {v : ℝ}
    (hv : I.cv.s2 I.P + ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law ≤ v) (hs : 0 ≤ I.cv.s2 I.P) :
    retrainWidth I z ≤ ENNReal.ofReal (2 * z * √(v / I.n)) := by
  have hn := I.n_pos
  have i1 : Integrable (fun x => max (I.cv.Vhat x) 0 / I.n) I.law := (hV.sup (integrable_const 0)).div_const _
  have i2 : Integrable (fun x => |I.cv.Vhat x - I.cv.s2 I.P|) I.law := (hV.sub (integrable_const _)).abs
  have h1 : ∫ x, max (I.cv.Vhat x) 0 / I.n ∂I.law ≤ v / I.n := by
    rw [integral_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ hv) hn.le
    have h2 : ∫ x, max (I.cv.Vhat x) 0 ∂I.law ≤ ∫ x, (I.cv.s2 I.P + |I.cv.Vhat x - I.cv.s2 I.P|) ∂I.law := by
      refine integral_mono (hV.sup (integrable_const 0)) ((integrable_const _).add i2) fun x => max_le ?_ (add_nonneg hs (abs_nonneg _))
      show I.cv.Vhat x ≤ I.cv.s2 I.P + |I.cv.Vhat x - I.cv.s2 I.P|
      linarith [le_abs_self (I.cv.Vhat x - I.cv.s2 I.P)]
    rwa [integral_add (integrable_const _) i2, integral_const, probReal_univ, one_smul] at h2
  have h3 := lintegral_sqrt_le i1 (fun x => div_nonneg (le_max_right _ _) hn.le) h1
  have e : ∀ x, ENNReal.ofReal (2 * (z * √(I.cv.Vhat x / I.n))) = ENNReal.ofReal (2 * z) * ENNReal.ofReal (√(max (I.cv.Vhat x) 0 / I.n)) :=
    fun x => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e1 : √(I.cv.Vhat x / I.n) = √(max (I.cv.Vhat x) 0 / I.n) := by
        rcases le_total 0 (I.cv.Vhat x) with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h, zero_div, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hn.le)]
      rw [e1]; ring
  unfold retrainWidth
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
end leaveOne

/-! ## The four rungs for the whole class -/

/-- Mean squared difference of the losses of two final models at a fresh point, averaged over pairs of folds. -/
noncomputable def meanDis {κ : Const} (I : Inst.{u} κ) : ℝ := ∫ x, ∫ ζ, onePt I.cv x ζ ∂I.P ∂I.law

/-- **What each rung guarantees for every network of the class** with one table of constants `κ`, uniformly over sample spaces, dimensions,
data distributions and training rules. `Sym I`: the folds start from the same initial value and use full batches. -/
structure RungsOnClass (κ : Const) (α : ℝ) : Prop where
  /-- 1. Kept: the loss table. `Rhat ± z √((1+μ_{K,b}) Dhat/n)` covers; on average it is `√(1+μ_{K,b})` textbook widths wide. -/
  table : ∀ σ : ℝ, 0 < σ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → NetPrice.Sym I → σ ^ 2 ≤ I.cv.s2 I.P →
    1 - α - η ≤ NetPrice.tableCover I (Measure.dirac ()) (NetPrice.loT (𝒰 := Unit) (zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b))
      (NetPrice.hiT (zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b)) ∧
    NetPrice.tableWidth I (Measure.dirac ()) (NetPrice.loT (𝒰 := Unit) (zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b))
      (NetPrice.hiT (zq (α / 2)) (1 + PriceOfTable.mu κ.K I.b))
      ≤ ENNReal.ofReal ((1 + η) * √(1 + PriceOfTable.mu κ.K I.b) * (2 * zq (α / 2) * √(I.cv.Dn I.P / I.n)))
  /-- 2. Kept in addition: the final models; bought: `m` fresh points. For every reading `a` of the disagreement that is at least the
  labelled one (so labels are not needed) the interval covers, is never wider than on rung 1, and shrinks to the textbook width with `a`. -/
  models : ∀ σ : ℝ, 0 < σ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → NetPrice.Sym I → σ ^ 2 ≤ I.cv.s2 I.P →
    ∀ m : ℕ, N ≤ m → ∀ a : I.Ω → (Fin m → I.Z) → ℝ, (∀ x w, freshGap I.cv x w ≤ a x w) → GapInterval I a α η (PriceOfTable.mu κ.K I.b)
  /-- 3. Bought in addition: a grouped retraining. The missing part of the variance is an exact average of products of group effects. -/
  groups : ∀ (I : Inst.{u} κ) (G : Type) [Fintype G] [DecidableEq G] (grp : CVNet.Pt κ.K I.b → G),
    I.cv.s2 I.P = I.cv.Dn I.P + groupCov I.cv grp I.P
  /-- 3, the version computed from held-out losses alone: its exact mean. -/
  groups_mean : ∀ I : Inst.{u} κ, NetPrice.Sym I → ∀ (G : Type) [Fintype G] [DecidableEq G] (grp : CVNet.Pt κ.K I.b → G),
    (∀ k g, (block grp k g).card < I.b) → ∫ x, groupChat I.cv grp x ∂I.law = (∑ k, ∑ l, if k = l then 0 else ∑ g, ∑ h,
      ((block grp k g).card : ℝ) * (block grp l h).card * lackAvg I grp k g l h) / I.n
  /-- 3, with groups of one observation: the interval has the right coverage and the true width. -/
  retrain : ∀ σ : ℝ, 0 < σ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ I : Inst.{u} κ, N ≤ I.b → σ ^ 2 ≤ I.cv.s2 I.P →
    |I.cv.cover I.P (zq (α / 2)) - (1 - α)| ≤ η ∧
    retrainWidth I (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)))
  /-- 4. Kept: the training record. No retraining; the right coverage and the true width. -/
  record : ∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool),
    N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
      |readCover I h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
      readWidth I h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)))

/-- A small excess of the variance costs little width. -/
lemma sqrt_excess {s x n : ℝ} (hs : 0 < s) (hn : 0 < n) {η : ℝ} (hη : 0 ≤ η) (h : x ≤ 2 * η * s) :
    √((s + x) / n) ≤ (1 + η) * √(s / n) := by
  have h1 : (s + x) / n ≤ (1 + η) ^ 2 * (s / n) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hn.le
    nlinarith [mul_nonneg (sq_nonneg η) hs.le]
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- **Every rung, for every network of the class.** No condition beyond the class itself: any table of constants, any level. -/
theorem ladder_class (κ : Const) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : RungsOnClass.{u} κ α := by
  have hz := isTwoSided_zq hα hα1
  refine ⟨fun σ hσ η hη => ?_, fun σ hσ η hη => ?_, fun I G _ _ grp => ?_, fun I hI G _ _ grp hs => ?_, fun σ hσ η hη => ?_,
    fun σ hσ ρ hρ η hη => ?_⟩
  · obtain ⟨N, H⟩ := NetPrice.price_upper_sym.{u, 0} κ hσ hα hα1 hη
    exact ⟨N, fun I hb hI hs => (H I hb hI hs Unit (Measure.dirac ())).1⟩
  · exact envelope_interval.{u} κ hσ hα hα1 hη
  · exact s2_eq_groups I.cv grp I.P (cond_bdd κ I) κ.two_le_K (le_trans one_le_two I.two_le_b)
  · exact (mean_groupChat I grp hI.2 hs).2
  · obtain ⟨N₁, h1⟩ := (multistep_network.{u} κ).2.2 σ hσ _ α hz η hη
    obtain ⟨N₂, h2⟩ := retrain_err.{u} κ (show 0 < 2 * η * σ ^ 2 by positivity)
    refine ⟨max N₁ N₂, fun I hb hs => ⟨h1 I ((le_max_left _ _).trans hb) hs, ?_⟩⟩
    obtain ⟨i, e⟩ := h2 I ((le_max_right _ _).trans hb)
    have hs0 : 0 < I.cv.s2 I.P := lt_of_lt_of_le (by positivity) hs
    refine (retrainWidth_le I hz.1.le i le_rfl hs0.le).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := sqrt_excess (n := I.n) hs0 I.n_pos hη.le (e.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
    have h4 : 0 ≤ 2 * zq (α / 2) := by linarith [hz.1]
    calc 2 * zq (α / 2) * √((I.cv.s2 I.P + ∫ x, |I.cv.Vhat x - I.cv.s2 I.P| ∂I.law) / I.n)
        ≤ 2 * zq (α / 2) * ((1 + η) * √(I.cv.s2 I.P / I.n)) := mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by ring
  · obtain ⟨N₁, h1⟩ := read_cover.{u} κ hα hα1 hσ hρ hη
    obtain ⟨N₂, h2⟩ := read_width.{u} κ hz.1 hσ hρ hη
    exact ⟨max N₁ N₂, fun I h w all hb hr hs => ⟨h1 I h w all ((le_max_left _ _).trans hb) hr hs,
      h2 I h w all ((le_max_right _ _).trans hb) hr hs⟩⟩

/-! ## The four rungs on one pair of populations -/

/-- **Four rungs, one table of constants, one pair of populations.** `D b` is a pair of populations, hard and easy, for one full-batch
training procedure at sample size `b`. Lengths are compared with the textbook width `2 z_{α/2} √(D/n)` of the easy population;
`c = cKT K T`. -/
structure RungsOnPair (κ : Const) (α ε c : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b) : Prop where
  /-- 1. Kept: the held-out losses. A confidence set computed from the loss tables of all training steps that covers on the hard
  population is on average at least `√(1+c) - ε` textbook widths long on the easy one. -/
  table_ge : ∃ δ : ℝ, 0 < δ ∧ ∀ b (hb : 2 ≤ b), PathPays.{v} (D b hb) α δ (√(1 + c) - ε)
  /-- 1. An interval computed from the last loss table covers on both and is at most `√(1+c) + ε` textbook widths wide. -/
  table_le : ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : (CVNet.Pt κ.K b → ℝ) × Unit → ℝ, Measurable A ∧ Measurable B ∧
    1 - α ≤ tableCover (D b hb).hard (Measure.dirac ()) A B ∧ 1 - α ≤ tableCover (D b hb).easy (Measure.dirac ()) A B ∧
    tableWidth (D b hb).easy (Measure.dirac ()) A B
      ≤ ENNReal.ofReal ((√(1 + c) + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))
  /-- 2. Kept in addition: the final models; bought: `m` fresh inputs, labels not needed. For every reading at least as large as the
  labelled one: right coverage on both, for every data set at most `√(1+c)` textbook widths, hence never more than rung 1. -/
  models : ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∀ m : ℕ, N ≤ m →
    (∀ a : (D b hb).hard.Ω → (Fin m → (D b hb).hard.Z) → ℝ, (∀ x w, freshGap (D b hb).hard.cv x w ≤ a x w) →
      GapInterval (D b hb).hard a α ε c) ∧
    (∀ a : (D b hb).easy.Ω → (Fin m → (D b hb).easy.Z) → ℝ, (∀ x w, freshGap (D b hb).easy.cv x w ≤ a x w) →
      GapInterval (D b hb).easy a α ε c)
  /-- 2. The explicit multiple with labelled fresh points: `√(1 + min c ((K-1)/2 · A/D))`, `A` the mean disagreement `meanDis`. -/
  models_width : ∀ b (hb : 2 ≤ b) (m : ℕ), 1 ≤ m → gapWidth (D b hb).easy (m := m) (freshGap (D b hb).easy.cv) (zq (α / 2)) c
    ≤ ENNReal.ofReal (√(1 + min c (((κ.K : ℝ) - 1) / 2 * meanDis (D b hb).easy / (D b hb).dE))
      * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))
  /-- 3. Bought: a grouped retraining. For every grouping the missing part of the variance is an exact average of products of group
  effects, on both populations. -/
  groups : ∀ b (hb : 2 ≤ b) (G : Type) [Fintype G] [DecidableEq G] (grp : CVNet.Pt κ.K b → G),
    (D b hb).s2H = (D b hb).dH + groupCov (D b hb).hard.cv grp (D b hb).PH ∧
    (D b hb).s2E = (D b hb).dE + groupCov (D b hb).easy.cv grp (D b hb).PE
  /-- 3. With groups of one observation, from held-out losses alone: right coverage on both, and the multiple is `1`. -/
  retrain : ∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b →
    1 - α - ε ≤ (D b hb).hard.cv.cover (D b hb).PH (zq (α / 2)) ∧ 1 - α - ε ≤ (D b hb).easy.cv.cover (D b hb).PE (zq (α / 2)) ∧
    retrainWidth (D b hb).easy (zq (α / 2)) ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))
  /-- 4. Kept: the training record; no retraining. Right coverage on both; the estimate reads `1 + c` on the hard population and `D` on
  the easy one; the multiple is `1`. -/
  record : ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
    1 - α - ε ≤ readCover (D b hb).hard h w all (zq (α / 2)) ∧ 1 - α - ε ≤ readCover (D b hb).easy h w all (zq (α / 2)) ∧
    readErr (D b hb).hard h w all (1 + c) ≤ ENNReal.ofReal ε ∧ readErr (D b hb).easy h w all (D b hb).dE ≤ ENNReal.ofReal ε ∧
    readWidth (D b hb).easy h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))

/-- **The ladder.** For every number of folds `K ≥ 2`, number of steps `T ≥ 1`, level `α` and accuracy `ε` there are one table of
constants `κ` and, for every sample size, one pair of populations for one training procedure (full batches, step size `1`), such that all
four rungs hold on this pair; and every rung is valid for every network of the class of `κ`. -/
theorem ladder (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ RungsOnClass.{u} κ α ∧ ∃ D : ∀ b, 2 ≤ b → Duo κ b,
      (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near (cKT K T) ε) ∧ RungsOnPair.{v} κ α ε (cKT K T) D := by
  have hz := isTwoSided_zq hα hα1
  have hc : 0 ≤ cKT K T := (cKT_pos hK T).le
  obtain ⟨κ, hκK, hκT, -, δ, D, hδ, h2, h3, h4⟩ := headline.{0, v} K T hK hT hα hα1 hε
  refine ⟨κ, hκK, hκT, ladder_class.{u} κ hα hα1, D, fun b hb => ⟨(h2 b hb).1, (h2 b hb).2.1⟩, ?_⟩
  have symH : ∀ b hb, NetPrice.Sym (D b hb).hard := fun b hb => ⟨(D b hb).sameInit, (D b hb).fullBatch⟩
  have symE : ∀ b hb, NetPrice.Sym (D b hb).easy := fun b hb => ⟨(D b hb).sameInit, (D b hb).fullBatch⟩
  have sH : ∀ b hb, (1 : ℝ) ^ 2 ≤ (D b hb).hard.cv.s2 (D b hb).hard.P := fun b hb => by rw [one_pow]; exact (h2 b hb).2.1.s2H_ge
  have sE : ∀ b hb, (1 : ℝ) ^ 2 ≤ (D b hb).easy.cv.s2 (D b hb).easy.P := fun b hb => by rw [one_pow]; exact (h2 b hb).2.1.s2E_ge
  refine ⟨⟨δ, hδ, fun b hb => (h2 b hb).2.2⟩, h4, ?_, ?_, ?_, ?_, h3⟩
  · -- the final models
    obtain ⟨r, hr, N₁, H⟩ := gapInterval_of.{0} κ one_pos hα hα1 hc hε
    obtain ⟨N₂, h5'⟩ := s2_le_cKT.{0} κ hr
    have eK : cKT κ.K κ.T = cKT K T := by rw [hκK, hκT]
    have h5 : ∀ I : Inst.{0} κ, N₂ ≤ I.b → NetPrice.Sym I → I.cv.s2 I.P ≤ (1 + cKT K T) * I.cv.Dn I.P + r := fun I hb hI => by
      have h := h5' I hb hI
      rwa [eK] at h
    refine ⟨max N₁ N₂, fun b hb hN m hm => ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
    · exact H (D b hb).hard ((le_max_left _ _).trans hN) (sH b hb) _ hc le_rfl (h5 (D b hb).hard ((le_max_right _ _).trans hN) (symH b hb))
        m ((le_max_left _ _).trans hm) a ha
    · exact H (D b hb).easy ((le_max_left _ _).trans hN) (sE b hb) _ hc le_rfl (h5 (D b hb).easy ((le_max_right _ _).trans hN) (symE b hb))
        m ((le_max_left _ _).trans hm) a ha
  · intro b hb m hm
    have h6 := gapWidth_le (D b hb).easy (m := m) (a := freshGap (D b hb).easy.cv) (z := zq (α / 2)) (c := cKT K T) hz.1.le hc
      (fun x w => freshGap_nonneg _ κ.two_le_K x w) (freshGap_integrable (D b hb).easy hm) (Dn_pos (D b hb).easy one_pos (sE b hb))
    have e := integral_freshGap (m := m) (D b hb).easy.cv (D b hb).easy.P (cond_bdd κ (D b hb).easy) κ.two_le_K hm
    rw [e] at h6
    exact h6
  · intro b hb G _ _ grp
    exact ⟨s2_eq_groups (D b hb).hard.cv grp (D b hb).PH (cond_bdd κ (D b hb).hard) κ.two_le_K (le_trans one_le_two hb),
      s2_eq_groups (D b hb).easy.cv grp (D b hb).PE (cond_bdd κ (D b hb).easy) κ.two_le_K (le_trans one_le_two hb)⟩
  · -- one retraining per observation
    obtain ⟨N₁, k1⟩ := (multistep_network.{0} κ).2.2 1 one_pos _ α hz ε hε
    obtain ⟨N₂, k2⟩ := retrain_err.{0} κ hε
    refine ⟨max N₁ N₂, fun b hb hN => ?_⟩
    have c1 := (abs_le.1 (k1 (D b hb).hard ((le_max_left _ _).trans hN) (sH b hb))).1
    have c2 := (abs_le.1 (k1 (D b hb).easy ((le_max_left _ _).trans hN) (sE b hb))).1
    refine ⟨by linarith, by linarith, ?_⟩
    obtain ⟨i, e⟩ := k2 (D b hb).easy ((le_max_right _ _).trans hN)
    have near := (h2 b hb).2.1
    have hd : 0 < (D b hb).dE := lt_of_lt_of_le one_pos near.dE_ge
    have h6 : (D b hb).easy.cv.s2 (D b hb).easy.P + ∫ x, |(D b hb).easy.cv.Vhat x - (D b hb).easy.cv.s2 (D b hb).easy.P| ∂(D b hb).easy.law
        ≤ (D b hb).dE + 2 * ε := by
      have h7 := (abs_le.1 near.s2E_dE).2
      have h8 : (D b hb).easy.cv.s2 (D b hb).easy.P = (D b hb).s2E := rfl
      rw [h8] at e ⊢
      linarith
    refine (retrainWidth_le (D b hb).easy hz.1.le i h6 (zero_le_one.trans near.s2E_ge)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h9 := sqrt_excess (n := (D b hb).easy.n) (x := 2 * ε) hd (D b hb).easy.n_pos hε.le (by nlinarith [near.dE_ge])
    have h10 : 0 ≤ 2 * zq (α / 2) := by linarith [hz.1]
    calc 2 * zq (α / 2) * √(((D b hb).dE + 2 * ε) / (D b hb).easy.n)
        ≤ 2 * zq (α / 2) * ((1 + ε) * √((D b hb).dE / (D b hb).easy.n)) := mul_le_mul_of_nonneg_left h9 h10
      _ = _ := by ring
end Ladder
