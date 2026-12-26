import Ladder.OneClass
/-! # The final models at fresh inputs without labels

Rung 2 of the ladder reads the final models at fresh inputs and does not ask for their labels. What can be read of model `k` at an
unlabelled input is its loss there under every value of the label: a curve. This module proves the lower bound for sets that read these
curves. The curve is a function of the prediction of the model, and the prediction is the loss of the same model with the label noise
switched off, so `fresh_near` applies.

* `record_pay`: `models_pay` for an arbitrary further record;
* `near_curves`: the curves of the final models at fresh inputs are nearly independent of the training sample;
* `gap_of_curves`: the label-free reading of rung 2 is a function of the curves. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace Ladder
open PriceOfTable PolyPrice CVNet

/-- **A further record that looks like noise does not pay**, for a pair of populations with the lower bound `PathPays`. The record is any
measurable function of the training sample and of `q` fresh observations. -/
theorem record_pay {κ : Const} {b : ℕ} (D : Duo κ b) {α δ w e : ℝ} (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (hs : 0 < D.s2H) (hD : 0 < D.dE)
    (pays : PathPays.{0} D α δ w) (he : e ≤ δ / 2) (q : ℕ) {𝓕 : Type} [MeasurableSpace 𝓕] {R : Measure 𝓕} [IsProbabilityMeasure R]
    {F : (Pt κ.K b → D.Z) × (Fin q → D.Z) → 𝓕} (mF : Measurable F)
    (nH : TVLe ((D.hard.law.prod (Measure.pi fun _ : Fin q => D.PH)).map fun s => (s.1, F s)) (D.hard.law.prod R) e)
    (nE : TVLe ((D.easy.law.prod (Measure.pi fun _ : Fin q => D.PE)).map fun s => (s.1, F s)) (D.easy.law.prod R) e)
    (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set ((((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝓕) × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hcov : 1 - α ≤ ((D.hard.law.prod (Measure.pi fun _ : Fin q => D.PH)).prod ν).real
      {s | (((pathTbl D.hard s.1.1, F s.1), s.2), D.hard.cv.Rbar D.PH s.1.1) ∈ C}) :
    ENNReal.ofReal ((w - e * √(8 * D.s2H / δ) / (2 * zq (α / 2) * √D.dE)) * (2 * zq (α / 2) * √(D.dE / D.easy.n)))
      ≤ ∫⁻ s, volume {r : ℝ | (((pathTbl D.easy s.1.1, F s.1), s.2), r) ∈ C}
          ∂(D.easy.law.prod (Measure.pi fun _ : Fin q => D.PE)).prod ν := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hK : 2 ≤ κ.K := κ.two_le_K
  have hK0 : (0 : ℝ) < κ.K := by exact_mod_cast (by omega : 0 < κ.K)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le (by norm_num) D.two_le_b : 0 < b)
  have hn : 0 < (κ.K : ℝ) * b := mul_pos hK0 hb0
  have hnE : D.easy.n = (κ.K : ℝ) * b := rfl
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = √(8 * D.s2H / δ) / √((κ.K : ℝ) * b) := ⟨_, rfl⟩
  have hBpos : 0 < B := by rw [hB]; positivity
  have hB2 : B ^ 2 = 8 * D.s2H / δ / ((κ.K : ℝ) * b) := by
    rw [hB, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn.le]
  have mtbl : ∀ I : Inst.{0} κ, Measurable (pathTbl I) := fun I =>
    Measurable.of_eval fun t => Measurable.of_eval fun p => (I.S.toCV t).measurable_loss p ∅
  have mRb : Measurable (D.hard.cv.Rbar D.PH) := (Finset.measurable_fun_sum _ fun k _ => D.hard.cv.measurable_risk D.PH k ∅).div_const _
  have mg : Measurable fun t : Fin (κ.T + 1) → Pt κ.K b → ℝ => (∑ p, t (Fin.last κ.T) p) / ((κ.K : ℝ) * b) := by fun_prop
  have hgR : ∀ x, (∑ p, pathTbl D.hard x (Fin.last κ.T) p) / ((κ.K : ℝ) * b) = D.hard.cv.Rhat x := fun x => rfl
  have tail : D.hard.law.real {x | B / 2 < |(∑ p, pathTbl D.hard x (Fin.last κ.T) p) / ((κ.K : ℝ) * b) - D.hard.cv.Rbar D.PH x|} ≤ δ / 2 := by
    have mRh : Measurable D.hard.cv.Rhat := (Finset.measurable_fun_sum _ fun p _ => D.hard.cv.measurable_loss p ∅).div_const _
    have msq : Measurable fun x => (D.hard.cv.Rhat x - D.hard.cv.Rbar D.PH x) ^ 2 := (mRh.sub mRb).pow_const 2
    have hint : Integrable (fun x => (D.hard.cv.Rhat x - D.hard.cv.Rbar D.PH x) ^ 2) D.hard.law := by
      by_contra hno
      have h0 : D.s2H = ((κ.K : ℝ) * b) * ∫ x, (D.hard.cv.Rhat x - D.hard.cv.Rbar D.PH x) ^ 2 ∂D.hard.law := rfl
      rw [integral_undef hno, mul_zero] at h0
      exact hs.ne' h0
    have h3 := mul_meas_ge_le_integral_of_nonneg (μ := D.hard.law) (f := fun x => (D.hard.cv.Rhat x - D.hard.cv.Rbar D.PH x) ^ 2)
      (ae_of_all _ fun x => sq_nonneg _) hint ((B / 2) ^ 2)
    have h4 : D.s2H = ((κ.K : ℝ) * b) * ∫ x, (D.hard.cv.Rhat x - D.hard.cv.Rbar D.PH x) ^ 2 ∂D.hard.law := rfl
    have h5 : D.hard.law.real {x | B / 2 < |(∑ p, pathTbl D.hard x (Fin.last κ.T) p) / ((κ.K : ℝ) * b) - D.hard.cv.Rbar D.PH x|}
        ≤ D.hard.law.real {x | (B / 2) ^ 2 ≤ (D.hard.cv.Rhat x - D.hard.cv.Rbar D.PH x) ^ 2} := by
      refine measureReal_mono fun x hx => ?_
      have hx' : B / 2 < |D.hard.cv.Rhat x - D.hard.cv.Rbar D.PH x| := hx
      show (B / 2) ^ 2 ≤ (D.hard.cv.Rhat x - D.hard.cv.Rbar D.PH x) ^ 2
      rw [← sq_abs (D.hard.cv.Rhat x - D.hard.cv.Rbar D.PH x)]
      exact pow_le_pow_left₀ (by positivity) hx'.le 2
    refine h5.trans ?_
    have h6 : (B / 2) ^ 2 = 2 * D.s2H / δ / ((κ.K : ℝ) * b) := by rw [div_pow, hB2]; ring
    have h7 : 0 < (B / 2) ^ 2 := by positivity
    have h8 : ∫ x, (D.hard.cv.Rhat x - D.hard.cv.Rbar D.PH x) ^ 2 ∂D.hard.law = (B / 2) ^ 2 * (δ / 2) := by
      rw [h6]
      have : ∫ x, (D.hard.cv.Rhat x - D.hard.cv.Rbar D.PH x) ^ 2 ∂D.hard.law = D.s2H / ((κ.K : ℝ) * b) := by
        rw [h4]; field_simp
      rw [this]; field_simp
    rw [h8] at h3
    exact le_of_mul_le_mul_left h3 h7
  have h := further_record (𝕋 := Fin (κ.T + 1) → Pt κ.K b → ℝ) (tH := pathTbl D.hard) (tE := pathTbl D.easy) (RH := D.hard.cv.Rbar D.PH)
    (mtbl D.hard) (mtbl D.easy) mRb mF mF nH nE
    (α := α) (δ := δ) (L := w * (2 * zq (α / 2) * √(D.dE / D.easy.n))) hBpos he mg tail
    (fun 𝒱 _ ν _ C hC hc => pays 𝒱 ν C hC hc) ν hC hcov
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [hnE, hB, Real.sqrt_div hD.le]
  have h1 : √D.dE ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have h2 : √((κ.K : ℝ) * b) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  field_simp

/-- The losses of the final models at fresh inputs under every value of the label: entry `(k, j, y)` is the loss of model `k` at the fresh
observation `j` after its label has been replaced by `y`. -/
noncomputable def lossCurves {κ : Const} {b : ℕ} (D : Duo κ b) (put : D.Z → ℝ → D.Z) (q : ℕ) (s : (Pt κ.K b → D.Z) × (Fin q → D.Z))
    (k : Fin κ.K) (j : Fin q) (y : ℝ) : ℝ := (D.S.toCV κ.T).φ s.1 k ∅ (put (s.2 j) y)

/-- A confidence set for the target may read the loss tables of all training steps, the loss curves of the `K` final models at `q` fresh
inputs (no label is seen), and an independent seed. If it covers with probability at least `1 - α` on the hard population, its average
length on the easy population is at least `w` textbook widths. -/
def InputsPay {κ : Const} {b : ℕ} (D : Duo κ b) (put : D.Z → ℝ → D.Z) (α : ℝ) (q : ℕ) (w : ℝ) : Prop :=
  ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (C : Set ((((Fin (κ.T + 1) → Pt κ.K b → ℝ) × (Fin κ.K → Fin q → ℝ → ℝ)) × 𝒰) × ℝ)), MeasurableSet C →
    1 - α ≤ ((D.hard.law.prod (Measure.pi fun _ : Fin q => D.PH)).prod ν).real
      {s | (((pathTbl D.hard s.1.1, lossCurves D put q s.1), s.2), D.hard.cv.Rbar D.PH s.1.1) ∈ C} →
    ENNReal.ofReal (w * (2 * zq (α / 2) * √(D.dE / D.easy.n)))
      ≤ ∫⁻ s, volume {r : ℝ | (((pathTbl D.easy s.1.1, lossCurves D put q s.1), s.2), r) ∈ C}
          ∂(D.easy.law.prod (Measure.pi fun _ : Fin q => D.PE)).prod ν

namespace Fresh
open NetPrice PolyPrice.Train

/-- The inverse of the squashing `x ↦ H tanh (x / H)`. -/
noncomputable def unsq (H v : ℝ) : ℝ := H * (Real.log ((1 + v / H) / (1 - v / H)) / 2)

lemma unsq_sq {H : ℝ} (hH : 0 < H) (x : ℝ) : unsq H (Train.sq H x) = x := by
  unfold unsq Train.sq
  have hc := Real.cosh_pos (x / H)
  have h1 : H * Real.tanh (x / H) / H = Real.tanh (x / H) := by field_simp
  have h2 : (1 + Real.tanh (x / H)) / (1 - Real.tanh (x / H)) = Real.exp (2 * (x / H)) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have e1 : 1 + Real.sinh (x / H) / Real.cosh (x / H) = Real.exp (x / H) / Real.cosh (x / H) := by
      rw [← Real.cosh_add_sinh, add_div, div_self hc.ne']
    have e2 : 1 - Real.sinh (x / H) / Real.cosh (x / H) = Real.exp (-(x / H)) / Real.cosh (x / H) := by
      rw [← Real.cosh_sub_sinh, sub_div, div_self hc.ne']
    rw [e1, e2, div_div_div_cancel_right₀ hc.ne', ← Real.exp_sub]
    congr 1; ring
  rw [h1, h2, Real.log_exp]
  field_simp

lemma measurable_unsq (H : ℝ) : Measurable (unsq H) :=
  ((Real.measurable_log.comp (((measurable_id.div_const H).const_add 1).div ((measurable_id.div_const H).const_sub 1))).div_const 2).const_mul H

section
variable {K b m r d q T : ℕ}

/-- The observation with its label replaced by `y`. -/
def put (ζ : Zc m r d T) (y : ℝ) : Zc m r d T := ((ζ.1.1, (ζ.1.2.1, (y, ζ.1.2.2.2))), ζ.2)

/-- The label that enters the loss of an observation. -/
def lab (ζ : Zc m r d T) : ℝ := ζ.1.2.2.1

lemma measurable_put (y : ℝ) : Measurable fun ζ : Zc m r d T => put ζ y := by
  unfold put; fun_prop

/-- The loss of a final model under the label `y`, read off from its loss with the label noise switched off. -/
lemma curve_eq (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (hT : stp r ≤ T) (x : Pt K b → Zc m r d T)
    (k : Fin K) (ζ : Zc m r d T) (y : ℝ) : ((specC H tau lam m r d K b T).toCV T).φ x k ∅ (put ζ y)
      = Train.sq H (unsq H (((specC H 0 lam m r d K b T).toCV T).φ x k ∅ ζ) + tau * y) := by
  rw [phiC_last hK hb H tau lam, phiC_last hK hb H 0 lam, phi_x hr H tau lam hT, phi_x hr H 0 lam hT, unsq_sq hH]
  congr 1
  dsimp only [Yx, Yf, put]
  ring

/-- The curves, computed from the losses with the label noise switched off. -/
noncomputable def cur (H tau : ℝ) (l : Fin K → Fin q → ℝ) (k : Fin K) (j : Fin q) (y : ℝ) : ℝ := Train.sq H (unsq H (l k j) + tau * y)

lemma measurable_cur (H tau : ℝ) : Measurable (cur H tau : (Fin K → Fin q → ℝ) → Fin K → Fin q → ℝ → ℝ) :=
  Measurable.of_eval fun k => Measurable.of_eval fun j => Measurable.of_eval fun y => by
    have h : Measurable fun l : Fin K → Fin q → ℝ => l k j := by fun_prop
    exact (Train.measurable_sq H).comp (((measurable_unsq H).comp h).add_const _)

/-- The general step: a record that is a measurable function of a nearly independent record is nearly independent. -/
lemma near_comp {X W 𝓐 𝓑 : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace 𝓐] [MeasurableSpace 𝓑] {P : Measure X} {ω : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ω] {R : Measure 𝓐} [IsProbabilityMeasure R] {F : X × W → 𝓐} (mF : Measurable F)
    {G : 𝓐 → 𝓑} (mG : Measurable G) {e : ℝ} (h : TVLe ((P.prod ω).map fun s => (s.1, F s)) (P.prod R) e) {F' : X × W → 𝓑}
    (hF : ∀ s, F' s = G (F s)) : TVLe ((P.prod ω).map fun s => (s.1, F' s)) (P.prod (R.map G)) e := by
  have mA : Measurable fun s : X × W => (s.1, F s) := measurable_fst.prodMk mF
  have key := h.map (measurable_id.prodMap mG)
  rw [Measure.map_map (measurable_id.prodMap mG) mA, ← Measure.map_prod_map _ _ measurable_id mG, Measure.map_id] at key
  have e1 : (fun s : X × W => (s.1, F' s)) = (Prod.map id G) ∘ fun s => (s.1, F s) := funext fun s => Prod.ext rfl (hF s)
  rw [e1]; exact key

/-- **The loss curves of the final models at fresh inputs are nearly independent of the training sample.** -/
lemma near_curves (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (hT : stp r ≤ T) (hd : Bool) (kap : ℝ)
    {R : Measure (Fin K → Fin q → ℝ)} [IsProbabilityMeasure R] {e : ℝ}
    (h : TVLe (((CVNet.sampleLaw K b (popC hd kap m r d T)).prod (Measure.pi fun _ : Fin q => popC hd kap m r d T)).map
          fun s => (s.1, fun k j => ((specC H 0 lam m r d K b T).toCV T).φ s.1 k ∅ (s.2 j)))
        ((CVNet.sampleLaw K b (popC hd kap m r d T)).prod R) e) :
    TVLe (((CVNet.sampleLaw K b (popC hd kap m r d T)).prod (Measure.pi fun _ : Fin q => popC hd kap m r d T)).map
          fun s => (s.1, fun k j y => ((specC H tau lam m r d K b T).toCV T).φ s.1 k ∅ (put (s.2 j) y)))
        ((CVNet.sampleLaw K b (popC hd kap m r d T)).prod (R.map (cur H tau))) e := by
  have hc := curve_eq (m := m) (d := d) hK hb hr hH tau lam hT
  generalize (specC H tau lam m r d K b T).toCV T = A at hc ⊢
  generalize (specC H 0 lam m r d K b T).toCV T = A₀ at h hc
  have mF : Measurable fun s : (Pt K b → Zc m r d T) × (Fin q → Zc m r d T) => fun (k : Fin K) (j : Fin q) => A₀.φ s.1 k ∅ (s.2 j) :=
    Measurable.of_eval fun k => Measurable.of_eval fun j => by
      have h1 : Measurable fun s : (Pt K b → Zc m r d T) × (Fin q → Zc m r d T) => (s.1, s.2 j) := by fun_prop
      exact (A₀.meas k ∅).comp h1
  exact near_comp mF (measurable_cur H tau) h fun s => funext fun k => funext fun j => funext fun y => hc s.1 k (s.2 j) y

/-- **The label-free reading of rung 2 is a function of the curves**: the supremum over all observations that look like the fresh one is
the supremum over its labels. -/
lemma gap_of_curves (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) {H : ℝ} (tau lam : ℝ) (hT : stp r ≤ T) (x : Pt K b → Zc m r d T)
    (w : Fin q → Zc m r d T) : labelFreeGap ((specC H tau lam m r d K b T).toCV T) Calm.seen x (fun i => Calm.seen (w i))
      = (∑ i, pairMean fun k l => ⨆ y : ℝ, (((specC H tau lam m r d K b T).toCV T).φ x k ∅ (put (w i) y)
          - ((specC H tau lam m r d K b T).toCV T).φ x l ∅ (put (w i) y)) ^ 2) / q := by
  have h : ∀ (k : Fin K) (i : Fin q) (ζ : Zc m r d T), Calm.seen ζ = Calm.seen (w i) →
      ((specC H tau lam m r d K b T).toCV T).φ x k ∅ ζ = ((specC H tau lam m r d K b T).toCV T).φ x k ∅ (put (w i) (lab ζ)) := fun k i ζ hζ => by
    have h0 : ((ζ.1.1, ζ.1.2.1) : (Train.Fs m r d × (Train.Fs m r d × Train.Fs m r d)) × (Fin m → ℝ)) = ((w i).1.1, (w i).1.2.1) := hζ
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    rw [phiC_last hK hb H tau lam, phiC_last hK hb H tau lam, phi_x hr H tau lam hT, phi_x hr H tau lam hT]
    congr 2
    dsimp only [Yx, Yf, put, lab]
    rw [h1, h2]
  unfold labelFreeGap
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg pairMean (funext fun k => funext fun l => congrArg sSup (Set.ext fun v => ⟨?_, ?_⟩))
  · rintro ⟨ζ, rfl⟩
    exact ⟨lab ζ.1, by dsimp only; rw [h k i ζ.1 ζ.2, h l i ζ.1 ζ.2]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨put (w i) y, rfl⟩, rfl⟩

end
end Fresh
end Ladder
