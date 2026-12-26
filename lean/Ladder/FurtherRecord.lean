import PolyPrice.Path
import PriceLean.Mix
import Ladder.NetBridge
/-! # A further record that is nearly independent of the data does not shorten the interval

Keep, besides the loss tables, any further record `F` (for instance the losses of the final models at fresh points). If, on both
populations, the pair (data, `F`) is within `e` in total variation of (data, independent noise with one fixed law), then a confidence set
that also reads `F` is on average at most `B e` shorter than the lower bound for sets that read only the loss tables; `B` is of the order
of the width itself. The reason: independent noise is an external seed, and the lower bound allows every external seed.

* `further_record`: the general statement;
* `models_pay`: for a pair of populations with the lower bound `PathPays`, the further record being the losses of the `K` final models at
  `q` labelled fresh points. Its hypotheses `nH`, `nE` (near independence) are proved in `Ladder.FreshNet`; the result without them is
  `Ladder.Fresh.ladder_models`. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Ladder
open PriceOfTable
universe v

/-- Changing the law under the integral of a function with values in `[0, B]`. -/
lemma lintegral_cap {𝒮 : Type*} [MeasurableSpace 𝒮] {P Q : Measure 𝒮} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {e B : ℝ}
    (h : TVLe P Q e) (hB : 0 < B) {f : 𝒮 → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ x, f x ≤ ENNReal.ofReal B) :
    ∫⁻ x, f x ∂P ≤ ∫⁻ x, f x ∂Q + ENNReal.ofReal (B * e) := by
  have hB0 : ENNReal.ofReal B ≠ 0 := by simpa using hB
  have hBt : ENNReal.ofReal B ≠ ∞ := ENNReal.ofReal_ne_top
  have key := h.lintegral_le (f := fun x => (ENNReal.ofReal B)⁻¹ * f x) (hf.const_mul _) fun x => by
    calc (ENNReal.ofReal B)⁻¹ * f x ≤ (ENNReal.ofReal B)⁻¹ * ENNReal.ofReal B := by gcongr; exact h1 x
      _ = 1 := ENNReal.inv_mul_cancel hB0 hBt
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hf] at key
  have k2 : ENNReal.ofReal B * ((ENNReal.ofReal B)⁻¹ * ∫⁻ x, f x ∂P)
      ≤ ENNReal.ofReal B * ((ENNReal.ofReal B)⁻¹ * ∫⁻ x, f x ∂Q + ENNReal.ofReal e) := by gcongr
  rwa [mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hB0 hBt, one_mul, one_mul, ← ENNReal.ofReal_mul hB.le] at k2

/-- **A further record that looks like noise does not pay.** -/
theorem further_record {𝕋 XH XE WH WE : Type*} {𝓕 𝒰 : Type v} [MeasurableSpace 𝕋] [MeasurableSpace XH] [MeasurableSpace XE]
    [MeasurableSpace WH] [MeasurableSpace WE] [MeasurableSpace 𝓕] [MeasurableSpace 𝒰]
    {PH : Measure XH} {PE : Measure XE} {ωH : Measure WH} {ωE : Measure WE} [IsProbabilityMeasure PH] [IsProbabilityMeasure PE]
    [IsProbabilityMeasure ωH] [IsProbabilityMeasure ωE] {tH : XH → 𝕋} {tE : XE → 𝕋} {RH : XH → ℝ} (mtH : Measurable tH)
    (mtE : Measurable tE) (mRH : Measurable RH) {FH : XH × WH → 𝓕} {FE : XE × WE → 𝓕} (mFH : Measurable FH) (mFE : Measurable FE)
    {R : Measure 𝓕} [IsProbabilityMeasure R] {e : ℝ}
    (nH : TVLe ((PH.prod ωH).map fun s => (s.1, FH s)) (PH.prod R) e)
    (nE : TVLe ((PE.prod ωE).map fun s => (s.1, FE s)) (PE.prod R) e)
    {α δ L B : ℝ} (hB : 0 < B) (he : e ≤ δ / 2) {g : 𝕋 → ℝ} (mg : Measurable g)
    (hg : PH.real {x | B / 2 < |g (tH x) - RH x|} ≤ δ / 2)
    (pays : ∀ (𝒱 : Type v) [MeasurableSpace 𝒱] (ν : Measure 𝒱) [IsProbabilityMeasure ν] (C : Set ((𝕋 × 𝒱) × ℝ)), MeasurableSet C →
      1 - α - δ ≤ (PH.prod ν).real {q | ((tH q.1, q.2), RH q.1) ∈ C} →
        ENNReal.ofReal L ≤ ∫⁻ q, volume {r : ℝ | ((tE q.1, q.2), r) ∈ C} ∂PE.prod ν)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((𝕋 × 𝓕) × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hcov : 1 - α ≤ ((PH.prod ωH).prod ν).real {s | (((tH s.1.1, FH s.1), s.2), RH s.1.1) ∈ C}) :
    ENNReal.ofReal (L - B * e) ≤ ∫⁻ s, volume {r : ℝ | (((tE s.1.1, FE s.1), s.2), r) ∈ C} ∂(PE.prod ωE).prod ν := by
  have mGH : Measurable fun s : XH × WH => (s.1, FH s) := measurable_fst.prodMk mFH
  have mGE : Measurable fun s : XE × WE => (s.1, FE s) := measurable_fst.prodMk mFE
  have pGH : IsProbabilityMeasure ((PH.prod ωH).map fun s => (s.1, FH s)) := (Measure.isProbabilityMeasure_map_iff mGH.aemeasurable).2 inferInstance
  have pGE : IsProbabilityMeasure ((PE.prod ωE).map fun s => (s.1, FE s)) := (Measure.isProbabilityMeasure_map_iff mGE.aemeasurable).2 inferInstance
  -- cut the set to a window around the centre
  obtain ⟨C₁, hC₁⟩ : ∃ S : Set (((𝕋 × 𝓕) × 𝒰) × ℝ), S = C ∩ {y | |g y.1.1.1 - y.2| ≤ B / 2} := ⟨_, rfl⟩
  have mC₁ : MeasurableSet C₁ := by
    rw [hC₁]
    refine hC.inter (measurableSet_le ?_ measurable_const)
    exact ((mg.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).sub measurable_snd).abs
  obtain ⟨C₂, hC₂⟩ : ∃ S : Set ((𝕋 × (𝓕 × 𝒰)) × ℝ), S = {y | (((y.1.1, y.1.2.1), y.1.2.2), y.2) ∈ C₁} := ⟨_, rfl⟩
  have mC₂ : MeasurableSet C₂ := by
    rw [hC₂]
    have m : Measurable fun y : (𝕋 × (𝓕 × 𝒰)) × ℝ => (((y.1.1, y.1.2.1), y.1.2.2), y.2) := by fun_prop
    exact m mC₁
  -- coverage on the hard side
  have cov : 1 - α - δ ≤ (PH.prod (R.prod ν)).real {q | ((tH q.1, q.2), RH q.1) ∈ C₂} := by
    obtain ⟨S, hS⟩ : ∃ S : Set ((XH × 𝓕) × 𝒰), S = {y | (((tH y.1.1, y.1.2), y.2), RH y.1.1) ∈ C₁} := ⟨_, rfl⟩
    have mS : MeasurableSet S := by
      rw [hS]
      have m : Measurable fun y : (XH × 𝓕) × 𝒰 => (((tH y.1.1, y.1.2), y.2), RH y.1.1) := by fun_prop
      exact m mC₁
    have mS' : MeasurableSet {q : XH × (𝓕 × 𝒰) | ((tH q.1, q.2), RH q.1) ∈ C₂} := by
      have m : Measurable fun q : XH × (𝓕 × 𝒰) => ((tH q.1, q.2), RH q.1) := by fun_prop
      exact m mC₂
    have a1 : ((PH.prod R).prod ν).real S = (PH.prod (R.prod ν)).real {q | ((tH q.1, q.2), RH q.1) ∈ C₂} := by
      rw [← (measurePreserving_prodAssoc PH R ν).measureReal_preimage mS'.nullMeasurableSet]
      congr 1
      rw [hS, hC₂]; rfl
    have a2 := (abs_le.1 ((nH.prod_right ν) S mS)).2
    have a3 : ((((PH.prod ωH).map fun s => (s.1, FH s))).prod ν).real S
        = ((PH.prod ωH).prod ν).real {s | (((tH s.1.1, FH s.1), s.2), RH s.1.1) ∈ C₁} := by
      have mp : MeasurePreserving (Prod.map (fun s : XH × WH => (s.1, FH s)) (id : 𝒰 → 𝒰)) ((PH.prod ωH).prod ν)
          (((PH.prod ωH).map fun s => (s.1, FH s)).prod ν) := (⟨mGH, rfl⟩ : MeasurePreserving _ _ _).prod (MeasurePreserving.id ν)
      rw [← mp.measureReal_preimage mS.nullMeasurableSet]
      congr 1
      rw [hS]; rfl
    have a4 : ((PH.prod ωH).prod ν).real {s | B / 2 < |g (tH s.1.1) - RH s.1.1|} ≤ δ / 2 := by
      have mB : MeasurableSet {x | B / 2 < |g (tH x) - RH x|} := measurableSet_lt measurable_const (((mg.comp mtH).sub mRH).abs)
      have mp : MeasurePreserving (fun s : (XH × WH) × 𝒰 => s.1.1) ((PH.prod ωH).prod ν) PH := measurePreserving_fst.comp measurePreserving_fst
      exact (mp.measureReal_preimage mB.nullMeasurableSet).trans_le hg
    have a5 : ((PH.prod ωH).prod ν).real {s | (((tH s.1.1, FH s.1), s.2), RH s.1.1) ∈ C}
        ≤ ((PH.prod ωH).prod ν).real {s | (((tH s.1.1, FH s.1), s.2), RH s.1.1) ∈ C₁}
          + ((PH.prod ωH).prod ν).real {s | B / 2 < |g (tH s.1.1) - RH s.1.1|} := by
      refine (measureReal_mono fun s hs => ?_).trans (measureReal_union_le _ _)
      by_cases h : B / 2 < |g (tH s.1.1) - RH s.1.1|
      · exact Or.inr h
      · refine Or.inl ?_
        show _ ∈ C₁
        rw [hC₁]; exact ⟨hs, not_lt.1 h⟩
    rw [← a1]
    rw [a3] at a2
    linarith
  -- length on the easy side
  have h := pays (𝓕 × 𝒰) (R.prod ν) C₂ mC₂ cov
  obtain ⟨len, hlen⟩ : ∃ f : (XE × 𝓕) × 𝒰 → ℝ≥0∞, f = fun y => volume {r : ℝ | (((tE y.1.1, y.1.2), y.2), r) ∈ C₁} := ⟨_, rfl⟩
  have mlen : Measurable len := by
    rw [hlen]
    have m : Measurable fun y : (XE × 𝓕) × 𝒰 => ((tE y.1.1, y.1.2), y.2) := by fun_prop
    exact (measurable_measure_prodMk_left mC₁).comp m
  have clen : ∀ y, len y ≤ ENNReal.ofReal B := fun y => by
    rw [hlen]
    have sub : {r : ℝ | (((tE y.1.1, y.1.2), y.2), r) ∈ C₁} ⊆ Set.Icc (g (tE y.1.1) - B / 2) (g (tE y.1.1) + B / 2) := fun r hr => by
      have hr' : (((tE y.1.1, y.1.2), y.2), r) ∈ C₁ := hr
      rw [hC₁] at hr'
      have := abs_le.1 (show |g (tE y.1.1) - r| ≤ B / 2 from hr'.2)
      constructor <;> linarith [this.1, this.2]
    refine (measure_mono sub).trans (le_of_eq ?_)
    rw [Real.volume_Icc]; congr 1; ring
  have b1 : ∫⁻ q, volume {r : ℝ | ((tE q.1, q.2), r) ∈ C₂} ∂PE.prod (R.prod ν) = ∫⁻ y, len y ∂(PE.prod R).prod ν := by
    have m : Measurable fun q : XE × (𝓕 × 𝒰) => volume {r : ℝ | ((tE q.1, q.2), r) ∈ C₂} := by
      have m' : Measurable fun q : XE × (𝓕 × 𝒰) => (tE q.1, q.2) := by fun_prop
      exact (measurable_measure_prodMk_left mC₂).comp m'
    rw [← (measurePreserving_prodAssoc PE R ν).lintegral_comp m]
    refine lintegral_congr fun y => ?_
    rw [hlen, hC₂]; rfl
  have b2 := lintegral_cap (nE.prod_right ν).symm hB mlen clen
  have b3 : ∫⁻ y, len y ∂((PE.prod ωE).map fun s => (s.1, FE s)).prod ν
      ≤ ∫⁻ s, volume {r : ℝ | (((tE s.1.1, FE s.1), s.2), r) ∈ C} ∂(PE.prod ωE).prod ν := by
    have mp : MeasurePreserving (Prod.map (fun s : XE × WE => (s.1, FE s)) (id : 𝒰 → 𝒰)) ((PE.prod ωE).prod ν)
        (((PE.prod ωE).map fun s => (s.1, FE s)).prod ν) := (⟨mGE, rfl⟩ : MeasurePreserving _ _ _).prod (MeasurePreserving.id ν)
    rw [← mp.lintegral_comp mlen]
    refine lintegral_mono fun s => ?_
    rw [hlen]
    refine measure_mono fun r hr => ?_
    have hr' : (((tE s.1.1, FE s.1), s.2), r) ∈ C₁ := hr
    rw [hC₁] at hr'; exact hr'.1
  have he0 : 0 ≤ e := nH.nonneg
  rw [ENNReal.ofReal_sub _ (mul_nonneg hB.le he0), tsub_le_iff_right]
  exact (h.trans (b1.trans_le b2)).trans (add_le_add_left b3 _)

/-! ## The losses of the final models at fresh points -/
open PolyPrice CVNet

/-- The losses of the `K` final models at `q` labelled fresh points. -/
noncomputable def freshLosses {κ : Const} (I : Inst.{0} κ) (q : ℕ) : (Pt κ.K I.b → I.Z) × (Fin q → I.Z) → Fin κ.K → Fin q → ℝ :=
  fun s k j => I.cv.φ s.1 k ∅ (s.2 j)

lemma measurable_freshLosses {κ : Const} (I : Inst.{0} κ) (q : ℕ) : Measurable (freshLosses I q) :=
  Measurable.of_eval fun k => Measurable.of_eval fun j => by
    have h : Measurable fun s : (Pt κ.K I.b → I.Z) × (Fin q → I.Z) => (s.1, s.2 j) := by fun_prop
    exact (I.cv.meas k ∅).comp h

/-- **Keeping the final models and `q` fresh points does not pay when the losses at the fresh points look like noise.** A pair of
populations carries the lower bound `PathPays` for sets that read the loss tables of all training steps. If the losses of the `K` final
models at `q` labelled fresh points are, on both populations, within `e` of noise independent of the data with one fixed law `R`, then
every measurable set that reads the loss tables of all steps, these losses and an external seed, and covers with probability `1 - α` on
the hard population, is on the easy population on average at least `w - e √(8 s²/δ) / (2 z √D)` textbook widths long. -/
theorem models_pay {κ : Const} {b : ℕ} (D : Duo κ b) {α δ w e : ℝ} (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (hs : 0 < D.s2H) (hD : 0 < D.dE)
    (pays : PathPays.{0} D α δ w) (he : e ≤ δ / 2) (q : ℕ) {R : Measure (Fin κ.K → Fin q → ℝ)} [IsProbabilityMeasure R]
    (nH : TVLe ((D.hard.law.prod (Measure.pi fun _ : Fin q => D.PH)).map fun s => (s.1, freshLosses D.hard q s)) (D.hard.law.prod R) e)
    (nE : TVLe ((D.easy.law.prod (Measure.pi fun _ : Fin q => D.PE)).map fun s => (s.1, freshLosses D.easy q s)) (D.easy.law.prod R) e)
    (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set ((((Fin (κ.T + 1) → Pt κ.K b → ℝ) × (Fin κ.K → Fin q → ℝ)) × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hcov : 1 - α ≤ ((D.hard.law.prod (Measure.pi fun _ : Fin q => D.PH)).prod ν).real
      {s | (((pathTbl D.hard s.1.1, freshLosses D.hard q s.1), s.2), D.hard.cv.Rbar D.PH s.1.1) ∈ C}) :
    ENNReal.ofReal ((w - e * √(8 * D.s2H / δ) / (2 * zq (α / 2) * √D.dE)) * (2 * zq (α / 2) * √(D.dE / D.easy.n)))
      ≤ ∫⁻ s, volume {r : ℝ | (((pathTbl D.easy s.1.1, freshLosses D.easy q s.1), s.2), r) ∈ C}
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
    (mtbl D.hard) (mtbl D.easy) mRb (measurable_freshLosses D.hard q) (measurable_freshLosses D.easy q) nH nE
    (α := α) (δ := δ) (L := w * (2 * zq (α / 2) * √(D.dE / D.easy.n))) hBpos he mg tail
    (fun 𝒱 _ ν _ C hC hc => pays 𝒱 ν C hC hc) ν hC hcov
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [hnE, hB, Real.sqrt_div hD.le]
  have h1 : √D.dE ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have h2 : √((κ.K : ℝ) * b) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  field_simp
end Ladder
