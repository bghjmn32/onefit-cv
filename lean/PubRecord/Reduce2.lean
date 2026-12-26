import PubRecord.BiPair
import PubRecord.Reduce
/-! # Reduction of the stronger hard pair to one column -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

section
variable {κ : Const} {b : ℕ} (D D' : Duo κ b) {𝒰 : Type v}

/-- Assembles the public record from (loss columns of the first block, (loss columns of the
second block, seed)); `s` is the common value of the four true variances. -/
noncomputable def glue2 (κ : Const) {b : ℕ} (x y s : ℝ) (q : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰)) :
    PubIn κ.K b κ.T κ.T × 𝒰 :=
  (((fun t p => x * q.1 t p + y * q.2.1 t p, fun t p => -x * q.1 t p + y * q.2.1 t p), (s, s)), q.2.2)

lemma measurable_glue2 (κ : Const) {b : ℕ} [MeasurableSpace 𝒰] (x y s : ℝ) :
    Measurable (glue2 κ x y s : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) → _) := by unfold glue2; fun_prop

variable {D D'} (hO : SameOpt D.S D'.S) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
include hO

lemma bi_loss (x y : ℝ) (t : ℕ) (z : Pt κ.K b → D.Z × D'.Z) (p : Pt κ.K b) : ((bi D.S D'.S x y).toCV t).loss z p ∅
    = x * (D.S.toCV t).loss (fsB z) p ∅ + y * (D'.S.toCV t).loss (snB z) p ∅ := by rw [bi_toCV hO]; rfl

lemma pub_hard2 {s : ℝ} (hs : x ^ 2 * D.s2H + y ^ 2 * D'.s2H = s) (z : Pt κ.K b → D.Z × D'.Z) (u : 𝒰) :
    (pub (biPair D D' hx hy).hard z, u) = glue2 κ x y s (ell D (fsB z), (ell D' (snB z), u)) := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) rfl
  · exact funext fun t => funext fun p => bi_loss hO x y t z p
  · exact funext fun t => funext fun p => bi_loss hO (-x) y t z p
  · exact (s2_bi hO x y D.PH D'.PH).trans hs
  · exact (s2_bi hO (-x) y D.PH D'.PH).trans ((by rw [neg_sq]; rfl : _ = x ^ 2 * D.s2H + y ^ 2 * D'.s2H).trans hs)

lemma pub_easy2 {s : ℝ} (hs : x ^ 2 * D.s2E + y ^ 2 * D'.s2E = s) (z : Pt κ.K b → D.Z × D'.Z) (u : 𝒰) :
    (pub (biPair D D' hx hy).easy z, u) = glue2 κ x y s (ell D (fsB z), (ell D' (snB z), u)) := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) rfl
  · exact funext fun t => funext fun p => bi_loss hO x y t z p
  · exact funext fun t => funext fun p => bi_loss hO (-x) y t z p
  · exact (s2_bi hO x y D.PE D'.PE).trans hs
  · exact (s2_bi hO (-x) y D.PE D'.PE).trans ((by rw [neg_sq]; rfl : _ = x ^ 2 * D.s2E + y ^ 2 * D'.s2E).trans hs)

lemma gap_hard2 (z : Pt κ.K b → D.Z × D'.Z) : gap (biPair D D' hx hy).hard z = 2 * x * D.hard.cv.Rbar D.PH (fsB z) := by
  have h1 : ∀ x : ℝ, ((bi D.S D'.S x y).toCV κ.dbl.T).Rbar (D.PH.prod D'.PH) z
      = x * (D.S.toCV κ.T).Rbar D.PH (fsB z) + y * (D'.S.toCV κ.T).Rbar D'.PH (snB z) := fun x => by
    rw [cvA2_eq hO, mix2_Rbar _ _ _ _ (base_bdd D) (base_bdd D') D.PH D'.PH]
  show ((bi D.S D'.S x y).toCV κ.dbl.T).Rbar (D.PH.prod D'.PH) z - ((bi D.S D'.S (-x) y).toCV κ.dbl.T).Rbar (D.PH.prod D'.PH) z
    = 2 * x * (D.S.toCV κ.T).Rbar D.PH (fsB z)
  rw [h1, h1]; ring

omit hO in
lemma mp_glue2 [MeasurableSpace 𝒰] (P₁ : Measure D.Z) (P₂ : Measure D'.Z) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : (Pt κ.K b → D.Z × D'.Z) × 𝒰 => (fsB q.1, (ell D' (snB q.1), q.2)))
      ((sampleLaw κ.K b (P₁.prod P₂)).prod ν)
      ((sampleLaw κ.K b P₁).prod (((sampleLaw κ.K b P₂).map (ell D')).prod ν)) := by
  have : IsProbabilityMeasure ((sampleLaw κ.K b P₂).map (ell D')) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_ell D').aemeasurable).2 inferInstance
  have h1 := (mp_splitB (K := κ.K) (b := b) P₁ P₂).prod (MeasurePreserving.id ν)
  have h2 := measurePreserving_prodAssoc (sampleLaw κ.K b P₁) (sampleLaw κ.K b P₂) ν
  have h3 := (MeasurePreserving.id (sampleLaw κ.K b P₁)).prod
    ((⟨measurable_ell D', rfl⟩ : MeasurePreserving (ell D') (sampleLaw κ.K b P₂) _).prod (MeasurePreserving.id ν))
  exact h3.comp (h2.comp h1)

theorem pubPays_of_path2 {α δ δ' q s : ℝ} (hx0 : 0 < x) (h : PathPays.{v} D α δ q)
    (tv : TVLe (D'.hard.law.map (pathTbl D'.hard)) (D'.easy.law.map (pathTbl D'.easy)) δ')
    (hs : x ^ 2 * D.s2H + y ^ 2 * D'.s2H = s) (hs' : x ^ 2 * D.s2E + y ^ 2 * D'.s2E = s) :
    PubPays.{v} (biPair D D' hx hy) α (δ - δ') q := by
  intro 𝒰 _ ν _ C hC hc
  obtain ⟨r, hrd⟩ : ∃ r, r = (2 * x)⁻¹ := ⟨_, rfl⟩
  have h2x : 0 < 2 * x := by linarith
  have hr0 : 0 < r := by rw [hrd]; positivity
  have hxr : 2 * x * r = 1 := by rw [hrd]; exact mul_inv_cancel₀ h2x.ne'
  have mE := measurable_ell D
  have mE' := measurable_ell D'
  have pH : IsProbabilityMeasure ((sampleLaw κ.K b D'.PH).map (ell D')) :=
    (Measure.isProbabilityMeasure_map_iff mE'.aemeasurable).2 inferInstance
  have pE : IsProbabilityMeasure ((sampleLaw κ.K b D'.PE).map (ell D')) :=
    (Measure.isProbabilityMeasure_map_iff mE'.aemeasurable).2 inferInstance
  have mG := measurable_glue2 (𝒰 := 𝒰) κ (b := b) x y s
  obtain ⟨C', hC'⟩ : ∃ C' : Set (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰)) × ℝ),
    C' = {w | (glue2 κ x y s w.1, 2 * x * w.2) ∈ C} := ⟨_, rfl⟩
  have mC' : MeasurableSet C' := by
    rw [hC']; exact ((mG.comp measurable_fst).prodMk (measurable_snd.const_mul (2 * x))) hC
  have mL : Measurable fun q : (Pt κ.K b → D.Z) × ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) => (ell D q.1, q.2) :=
    (mE.comp measurable_fst).prodMk measurable_snd
  have mR : Measurable fun q : (Pt κ.K b → D.Z) × ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) => D.hard.cv.Rbar D.PH q.1 := by
    have h0 : Measurable (D.hard.cv.Rbar D.PH) := by
      unfold CVArray.Rbar
      exact (Finset.measurable_fun_sum _ fun k _ => D.hard.cv.measurable_risk D.PH k ∅).div_const _
    exact h0.comp measurable_fst
  obtain ⟨S, hS⟩ : ∃ S : Set ((Pt κ.K b → D.Z) × ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰)),
    S = {q | ((ell D q.1, q.2), D.hard.cv.Rbar D.PH q.1) ∈ C'} := ⟨_, rfl⟩
  have mS : MeasurableSet S := by rw [hS]; exact (mL.prodMk mR) mC'
  have c1 : pubSetCover (biPair D D' hx hy).hard ν C
      = ((sampleLaw κ.K b D.PH).prod (((sampleLaw κ.K b D'.PH).map (ell D')).prod ν)).real S := by
    rw [← (mp_glue2 (D := D) (D' := D') D.PH D'.PH ν).measureReal_preimage mS.nullMeasurableSet]
    unfold pubSetCover
    congr 1
    ext ⟨z, u⟩
    rw [hS, hC']
    show ((pub (biPair D D' hx hy).hard z, u), gap (biPair D D' hx hy).hard z) ∈ C
      ↔ (glue2 κ x y s (ell D (fsB z), (ell D' (snB z), u)), 2 * x * D.hard.cv.Rbar D.PH (fsB z)) ∈ C
    have e1 : ((pub (biPair D D' hx hy).hard z, u), gap (biPair D D' hx hy).hard z)
        = (glue2 κ x y s (ell D (fsB z), (ell D' (snB z), u)), 2 * x * D.hard.cv.Rbar D.PH (fsB z)) :=
      Prod.ext (pub_hard2 hO hx hy hs z u) (gap_hard2 hO hx hy z)
    exact iff_of_eq (congrArg (· ∈ C) e1)
  have c2 := tv_prod_right (sampleLaw κ.K b D.PH) (tv_prod_left ν tv) S mS
  have c3 : 1 - α - δ ≤ setCover D.hard (((sampleLaw κ.K b D'.PE).map (ell D')).prod ν) C' := by
    have c4 := (abs_le.1 c2).2
    have c5 : ((sampleLaw κ.K b D.PH).prod (((sampleLaw κ.K b D'.PH).map (ell D')).prod ν)).real S
        - ((sampleLaw κ.K b D.PH).prod (((sampleLaw κ.K b D'.PE).map (ell D')).prod ν)).real S ≤ δ' := c4
    have c6 : setCover D.hard (((sampleLaw κ.K b D'.PE).map (ell D')).prod ν) C'
        = ((sampleLaw κ.K b D.PH).prod (((sampleLaw κ.K b D'.PE).map (ell D')).prod ν)).real S := by rw [hS]; rfl
    rw [c1] at hc
    rw [c6]
    linarith
  have key := h ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) (((sampleLaw κ.K b D'.PE).map (ell D')).prod ν) C' mC' c3
  have mW : Measurable fun q : (Pt κ.K b → D.Z) × ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) =>
      volume {t : ℝ | (glue2 κ x y s (ell D q.1, q.2), t) ∈ C} := (measurable_measure_prodMk_left hC).comp (mG.comp mL)
  have w1 : pubSetSize (biPair D D' hx hy).easy ν C
      = ∫⁻ q, volume {t : ℝ | (glue2 κ x y s (ell D q.1, q.2), t) ∈ C}
        ∂(sampleLaw κ.K b D.PE).prod (((sampleLaw κ.K b D'.PE).map (ell D')).prod ν) := by
    rw [← (mp_glue2 (D := D) (D' := D') D.PE D'.PE ν).lintegral_comp mW]
    unfold pubSetSize
    exact lintegral_congr fun q => congrArg (fun r => volume {t : ℝ | (r, t) ∈ C}) (pub_easy2 hO hx hy hs' q.1 q.2)
  have w2 : setSize D.easy (((sampleLaw κ.K b D'.PE).map (ell D')).prod ν) C'
      = ENNReal.ofReal r * pubSetSize (biPair D D' hx hy).easy ν C := by
    rw [w1, ← lintegral_const_mul _ mW, hC']
    exact lintegral_congr fun q => volume_scale hr0 hxr {t : ℝ | (glue2 κ x y s (ell D q.1, q.2), t) ∈ C}
  rw [w2] at key
  have k2 := mul_le_mul_right key (ENNReal.ofReal (2 * x))
  have k3 : ENNReal.ofReal (2 * x) * (ENNReal.ofReal r * pubSetSize (biPair D D' hx hy).easy ν C) = pubSetSize (biPair D D' hx hy).easy ν C := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul h2x.le, hxr, ENNReal.ofReal_one, one_mul]
  rw [k3, ← ENNReal.ofReal_mul h2x.le] at k2
  refine le_trans (le_of_eq ?_) k2
  congr 1
  have e1 : (biPair D D' hx hy).easy.diff.Dn (biPair D D' hx hy).PE = 4 * x ^ 2 * D.dE := Dn_bidiff hO x y D.PE D'.PE
  have e2 : (biPair D D' hx hy).easy.n = D.easy.n := rfl
  have e3 : √(4 * x ^ 2 * D.dE / D.easy.n) = 2 * x * √(D.dE / D.easy.n) := by
    rw [mul_div_assoc, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * x ^ 2), show (4 : ℝ) * x ^ 2 = (2 * x) ^ 2 by ring, Real.sqrt_sq h2x.le]
  rw [e1, e2, e3]
  ring

end
end PubRecord
