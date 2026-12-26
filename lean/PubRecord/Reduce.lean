import PubRecord.DblNear
import PubRecord.Tv
/-! # Reduction from two columns to one -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

lemma volume_scale {a r : ℝ} (hr : 0 < r) (har : a * r = 1) (s : Set ℝ) : volume {t : ℝ | a * t ∈ s} = ENNReal.ofReal r * volume s := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one har
  have e : a⁻¹ = r := inv_eq_of_mul_eq_one_right har
  have h := Real.volume_preimage_mul_left ha s
  rw [e, abs_of_pos hr] at h
  exact h

section
variable {κ : Const} {b : ℕ} (D : Duo κ b)

/-- The whole loss path of the single-column hard example. -/
noncomputable def ell (x : Pt κ.K b → D.Z) : Fin (κ.T + 1) → Pt κ.K b → ℝ := fun t p => (D.S.toCV t).loss x p ∅

lemma measurable_ell : Measurable (ell D) :=
  Measurable.of_eval fun t => Measurable.of_eval fun p => (D.S.toCV t).measurable_loss p ∅

/-- The common value of the four true variances. -/
noncomputable def sBar : ℝ := (D.s2H + D.s2E) / 2

variable {𝒰 : Type v}

/-- Assembles the public record from (loss columns of the first block, (loss columns of the
second block, seed)). -/
noncomputable def glue (q : (Fin (κ.T + 1) → Pt κ.K b → ℝ) × ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰)) : PubIn κ.K b κ.T κ.T × 𝒰 :=
  (((fun t p => rt * q.1 t p + rt * q.2.1 t p, fun t p => -rt * q.1 t p + rt * q.2.1 t p), (sBar D, sBar D)), q.2.2)

lemma measurable_glue [MeasurableSpace 𝒰] : Measurable (glue D : _ × (_ × 𝒰) → _) := by unfold glue; fun_prop

lemma pub_hard (x : Pt κ.K b → D.Z × D.Z) (u : 𝒰) : (pub (dblPair D).hard x, u) = glue D (ell D (fs x), (ell D (sn x), u)) := by
  have h1 : ∀ (t : ℕ) (p : Pt κ.K b), ((dbl D.S rt rt).toCV t).loss x p ∅
      = rt * (D.S.toCV t).loss (fs x) p ∅ + rt * (D.S.toCV t).loss (sn x) p ∅ := fun t p => by rw [dbl_toCV]; rfl
  have h2 : ∀ (t : ℕ) (p : Pt κ.K b), ((dbl D.S (-rt) rt).toCV t).loss x p ∅
      = -rt * (D.S.toCV t).loss (fs x) p ∅ + rt * (D.S.toCV t).loss (sn x) p ∅ := fun t p => by rw [dbl_toCV]; rfl
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) rfl
  · exact funext fun t => funext fun p => h1 t p
  · exact funext fun t => funext fun p => h2 t p
  · exact s2_A D D.PH D.PE
  · exact s2_B D D.PH D.PE

lemma pub_easy (x : Pt κ.K b → D.Z × D.Z) (u : 𝒰) : (pub (dblPair D).easy x, u) = glue D (ell D (fs x), (ell D (sn x), u)) := by
  have h1 : ∀ (t : ℕ) (p : Pt κ.K b), ((dbl D.S rt rt).toCV t).loss x p ∅
      = rt * (D.S.toCV t).loss (fs x) p ∅ + rt * (D.S.toCV t).loss (sn x) p ∅ := fun t p => by rw [dbl_toCV]; rfl
  have h2 : ∀ (t : ℕ) (p : Pt κ.K b), ((dbl D.S (-rt) rt).toCV t).loss x p ∅
      = -rt * (D.S.toCV t).loss (fs x) p ∅ + rt * (D.S.toCV t).loss (sn x) p ∅ := fun t p => by rw [dbl_toCV]; rfl
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) rfl
  · exact funext fun t => funext fun p => h1 t p
  · exact funext fun t => funext fun p => h2 t p
  · exact (s2_A D D.PE D.PH).trans (congrArg (· / 2) (add_comm _ _))
  · exact (s2_B D D.PE D.PH).trans (congrArg (· / 2) (add_comm _ _))

lemma gap_hard (x : Pt κ.K b → D.Z × D.Z) : gap (dblPair D).hard x = √2 * D.hard.cv.Rbar D.PH (fs x) := by
  have h1 : ((dbl D.S rt rt).toCV κ.dbl.T).Rbar (D.PH.prod D.PE) x
      = rt * (D.S.toCV κ.T).Rbar D.PH (fs x) + rt * (D.S.toCV κ.T).Rbar D.PE (sn x) := by
    rw [cvA_eq, mix_Rbar _ _ _ (base_bdd D) D.PH D.PE]
  have h2 : ((dbl D.S (-rt) rt).toCV κ.dbl.T).Rbar (D.PH.prod D.PE) x
      = -rt * (D.S.toCV κ.T).Rbar D.PH (fs x) + rt * (D.S.toCV κ.T).Rbar D.PE (sn x) := by
    rw [cvB_eq, mix_Rbar _ _ _ (base_bdd D) D.PH D.PE]
  show ((dbl D.S rt rt).toCV κ.dbl.T).Rbar (D.PH.prod D.PE) x - ((dbl D.S (-rt) rt).toCV κ.dbl.T).Rbar (D.PH.prod D.PE) x
    = √2 * (D.S.toCV κ.T).Rbar D.PH (fs x)
  rw [h1, h2, ← rt_add]; ring

lemma mp_glue [MeasurableSpace 𝒰] (P₁ P₂ : Measure D.Z) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : (Pt κ.K b → D.Z × D.Z) × 𝒰 => (fs q.1, (ell D (sn q.1), q.2)))
      ((sampleLaw κ.K b (P₁.prod P₂)).prod ν)
      ((sampleLaw κ.K b P₁).prod (((sampleLaw κ.K b P₂).map (ell D)).prod ν)) := by
  have : IsProbabilityMeasure ((sampleLaw κ.K b P₂).map (ell D)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_ell D).aemeasurable).2 inferInstance
  have h1 := (mp_split (K := κ.K) (b := b) P₁ P₂).prod (MeasurePreserving.id ν)
  have h2 := measurePreserving_prodAssoc (sampleLaw κ.K b P₁) (sampleLaw κ.K b P₂) ν
  have h3 := (MeasurePreserving.id (sampleLaw κ.K b P₁)).prod
    ((⟨measurable_ell D, rfl⟩ : MeasurePreserving (ell D) (sampleLaw κ.K b P₂) _).prod (MeasurePreserving.id ν))
  exact h3.comp (h2.comp h1)

theorem pubPays_of_path {α δ δ' q : ℝ} (h : PathPays.{v} D α δ q)
    (tv : TVLe (D.hard.law.map (pathTbl D.hard)) (D.easy.law.map (pathTbl D.easy)) δ') :
    PubPays.{v} (dblPair D) α (δ - δ') q := by
  intro 𝒰 _ ν _ C hC hc
  have mE := measurable_ell D
  have pE : IsProbabilityMeasure ((sampleLaw κ.K b D.PH).map (ell D)) :=
    (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance
  have pH : IsProbabilityMeasure ((sampleLaw κ.K b D.PE).map (ell D)) :=
    (Measure.isProbabilityMeasure_map_iff mE.aemeasurable).2 inferInstance
  have mG := measurable_glue (𝒰 := 𝒰) D
  have hm : √2 * rt = 1 := rt_mul
  obtain ⟨C', hC'⟩ : ∃ C' : Set (((Fin (κ.T + 1) → Pt κ.K b → ℝ) × ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰)) × ℝ),
    C' = {w | (glue D w.1, √2 * w.2) ∈ C} := ⟨_, rfl⟩
  have mC' : MeasurableSet C' := by
    rw [hC']; exact ((mG.comp measurable_fst).prodMk (measurable_snd.const_mul √2)) hC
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
  have c1 : pubSetCover (dblPair D).hard ν C
      = ((sampleLaw κ.K b D.PH).prod (((sampleLaw κ.K b D.PE).map (ell D)).prod ν)).real S := by
    rw [← (mp_glue D D.PH D.PE ν).measureReal_preimage mS.nullMeasurableSet]
    unfold pubSetCover
    congr 1
    ext ⟨x, u⟩
    rw [hS, hC']
    show ((pub (dblPair D).hard x, u), gap (dblPair D).hard x) ∈ C
      ↔ (glue D (ell D (fs x), (ell D (sn x), u)), √2 * D.hard.cv.Rbar D.PH (fs x)) ∈ C
    have e1 : ((pub (dblPair D).hard x, u), gap (dblPair D).hard x)
        = (glue D (ell D (fs x), (ell D (sn x), u)), √2 * D.hard.cv.Rbar D.PH (fs x)) := Prod.ext (pub_hard D x u) (gap_hard D x)
    exact iff_of_eq (congrArg (· ∈ C) e1)
  have c2 := tv_prod_right (sampleLaw κ.K b D.PH) (tv_prod_left ν tv) S mS
  have c3 : 1 - α - δ ≤ setCover D.hard (((sampleLaw κ.K b D.PH).map (ell D)).prod ν) C' := by
    have c4 := (abs_le.1 c2).1
    have c5 : ((sampleLaw κ.K b D.PH).prod (((sampleLaw κ.K b D.PH).map (ell D)).prod ν)).real S
        - ((sampleLaw κ.K b D.PH).prod (((sampleLaw κ.K b D.PE).map (ell D)).prod ν)).real S ≥ -δ' := c4
    have c6 : setCover D.hard (((sampleLaw κ.K b D.PH).map (ell D)).prod ν) C'
        = ((sampleLaw κ.K b D.PH).prod (((sampleLaw κ.K b D.PH).map (ell D)).prod ν)).real S := by rw [hS]; rfl
    rw [c1] at hc
    rw [c6]
    linarith
  have key := h ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) (((sampleLaw κ.K b D.PH).map (ell D)).prod ν) C' mC' c3
  have mW : Measurable fun q : (Pt κ.K b → D.Z) × ((Fin (κ.T + 1) → Pt κ.K b → ℝ) × 𝒰) =>
      volume {t : ℝ | (glue D (ell D q.1, q.2), t) ∈ C} := (measurable_measure_prodMk_left hC).comp (mG.comp mL)
  have w1 : pubSetSize (dblPair D).easy ν C
      = ∫⁻ q, volume {t : ℝ | (glue D (ell D q.1, q.2), t) ∈ C}
        ∂(sampleLaw κ.K b D.PE).prod (((sampleLaw κ.K b D.PH).map (ell D)).prod ν) := by
    rw [← (mp_glue D D.PE D.PH ν).lintegral_comp mW]
    unfold pubSetSize
    exact lintegral_congr fun q => congrArg (fun r => volume {t : ℝ | (r, t) ∈ C}) (pub_easy D q.1 q.2)
  have w2 : setSize D.easy (((sampleLaw κ.K b D.PH).map (ell D)).prod ν) C' = ENNReal.ofReal rt * pubSetSize (dblPair D).easy ν C := by
    rw [w1, ← lintegral_const_mul _ mW, hC']
    exact lintegral_congr fun q => volume_scale rt_pos hm {t : ℝ | (glue D (ell D q.1, q.2), t) ∈ C}
  rw [w2] at key
  have k2 := mul_le_mul_right key (ENNReal.ofReal √2)
  have k3 : ENNReal.ofReal √2 * (ENNReal.ofReal rt * pubSetSize (dblPair D).easy ν C) = pubSetSize (dblPair D).easy ν C := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2), hm, ENNReal.ofReal_one, one_mul]
  rw [k3, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)] at k2
  refine le_trans (le_of_eq ?_) k2
  congr 1
  have e1 : (dblPair D).easy.diff.Dn (dblPair D).PE = 2 * D.dE := Dn_diff D D.PE D.PH
  have e2 : (dblPair D).easy.n = D.easy.n := rfl
  rw [e1, e2, mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end
end PubRecord
