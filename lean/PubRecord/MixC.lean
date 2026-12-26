import PubRecord.MixPath
import PolyPrice.PathLower
/-! # Loss columns that are independent noise become part of the seed -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train
universe v

section
variable {K m r d m' r' d' b T : ℕ}

lemma mp_unz2 {𝒰 : Type*} [MeasurableSpace 𝒰] (P₁ : Measure (Zp m r d)) (P₂ : Measure (Zp m' r' d')) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : ((Pt K b → Zc m r d T) × (Pt K b → Zc m' r' d' T)) × 𝒰 =>
        (((fun p => (q.1.1 p).1, fun p => (q.1.2 p).1) : (Pt K b → Zp m r d) × (Pt K b → Zp m' r' d')),
          ((fun p => (q.1.1 p).2, fun p => (q.1.2 p).2), q.2)))
      (((sampleLaw K b (P₁.prod (gs (Fin T)))).prod (sampleLaw K b (P₂.prod (gs (Fin T))))).prod ν)
      (((sampleLaw K b P₁).prod (sampleLaw K b P₂)).prod
        (((Measure.pi fun _ : Pt K b => gs (Fin T)).prod (Measure.pi fun _ : Pt K b => gs (Fin T))).prod ν)) := by
  have h1 := (mp_unzip (ι := Pt K b) P₁ (gs (Fin T))).prod (mp_unzip (ι := Pt K b) P₂ (gs (Fin T)))
  have h2 := mp_comm4 (Measure.pi fun _ : Pt K b => P₁) (Measure.pi fun _ : Pt K b => gs (Fin T)) (Measure.pi fun _ : Pt K b => P₂)
    (Measure.pi fun _ : Pt K b => gs (Fin T))
  have h3 := (h2.comp h1).prod (MeasurePreserving.id ν)
  have h4 := measurePreserving_prodAssoc ((Measure.pi fun _ : Pt K b => P₁).prod (Measure.pi fun _ : Pt K b => P₂))
    ((Measure.pi fun _ : Pt K b => gs (Fin T)).prod (Measure.pi fun _ : Pt K b => gs (Fin T))) ν
  exact h4.comp h3

/-- Assembles the whole path from the last loss table and the noise. -/
noncomputable def asm1 (H : ℝ) (q : (Pt K b → ℝ) × (Pt K b → Fin T → ℝ)) : Fin (T + 1) → Pt K b → ℝ :=
  (asm (𝒰 := Unit) H (q.1, (q.2, ()))).1

lemma measurable_asm1 (H : ℝ) : Measurable (asm1 H : (Pt K b → ℝ) × (Pt K b → Fin T → ℝ) → _) :=
  measurable_fst.comp ((measurable_asm (𝒰 := Unit) H).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))

lemma path_asm1 (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (x : Pt K b → Zc m r d T) :
    (fun (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss x p ∅)
      = asm1 H ((fun p => ((specP H tau lam m r d K b).toCV T).loss (fun p => (x p).1) p ∅), fun p => (x p).2) :=
  congrArg Prod.fst (path_eq (𝒰 := Unit) hK hb H tau lam x ())

set_option maxHeartbeats 1600000 in
theorem pair_of_table (hK : 2 ≤ K) (hb : 1 ≤ b) {H tau lam kE' H' tau' lam' x w thr L : ℝ}
    (h : ∀ (𝒱 : Type v) [MeasurableSpace 𝒱] (ν : Measure 𝒱) [IsProbabilityMeasure ν] (C : Set ((((Pt K b → ℝ) × (Pt K b → ℝ)) × 𝒱) × ℝ)),
      MeasurableSet C →
      thr ≤ (((sampleLaw K b (popP true (1 / 2) m r d)).prod (sampleLaw K b (popP true (1 / 2) m' r' d'))).prod ν).real
        {q | (((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1.1 p ∅, fun p => ((specP H' tau' lam' m' r' d' K b).toCV T).loss q.1.2 p ∅), q.2),
          x * ((specP H tau lam m r d K b).toCV T).Rbar (popP true (1 / 2) m r d) q.1.1
            + w * ((specP H' tau' lam' m' r' d' K b).toCV T).Rbar (popP true (1 / 2) m' r' d') q.1.2) ∈ C} →
      ENNReal.ofReal L ≤ ∫⁻ q, volume {s : ℝ | (((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1.1 p ∅,
            fun p => ((specP H' tau' lam' m' r' d' K b).toCV T).loss q.1.2 p ∅), q.2), s) ∈ C}
          ∂((sampleLaw K b (popP false kE' m r d)).prod (sampleLaw K b (popP true (1 / 2) m' r' d'))).prod ν)
    (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (C : Set ((((Fin (T + 1) → Pt K b → ℝ) × (Fin (T + 1) → Pt K b → ℝ)) × 𝒰) × ℝ)) (hC : MeasurableSet C)
    (hc : thr ≤ (((sampleLaw K b (popC true (1 / 2) m r d T)).prod (sampleLaw K b (popC true (1 / 2) m' r' d' T))).prod ν).real
      {q | (((fun (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss q.1.1 p ∅,
          fun (t : Fin (T + 1)) p => ((specC H' tau' lam' m' r' d' K b T).toCV t).loss q.1.2 p ∅), q.2),
        x * ((specC H tau lam m r d K b T).toCV T).Rbar (popC true (1 / 2) m r d T) q.1.1
          + w * ((specC H' tau' lam' m' r' d' K b T).toCV T).Rbar (popC true (1 / 2) m' r' d' T) q.1.2) ∈ C}) :
    ENNReal.ofReal L ≤ ∫⁻ q, volume {s : ℝ | (((fun (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss q.1.1 p ∅,
          fun (t : Fin (T + 1)) p => ((specC H' tau' lam' m' r' d' K b T).toCV t).loss q.1.2 p ∅), q.2), s) ∈ C}
        ∂((sampleLaw K b (popC false kE' m r d T)).prod (sampleLaw K b (popC true (1 / 2) m' r' d' T))).prod ν := by
  obtain ⟨G, hG⟩ : ∃ G : ((Pt K b → ℝ) × (Pt K b → ℝ)) × (((Pt K b → Fin T → ℝ) × (Pt K b → Fin T → ℝ)) × 𝒰) →
      ((Fin (T + 1) → Pt K b → ℝ) × (Fin (T + 1) → Pt K b → ℝ)) × 𝒰,
    G = fun q => ((asm1 H (q.1.1, q.2.1.1), asm1 H' (q.1.2, q.2.1.2)), q.2.2) := ⟨_, rfl⟩
  have m1 := measurable_asm1 (K := K) (b := b) (T := T) H
  have m2 := measurable_asm1 (K := K) (b := b) (T := T) H'
  have mG : Measurable G := by
    rw [hG]
    exact ((m1.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd)))).prodMk
      (m2.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd))))).prodMk
      (measurable_snd.comp measurable_snd)
  have mC' : MeasurableSet {q : (((Pt K b → ℝ) × (Pt K b → ℝ)) × (((Pt K b → Fin T → ℝ) × (Pt K b → Fin T → ℝ)) × 𝒰)) × ℝ | (G q.1, q.2) ∈ C} :=
    ((mG.comp measurable_fst).prodMk measurable_snd) hC
  have mL : Measurable fun q : ((Pt K b → Zp m r d) × (Pt K b → Zp m' r' d')) × (((Pt K b → Fin T → ℝ) × (Pt K b → Fin T → ℝ)) × 𝒰) =>
      (((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1.1 p ∅, fun p => ((specP H' tau' lam' m' r' d' K b).toCV T).loss q.1.2 p ∅)
        : (Pt K b → ℝ) × (Pt K b → ℝ)), q.2) :=
    (((measurable_tblx ((specP H tau lam m r d K b).toCV T)).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_tblx ((specP H' tau' lam' m' r' d' K b).toCV T)).comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  have mR : Measurable fun q : ((Pt K b → Zp m r d) × (Pt K b → Zp m' r' d')) × (((Pt K b → Fin T → ℝ) × (Pt K b → Fin T → ℝ)) × 𝒰) =>
      x * ((specP H tau lam m r d K b).toCV T).Rbar (popP true (1 / 2) m r d) q.1.1
        + w * ((specP H' tau' lam' m' r' d' K b).toCV T).Rbar (popP true (1 / 2) m' r' d') q.1.2 :=
    (((measurable_Rbarx ((specP H tau lam m r d K b).toCV T) (popP true (1 / 2) m r d)).comp (measurable_fst.comp measurable_fst)).const_mul x).add
      (((measurable_Rbarx ((specP H' tau' lam' m' r' d' K b).toCV T) (popP true (1 / 2) m' r' d')).comp (measurable_snd.comp measurable_fst)).const_mul w)
  have pH := mp_unz2 (K := K) (b := b) (T := T) (popP true (1 / 2) m r d) (popP true (1 / 2) m' r' d') ν
  have pE := mp_unz2 (K := K) (b := b) (T := T) (popP false kE' m r d) (popP true (1 / 2) m' r' d') ν
  have mS := (mL.prodMk mR) mC'
  have e1 : ∀ (q : ((Pt K b → Zc m r d T) × (Pt K b → Zc m' r' d' T)) × 𝒰),
      (((fun (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss q.1.1 p ∅,
          fun (t : Fin (T + 1)) p => ((specC H' tau' lam' m' r' d' K b T).toCV t).loss q.1.2 p ∅)
            : (Fin (T + 1) → Pt K b → ℝ) × (Fin (T + 1) → Pt K b → ℝ)), q.2)
        = G ((fun p => ((specP H tau lam m r d K b).toCV T).loss (fun p => (q.1.1 p).1) p ∅,
            fun p => ((specP H' tau' lam' m' r' d' K b).toCV T).loss (fun p => (q.1.2 p).1) p ∅), ((fun p => (q.1.1 p).2, fun p => (q.1.2 p).2), q.2)) := by
    intro q
    rw [hG, path_asm1 hK hb H tau lam q.1.1, path_asm1 hK hb H' tau' lam' q.1.2]
  have c1 := pH.measureReal_preimage mS.nullMeasurableSet
  refine (h _ (((Measure.pi fun _ : Pt K b => gs (Fin T)).prod (Measure.pi fun _ : Pt K b => gs (Fin T))).prod ν) _ mC'
    (hc.trans_eq (Eq.trans ?_ c1))).trans (le_of_eq ?_)
  · refine congrArg (Measure.real _) (Set.ext fun q => ?_)
    have e3 := Rbar_C (K := K) (b := b) (T := T) hK hb H tau lam true (1 / 2) q.1.1
    have e4 := Rbar_C (K := K) (b := b) (T := T) hK hb H' tau' lam' true (1 / 2) q.1.2
    simp only [Set.mem_ofPred_eq]
    rw [e1 q, e3, e4]
    rfl
  · have mW : Measurable fun q : ((Pt K b → Zp m r d) × (Pt K b → Zp m' r' d')) × (((Pt K b → Fin T → ℝ) × (Pt K b → Fin T → ℝ)) × 𝒰) =>
        volume {s : ℝ | ((((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1.1 p ∅, fun p => ((specP H' tau' lam' m' r' d' K b).toCV T).loss q.1.2 p ∅)
          : (Pt K b → ℝ) × (Pt K b → ℝ)), q.2), s) ∈ {q : (((Pt K b → ℝ) × (Pt K b → ℝ)) × (((Pt K b → Fin T → ℝ) × (Pt K b → Fin T → ℝ)) × 𝒰)) × ℝ | (G q.1, q.2) ∈ C}} :=
      (measurable_measure_prodMk_left mC').comp mL
    refine (pE.lintegral_comp mW).symm.trans (lintegral_congr fun q => ?_)
    rw [e1 q]
    rfl

end

end PubRecord
