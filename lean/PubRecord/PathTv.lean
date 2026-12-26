import PubRecord.Close
import PubRecord.Tv
import PolyPrice.PathLower
/-! # Total variation for the whole path of losses -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {K m r d b T : ℕ}

lemma path_law (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) :
    (sampleLaw K b (popC hd kap m r d T)).map (fun x (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss x p ∅)
      = ((((sampleLaw K b (popP hd kap m r d)).map fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅).prod
          (Measure.pi fun _ : Pt K b => gs (Fin T))).map
        fun q : (Pt K b → ℝ) × (Pt K b → Fin T → ℝ) => (asm H (q.1, (q.2, ()))).1) := by
  have mt := measurable_tblx (K := K) (b := b) ((specP H tau lam m r d K b).toCV T)
  have mz := mp_unzip (ι := Pt K b) (popP hd kap m r d) (gs (Fin T))
  have mF : Measurable fun q : (Pt K b → ℝ) × (Pt K b → Fin T → ℝ) => (asm (𝒰 := Unit) H (q.1, (q.2, ()))).1 :=
    measurable_fst.comp ((measurable_asm (𝒰 := Unit) H).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hp : IsProbabilityMeasure ((sampleLaw K b (popP hd kap m r d)).map fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅) :=
    (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).2 inferInstance
  have m1 : MeasurePreserving (Prod.map (fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅) id)
      ((sampleLaw K b (popP hd kap m r d)).prod (Measure.pi fun _ : Pt K b => gs (Fin T))) _ :=
    (⟨mt, rfl⟩ : MeasurePreserving _ (sampleLaw K b (popP hd kap m r d)) _).prod (MeasurePreserving.id _)
  rw [← m1.map_eq, Measure.map_map mF m1.measurable]
  have m2 : (sampleLaw K b (popP hd kap m r d)).prod (Measure.pi fun _ : Pt K b => gs (Fin T))
      = (sampleLaw K b (popC hd kap m r d T)).map fun G => ((fun i => (G i).1), fun i => (G i).2) := mz.map_eq.symm
  rw [m2, Measure.map_map (mF.comp m1.measurable) mz.measurable]
  refine congrArg (fun g => Measure.map g _) (funext fun x => ?_)
  exact congrArg Prod.fst (path_eq (𝒰 := Unit) hK hb H tau lam x ())

end

theorem path_tv {K : ℕ} (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) {κE : ℝ} (hκ : κE ^ 2 ≤ 1) (T m r : ℕ) {b : ℕ} (hb : 2 ≤ b)
    {e : ℝ} (h : TVLe ((duoP hK hH tau lam hκ T m r hb).hard.law.map (tbl (duoP hK hH tau lam hκ T m r hb).hard))
      ((duoP hK hH tau lam hκ T m r hb).easy.law.map (tbl (duoP hK hH tau lam hκ T m r hb).easy)) e) :
    TVLe ((duoC hK hH tau lam hκ T m r hb).hard.law.map (pathTbl (duoC hK hH tau lam hκ T m r hb).hard))
      ((duoC hK hH tau lam hκ T m r hb).easy.law.map (pathTbl (duoC hK hH tau lam hκ T m r hb).easy)) e := by
  have hb1 : 1 ≤ b := by omega
  have e1 := path_law (K := K) (m := m) (r := r) (d := (K - 1) * b) (b := b) (T := T) hK hb1 H tau lam true (1 / 2)
  have e2 := path_law (K := K) (m := m) (r := r) (d := (K - 1) * b) (b := b) (T := T) hK hb1 H tau lam false κE
  have mt := measurable_tblx (K := K) (b := b) ((specP H tau lam m r ((K - 1) * b) K b).toCV T)
  have p1 : IsProbabilityMeasure ((sampleLaw K b (popP true (1 / 2) m r ((K - 1) * b))).map
      fun x p => ((specP H tau lam m r ((K - 1) * b) K b).toCV T).loss x p ∅) :=
    (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure ((sampleLaw K b (popP false κE m r ((K - 1) * b))).map
      fun x p => ((specP H tau lam m r ((K - 1) * b) K b).toCV T).loss x p ∅) :=
    (Measure.isProbabilityMeasure_map_iff mt.aemeasurable).2 inferInstance
  have mF : Measurable fun q : (Pt K b → ℝ) × (Pt K b → Fin T → ℝ) => (asm (𝒰 := Unit) H (q.1, (q.2, ()))).1 :=
    measurable_fst.comp ((measurable_asm (𝒰 := Unit) H).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have h' : TVLe ((sampleLaw K b (popP true (1 / 2) m r ((K - 1) * b))).map
      fun x p => ((specP H tau lam m r ((K - 1) * b) K b).toCV T).loss x p ∅)
      ((sampleLaw K b (popP false κE m r ((K - 1) * b))).map
      fun x p => ((specP H tau lam m r ((K - 1) * b) K b).toCV T).loss x p ∅) e := h
  have key := (tv_prod_left (Measure.pi fun _ : Pt K b => gs (Fin T)) h').map mF
  rw [← e1, ← e2] at key
  exact key

end PubRecord
