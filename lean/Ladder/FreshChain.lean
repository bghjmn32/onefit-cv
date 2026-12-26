import Ladder.FreshNet
import PolyPrice.PathLower
/-! # The same statement when the loss tables of all training steps are kept

`fresh_chain`: `fresh_near` for the class whose data points carry the noise that fills the loss tables of the earlier steps. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000

namespace Ladder.Fresh
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {K b m r d q T : ℕ}

lemma fresh_chain (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam : ℝ) (hd : Bool) (kap : ℝ) {R : Measure (Fin K → Fin q → ℝ)} [IsProbabilityMeasure R] {e : ℝ}
    (h : TVLe (((CVNet.sampleLaw K b (popP hd kap m r d)).prod (Measure.pi fun _ : Fin q => popP hd kap m r d)).map
          fun s => (s.1, fun k j => ((specP H tau lam m r d K b).toCV T).φ s.1 k ∅ (s.2 j)))
        ((CVNet.sampleLaw K b (popP hd kap m r d)).prod R) e) :
    TVLe (((CVNet.sampleLaw K b (popC hd kap m r d T)).prod (Measure.pi fun _ : Fin q => popC hd kap m r d T)).map
          fun s => (s.1, fun k j => ((specC H tau lam m r d K b T).toCV T).φ s.1 k ∅ (s.2 j)))
        ((CVNet.sampleLaw K b (popC hd kap m r d T)).prod R) e := by
  obtain ⟨A, hA⟩ : ∃ A, A = (specP H tau lam m r d K b).toCV T := ⟨_, rfl⟩
  rw [← hA] at h
  have mA : Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Zp m r d) => (s.1, fun k j => A.φ s.1 k ∅ (s.2 j)) := by
    refine measurable_fst.prodMk (Measurable.of_eval fun k => Measurable.of_eval fun j => ?_)
    have h1 : Measurable fun s : (Pt K b → Zp m r d) × (Fin q → Zp m r d) => (s.1, s.2 j) := by fun_prop
    exact (A.meas k ∅).comp h1
  have pA : IsProbabilityMeasure (((CVNet.sampleLaw K b (popP hd kap m r d)).prod (Measure.pi fun _ : Fin q => popP hd kap m r d)).map
      fun s => (s.1, fun k j => A.φ s.1 k ∅ (s.2 j))) := (Measure.isProbabilityMeasure_map_iff mA.aemeasurable).2 inferInstance
  -- put the noise of the earlier steps back
  obtain ⟨J, hJ⟩ : ∃ J : ((Pt K b → Zp m r d) × (Fin K → Fin q → ℝ)) × (Pt K b → Fin T → ℝ) → (Pt K b → Zc m r d T) × (Fin K → Fin q → ℝ),
      J = fun s => (fun p => (s.1.1 p, s.2 p), s.1.2) := ⟨_, rfl⟩
  have mJ : Measurable J := by
    rw [hJ]
    exact (Measurable.of_eval fun p => ((measurable_pi_apply p).comp (measurable_fst.comp measurable_fst)).prodMk ((measurable_pi_apply p).comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have key := (h.prod_right (Measure.pi fun _ : Pt K b => gs (Fin T))).map mJ
  -- the reference side
  have zp := mp_zip (S := Pt K b) (popP hd kap m r d) (gs (Fin T))
  have eR : (((CVNet.sampleLaw K b (popP hd kap m r d)).prod R).prod (Measure.pi fun _ : Pt K b => gs (Fin T))).map J
      = (CVNet.sampleLaw K b (popC hd kap m r d T)).prod R := by
    have r1 := (zp.prod (MeasurePreserving.id R)).comp ((measurePreserving_prodAssoc (CVNet.sampleLaw K b (popP hd kap m r d))
      (Measure.pi fun _ : Pt K b => gs (Fin T)) R).symm.comp (((MeasurePreserving.id (CVNet.sampleLaw K b (popP hd kap m r d))).prod
        (Measure.measurePreserving_swap (μ := R) (ν := Measure.pi fun _ : Pt K b => gs (Fin T)))).comp (measurePreserving_prodAssoc _ _ _)))
    rw [hJ]
    exact r1.map_eq
  -- the actual side
  have eL : ((((CVNet.sampleLaw K b (popP hd kap m r d)).prod (Measure.pi fun _ : Fin q => popP hd kap m r d)).map
        fun s => (s.1, fun k j => A.φ s.1 k ∅ (s.2 j))).prod (Measure.pi fun _ : Pt K b => gs (Fin T))).map J
      = ((CVNet.sampleLaw K b (popC hd kap m r d T)).prod (Measure.pi fun _ : Fin q => popC hd kap m r d T)).map
          fun s => (s.1, fun k j => ((specC H tau lam m r d K b T).toCV T).φ s.1 k ∅ (s.2 j)) := by
    have fs : MeasurePreserving (fun (z : Fin q → Zc m r d T) j => (z j).1) (Measure.pi fun _ : Fin q => popC hd kap m r d T)
        (Measure.pi fun _ : Fin q => popP hd kap m r d) := measurePreserving_pi _ _ fun _ => mp_fstC hd kap
    have un := mp_unzC (𝒰 := Fin q → Zc m r d T) (K := K) (b := b) (m := m) (r := r) (d := d) (T := T) hd kap (Measure.pi fun _ : Fin q => popC hd kap m r d T)
    have fs2 : MeasurePreserving (fun z : (Pt K b → Fin T → ℝ) × (Fin q → Zc m r d T) => ((fun j => (z.2 j).1), z.1))
        ((Measure.pi fun _ : Pt K b => gs (Fin T)).prod (Measure.pi fun _ : Fin q => popC hd kap m r d T))
        ((Measure.pi fun _ : Fin q => popP hd kap m r d).prod (Measure.pi fun _ : Pt K b => gs (Fin T))) :=
      (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Pt K b => gs (Fin T)) (ν := Measure.pi fun _ : Fin q => popP hd kap m r d)).comp
        ((MeasurePreserving.id (Measure.pi fun _ : Pt K b => gs (Fin T))).prod fs)
    have r2 := (measurePreserving_prodAssoc (CVNet.sampleLaw K b (popP hd kap m r d)) (Measure.pi fun _ : Fin q => popP hd kap m r d)
      (Measure.pi fun _ : Pt K b => gs (Fin T))).symm.comp (((MeasurePreserving.id (CVNet.sampleLaw K b (popP hd kap m r d))).prod fs2).comp un)
    have e1 : ((((CVNet.sampleLaw K b (popP hd kap m r d)).prod (Measure.pi fun _ : Fin q => popP hd kap m r d)).map
        fun s => (s.1, fun k j => A.φ s.1 k ∅ (s.2 j))).prod (Measure.pi fun _ : Pt K b => gs (Fin T)))
        = (((CVNet.sampleLaw K b (popP hd kap m r d)).prod (Measure.pi fun _ : Fin q => popP hd kap m r d)).prod (Measure.pi fun _ : Pt K b => gs (Fin T))).map
          (Prod.map (fun s => (s.1, fun k j => A.φ s.1 k ∅ (s.2 j))) id) := by
      rw [← Measure.map_prod_map _ _ mA measurable_id, Measure.map_id]
    rw [e1, Measure.map_map mJ (mA.prodMap measurable_id), ← r2.map_eq, Measure.map_map (mJ.comp (mA.prodMap measurable_id)) r2.measurable]
    congr 1
    funext s
    rw [hJ]
    refine Prod.ext rfl (funext fun k => funext fun j => ?_)
    have h2 := phiC_last hK hb H tau lam s.1 k (s.2 j)
    rw [← hA] at h2
    exact h2.symm
  rw [eR, eL] at key
  exact key

end
end Ladder.Fresh
