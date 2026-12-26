import PolyPrice.TrainLower
/-! # The loss tables on the hard and the easy population almost agree -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train
universe v

lemma gaussTarget_fst {X : Type*} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q] {g : X → ℝ} (hg : Measurable g)
    (v : ℝ≥0) : (gaussTarget Q g v).map Prod.fst = Q := by
  unfold gaussTarget
  rw [Measure.map_map measurable_fst (by fun_prop)]
  exact measurePreserving_fst.map_eq

section
variable {K m r d b : ℕ}

lemma tables_close (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) (H tau lam kap kE' : ℝ) {T : ℕ} (hT : stp r ≤ T)
    {Q : Measure (Pt K b → ℝ)} [IsProbabilityMeasure Q] {v : ℝ≥0} {e : ℝ}
    (tvE : TVLe ((flM K b m r d).map (tab false tau lam kE')) Q e)
    (tvH : TVLe ((flM K b m r d).map fun f => (tab true tau lam kap f, tgt lam kap f)) (gaussTarget Q mn v) e) :
    TVLe ((sampleLaw K b (popP true kap m r d)).map fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅)
      ((sampleLaw K b (popP false kE' m r d)).map fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅) (e + e) := by
  have mgn : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
  have mt := measurable_tabP (K := K) (m := m) (r := r) (d := d) (b := b)
  have h1 := tvH.map measurable_fst
  rw [gaussTarget_fst Q mgn v, Measure.map_map measurable_fst ((mt true tau lam kap).prodMk (measurable_tgtP lam kap))] at h1
  have h2 := (h1.trans tvE.symm).map (measurable_sqv H)
  have e1 : ∀ (hd : Bool) (k : ℝ), (sampleLaw K b (popP hd k m r d)).map (fun x p => ((specP H tau lam m r d K b).toCV T).loss x p ∅)
      = ((flM K b m r d).map (tab hd tau lam k)).map fun e p => sq H (e p) := fun hd k => by
    rw [← (mp_smp (K := K) (b := b) (m := m) (r := r) (d := d) hd k).map_eq,
      Measure.map_map (measurable_tblx _) (measurable_smp hd k), Measure.map_map (measurable_sqv H) (mt hd tau lam k)]
    exact congrArg (fun g => Measure.map g _) (funext fun f => funext fun p => loss_eq hr hcw H tau lam hd k hT f p)
  rw [e1, e1]
  exact h2

end

end PubRecord
