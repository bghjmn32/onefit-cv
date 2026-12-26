import PubRecord.MixGen
/-! # Lower bound after mixing in a flat block: the loss table -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {K b m r d d' T : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]

theorem mix_table (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) (hcw : cw K b d = (Lr K b)⁻¹) (hcw' : cw K b d' = (Lr K b)⁻¹)
    (hstp : stp r ≤ T) (hT : 1 ≤ T) {H H' tau lam kE' tau' x w : ℝ} (ht' : 0 < tau')
    {Q : Measure (Pt K b → ℝ)} [IsProbabilityMeasure Q] {V : ℝ} (hV : 0 < V) {e : ℝ}
    (tvE : TVLe ((flM K b m r d).map (tab false tau lam kE')) Q e)
    (tvH : TVLe ((flM K b m r d).map fun f => (tab true tau lam (1 / 2) f, tgt lam (1 / 2) f)) (gaussTarget Q mn (Real.toNNReal V)) e)
    (hx : 0 < x) {δa δb : ℝ} (hδa : 0 ≤ δa) (hδb : 0 ≤ δb) (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (mvA : ∀ C : Set (((Pt K b → ℝ) × (𝒰 × Fl K b 0 1 d')) × ℝ), MeasurableSet C →
      ((flM K b m r d).prod (ν.prod (flM K b 0 1 d'))) {q | ((tab true tau lam (1 / 2) q.1, q.2),
          ((specP H tau lam m r d K b).toCV T).Rbar (popP true (1 / 2) m r d) (smp true (1 / 2) q.1)) ∈ C}
        ≤ ((flM K b m r d).prod (ν.prod (flM K b 0 1 d'))) {q | ((tab true tau lam (1 / 2) q.1, q.2), tgt lam (1 / 2) q.1) ∈ C}
          + ENNReal.ofReal δa)
    (mvB : ∀ C : Set (((Pt K b → ℝ) × (𝒰 × Fl K b m r d)) × ℝ), MeasurableSet C →
      ((flM K b 0 1 d').prod (ν.prod (flM K b m r d))) {q | ((tab true tau' (-2 * tau') (1 / 2) q.1, q.2),
          ((specP H' tau' (-2 * tau') 0 1 d' K b).toCV T).Rbar (popP true (1 / 2) 0 1 d') (smp true (1 / 2) q.1)) ∈ C}
        ≤ ((flM K b 0 1 d').prod (ν.prod (flM K b m r d))) {q | ((tab true tau' (-2 * tau') (1 / 2) q.1, q.2), tgt (-2 * tau') (1 / 2) q.1) ∈ C}
          + ENNReal.ofReal δb)
    {α : ℝ} {C : Set ((((Pt K b → ℝ) × (Pt K b → ℝ)) × 𝒰) × ℝ)} (hC : MeasurableSet C)
    (hcov : 1 - α ≤ (((sampleLaw K b (popP true (1 / 2) m r d)).prod (sampleLaw K b (popP true (1 / 2) 0 1 d'))).prod ν).real
      {q | (((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1.1 p ∅, fun p => ((specP H' tau' (-2 * tau') 0 1 d' K b).toCV T).loss q.1.2 p ∅), q.2),
        x * ((specP H tau lam m r d K b).toCV T).Rbar (popP true (1 / 2) m r d) q.1.1
          + w * ((specP H' tau' (-2 * tau') 0 1 d' K b).toCV T).Rbar (popP true (1 / 2) 0 1 d') q.1.2) ∈ C}) :
    ENNReal.ofReal (2 * √(x ^ 2 * V + w ^ 2 * (tau' ^ 2 / ((K : ℝ) * b))) * zq ((α + (δa + δb) + e + e) / 2))
      ≤ ∫⁻ q, volume {s : ℝ | (((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1.1 p ∅,
            fun p => ((specP H' tau' (-2 * tau') 0 1 d' K b).toCV T).loss q.1.2 p ∅), q.2), s) ∈ C}
          ∂((sampleLaw K b (popP false kE' m r d)).prod (sampleLaw K b (popP true (1 / 2) 0 1 d'))).prod ν := by
  have hn := nr_pos hK hb
  have hs1 : stp 1 ≤ T := by have : stp 1 = 1 := rfl
                             omega
  have mgn : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
  have mtH := measurable_tabP (K := K) (b := b) (m := m) (r := r) (d := d) true tau lam (1 / 2)
  have mtE := measurable_tabP (K := K) (b := b) (m := m) (r := r) (d := d) false tau lam kE'
  have mgH := measurable_tgtP (K := K) (b := b) (m := m) (r := r) (d := d) lam (1 / 2)
  have mtF := measurable_tabP (K := K) (b := b) (m := 0) (r := 1) (d := d') true tau' (-2 * tau') (1 / 2)
  have mgF := measurable_tgtP (K := K) (b := b) (m := 0) (r := 1) (d := d') (-2 * tau') (1 / 2)
  obtain ⟨QF, hQF⟩ : ∃ QF, QF = (flM K b 0 1 d').map (tab true tau' (-2 * tau') (1 / 2)) := ⟨_, rfl⟩
  have pQF : IsProbabilityMeasure QF := by rw [hQF]; exact (Measure.isProbabilityMeasure_map_iff mtF.aemeasurable).2 inferInstance
  have hlin := lin_law (r := 1) (d := d') hK hb true ht'
  rw [← hQF] at hlin
  have vF : 0 < tau' ^ 2 / ((K : ℝ) * b) := by positivity
  have pH := (mp_smp (K := K) (b := b) (m := m) (r := r) (d := d) true (1 / 2)).prod
    (mp_smp (K := K) (b := b) (m := 0) (r := 1) (d := d') true (1 / 2))
  have pE := (mp_smp (K := K) (b := b) (m := m) (r := r) (d := d) false kE').prod
    (mp_smp (K := K) (b := b) (m := 0) (r := 1) (d := d') true (1 / 2))
  have mL : Measurable fun q : (Pt K b → Zp m r d) × (Pt K b → Zp 0 1 d') =>
      ((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1 p ∅), fun p => ((specP H' tau' (-2 * tau') 0 1 d' K b).toCV T).loss q.2 p ∅) :=
    ((measurable_tblx _).comp measurable_fst).prodMk ((measurable_tblx _).comp measurable_snd)
  have mRa := measurable_Rbarx ((specP H tau lam m r d K b).toCV T) (popP true (1 / 2) m r d)
  have mRb := measurable_Rbarx ((specP H' tau' (-2 * tau') 0 1 d' K b).toCV T) (popP true (1 / 2) 0 1 d')
  have mR : Measurable fun q : (Pt K b → Zp m r d) × (Pt K b → Zp 0 1 d') =>
      x * ((specP H tau lam m r d K b).toCV T).Rbar (popP true (1 / 2) m r d) q.1
        + w * ((specP H' tau' (-2 * tau') 0 1 d' K b).toCV T).Rbar (popP true (1 / 2) 0 1 d') q.2 :=
    ((mRa.comp measurable_fst).const_mul x).add ((mRb.comp measurable_snd).const_mul w)
  have mS : Measurable fun t : (Pt K b → ℝ) × (Pt K b → ℝ) => ((fun p => sq H (t.1 p)), fun p => sq H' (t.2 p)) :=
    ((measurable_sqv H).comp measurable_fst).prodMk ((measurable_sqv H').comp measurable_snd)
  have mG : Measurable fun t : (Pt K b → ℝ) × (Pt K b → ℝ) => x * mn t.1 + w * mn t.2 := by fun_prop
  have hV0 : 0 < x ^ 2 * V + w ^ 2 * (tau' ^ 2 / ((K : ℝ) * b)) := by positivity
  have tE : TVLe (((flM K b m r d).prod (flM K b 0 1 d')).map fun f => (tab false tau lam kE' f.1, tab true tau' (-2 * tau') (1 / 2) f.2))
      (Q.prod QF) e := by
    have pE' : IsProbabilityMeasure ((flM K b m r d).map (tab false tau lam kE')) := (Measure.isProbabilityMeasure_map_iff mtE.aemeasurable).2 inferInstance
    have h := tvE.prod_right QF
    rw [hQF, Measure.map_prod_map _ _ mtE mtF] at h
    rw [hQF]; exact h
  have tH : TVLe (((flM K b m r d).prod (flM K b 0 1 d')).map fun f =>
        ((tab true tau lam (1 / 2) f.1, tab true tau' (-2 * tau') (1 / 2) f.2), x * tgt lam (1 / 2) f.1 + w * tgt (-2 * tau') (1 / 2) f.2))
      (gaussTarget (Q.prod QF) (fun t => x * mn t.1 + w * mn t.2) (Real.toNNReal (x ^ 2 * V + w ^ 2 * (tau' ^ 2 / ((K : ℝ) * b))))) e := by
    have q1 : IsProbabilityMeasure ((flM K b m r d).map fun f => (tab true tau lam (1 / 2) f, tgt lam (1 / 2) f)) :=
      (Measure.isProbabilityMeasure_map_iff (mtH.prodMk mgH).aemeasurable).2 inferInstance
    have q2 : IsProbabilityMeasure (gaussTarget Q mn (Real.toNNReal V)) := isProbabilityMeasure_gaussTarget Q mgn _
    have q3 : IsProbabilityMeasure (gaussTarget QF mn (Real.toNNReal (tau' ^ 2 / ((K : ℝ) * b)))) := isProbabilityMeasure_gaussTarget QF mgn _
    have mF : Measurable fun q : ((Pt K b → ℝ) × ℝ) × ((Pt K b → ℝ) × ℝ) => ((q.1.1, q.2.1), x * q.1.2 + w * q.2.2) := by fun_prop
    have h := (tvH.prod_right (gaussTarget QF mn (Real.toNNReal (tau' ^ 2 / ((K : ℝ) * b))))).map mF
    rw [gaussTarget_mix Q QF mgn mgn, Real.coe_toNNReal _ hV.le, Real.coe_toNNReal _ vF.le, ← hlin,
      Measure.map_prod_map _ _ (mtH.prodMk mgH) (mtF.prodMk mgF), Measure.map_map mF ((mtH.prodMk mgH).prodMap (mtF.prodMk mgF))] at h
    exact h
  have hmove := two_move (μa := flM K b m r d) (μb := flM K b 0 1 d') ν (x := x) (w := w) mtH mtF
    (mRa.comp (measurable_smp true (1 / 2))) mgH (mRb.comp (measurable_smp true (1 / 2))) mgF hδa hδb mvA mvB
    (C := {q | (((fun p => sq H (q.1.1.1 p), fun p => sq H' (q.1.1.2 p)), q.1.2), q.2) ∈ C})
    ((((mS.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd) hC)
  have key := lower_move pH pE mL mL mR
    (tH := fun f => (tab true tau lam (1 / 2) f.1, tab true tau' (-2 * tau') (1 / 2) f.2))
    (tE := fun f => (tab false tau lam kE' f.1, tab true tau' (-2 * tau') (1 / 2) f.2))
    (g := fun f => x * tgt lam (1 / 2) f.1 + w * tgt (-2 * tau') (1 / 2) f.2)
    ((mtH.comp measurable_fst).prodMk (mtF.comp measurable_snd)) ((mtE.comp measurable_fst).prodMk (mtF.comp measurable_snd))
    (((mgH.comp measurable_fst).const_mul x).add ((mgF.comp measurable_snd).const_mul w)) mS
    (fun f => Prod.ext (funext fun p => loss_eq hr hcw H tau lam true (1 / 2) hstp f.1 p)
      (funext fun p => loss_eq (le_refl 1) hcw' H' tau' (-2 * tau') true (1 / 2) hs1 f.2 p))
    (fun f => Prod.ext (funext fun p => loss_eq hr hcw H tau lam false kE' hstp f.1 p)
      (funext fun p => loss_eq (le_refl 1) hcw' H' tau' (-2 * tau') true (1 / 2) hs1 f.2 p))
    mG (Real.toNNReal_pos.2 hV0).ne' tE tH ν (δ := δa + δb) (by positivity) hC hmove hcov
  rw [Real.coe_toNNReal _ hV0.le] at key
  exact key

end

end PubRecord
