import BB.Sharp
/-! # Affine changes of the evaluation loss -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BB

section Aff
variable {N : ℕ} {Y O : Type*} [MeasurableSpace Y] [MeasurableSpace O] {K b : ℕ}
  {ev ev' : O → Y → ℝ} {A : BBRule (Fin N) Y O} {P : Measure (Fin N × Y)} {a c : ℝ}

/-- The two evaluation losses differ by an affine map almost everywhere on the population. -/
def AffOn (ev ev' : O → Y → ℝ) (A : BBRule (Fin N) Y O) (P : Measure (Fin N × Y)) (a c : ℝ) : Prop :=
  ∀ᵐ z ∂P, ∀ S : Multiset (Fin N × Y), ev' (A S z.1) z.2 = a * ev (A S z.1) z.2 + c

lemma foldRisk_aff (h : AffOn ev ev' A P a c) (hR : Regular K b ev A P) (d : Pt K b → Fin N × Y) (k : Fin K) :
    foldRisk (lossOf A ev') P d k = a * foldRisk (lossOf A ev) P d k + c := by
  have := hR.prob
  unfold foldRisk
  have e : ∫ z, lossOf A ev' (trainSet d k) z ∂P = ∫ z, (a * lossOf A ev (trainSet d k) z + c) ∂P :=
    integral_congr_ae (h.mono fun z hz => hz _)
  rw [e, integral_add ((hR.int_loss _).const_mul a) (integrable_const c), integral_const_mul]
  simp

lemma Rbar_aff (hK : 1 ≤ K) (h : AffOn ev ev' A P a c) (hR : Regular K b ev A P)
    (d : Pt K b → Fin N × Y) :
    Rbar (lossOf A ev') P d = a * Rbar (lossOf A ev) P d + c := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  unfold Rbar
  simp only [foldRisk_aff h hR, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

omit [MeasurableSpace O] in
lemma table_aff (h : AffOn ev ev' A P a c) (hP : IsProbabilityMeasure P) :
    ∀ᵐ d ∂sampleLaw K b P, ∀ p, lossTable (lossOf A ev') d p = a * lossTable (lossOf A ev) d p + c := by
  rw [ae_all_iff]
  intro p
  have mp := measurePreserving_eval (fun _ : Pt K b => P) p
  exact (mp.quasiMeasurePreserving.ae h).mono fun d hd => hd _

lemma resid_aff (h : AffOn ev ev' A P a c) (hR : Regular K b ev A P) :
    ∀ᵐ d ∂sampleLaw K b P, ∀ p, resid (lossOf A ev') P d p = a * resid (lossOf A ev) P d p :=
  (table_aff h hR.prob).mono fun d hd p => by
    unfold resid; rw [hd p, foldRisk_aff h hR]; ring

lemma mom_aff (h : AffOn ev ev' A P a c) (hR : Regular K b ev A P) (p q : Pt K b) :
    ∫ x, resid (lossOf A ev') P x p * resid (lossOf A ev') P x q ∂sampleLaw K b P
      = a ^ 2 * ∫ x, resid (lossOf A ev) P x p * resid (lossOf A ev) P x q ∂sampleLaw K b P := by
  rw [← integral_const_mul]
  exact integral_congr_ae ((resid_aff h hR).mono fun d hd => by
    show _ = _
    simp only [hd]; ring)

lemma Dn_aff (h : AffOn ev ev' A P a c) (hR : Regular K b ev A P) :
    Dn K b (lossOf A ev') P = a ^ 2 * Dn K b (lossOf A ev) P := by
  unfold Dn
  simp only [sq (resid _ _ _ _), mom_aff h hR, ← Finset.mul_sum]
  ring

lemma Cn_aff (h : AffOn ev ev' A P a c) (hR : Regular K b ev A P) :
    Cn K b (lossOf A ev') P = a ^ 2 * Cn K b (lossOf A ev) P := by
  unfold Cn
  have e : ∀ p q : Pt K b, (if p.1 = q.1 then 0 else
      ∫ x, resid (lossOf A ev') P x p * resid (lossOf A ev') P x q ∂sampleLaw K b P)
      = a ^ 2 * (if p.1 = q.1 then 0 else
      ∫ x, resid (lossOf A ev) P x p * resid (lossOf A ev) P x q ∂sampleLaw K b P) := fun p q => by
    split_ifs
    · simp
    · exact mom_aff h hR p q
  simp only [e, ← Finset.mul_sum]
  ring

lemma Regular.aff (hK : 1 ≤ K) (h : AffOn ev ev' A P a c) (hR : Regular K b ev A P) :
    Regular K b ev' A P where
  prob := hR.prob
  unif := hR.unif
  meas_obs := hR.meas_obs
  meas_tgt := by
    have e : Rbar (K := K) (b := b) (lossOf A ev') P = fun d => a * Rbar (lossOf A ev) P d + c := by
      funext d; exact Rbar_aff hK h hR d
    rw [e]; exact (hR.meas_tgt.const_mul a).add_const c
  int_loss := fun S => by
    have := hR.prob
    exact (((hR.int_loss S).const_mul a).add (integrable_const c)).congr
      (h.mono fun z hz => (hz S).symm)
  int_mom := fun p q => ((hR.int_mom p q).const_mul (a ^ 2)).congr
    ((resid_aff h hR).mono fun d hd => by
      show _ = _
      simp only [hd]; ring)

variable {𝒰 : Type*} [MeasurableSpace 𝒰]

/-- Translation and scaling of a confidence set: `r` is in it if and only if `a·r + c` is in the
original set. -/
def affC (C : Set ((ObsSpace K b (Fin N) Y O × 𝒰) × ℝ)) (a c : ℝ) :
    Set ((ObsSpace K b (Fin N) Y O × 𝒰) × ℝ) := {q | (q.1, a * q.2 + c) ∈ C}

lemma measurableSet_affC {C : Set ((ObsSpace K b (Fin N) Y O × 𝒰) × ℝ)} (hC : MeasurableSet C) (a c : ℝ) :
    MeasurableSet (affC C a c) := by
  have h : Measurable fun q : (ObsSpace K b (Fin N) Y O × 𝒰) × ℝ => (q.1, a * q.2 + c) :=
    measurable_fst.prodMk ((measurable_snd.const_mul a).add_const c)
  exact h hC

lemma cover_aff (hK : 1 ≤ K) (h : AffOn ev ev' A P a c) (hR : Regular K b ev A P) (ν : Measure 𝒰)
    (C : Set ((ObsSpace K b (Fin N) Y O × 𝒰) × ℝ)) :
    bbCover A ev' P ν C = bbCover A ev P ν (affC C a c) := by
  unfold bbCover
  congr 1
  ext q
  simp only [mem_ofPred_eq, affC, Rbar_aff hK h hR]

omit [MeasurableSpace O] in
lemma width_aff (ha : 0 < a) (A : BBRule (Fin N) Y O) (P : Measure (Fin N × Y)) (ν : Measure 𝒰)
    (C : Set ((ObsSpace K b (Fin N) Y O × 𝒰) × ℝ)) :
    bbWidth A P ν C = ENNReal.ofReal a * bbWidth A P ν (affC C a c) := by
  unfold bbWidth
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  set T : Set ℝ := {r | ((obs A q.1, q.2), r) ∈ C} with hT
  have e : {r : ℝ | ((obs A q.1, q.2), r) ∈ affC C a c} = (fun r => a * r) ⁻¹' ((fun r => r + c) ⁻¹' T) := by
    ext r; simp only [affC, mem_ofPred_eq, mem_preimage, hT]
  rw [e, Real.volume_preimage_mul_left ha.ne', measure_preimage_add_right, ← mul_assoc,
    ← ENNReal.ofReal_mul ha.le, abs_of_pos (inv_pos.2 ha), mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one,
    one_mul]

lemma cover_rhatI_aff (hK : 1 ≤ K) (hb : 1 ≤ b) (ha : 0 < a) (h : AffOn ev ev' A P a c)
    (hR : Regular K b ev A P) (ν : Measure 𝒰) [IsProbabilityMeasure ν] (w : ℝ) :
    bbCover A ev' P ν (rhatI K b ev' (a * w)) = bbCover A ev P ν (rhatI K b ev w) := by
  have := hR.prob
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have h1 : ∀ᵐ q ∂(sampleLaw K b P).prod ν, ∀ p,
      lossTable (lossOf A ev') q.1 p = a * lossTable (lossOf A ev) q.1 p + c :=
    (Measure.quasiMeasurePreserving_fst (μ := sampleLaw K b P) (ν := ν)).ae (table_aff h hR.prob)
  unfold bbCover
  refine measure_congr (h1.mono fun q hq => ?_)
  have e : Rhat (lossTable (lossOf A ev') q.1) = a * Rhat (lossTable (lossOf A ev) q.1) + c := by
    have hcard : ((Finset.univ : Finset (Pt K b)).card : ℝ) = K * b := by simp
    unfold Rhat
    simp only [hq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
  show |Rbar (lossOf A ev') P q.1 - Rhat (lossTable (lossOf A ev') q.1)| ≤ a * w
    ↔ |Rbar (lossOf A ev) P q.1 - Rhat (lossTable (lossOf A ev) q.1)| ≤ w
  rw [Rbar_aff hK h hR, e, show a * Rbar (lossOf A ev) P q.1 + c - (a * Rhat (lossTable (lossOf A ev) q.1) + c)
      = a * (Rbar (lossOf A ev) P q.1 - Rhat (lossTable (lossOf A ev) q.1)) by ring, abs_mul,
    abs_of_pos ha, mul_le_mul_iff_right₀ ha]

end Aff
end PriceOfTable.BB
