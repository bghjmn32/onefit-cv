import PolyPrice.TrainMdl
import PolyPrice.TrainKap
/-! # The two populations have the same within-fold variance -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PolyPrice.Train
open PriceOfTable NetPrice CVNet PolyPrice

variable {K b m r d : ℕ}

/-- Erases the two items that training does not read (evaluation features and score noise). -/
def trn (z : Zp m r d) : Zp m r d := ((z.1.1, (z.1.2.1, 0)), (z.2.1, (0, z.2.2.2)))

lemma measurable_trn : Measurable (trn : Zp m r d → Zp m r d) := by unfold trn; fun_prop

lemma map_trn (hd : Bool) {kap : ℝ} (hk : kap ^ 2 ≤ 1) :
    (popP hd kap m r d).map trn = (popP false 0 m r d).map trn := by
  have key : ∀ (hd : Bool) {kap : ℝ}, kap ^ 2 ≤ 1 → (popP hd kap m r d).map trn
      = ((FM m r d).prod ((FM m r d).map fun B => (B, (0 : Fs m r d)))).prod
        ((gs (Fin m)).prod ((gaussianReal 0 1).map fun t => ((0 : ℝ), t))) := by
    intro hd kap hk
    have e : (trn ∘ mkP hd kap : Zp m r d → Zp m r d)
        = Prod.map (Prod.map id fun q : Fs m r d × Fs m r d => (q.1, (0 : Fs m r d)))
          (Prod.map id fun q : ℝ × ℝ => ((0 : ℝ), kap * q.1 + √(1 - kap ^ 2) * q.2)) := rfl
    have m1 : Measurable fun B : Fs m r d => (B, (0 : Fs m r d)) := measurable_id.prodMk measurable_const
    have m2 : Measurable fun t : ℝ => ((0 : ℝ), t) := measurable_const.prodMk measurable_id
    have m3 : Measurable fun q : ℝ × ℝ => kap * q.1 + √(1 - kap ^ 2) * q.2 := by fun_prop
    have m4 : Measurable fun q : Fs m r d × Fs m r d => (q.1, (0 : Fs m r d)) := measurable_fst.prodMk measurable_const
    have m5 : Measurable fun q : ℝ × ℝ => ((0 : ℝ), kap * q.1 + √(1 - kap ^ 2) * q.2) := measurable_const.prodMk m3
    have h1 : ((FM m r d).prod (FM m r d)).map (fun q => (q.1, (0 : Fs m r d))) = (FM m r d).map fun B => (B, (0 : Fs m r d)) := by
      have h := Measure.map_map (μ := (FM m r d).prod (FM m r d)) m1 measurable_fst
      rw [(measurePreserving_fst (μ := FM m r d) (ν := FM m r d)).map_eq] at h
      exact h.symm
    have h2 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => ((0 : ℝ), kap * q.1 + √(1 - kap ^ 2) * q.2))
        = (gaussianReal 0 1).map fun t => ((0 : ℝ), t) := by
      have h := Measure.map_map (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) m2 m3
      rw [law_rho hk] at h
      exact h.symm
    unfold popP rawP
    rw [Measure.map_map measurable_trn (measurable_mkP hd kap), e,
      ← Measure.map_prod_map _ _ (measurable_id.prodMap m4) (measurable_id.prodMap m5),
      ← Measure.map_prod_map _ _ measurable_id m4, ← Measure.map_prod_map _ _ measurable_id m5, Measure.map_id, Measure.map_id, h1, h2]
  rw [key hd hk, key false (by norm_num)]

lemma condVar_trn (hr : 1 ≤ r) (H tau lam : ℝ) {T : ℕ} (hT : stp r ≤ T) (hd : Bool) (kap : ℝ) (x : Pt K b → Zp m r d) (k : Fin K) :
    ((specP H tau lam m r d K b).toCV T).condVar (popP hd kap m r d) x k ∅
      = ((specP H tau lam m r d K b).toCV T).condVar (popP false 0 m r d) (fun p => trn (x p)) k ∅ := by
  obtain ⟨F, hF⟩ : ∃ F : Rd m r d → ℝ, F = fun q => sq H ((√(((r : ℝ) + 1) * m))⁻¹ * ∑ h, (q.2.2.1 h
      * ∏ s, dot (Wx k x (h, s)) (q.1 (h, s)) + ∑ s, dot (Vx k x (h, s)) (q.2.1 (h, s))) + tau * q.2.2.2 + tx lam k x) := ⟨_, rfl⟩
  have mF : Measurable F := by
    rw [hF]
    refine (measurable_sq H).comp ?_
    unfold dot
    fun_prop
  have e1 : ∀ ζ, ((specP H tau lam m r d K b).toCV T).φ x k ∅ ζ = F (prj ζ) := fun ζ => by
    rw [hF]; exact phi_x hr H tau lam hT x k ζ
  have e2 : ∀ ζ, ((specP H tau lam m r d K b).toCV T).φ (fun p => trn (x p)) k ∅ ζ = F (prj ζ) := fun ζ => by
    rw [hF]; exact phi_x hr H tau lam hT (fun p => trn (x p)) k ζ
  have h1 : ∀ (hd : Bool) (kap : ℝ), ∫ ζ, F (prj ζ) ∂popP hd kap m r d = ∫ q, F q ∂((FM m r d).prod (ncM m r d)) :=
    fun hd kap => mp_int (mp_prj hd kap) mF.aestronglyMeasurable
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ q, F q ∂((FM m r d).prod (ncM m r d)) := ⟨_, rfl⟩
  have h2 : ∀ (hd : Bool) (kap : ℝ), ∫ ζ, (F (prj ζ) - I) ^ 2 ∂popP hd kap m r d = ∫ q, (F q - I) ^ 2 ∂((FM m r d).prod (ncM m r d)) :=
    fun hd kap => mp_int (mp_prj hd kap) (F := fun q => (F q - I) ^ 2) ((mF.sub_const I).pow_const 2).aestronglyMeasurable
  unfold CVArray.condVar CVArray.risk
  simp only [e1, e2, h1, ← hI, h2]

lemma int_sample_map {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] {t : Z → Z} (mt : Measurable t)
    {f g : (Pt K b → Z) → ℝ} (mg : Measurable g) (h : ∀ x, f x = g fun p => t (x p)) :
    ∫ x, f x ∂sampleLaw K b P = ∫ y, g y ∂sampleLaw K b (P.map t) := by
  have m1 : Measurable fun (x : Pt K b → Z) p => t (x p) := Measurable.of_eval fun p => mt.comp (measurable_pi_apply p)
  rw [sampleLaw_map' P mt, integral_map m1.aemeasurable mg.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ h)

lemma int_condVar_trn (hr : 1 ≤ r) (H tau lam : ℝ) {T : ℕ} (hT : stp r ≤ T) (hd : Bool) {kap : ℝ} (hk : kap ^ 2 ≤ 1) (k : Fin K) :
    ∫ x, ((specP H tau lam m r d K b).toCV T).condVar (popP hd kap m r d) x k ∅ ∂sampleLaw K b (popP hd kap m r d)
      = ∫ y, ((specP H tau lam m r d K b).toCV T).condVar (popP false 0 m r d) y k ∅ ∂sampleLaw K b ((popP false 0 m r d).map trn) := by
  have mg : Measurable fun y => ((specP H tau lam m r d K b).toCV T).condVar (popP false 0 m r d) y k ∅ :=
    CVArray.measurable_condVar _ _ k ∅
  have h := int_sample_map (popP hd kap m r d) measurable_trn mg (fun x => condVar_trn hr H tau lam hT hd kap x k)
  rw [map_trn hd hk] at h
  exact h

theorem Dn_same (hr : 1 ≤ r) (H tau lam : ℝ) {T : ℕ} (hT : stp r ≤ T) (hd hd' : Bool) {kap kap' : ℝ} (hk : kap ^ 2 ≤ 1)
    (hk' : kap' ^ 2 ≤ 1) :
    ((specP H tau lam m r d K b).toCV T).Dn (popP hd kap m r d) = ((specP H tau lam m r d K b).toCV T).Dn (popP hd' kap' m r d) := by
  have e := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin K)) = Finset.univ) fun k _ =>
    (int_condVar_trn (m := m) (r := r) (d := d) (b := b) hr H tau lam hT hd hk k).trans
      (int_condVar_trn (m := m) (r := r) (d := d) (b := b) hr H tau lam hT hd' hk' k).symm
  exact congrArg (fun t : ℝ => t / (K : ℝ)) e

end PolyPrice.Train
