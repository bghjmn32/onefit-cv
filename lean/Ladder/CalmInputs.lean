import Ladder.CalmPair
/-! # On calm data the final models can be compared without labels

What is seen of an observation without its labels are its features and group scalars (`seen`). Calm observations all look the same, and
for every label the losses of two fold models at such an input differ by at most the difference of their mean labels.

* `seen_calm`: on the calm population `seen` is constant;
* `labelFree_calm`: the label-free reading at inputs that look calm is at most `labelGap`;
* `mean_labelGap`: its mean is at most `8 λ²/n`. -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

namespace Ladder.Calm
open PriceOfTable hiding sampleLaw
open NetPrice CVNet PolyPrice PolyPrice.Train

section
variable {m r d K b T : ℕ}

/-- **What is seen of an observation without its labels**: all its features and its group scalars. The two label noises, and the noises
of the earlier tables, are dropped. -/
def seen (ζ : Zc m r d T) : (Fs m r d × (Fs m r d × Fs m r d)) × (Fin m → ℝ) := (ζ.1.1, ζ.1.2.1)

/-- Calm observations all look the same. -/
lemma seen_calm (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) : ∀ᵐ ζ ∂popSC tau kap i₀ j₀ T, seen ζ = 0 := by
  have h0 : Measurable fun z : Zp m r d => ((z.1, z.2.1) : (Fs m r d × (Fs m r d × Fs m r d)) × (Fin m → ℝ)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have s1 : MeasurableSingletonClass (Fs m r d) := Pi.instMeasurableSingletonClass
  have s2 : MeasurableSingletonClass (Fs m r d × Fs m r d) := Prod.instMeasurableSingletonClass
  have s3 : MeasurableSingletonClass (Fs m r d × (Fs m r d × Fs m r d)) := Prod.instMeasurableSingletonClass
  have s4 : MeasurableSingletonClass ((Fs m r d × (Fs m r d × Fs m r d)) × (Fin m → ℝ)) := Prod.instMeasurableSingletonClass
  have h1 : ∀ᵐ z ∂popS tau kap i₀ j₀, ((z.1, z.2.1) : (Fs m r d × (Fs m r d × Fs m r d)) × (Fin m → ℝ)) = 0 := by
    unfold popS
    exact (ae_map_iff (measurable_calmPt tau i₀ j₀).aemeasurable (h0 (measurableSet_singleton 0))).2 (ae_of_all _ fun z => rfl)
  exact (mp_fstS (T := T) tau kap i₀ j₀).quasiMeasurePreserving.ae h1

/-- A bound for the difference of the losses of two fold models: twice the squares of their mean labels, averaged over pairs. -/
noncomputable def labelGap (lam : ℝ) (x : Pt K b → Zp m r d) : ℝ := pairMean fun k l => 2 * tx lam k x ^ 2 + 2 * tx lam l x ^ 2

lemma labelGap_nonneg (hK : 2 ≤ K) (lam : ℝ) (x : Pt K b → Zp m r d) : 0 ≤ labelGap lam x := by
  have h := pairMean_mono hK (g := fun _ _ => (0 : ℝ)) (h := fun k l => 2 * tx lam k x ^ 2 + 2 * tx lam l x ^ 2)
    fun k l _ => by positivity
  rwa [pairMean_const hK] at h

/-- At an input that looks calm, and whatever the label, the final model of fold `k` has the loss `sq (τ ξ + λ p_k)`. -/
lemma phi_seen (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) (H tau lam : ℝ) (hT : stp r ≤ T) (x : Pt K b → Zc m r d T) (k : Fin K)
    {ζ : Zc m r d T} (h : seen ζ = 0) :
    ((specC H tau lam m r d K b T).toCV T).φ x k ∅ ζ = Train.sq H (tau * ζ.1.2.2.1 + tx lam k fun p => (x p).1) := by
  rw [phiC_last hK hb, phi_x hr H tau lam hT]
  have h1 : ζ.1.1 = 0 := congrArg Prod.fst h
  have h2 : ζ.1.2.1 = 0 := congrArg Prod.snd h
  have e : Yx tau k (fun p => (x p).1) ζ.1 = tau * ζ.1.2.2.1 := by
    unfold Yx Yf
    rw [h1, h2]
    simp [NetPrice.dot]
  rw [e]

/-- **The label-free reading at inputs that look calm.** -/
lemma labelFree_calm (hK : 2 ≤ K) (hb : 1 ≤ b) (hr : 1 ≤ r) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) (hT : stp r ≤ T)
    (x : Pt K b → Zc m r d T) {q : ℕ} (hq : 1 ≤ q) (w : Fin q → Zc m r d T) (hw : ∀ i, seen (w i) = 0) :
    labelFreeGap ((specC H tau lam m r d K b T).toCV T) seen x (fun i => seen (w i)) ≤ labelGap lam fun p => (x p).1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold labelFreeGap
  rw [div_le_iff₀ hq0]
  have h1 : ∀ i ∈ (univ : Finset (Fin q)), (pairMean fun k l => ⨆ ζ : {ζ : Zc m r d T // seen ζ = seen (w i)},
      (((specC H tau lam m r d K b T).toCV T).φ x k ∅ ζ.1 - ((specC H tau lam m r d K b T).toCV T).φ x l ∅ ζ.1) ^ 2)
      ≤ labelGap lam fun p => (x p).1 := fun i _ => by
    refine pairMean_mono hK fun k l _ => ?_
    have : Nonempty {ζ : Zc m r d T // seen ζ = seen (w i)} := ⟨⟨w i, rfl⟩⟩
    refine ciSup_le fun ζ => ?_
    have h0 : seen ζ.1 = 0 := ζ.2.trans (hw i)
    rw [phi_seen hK hb hr H tau lam hT x k h0, phi_seen hK hb hr H tau lam hT x l h0]
    have h2 := sq_lip hH (tau * ζ.1.1.2.2.1 + tx lam k fun p => (x p).1) (tau * ζ.1.1.2.2.1 + tx lam l fun p => (x p).1)
    rw [add_sub_add_left_eq_sub] at h2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, sq_abs] at h3
    nlinarith [sq_nonneg ((tx lam k fun p => (x p).1) + tx lam l fun p => (x p).1)]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- The bound has all moments on calm data. -/
lemma int_labelGap (hK : 2 ≤ K) (hb : 1 ≤ b) (hm : 1 ≤ m) {tau : ℝ} (ht0 : tau ≠ 0) (ht : tau ^ 2 ≤ 1) {kap : ℝ} (hκ : kap ^ 2 ≤ 1)
    (lam : ℝ) (i₀ : Sl m r) (j₀ : Fin d) (k : Fin K) : Integrable (fun x => tx lam k x ^ 2) (sampleLaw K b (popS tau kap i₀ j₀)) :=
  (((mdl_calm (K := K) (b := b) hK hb hm ht0 ht hκ lam i₀ j₀).ot k).pow 2).int

lemma sq_labelGap (hK : 2 ≤ K) (hb : 1 ≤ b) (hm : 1 ≤ m) {tau : ℝ} (ht0 : tau ≠ 0) (ht : tau ^ 2 ≤ 1) {kap : ℝ} (hκ : kap ^ 2 ≤ 1)
    (lam : ℝ) (i₀ : Sl m r) (j₀ : Fin d) (k : Fin K) :
    ∫ x, tx lam k x ^ 2 ∂sampleLaw K b (popS tau kap i₀ j₀) ≤ 2 * lam ^ 2 / ((K : ℝ) * b) := by
  rw [le_div_iff₀' (nr_pos hK hb)]
  exact (mdl_calm (K := K) (b := b) hK hb hm ht0 ht hκ lam i₀ j₀).t2 k

/-- The bound is integrable on calm data, with mean at most `8 λ²/n`. -/
lemma mean_labelGap₀ (hK : 2 ≤ K) (hb : 1 ≤ b) (hm : 1 ≤ m) {tau : ℝ} (ht0 : tau ≠ 0) (ht : tau ^ 2 ≤ 1) {kap : ℝ} (hκ : kap ^ 2 ≤ 1)
    (lam : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    Integrable (labelGap lam) (sampleLaw K b (popS tau kap i₀ j₀)) ∧
    ∫ x, labelGap lam x ∂sampleLaw K b (popS tau kap i₀ j₀) ≤ 8 * lam ^ 2 / ((K : ℝ) * b) := by
  have i2 := int_labelGap (K := K) (b := b) hK hb hm ht0 ht hκ lam i₀ j₀
  have h2 := sq_labelGap (K := K) (b := b) hK hb hm ht0 ht hκ lam i₀ j₀
  have i3 : ∀ k l : Fin K, Integrable (fun x => 2 * tx lam k x ^ 2 + 2 * tx lam l x ^ 2) (sampleLaw K b (popS tau kap i₀ j₀)) :=
    fun k l => ((i2 k).const_mul 2).add ((i2 l).const_mul 2)
  refine ⟨integrable_pairMean i3, ?_⟩
  unfold labelGap
  rw [integral_pairMean i3]
  refine (pairMean_mono hK (h := fun _ _ => 8 * lam ^ 2 / ((K : ℝ) * b)) fun k l _ => ?_).trans (le_of_eq (pairMean_const hK _))
  rw [integral_add ((i2 k).const_mul 2) ((i2 l).const_mul 2), integral_const_mul, integral_const_mul]
  have h3 : 8 * lam ^ 2 / ((K : ℝ) * b) = 2 * (2 * lam ^ 2 / ((K : ℝ) * b)) + 2 * (2 * lam ^ 2 / ((K : ℝ) * b)) := by ring
  rw [h3]
  linarith [h2 k, h2 l]

lemma mp_calmFst (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    MeasurePreserving (fun (x : Pt K b → Zc m r d T) p => (x p).1) (sampleLaw K b (popSC tau kap i₀ j₀ T))
      (sampleLaw K b (popS tau kap i₀ j₀)) := mp_lift (mp_fstS (T := T) tau kap i₀ j₀)

/-- The same for observations that carry the noises of the earlier tables. -/
lemma mean_labelGap (hK : 2 ≤ K) (hb : 1 ≤ b) (hm : 1 ≤ m) {tau : ℝ} (ht0 : tau ≠ 0) (ht : tau ^ 2 ≤ 1) {kap : ℝ} (hκ : kap ^ 2 ≤ 1)
    (lam : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    Integrable (fun x : Pt K b → Zc m r d T => labelGap lam fun p => (x p).1) (sampleLaw K b (popSC tau kap i₀ j₀ T)) ∧
    ∫ x : Pt K b → Zc m r d T, labelGap lam (fun p => (x p).1) ∂sampleLaw K b (popSC tau kap i₀ j₀ T) ≤ 8 * lam ^ 2 / ((K : ℝ) * b) := by
  obtain ⟨i5, h5⟩ := mean_labelGap₀ (K := K) (b := b) hK hb hm ht0 ht hκ lam i₀ j₀
  have hp := mp_calmFst (K := K) (b := b) (T := T) tau kap i₀ j₀
  exact ⟨hp.integrable_comp_of_integrable (g := labelGap lam) i5, (mp_int (F := labelGap lam) hp i5.aestronglyMeasurable).le.trans h5⟩

end

section
variable {K : ℕ} (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) {κE : ℝ} (hκ : κE ^ 2 ≤ 1) (T : ℕ) {m r : ℕ} (i₀ : Sl m r) {b : ℕ}
  (hb : 2 ≤ b)

/-- **On the calm population the label-free reading is small** at almost all fresh points. -/
theorem labelFree_easy (hr : 1 ≤ r) (hT : stp r ≤ T) {q : ℕ} (hq : 1 ≤ q) :
    ∀ᵐ s ∂(duoS hK hH tau lam hκ T i₀ hb).easy.law.prod (Measure.pi fun _ : Fin q => (duoS hK hH tau lam hκ T i₀ hb).PE),
      labelFreeGap (duoS hK hH tau lam hκ T i₀ hb).easy.cv (seen (m := m) (r := r) (d := (K - 1) * b) (T := T)) s.1
        (fun i => seen (m := m) (r := r) (d := (K - 1) * b) (T := T) (s.2 i))
        ≤ labelGap lam fun p => ((s.1 : Pt K b → Zc m r ((K - 1) * b) T) p).1 := by
  have h1 : ∀ᵐ w ∂Measure.pi fun _ : Fin q => popSC tau κE i₀ (j0 hK hb) T, ∀ i, seen (w i) = 0 :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin q => popSC tau κE i₀ (j0 hK hb) T) i).quasiMeasurePreserving.ae
      (seen_calm tau κE i₀ (j0 hK hb))
  have h2 := (measurePreserving_snd (μ := (duoS hK hH tau lam hκ T i₀ hb).easy.law)
    (ν := Measure.pi fun _ : Fin q => popSC tau κE i₀ (j0 hK hb) T)).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with s hs
  exact labelFree_calm hK (show 1 ≤ b by omega) hr hH tau lam hT s.1 hq s.2 hs

end
end Ladder.Calm
