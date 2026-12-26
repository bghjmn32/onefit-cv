import Ladder.CalmModel
import Ladder.FourRungs
/-! # The second rung is strictly below the first

One training procedure (full batches, steps of size one), one table of constants, and at every sample size a pair of populations:
the hard one of the lower bound, and a calm one. Their loss tables, of all training steps, cannot be told apart, so an interval read from
the tables pays `√(1+c)` on the calm population. On the calm population two final models differ by `O(1/n)` in mean square, so the interval
that also reads the final models at fresh points has the textbook width.

* `duoS`: the pair; `strict_params`: its four numbers, the price of the tables, the disagreement;
* `ladder_strict`: the statement. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false

namespace Ladder.Calm
open PriceOfTable hiding sampleLaw
open NetPrice CVNet PolyPrice PolyPrice.Train
universe v

/-! ## The calm population for steps of size one -/
section
variable {m r d K b T : ℕ}

/-- The calm population; every observation carries in addition the `T` independent noises of the earlier tables. -/
noncomputable def popSC (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) (T : ℕ) : Measure (Zc m r d T) := (popS tau kap i₀ j₀).prod (gs (Fin T))

instance (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) : IsProbabilityMeasure (popSC tau kap i₀ j₀ T) := by unfold popSC; infer_instance

lemma popSC_eq (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    popSC tau kap i₀ j₀ T = (popC false kap m r d T).map (Prod.map (calmPt tau i₀ j₀) id) := by
  have h := Measure.map_prod_map (popP false kap m r d) (gs (Fin T)) (measurable_calmPt tau i₀ j₀) measurable_id
  rw [Measure.map_id] at h
  exact h

lemma mp_fstS (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) :
    MeasurePreserving (Prod.fst : Zc m r d T → Zp m r d) (popSC tau kap i₀ j₀ T) (popS tau kap i₀ j₀) := measurePreserving_fst

/-- **The calm population belongs to the same class**: the same training procedure, the same table of constants. -/
theorem hyp_calm (hK : 2 ≤ K) (hb : 1 ≤ b) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) {kap : ℝ} (hk : kap ^ 2 ≤ 1) (T : ℕ) (i₀ : Sl m r)
    (j₀ : Fin d) (hdL : (d : ℝ) ≤ (K : ℝ) * b) :
    GDHyp (specC H tau lam m r d K b T) (popSC tau kap i₀ j₀ T) T (tabC K T m r hK hH lam).A (tabC K T m r hK hH lam).C₀
      (tabC K T m r hK hH lam).C (tabC K T m r hK hH lam).M (tabC K T m r hK hH lam).c (tabC K T m r hK hH lam).Cp := by
  rw [popSC_eq]
  refine push_hyp (hyp_allC hK hb hH tau lam false hk T m r hdL) ((measurable_calmPt tau i₀ j₀).prodMap measurable_id) fun z θ => ?_
  have h1 : ‖rdP (calmPt tau i₀ j₀ z.1) (drp θ)‖ ^ 2 ≤ ‖rdP z.1 (drp θ)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (rd_calm tau i₀ j₀ z.1 (drp θ)) 2
  have h2 : ‖app (rdP (calmPt tau i₀ j₀ z.1) (drp θ)) (clk θ)‖ ^ 2 = ‖rdP (calmPt tau i₀ j₀ z.1) (drp θ)‖ ^ 2 + clk θ ^ 2 := by
    rw [normsq_xl, drp_app, clk_app]
  have h3 : ‖app (rdP z.1 (drp θ)) (clk θ)‖ ^ 2 = ‖rdP z.1 (drp θ)‖ ^ 2 + clk θ ^ 2 := by rw [normsq_xl, drp_app, clk_app]
  have h4 : ‖app (rdP (calmPt tau i₀ j₀ z.1) (drp θ)) (clk θ)‖ ≤ ‖app (rdP z.1 (drp θ)) (clk θ)‖ :=
    le_of_sq_le_sq (by rw [h2, h3]; linarith) (norm_nonneg _)
  exact h4

lemma mp_unzS {𝒰 : Type*} [MeasurableSpace 𝒰] (tau kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d) (ν : Measure 𝒰) [IsProbabilityMeasure ν] :
    MeasurePreserving (unzC : (Pt K b → Zc m r d T) × 𝒰 → _) ((sampleLaw K b (popSC tau kap i₀ j₀ T)).prod ν)
      ((sampleLaw K b (popS tau kap i₀ j₀)).prod ((Measure.pi fun _ : Pt K b => gs (Fin T)).prod ν)) := by
  have h1 := (PolyPrice.mp_unzip (S := Pt K b) (popS tau kap i₀ j₀) (gs (Fin T))).prod (MeasurePreserving.id ν)
  have h2 := measurePreserving_prodAssoc (Measure.pi fun _ : Pt K b => popS tau kap i₀ j₀) (Measure.pi fun _ : Pt K b => gs (Fin T)) ν
  exact h2.comp h1

/-- Mean length on calm data: reading all tables is reading the last one and an independent seed. -/
lemma width_pathS {𝒰 : Type*} [MeasurableSpace 𝒰] (hK : 2 ≤ K) (hb : 1 ≤ b) (H tau lam kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν] {C : Set (((Fin (T + 1) → Pt K b → ℝ) × 𝒰) × ℝ)} (hC : MeasurableSet C) :
    ∫⁻ q, volume {s : ℝ | (((fun (t : Fin (T + 1)) p => ((specC H tau lam m r d K b T).toCV t).loss q.1 p ∅), q.2), s) ∈ C}
          ∂(sampleLaw K b (popSC tau kap i₀ j₀ T)).prod ν
      = ∫⁻ q, volume {s : ℝ | (asm H ((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1 p ∅), q.2), s) ∈ C}
          ∂(sampleLaw K b (popS tau kap i₀ j₀)).prod ((Measure.pi fun _ : Pt K b => gs (Fin T)).prod ν) := by
  have mT := measurable_path (K := K) (b := b) (m := m) (r := r) (d := d) (T := T) (𝒰 := 𝒰) H tau lam
  have mW : Measurable fun q : (Pt K b → Zp m r d) × ((Pt K b → Fin T → ℝ) × 𝒰) =>
      volume {s : ℝ | (asm H ((fun p => ((specP H tau lam m r d K b).toCV T).loss q.1 p ∅), q.2), s) ∈ C} :=
    (measurable_measure_prodMk_left hC).comp mT
  have h1 := (mp_unzS (K := K) (b := b) (m := m) (r := r) (d := d) (T := T) tau kap i₀ j₀ ν).lintegral_comp mW
  refine Eq.trans (lintegral_congr fun q => ?_) h1
  rw [path_eq hK hb H tau lam q.1 q.2]
  rfl

/-! ## Two final models on calm data -/

/-- Squashing does not enlarge differences. -/
lemma sq_lip {H : ℝ} (hH : 0 < H) (x y : ℝ) : |Train.sq H x - Train.sq H y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Train.sq H) (f' := fun x => 1 - (Train.sq H x / H) ^ 2) (C := 1)
    (s := Set.univ) (x := y) (y := x) (fun u _ => (hasDerivAt_sq hH u).hasDerivWithinAt) (fun u _ => by
      have h1 : |Train.sq H u / H| ≤ 1 := by rw [abs_div, abs_of_pos hH, div_le_one hH]; exact abs_sq_le hH u
      have h2 : (Train.sq H u / H) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h1
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith [sq_nonneg (Train.sq H u / H)]) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa using h

/-- Given any training data, two fold models differ at a calm point only through the means of their training labels. -/
lemma inner_le (hK : 2 ≤ K) (hr : 1 ≤ r) {H : ℝ} (hH : 0 < H) {tau : ℝ} (ht0 : tau ≠ 0) (lam kap : ℝ) (i₀ : Sl m r) (j₀ : Fin d)
    (hT : stp r ≤ T) (x : Pt K b → Zp m r d) :
    ∫ ζ, onePt ((specP H tau lam m r d K b).toCV T) x ζ ∂popS tau kap i₀ j₀
      ≤ pairMean fun k l => 2 * tx lam k x ^ 2 + 2 * tx lam l x ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = (specP H tau lam m r d K b).toCV T := ⟨_, rfl⟩
  have hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ H := fun x k B ζ => by rw [hA]; exact bdd_x hH tau lam T x k B ζ
  have mo := measurable_onePt_fixed A x
  have mc := measurable_calmPt (m := m) (r := r) tau i₀ j₀
  rw [← hA, ← mp_int (mp_calm tau kap i₀ j₀) mo.aestronglyMeasurable]
  have i1 : Integrable (fun z => onePt A x (calmPt tau i₀ j₀ z)) (popP false kap m r d) :=
    Integrable.of_bound (mo.comp mc).aestronglyMeasurable ((2 * H) ^ 2) (ae_of_all _ fun z => abs_onePt_le A hM hK x _)
  refine (integral_mono i1 (integrable_const (pairMean fun k l => 2 * tx lam k x ^ 2 + 2 * tx lam l x ^ 2)) fun z => ?_).trans
    (le_of_eq (by rw [integral_const, probReal_univ, one_smul]))
  show onePt A x (calmPt tau i₀ j₀ z) ≤ _
  refine pairMean_mono hK fun k l _ => ?_
  have e : ∀ k, A.φ x k ∅ (calmPt tau i₀ j₀ z) = Train.sq H (Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z + tx lam k x) := fun k => by
    rw [hA, phi_x hr H tau lam hT, Yx, Yf_calm ht0]
  rw [e, e]
  have h1 := sq_lip hH (Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z + tx lam k x) (Yf tau (W₀ m r j₀) (V₀ i₀ j₀) z + tx lam l x)
  rw [add_sub_add_left_eq_sub] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, sq_abs] at h2
  nlinarith [sq_nonneg (tx lam k x + tx lam l x)]

end

/-! ## The pair -/
section
variable {K : ℕ}

/-- The coordinate used by the calm point. -/
def j0 (hK : 2 ≤ K) {b : ℕ} (hb : 2 ≤ b) : Fin ((K - 1) * b) := ⟨0, Nat.mul_pos (by omega) (by omega)⟩

/-- **The pair**: the hard population of the lower bound and the calm one, for the same training procedure. -/
noncomputable def duoS (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) {κE : ℝ} (hκ : κE ^ 2 ≤ 1) (T : ℕ) {m r : ℕ} (i₀ : Sl m r)
    {b : ℕ} (hb : 2 ≤ b) : Duo (tabC K T m r hK hH lam) b where
  two_le_b := hb
  Z := Zc m r ((K - 1) * b) T
  Θ := Tc m r ((K - 1) * b)
  E := Ec m r
  S := specC H tau lam m r ((K - 1) * b) K b T
  PH := popC true (1 / 2) m r ((K - 1) * b) T
  PE := popSC tau κE i₀ (j0 hK hb) T
  hypH := hyp_allC hK (by omega) hH tau lam true (by norm_num) T m r
    (by exact_mod_cast Nat.mul_le_mul_right b (Nat.sub_le K 1))
  hypE := hyp_calm hK (by omega) hH tau lam hκ T i₀ (j0 hK hb)
    (by exact_mod_cast Nat.mul_le_mul_right b (Nat.sub_le K 1))
  trainLoss := fun _ => PsiC
  isGrad := fun _ e => hasGradientAt_PsiC e
  fullBatch := fun _ _ _ => rfl
  sameInit := fun _ _ => rfl
  noMomentum := fun _ => rfl
  noDecay := fun _ => ⟨rfl, rfl⟩

variable (hK : 2 ≤ K) {H : ℝ} (hH : 0 < H) (tau lam : ℝ) {κE : ℝ} (hκ : κE ^ 2 ≤ 1) (T : ℕ) {m r : ℕ} (i₀ : Sl m r) {b : ℕ} (hb : 2 ≤ b)

lemma duoS_s2H : (duoS hK hH tau lam hκ T i₀ hb).s2H
    = ((specP H tau lam m r ((K - 1) * b) K b).toCV T).s2 (popP true (1 / 2) m r ((K - 1) * b)) :=
  lift_s2 _ _ (mp_fstC true (1 / 2)) (phiC_last hK (show 1 ≤ b by omega) H tau lam)
lemma duoS_dH : (duoS hK hH tau lam hκ T i₀ hb).dH
    = ((specP H tau lam m r ((K - 1) * b) K b).toCV T).Dn (popP true (1 / 2) m r ((K - 1) * b)) :=
  lift_Dn _ _ (mp_fstC true (1 / 2)) (phiC_last hK (show 1 ≤ b by omega) H tau lam)
lemma duoS_s2E : (duoS hK hH tau lam hκ T i₀ hb).s2E
    = ((specP H tau lam m r ((K - 1) * b) K b).toCV T).s2 (popS tau κE i₀ (j0 hK hb)) :=
  lift_s2 _ _ (mp_fstS tau κE i₀ (j0 hK hb)) (phiC_last hK (show 1 ≤ b by omega) H tau lam)
lemma duoS_dE : (duoS hK hH tau lam hκ T i₀ hb).dE
    = ((specP H tau lam m r ((K - 1) * b) K b).toCV T).Dn (popS tau κE i₀ (j0 hK hb)) :=
  lift_Dn _ _ (mp_fstS tau κE i₀ (j0 hK hb)) (phiC_last hK (show 1 ≤ b by omega) H tau lam)

/-- **Two final models on calm data differ by `8 λ²/n` in mean square.** -/
theorem dis_calm (hr : 1 ≤ r) (hm : 1 ≤ m) (ht0 : tau ≠ 0) (ht : tau ^ 2 ≤ 1) (hT : stp r ≤ T) :
    meanDis (duoS hK hH tau lam hκ T i₀ hb).easy ≤ 8 * lam ^ 2 / ((K : ℝ) * b) := by
  have hb1 : 1 ≤ b := by omega
  have hn := nr_pos hK hb1
  have M := mdl_calm (K := K) (b := b) hK hb1 hm ht0 ht hκ lam i₀ (j0 hK hb)
  obtain ⟨A, hA⟩ : ∃ A, A = (specP H tau lam m r ((K - 1) * b) K b).toCV T := ⟨_, rfl⟩
  have hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ H := fun x k B ζ => by rw [hA]; exact bdd_x hH tau lam T x k B ζ
  have mG : Measurable fun x : Pt K b → Zp m r ((K - 1) * b) => ∫ ζ, onePt A x ζ ∂popS tau κE i₀ (j0 hK hb) := meanRead_meas A _ hM
  have e1 : meanDis (duoS hK hH tau lam hκ T i₀ hb).easy
      = ∫ x, ∫ ζ, onePt A x ζ ∂popS tau κE i₀ (j0 hK hb) ∂sampleLaw K b (popS tau κE i₀ (j0 hK hb)) := by
    rw [← mp_int (mp_lift (mp_fstS (T := T) tau κE i₀ (j0 hK hb))) mG.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun (x : CVNet.Pt K b → Zc m r ((K - 1) * b) T) => ?_)
    show ∫ ζ, onePt ((specC H tau lam m r ((K - 1) * b) K b T).toCV T) x ζ ∂popSC tau κE i₀ (j0 hK hb) T
      = ∫ ζ, onePt A (fun p => (x p).1) ζ ∂popS tau κE i₀ (j0 hK hb)
    rw [← mp_int (mp_fstS (T := T) tau κE i₀ (j0 hK hb)) (measurable_onePt_fixed A _).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    show pairMean _ = pairMean _
    refine congrArg pairMean (funext fun k => funext fun l => ?_)
    have e : ∀ k : Fin K, ((specC H tau lam m r ((K - 1) * b) K b T).toCV T).φ x k ∅ ζ = A.φ (fun p => (x p).1) k ∅ ζ.1 := fun k => by
      rw [hA]; exact phiC_last hK hb1 H tau lam x k ζ
    exact congrArg₂ (fun u v : ℝ => (u - v) ^ 2) (e k) (e l)
  rw [e1]
  have i2 : ∀ k : Fin K, Integrable (fun x => tx lam k x ^ 2) (sampleLaw K b (popS tau κE i₀ (j0 hK hb))) := fun k => ((M.ot k).pow 2).int
  have i3 : ∀ k l : Fin K, Integrable (fun x => 2 * tx lam k x ^ 2 + 2 * tx lam l x ^ 2) (sampleLaw K b (popS tau κE i₀ (j0 hK hb))) :=
    fun k l => ((i2 k).const_mul 2).add ((i2 l).const_mul 2)
  have i4 : Integrable (fun x => ∫ ζ, onePt A x ζ ∂popS tau κE i₀ (j0 hK hb)) (sampleLaw K b (popS tau κE i₀ (j0 hK hb))) :=
    Integrable.of_bound mG.aestronglyMeasurable ((2 * H) ^ 2) (ae_of_all _ fun x => meanRead_bdd A _ hM hK x)
  refine (integral_mono i4 (integrable_pairMean i3) fun x => by
    rw [hA]; exact inner_le hK hr hH ht0 lam κE i₀ (j0 hK hb) hT x).trans ?_
  rw [integral_pairMean i3]
  have h2 : ∀ k : Fin K, ∫ x, tx lam k x ^ 2 ∂sampleLaw K b (popS tau κE i₀ (j0 hK hb)) ≤ 2 * lam ^ 2 / ((K : ℝ) * b) := fun k => by
    rw [le_div_iff₀' hn]; exact M.t2 k
  refine (pairMean_mono hK (h := fun _ _ => 8 * lam ^ 2 / ((K : ℝ) * b)) fun k l _ => ?_).trans (le_of_eq (pairMean_const hK _))
  rw [integral_add ((i2 k).const_mul 2) ((i2 l).const_mul 2), integral_const_mul, integral_const_mul]
  have h3 : 8 * lam ^ 2 / ((K : ℝ) * b) = 2 * (2 * lam ^ 2 / ((K : ℝ) * b)) + 2 * (2 * lam ^ 2 / ((K : ℝ) * b)) := by ring
  rw [h3]
  linarith [h2 k, h2 l]

/-- **From one table to all tables of the training path.** -/
theorem path_pays {α δ q : ℝ}
    (h : ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (C : Set (((Pt K b → ℝ) × 𝒰) × ℝ)), MeasurableSet C →
      1 - α - δ ≤ ((sampleLaw K b (popP true (1 / 2) m r ((K - 1) * b))).prod ν).real
        {w | (((fun p => ((specP H tau lam m r ((K - 1) * b) K b).toCV T).loss w.1 p ∅), w.2),
          ((specP H tau lam m r ((K - 1) * b) K b).toCV T).Rbar (popP true (1 / 2) m r ((K - 1) * b)) w.1) ∈ C} →
      ENNReal.ofReal (q * (2 * zq (α / 2) * √((duoS hK hH tau lam hκ T i₀ hb).dE / ((K : ℝ) * b))))
        ≤ ∫⁻ w, volume {s : ℝ | (((fun p => ((specP H tau lam m r ((K - 1) * b) K b).toCV T).loss w.1 p ∅), w.2), s) ∈ C}
          ∂(sampleLaw K b (popS tau κE i₀ (j0 hK hb))).prod ν) :
    PathPays.{v} (duoS hK hH tau lam hκ T i₀ hb) α δ q := by
  intro 𝒰 _ ν _ C hC hc
  have hb1 : 1 ≤ b := by omega
  have mC : MeasurableSet {w : ((Pt K b → ℝ) × ((Pt K b → Fin T → ℝ) × 𝒰)) × ℝ | (asm H w.1, w.2) ∈ C} :=
    (((measurable_asm H).comp measurable_fst).prodMk measurable_snd) hC
  have e1 := cover_path (m := m) (r := r) (d := (K - 1) * b) hK hb1 H tau lam true (1 / 2) ν hC
  have e2 := width_pathS (m := m) (r := r) (d := (K - 1) * b) hK hb1 H tau lam κE i₀ (j0 hK hb) ν hC
  have key := h ((Pt K b → Fin T → ℝ) × 𝒰) ((Measure.pi fun _ : Pt K b => gs (Fin T)).prod ν)
    {w | (asm H w.1, w.2) ∈ C} mC (hc.trans_eq e1)
  exact key.trans_eq e2.symm

end
end Ladder.Calm
