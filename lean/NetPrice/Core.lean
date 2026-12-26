import NetPrice.Hyp
import PriceLean.Interval
/-! # Lower bound for widths at finite fold size -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace NetPrice
open PriceOfTable CVNet

section seed
variable {Ω X 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace 𝒰]

lemma lintegral_seed (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {φ : Ω → X}
    (hφ : Measurable φ) {g : X × 𝒰 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ q, g (φ q.1, q.2) ∂μ.prod ν = ∫⁻ r, g r ∂(μ.map φ).prod ν := by
  have h := Measure.map_prod_map μ ν hφ measurable_id
  rw [Measure.map_id] at h
  rw [h, lintegral_map hg (hφ.prodMap measurable_id)]
  rfl

lemma real_seed (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {φ : Ω → X}
    (hφ : Measurable φ) {S : Set (X × 𝒰)} (hS : MeasurableSet S) :
    (μ.prod ν).real {q | (φ q.1, q.2) ∈ S} = ((μ.map φ).prod ν).real S := by
  have h := Measure.map_prod_map μ ν hφ measurable_id
  rw [Measure.map_id] at h
  rw [h, map_measureReal_apply (hφ.prodMap measurable_id) hS]
  rfl

end seed

section
variable {d K b : ℕ}

/-- The loss table as a function of the unbounded table and the signs. -/
noncomputable def tab (om tau : ℝ) (r : (Pt K b → ℝ) × (Pt K b → Bool)) (p : Pt K b) : ℝ := sl om (r.1 p) + tau * Witness.sgn (r.2 p)

lemma measurable_tab (om tau : ℝ) : Measurable (tab om tau : (Pt K b → ℝ) × (Pt K b → Bool) → Pt K b → ℝ) := by
  refine Measurable.of_eval fun p => ?_
  exact ((measurable_sl om).comp ((measurable_pi_apply p).comp measurable_fst)).add
    ((measurable_sgn.comp ((measurable_pi_apply p).comp measurable_snd)).const_mul tau)

/-- The cross-validation procedure with deletions given by the training rule. -/
noncomputable abbrev cvA (om tau : ℝ) (d K b t : ℕ) : CVArray (Zs d) K b := (oneSpec om tau d K b).toCV (t + 1)

lemma measurable_tR {Z : Type*} [MeasurableSpace Z] (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] :
    Measurable fun x : Pt K b → Z => ((fun p => A.loss x p ∅), A.Rbar P x) := by
  refine (Measurable.of_eval fun p => A.measurable_loss p ∅).prodMk ?_
  unfold CVArray.Rbar
  exact (Finset.measurable_fun_sum _ fun k _ => A.measurable_risk P k ∅).div_const _

lemma measurable_tG' {om : ℝ} (hom : 0 < om) (tau : ℝ) (pm : Pm) (h : Bool) :
    Measurable fun r : Fg K b d × (Pt K b → Bool) => (tab om tau (uG pm h r.1, r.2), RG om pm h r.1) :=
  ((measurable_tab om tau).comp (((measurable_uG pm h).comp measurable_fst).prodMk measurable_snd)).prodMk
    ((measurable_RG hom pm h).comp measurable_fst)

theorem map_tR {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) (pm : Pm) (h : Bool) :
    (sampleLaw K b (popn pm h d)).map (fun x => ((fun p => (cvA om tau d K b t).loss x p ∅), (cvA om tau d K b t).Rbar (popn pm h d) x))
      = ((fgM K b d).prod (coins K b)).map (fun r => (tab om tau (uG pm h r.1, r.2), RG om pm h r.1)) := by
  have ms : Measurable fun f : Fl K b d => ((f.1, f.2.1), f.2.2) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have hl : ∀ (f : Fl K b d) p, (cvA om tau d K b t).loss (smp pm h f) p ∅
      = tab om tau (uG pm h (f.1, f.2.1), f.2.2) p := fun f p => loss_smp om tau t pm h f p
  have hR : ∀ f : Fl K b d, (cvA om tau d K b t).Rbar (popn pm h d) (smp pm h f) = RG om pm h (f.1, f.2.1) :=
    fun f => Rbar_smp hom tau t pm h f
  generalize cvA om tau d K b t = A at hl hR ⊢
  have e : ∀ f : Fl K b d, ((fun p => A.loss (smp pm h f) p ∅), A.Rbar (popn pm h d) (smp pm h f))
        = (tab om tau (uG pm h (f.1, f.2.1), f.2.2), RG om pm h (f.1, f.2.1)) := fun f =>
    Prod.ext (funext fun p => hl f p) (hR f)
  rw [← map_smp, ← flM_split, Measure.map_map (measurable_tR _ _) (measurable_smp pm h),
    Measure.map_map (measurable_tG' hom tau pm h) ms]
  exact congrArg (fun φ => (flM K b d).map φ) (funext e)

/-- Mean error of replacing the target by `e^{-ω²/2} η̄`. -/
noncomputable def rho (om : ℝ) (pm : Pm) (K b d : ℕ) : ℝ :=
  (om + om ^ 2 / 4) * ((pm.be true ^ 2 + pm.ga true ^ 2) / Lr K b) + om ^ 2 / 4 * (c4 / d)

/-- Interval endpoint after rescaling. -/
noncomputable def lo {𝒰 : Type*} (om tau η₀ : ℝ) (A : (Pt K b → ℝ) × 𝒰 → ℝ) (r : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) : ℝ :=
  (A (tab om tau (r.1, r.2.1), r.2.2) - η₀) / Real.exp (-(om ^ 2 / 2))

noncomputable def hi {𝒰 : Type*} (om tau η₀ : ℝ) (B : (Pt K b → ℝ) × 𝒰 → ℝ) (r : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) : ℝ :=
  (B (tab om tau (r.1, r.2.1), r.2.2) + η₀) / Real.exp (-(om ^ 2 / 2))

lemma measurable_reT {𝒰 : Type*} [MeasurableSpace 𝒰] (om tau : ℝ) :
    Measurable fun r : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰) => (tab om tau (r.1, r.2.1), r.2.2) :=
  ((measurable_tab om tau).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd)

lemma measurable_lo {𝒰 : Type*} [MeasurableSpace 𝒰] (om tau η₀ : ℝ) {A : (Pt K b → ℝ) × 𝒰 → ℝ} (hA : Measurable A) :
    Measurable (lo om tau η₀ A) := ((hA.comp (measurable_reT om tau)).sub_const _).div_const _

lemma measurable_hi {𝒰 : Type*} [MeasurableSpace 𝒰] (om tau η₀ : ℝ) {B : (Pt K b → ℝ) × 𝒰 → ℝ} (hB : Measurable B) :
    Measurable (hi om tau η₀ B) := ((hB.comp (measurable_reT om tau)).add_const _).div_const _

theorem cover_transfer (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) {pm : Pm}
    (has : pm.a ^ 2 + pm.s ^ 2 = 1) (hN : Nrm pm K b d) {η₀ : ℝ} (hη : 0 < η₀) {α : ℝ}
    {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {A B : (Pt K b → ℝ) × 𝒰 → ℝ}
    (hA : Measurable A) (hB : Measurable B)
    (hcov : 1 - α ≤ ((sampleLaw K b (popn pm true d)).prod ν).real
      {q | A ((fun p => (cvA om tau d K b t).loss q.1 p ∅), q.2) ≤ (cvA om tau d K b t).Rbar (popn pm true d) q.1 ∧
        (cvA om tau d K b t).Rbar (popn pm true d) q.1 ≤ B ((fun p => (cvA om tau d K b t).loss q.1 p ∅), q.2)}) :
    1 - (α + rho om pm K b d / η₀) ≤ (((fgM K b d).map (uE pm true)).prod ((coins K b).prod ν)).real
      {q | lo om tau η₀ A (q.1.1, q.2) ≤ q.1.2 ∧ q.1.2 ≤ hi om tau η₀ B (q.1.1, q.2)} := by
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(om ^ 2 / 2)) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.exp_pos _
  let S : Set (((Pt K b → ℝ) × ℝ) × 𝒰) := {r | A (r.1.1, r.2) ≤ r.1.2 ∧ r.1.2 ≤ B (r.1.1, r.2)}
  have mS : MeasurableSet S := by
    have m1 : Measurable fun r : ((Pt K b → ℝ) × ℝ) × 𝒰 => A (r.1.1, r.2) :=
      hA.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have m2 : Measurable fun r : ((Pt K b → ℝ) × ℝ) × 𝒰 => B (r.1.1, r.2) :=
      hB.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have m3 : Measurable fun r : ((Pt K b → ℝ) × ℝ) × 𝒰 => r.1.2 := measurable_snd.comp measurable_fst
    exact (measurableSet_le m1 m3).inter (measurableSet_le m3 m2)
  have h1 := real_seed (sampleLaw K b (popn pm true d)) ν (measurable_tR (cvA om tau d K b t) (popn pm true d)) mS
  have h2 := real_seed ((fgM K b d).prod (coins K b)) ν (measurable_tG' (K := K) (b := b) (d := d) hom tau pm true) mS
  rw [map_tR hom, ← h2] at h1
  have h3 : 1 - α ≤ (((fgM K b d).prod (coins K b)).prod ν).real
      {q | (((tab om tau (uG pm true q.1.1, q.1.2), RG om pm true q.1.1), q.2) : ((Pt K b → ℝ) × ℝ) × 𝒰) ∈ S} := by
    rw [← h1]; exact hcov
  obtain ⟨g1, g2⟩ := integral_RG_sub (d := d) hK hb hd hom has hN true
  let Df : Fg K b d → ℝ := fun q => |RG om pm true q - Real.exp (-(om ^ 2 / 2)) * mn (etaF pm true q.2)|
  have h4 : (fgM K b d).real {q | η₀ ≤ Df q} ≤ rho om pm K b d / η₀ := by
    have h5 := mul_meas_ge_le_integral_of_nonneg (μ := fgM K b d) (f := Df) (ae_of_all _ fun q => abs_nonneg _) g1 η₀
    rw [le_div_iff₀ hη, mul_comm]
    exact h5.trans g2
  have mD : Measurable Df := by
    have m1 : Measurable fun q : Fg K b d => mn (etaF pm true q.2) := by
      have : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
      exact this.comp ((measurable_etaF pm true).comp measurable_snd)
    exact ((measurable_RG hom pm true).sub (m1.const_mul _)).abs
  have h6 : (((fgM K b d).prod (coins K b)).prod ν).real {q | η₀ ≤ Df q.1.1} ≤ rho om pm K b d / η₀ := by
    have e : (((fgM K b d).prod (coins K b)).prod ν).map (fun q => q.1.1) = fgM K b d := by
      have e1 : (((fgM K b d).prod (coins K b)).prod ν).map Prod.fst = (fgM K b d).prod (coins K b) := measurePreserving_fst.map_eq
      have e2 : ((fgM K b d).prod (coins K b)).map Prod.fst = fgM K b d := measurePreserving_fst.map_eq
      have e3 : (fun q : (Fg K b d × (Pt K b → Bool)) × 𝒰 => q.1.1) = Prod.fst ∘ Prod.fst := rfl
      rw [e3, ← Measure.map_map measurable_fst measurable_fst, e1, e2]
    have e4 := map_measureReal_apply (μ := ((fgM K b d).prod (coins K b)).prod ν) (f := fun q => q.1.1)
      (measurable_fst.comp measurable_fst) (measurableSet_le measurable_const mD : MeasurableSet {q | η₀ ≤ Df q})
    rw [e] at e4
    exact e4.symm.le.trans h4
  let S' : Set (((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰)) :=
    {q | lo om tau η₀ A (q.1.1, q.2) ≤ q.1.2 ∧ q.1.2 ≤ hi om tau η₀ B (q.1.1, q.2)}
  have mS' : MeasurableSet S' := by
    have m0 : Measurable fun q : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => (q.1.1, q.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have m3 : Measurable fun q : ((Pt K b → ℝ) × ℝ) × ((Pt K b → Bool) × 𝒰) => q.1.2 := measurable_snd.comp measurable_fst
    exact (measurableSet_le ((measurable_lo om tau η₀ hA).comp m0) m3).inter
      (measurableSet_le m3 ((measurable_hi om tau η₀ hB).comp m0))
  have h7 := real_seed (fgM K b d) ((coins K b).prod ν) (measurable_uE (d := d) pm true) mS'
  have mE : Measurable fun q : Fg K b d × ((Pt K b → Bool) × 𝒰) => (uE pm true q.1, q.2) :=
    ((measurable_uE pm true).comp measurable_fst).prodMk measurable_snd
  have h8 : (((fgM K b d).prod (coins K b)).prod ν).map MeasurableEquiv.prodAssoc = (fgM K b d).prod ((coins K b).prod ν) :=
    (measurePreserving_prodAssoc (fgM K b d) (coins K b) ν).map_eq
  have h9 := map_measureReal_apply (μ := ((fgM K b d).prod (coins K b)).prod ν)
    (MeasurableEquiv.prodAssoc (α := Fg K b d) (β := Pt K b → Bool) (γ := 𝒰)).measurable (mE mS')
  rw [h8] at h9
  have h10 : (((fgM K b d).map (uE pm true)).prod ((coins K b).prod ν)).real S'
      = (((fgM K b d).prod (coins K b)).prod ν).real
        (MeasurableEquiv.prodAssoc ⁻¹' ((fun q : Fg K b d × ((Pt K b → Bool) × 𝒰) => (uE pm true q.1, q.2)) ⁻¹' S')) := by
    rw [← h7]; exact h9
  show _ ≤ (((fgM K b d).map (uE pm true)).prod ((coins K b).prod ν)).real S'
  rw [h10]
  have hsub : {q : (Fg K b d × (Pt K b → Bool)) × 𝒰 |
        (((tab om tau (uG pm true q.1.1, q.1.2), RG om pm true q.1.1), q.2) : ((Pt K b → ℝ) × ℝ) × 𝒰) ∈ S}
      ⊆ (MeasurableEquiv.prodAssoc ⁻¹' ((fun q : Fg K b d × ((Pt K b → Bool) × 𝒰) => (uE pm true q.1, q.2)) ⁻¹' S'))
        ∪ {q | η₀ ≤ Df q.1.1} := by
    intro q hq
    by_cases hD : η₀ ≤ Df q.1.1
    · exact Or.inr hD
    · refine Or.inl ?_
      obtain ⟨a1, a2⟩ : A (tab om tau (uG pm true q.1.1, q.1.2), q.2) ≤ RG om pm true q.1.1 ∧
        RG om pm true q.1.1 ≤ B (tab om tau (uG pm true q.1.1, q.1.2), q.2) := hq
      have a3 : |RG om pm true q.1.1 - c * mn (etaF pm true q.1.1.2)| < η₀ := by rw [hc]; exact not_le.1 hD
      rw [abs_lt] at a3
      show (A (tab om tau (uG pm true q.1.1, q.1.2), q.2) - η₀) / Real.exp (-(om ^ 2 / 2)) ≤ mn (etaF pm true q.1.1.2) ∧
        mn (etaF pm true q.1.1.2) ≤ (B (tab om tau (uG pm true q.1.1, q.1.2), q.2) + η₀) / Real.exp (-(om ^ 2 / 2))
      rw [← hc, div_le_iff₀ hc0, le_div_iff₀ hc0, mul_comm _ c]
      constructor <;> linarith [a3.1, a3.2]
  have h11 := (measureReal_mono (μ := ((fgM K b d).prod (coins K b)).prod ν) hsub).trans (measureReal_union_le _ _)
  linarith

theorem width_transfer {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) (pm : Pm) {η₀ : ℝ} (_hη : 0 < η₀)
    {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {A B : (Pt K b → ℝ) × 𝒰 → ℝ}
    (hA : Measurable A) (hB : Measurable B) :
    ∫⁻ q, ENNReal.ofReal (hi om tau η₀ B q - lo om tau η₀ A q)
        ∂((fgM K b d).map fun q => (uE pm false q).1).prod ((coins K b).prod ν)
      ≤ ENNReal.ofReal (Real.exp (-(om ^ 2 / 2)))⁻¹ * (∫⁻ q, ENNReal.ofReal
          (B ((fun p => (cvA om tau d K b t).loss q.1 p ∅), q.2) - A ((fun p => (cvA om tau d K b t).loss q.1 p ∅), q.2))
            ∂(sampleLaw K b (popn pm false d)).prod ν + ENNReal.ofReal (2 * η₀)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(om ^ 2 / 2)) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.exp_pos _
  let W : (Pt K b → ℝ) × 𝒰 → ℝ≥0∞ := fun r => ENNReal.ofReal (B r - A r)
  have mW : Measurable W := (hB.sub hA).ennreal_ofReal
  let g : ((Pt K b → ℝ) × ℝ) × 𝒰 → ℝ≥0∞ := fun r => W (r.1.1, r.2)
  have mg : Measurable g := mW.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h1 := lintegral_seed (sampleLaw K b (popn pm false d)) ν (measurable_tR (cvA om tau d K b t) (popn pm false d)) mg
  have h2 := lintegral_seed ((fgM K b d).prod (coins K b)) ν (measurable_tG' (K := K) (b := b) (d := d) hom tau pm false) mg
  rw [map_tR hom, ← h2] at h1
  have mH : Measurable fun q : (Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰) => ENNReal.ofReal (hi om tau η₀ B q - lo om tau η₀ A q) :=
    ((measurable_hi om tau η₀ hB).sub (measurable_lo om tau η₀ hA)).ennreal_ofReal
  have h3 := lintegral_seed (fgM K b d) ((coins K b).prod ν) (measurable_uG (d := d) pm false) mH
  have h4 : ∫⁻ q, ENNReal.ofReal (hi om tau η₀ B (uG pm false q.1, q.2) - lo om tau η₀ A (uG pm false q.1, q.2))
        ∂(fgM K b d).prod ((coins K b).prod ν)
      = ∫⁻ r, ENNReal.ofReal (hi om tau η₀ B (uG pm false r.1.1, (r.1.2, r.2)) - lo om tau η₀ A (uG pm false r.1.1, (r.1.2, r.2)))
        ∂((fgM K b d).prod (coins K b)).prod ν :=
    ((measurePreserving_prodAssoc (fgM K b d) (coins K b) ν).lintegral_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding
      (fun q => ENNReal.ofReal (hi om tau η₀ B (uG pm false q.1, q.2) - lo om tau η₀ A (uG pm false q.1, q.2)))).symm
  have h5 : (fgM K b d).map (fun q => (uE pm false q).1) = (fgM K b d).map (uG pm false) := rfl
  rw [h5, ← h3, h4]
  have h6 : ∀ r : (Fg K b d × (Pt K b → Bool)) × 𝒰,
      ENNReal.ofReal (hi om tau η₀ B (uG pm false r.1.1, (r.1.2, r.2)) - lo om tau η₀ A (uG pm false r.1.1, (r.1.2, r.2)))
        ≤ ENNReal.ofReal c⁻¹ * (g ((tab om tau (uG pm false r.1.1, r.1.2), RG om pm false r.1.1), r.2) + ENNReal.ofReal (2 * η₀)) := by
    intro r
    have e : hi om tau η₀ B (uG pm false r.1.1, (r.1.2, r.2)) - lo om tau η₀ A (uG pm false r.1.1, (r.1.2, r.2))
        = c⁻¹ * ((B (tab om tau (uG pm false r.1.1, r.1.2), r.2) - A (tab om tau (uG pm false r.1.1, r.1.2), r.2)) + 2 * η₀) := by
      unfold hi lo; rw [← hc]; field_simp; ring
    rw [e, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right ENNReal.ofReal_add_le _
  refine (lintegral_mono h6).trans (le_of_eq ?_)
  have mG : Measurable fun r : (Fg K b d × (Pt K b → Bool)) × 𝒰 =>
      g ((tab om tau (uG pm false r.1.1, r.1.2), RG om pm false r.1.1), r.2) :=
    mg.comp (((measurable_tG' hom tau pm false).comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_const_mul _ (mG.add_const _), lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    ← h1, ← hc]

theorem core_lower (hK : 2 ≤ K) (hb : 1 ≤ b) (hd : 0 < d) {om : ℝ} (hom : 0 < om) (tau : ℝ) (t : ℕ) {pm : Pm} (hg : pm.Good)
    (has : pm.a ^ 2 + pm.s ^ 2 = 1) (hN : Nrm pm K b d) {η₀ : ℝ} (hη : 0 < η₀) {α : ℝ}
    {𝒰 : Type*} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] {A B : (Pt K b → ℝ) × 𝒰 → ℝ}
    (hA : Measurable A) (hB : Measurable B)
    (hcov : 1 - α ≤ ((sampleLaw K b (popn pm true d)).prod ν).real
      {q | A ((fun p => (cvA om tau d K b t).loss q.1 p ∅), q.2) ≤ (cvA om tau d K b t).Rbar (popn pm true d) q.1 ∧
        (cvA om tau d K b t).Rbar (popn pm true d) q.1 ≤ B ((fun p => (cvA om tau d K b t).loss q.1 p ∅), q.2)}) :
    ENNReal.ofReal (Real.exp (-(om ^ 2 / 2)) * (2 * √((2 * pm.a ^ 2 + pm.s ^ 2) / ((K : ℝ) * b))
        * zq ((α + rho om pm K b d / η₀ + e1 K b d + (e1 K b d + wErr d K)) / 2)) - 2 * η₀)
      ≤ ∫⁻ q, ENNReal.ofReal
          (B ((fun p => (cvA om tau d K b t).loss q.1 p ∅), q.2) - A ((fun p => (cvA om tau d K b t).loss q.1 p ∅), q.2))
            ∂(sampleLaw K b (popn pm false d)).prod ν := by
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(om ^ 2 / 2)) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.exp_pos _
  have hn := nr_pos hK hb
  have hv0 : 0 < (2 * pm.a ^ 2 + pm.s ^ 2) / ((K : ℝ) * b) := by
    have : 0 < 2 * pm.a ^ 2 + pm.s ^ 2 := by nlinarith [sq_nonneg pm.a]
    positivity
  have hv : Real.toNNReal ((2 * pm.a ^ 2 + pm.s ^ 2) / ((K : ℝ) * b)) ≠ 0 := (Real.toNNReal_pos.2 hv0).ne'
  have mgn : Measurable (mn : (Pt K b → ℝ) → ℝ) := by unfold mn; fun_prop
  have i1 : IsProbabilityMeasure ((fgM K b d).map fun q => (uE pm false q).1) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp (measurable_uE pm false)).aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure ((fgM K b d).map (uE pm true)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_uE pm true).aemeasurable).2 inferInstance
  have h1 := cover_transfer hK hb hd hom tau t has hN hη ν hA hB hcov
  have h2 := interval_width_lower_bound _ (Qt pm K b) _ ((coins K b).prod ν) mgn hv (tv_easy hK hb hd hg hN).symm
    (tv_hard hK hb hd hg hN) (measurable_lo om tau η₀ hA) (measurable_hi om tau η₀ hB) h1
  have h3 := h2.trans (width_transfer hom tau t pm hη ν hA hB)
  rw [Real.coe_toNNReal _ hv0.le, ← hc] at h3
  rw [← hc]
  obtain ⟨Wd, hW⟩ : ∃ Wd, Wd = ∫⁻ q, ENNReal.ofReal
      (B ((fun p => (cvA om tau d K b t).loss q.1 p ∅), q.2) - A ((fun p => (cvA om tau d K b t).loss q.1 p ∅), q.2))
        ∂(sampleLaw K b (popn pm false d)).prod ν := ⟨_, rfl⟩
  rw [← hW] at h3 ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * √((2 * pm.a ^ 2 + pm.s ^ 2) / ((K : ℝ) * b))
      * zq ((α + rho om pm K b d / η₀ + e1 K b d + (e1 K b d + wErr d K)) / 2) := ⟨_, rfl⟩
  rw [← hX] at h3 ⊢
  have h4 : ENNReal.ofReal (c * X) ≤ Wd + ENNReal.ofReal (2 * η₀) := by
    rw [ENNReal.ofReal_mul hc0.le]
    refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc0.le, mul_inv_cancel₀ hc0.ne', ENNReal.ofReal_one, one_mul]
  rw [ENNReal.ofReal_sub _ (by positivity)]
  exact tsub_le_iff_right.2 h4

end
end NetPrice
