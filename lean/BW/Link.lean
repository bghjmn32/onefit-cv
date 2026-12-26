import BW.Reduce
/-! # The interface between black-box quantities and the base problem -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

/-- The public evaluation loss: 1 for a wrong label. -/
def ev01 (o y : Bool) : ℝ := if o = y then 0 else 1

lemma lossOf_ev01 {X : Type*} (A : Clf X) : lossOf A ev01 = err01 A := rfl

/-- The interval given by two endpoints, as a confidence set. -/
def Reg {S : Type*} (lo hi : S → ℝ) : Set (S × ℝ) := {x | lo x.1 ≤ x.2 ∧ x.2 ≤ hi x.1}

lemma measurableSet_Reg {S : Type*} [MeasurableSpace S] {lo hi : S → ℝ} (hl : Measurable lo) (hh : Measurable hi) :
    MeasurableSet (Reg lo hi) :=
  (measurableSet_le (hl.comp measurable_fst) measurable_snd).inter (measurableSet_le measurable_snd (hh.comp measurable_fst))

lemma volume_Reg {S : Type*} (lo hi : S → ℝ) (s : S) : volume {r : ℝ | (s, r) ∈ Reg lo hi} = ENNReal.ofReal (hi s - lo s) := by
  have : {r : ℝ | (s, r) ∈ Reg lo hi} = Icc (lo s) (hi s) := rfl
  rw [this, Real.volume_Icc]

section
variable {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}
  {𝒰 : Type} [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]

lemma sample_popB (ω : Om M H 𝒵) :
    MeasurePreserving (fun (j : Pt K b → Fin M) t => pt ω (j t)) (sampleLaw K b (unf M)) (sampleLaw K b (popB ω)) :=
  measurePreserving_pi _ _ fun _ => ⟨measurable_pt ω, rfl⟩

lemma member_lint (ω : Om M H 𝒵) {F : (OS K b M H × 𝒰) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F ((obs (bbR β ω) q.1, q.2), Rbar (err01 (bbR β ω)) (popB ω) q.1) ∂((sampleLaw K b (popB ω)).prod ν)
      = ∫⁻ j, ∫⁻ u, F ((ObsJ β ω j, u), RmJ β ω.1 j) ∂ν ∂sampleLaw K b (unf M) := by
  have mf : Measurable fun q : (Pt K b → Xin M H × Bool) × 𝒰 =>
      F ((obs (bbR β ω) q.1, q.2), Rbar (err01 (bbR β ω)) (popB ω) q.1) := by
    have m1 : Measurable fun d : Pt K b → Xin M H × Bool => obs (bbR β ω) d := Measurable.of_discrete
    have m2 : Measurable fun d : Pt K b → Xin M H × Bool => Rbar (err01 (bbR β ω)) (popB ω) d := Measurable.of_discrete
    exact hF.comp (((m1.comp measurable_fst).prodMk measurable_snd).prodMk (m2.comp measurable_fst))
  rw [lintegral_prod _ mf.aemeasurable, ← (sample_popB ω).map_eq, lintegral_map mf.lintegral_prod_right' (sample_popB ω).measurable]
  refine lintegral_congr fun j => lintegral_congr fun u => ?_
  have e1 : obs (bbR β ω) (fun t => pt ω (j t)) = ObsJ β ω j := obs_eq β ω j
  have e2 : Rbar (err01 (bbR β ω)) (popB ω) (fun t => pt ω (j t)) = RmJ β ω.1 j := by
    unfold Rbar RmJ; rw [risk_pt]
  rw [e1, e2]

/-- The 0/1 bits of a loss table. -/
noncomputable def bitsOf (T : Pt K b → ℝ) : Pt K b → Bool := fun t => decide (T t = 1)

lemma measurable_bitsOf : Measurable (bitsOf : (Pt K b → ℝ) → Pt K b → Bool) := by
  refine Measurable.of_eval fun t => ?_
  have h : MeasurableSet {T : Pt K b → ℝ | T t = 1} := measurableSet_eq_fun (measurable_pi_apply t) measurable_const
  exact measurable_to_bool (by
    have : (fun T : Pt K b → ℝ => bitsOf T t) ⁻¹' {true} = {T : Pt K b → ℝ | T t = 1} := by
      ext T; simp [bitsOf]
    rw [this]; exact h)

lemma bitsOf_table (s : Pt K b → 𝒵) : bitsOf (lossTable (ellB β) s) = tauB β s := by
  funext t
  unfold bitsOf tauB lossTable ellB bit
  cases β (trainSet s t.1) (s t) <;> simp

/-- The seed of an interval that reads only the base table: sample blocks, labels and decoy
outputs, together with the analyst's own seed. -/
abbrev Sd' (K b M H : ℕ) (𝒰 : Type) := ((Pt K b → Fin M) × Sd K M H) × 𝒰

noncomputable def sdLaw' (K b M H : ℕ) (ν : Measure 𝒰) : Measure (Sd' K b M H 𝒰) :=
  ((sampleLaw K b (unf M)).prod (sdLaw K M H)).prod ν

instance : IsProbabilityMeasure (sdLaw' K b M H ν) := by unfold sdLaw'; infer_instance

/-- Assembles an observation from (loss table, seed). -/
noncomputable def fake (x : (Pt K b → ℝ) × Sd' K b M H 𝒰) : OS K b M H × 𝒰 := (ObsI x.2.1.1 (bitsOf x.1) x.2.1.2, x.2.2)

lemma measurable_fake : Measurable (fake : (Pt K b → ℝ) × Sd' K b M H 𝒰 → OS K b M H × 𝒰) := by
  unfold fake
  have h : Measurable fun x : (Pt K b → ℝ) × Sd' K b M H 𝒰 => (x.2.1.1, bitsOf x.1, x.2.1.2) :=
    (measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_bitsOf.comp measurable_fst).prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  exact ((Measurable.of_discrete (f := fun w : (Pt K b → Fin M) × ((Pt K b → Bool) × Sd K M H) =>
    (ObsI w.1 w.2.1 w.2.2 : OS K b M H))).comp h).prodMk (measurable_snd.comp measurable_snd)

lemma base_lint (hβ : MeasB K b β) (P : Measure 𝒵) [IsProbabilityMeasure P]
    (mR : Measurable (Rbar (ellB β) P : (Pt K b → 𝒵) → ℝ)) {F : (OS K b M H × 𝒰) × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F (fake (lossTable (ellB β) q.1, q.2), Rbar (ellB β) P q.1) ∂((sampleLaw K b P).prod (sdLaw' K b M H ν))
      = ∫⁻ j, ∫⁻ s, ∫⁻ y, ∫⁻ u, F ((ObsI j (tauB β s) y, u), Rbar (ellB β) P s) ∂ν ∂sdLaw K M H ∂sampleLaw K b P
          ∂sampleLaw K b (unf M) := by
  let g : (Pt K b → 𝒵) × Sd' K b M H 𝒰 → ℝ≥0∞ := fun q => F ((ObsI q.2.1.1 (tauB β q.1) q.2.1.2, q.2.2), Rbar (ellB β) P q.1)
  have e0 : ∀ q : (Pt K b → 𝒵) × Sd' K b M H 𝒰, F (fake (lossTable (ellB β) q.1, q.2), Rbar (ellB β) P q.1) = g q := fun q => by
    simp only [g, fake, bitsOf_table]
  have mg : Measurable g := by
    have h : Measurable fun x : (Pt K b → 𝒵) × Sd' K b M H 𝒰 => (x.2.1.1, tauB β x.1, x.2.1.2) :=
      (measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
        (((measurable_tauB hβ).comp measurable_fst).prodMk (measurable_snd.comp (measurable_fst.comp measurable_snd)))
    have h2 := (Measurable.of_discrete (f := fun w : (Pt K b → Fin M) × ((Pt K b → Bool) × Sd K M H) =>
      (ObsI w.1 w.2.1 w.2.2 : OS K b M H))).comp h
    exact hF.comp ((h2.prodMk (measurable_snd.comp measurable_snd)).prodMk (mR.comp measurable_fst))
  simp_rw [e0]
  rw [lintegral_prod _ mg.aemeasurable]
  have e1 : ∀ s : Pt K b → 𝒵, ∫⁻ x, g (s, x) ∂sdLaw' K b M H ν
      = ∫⁻ j, ∫⁻ y, ∫⁻ u, g (s, ((j, y), u)) ∂ν ∂sdLaw K M H ∂sampleLaw K b (unf M) := fun s => by
    unfold sdLaw'
    have mgs : Measurable fun x : Sd' K b M H 𝒰 => g (s, x) := mg.comp measurable_prodMk_left
    rw [lintegral_prod _ mgs.aemeasurable]
    exact lintegral_prod (fun jy : (Pt K b → Fin M) × Sd K M H => ∫⁻ u, g (s, (jy, u)) ∂ν) Measurable.of_discrete.aemeasurable
  simp_rw [e1]
  have m2 : Measurable fun w : (Pt K b → 𝒵) × (Pt K b → Fin M) => ∫⁻ y, ∫⁻ u, g (w.1, ((w.2, y), u)) ∂ν ∂sdLaw K M H := by
    have m3 : Measurable fun v : ((Pt K b → 𝒵) × (Pt K b → Fin M)) × Sd K M H => ∫⁻ u, g (v.1.1, ((v.1.2, v.2), u)) ∂ν := by
      have m4 : Measurable fun z : (((Pt K b → 𝒵) × (Pt K b → Fin M)) × Sd K M H) × 𝒰 => g (z.1.1.1, ((z.1.1.2, z.1.2), z.2)) :=
        mg.comp (by fun_prop)
      exact m4.lintegral_prod_right'
    exact m3.lintegral_prod_right'
  exact lintegral_lintegral_swap m2.aemeasurable

end
end PriceOfTable.BW
