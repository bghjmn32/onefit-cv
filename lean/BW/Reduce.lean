import BW.Conc
/-! # Reduction to intervals that read only the loss table and a seed -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

/-- The observation space (a finite set). -/
abbrev OS (K b M H : ℕ) := ObsSpace K b (Xin M H) Bool Bool
/-- The seed of the ideal world: the labels and the visible parts of the blocks. -/
abbrev Sd (K M H : ℕ) := (Fin M → Bool) × (Fin M → Vis K H)

section defs
variable {K b M H : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- The prior on the hidden table. -/
noncomputable def LamO (M H : ℕ) (P : Measure 𝒵) : Measure (Om M H 𝒵) :=
  (Measure.pi fun _ : Fin M => P).prod ((Measure.pi fun _ : Fin M => coin).prod (Measure.pi fun _ : Fin M => decLaw M H))

/-- Law of the ideal seed. -/
noncomputable def sdLaw (K M H : ℕ) : Measure (Sd K M H) :=
  (Measure.pi fun _ : Fin M => coin).prod (Measure.pi fun _ : Fin M => visLaw K H)

instance [NeZero H] (P : Measure 𝒵) [IsProbabilityMeasure P] : IsProbabilityMeasure (LamO M H P) := by unfold LamO; infer_instance
instance [NeZero H] : IsProbabilityMeasure (sdLaw K M H) := by unfold sdLaw; infer_instance

/-- The observation of the member `ω` when the sample blocks are `j`. -/
def ObsJ [NeZero H] (β : Multiset 𝒵 → 𝒵 → Bool) (ω : Om M H 𝒵) (j : Pt K b → Fin M) : OS K b M H :=
  Ob j ω.2.1 fun i => visR1 j ω.2.1 (bZ β ω.1 j) i (ω.2.2 i)

/-- The target of the member. -/
noncomputable def RmJ (β : Multiset 𝒵 → 𝒵 → Bool) (Z : Fin M → 𝒵) (j : Pt K b → Fin M) : ℝ :=
  (∑ k, rskB j (bZ β Z j) k) / K

/-- The ideal observation: it uses only the 0/1 bits of the loss table and an independent seed. -/
def ObsI [NeZero H] (j : Pt K b → Fin M) (τ : Pt K b → Bool) (y : Sd K M H) : OS K b M H :=
  Ob j y.1 fun i => visI1 j y.1 τ i (y.2 i)

/-- The cost of the replacement. -/
noncomputable def epsH (K M H : ℕ) : ℝ := M * √(2 ^ (K + 1) / H)

lemma epsH_nonneg (K M H : ℕ) : 0 ≤ epsH K M H := by unfold epsH; positivity

/-- Measurability of the rule: the error bit of every model is measurable in (training features,
test features). -/
def MeasB (K b : ℕ) (β : Multiset 𝒵 → 𝒵 → Bool) : Prop :=
  ∀ m : Md K, Measurable fun q : (Pt K b → 𝒵) × 𝒵 => β ((setO K b m).val.map q.1) q.2

end defs

section
variable {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type*} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}

lemma measurable_pull (j : Pt K b → Fin M) : Measurable fun Z : Fin M → 𝒵 => (fun t => Z (j t) : Pt K b → 𝒵) :=
  Measurable.of_eval fun t => measurable_pi_apply (j t)

lemma measurable_bZ (hβ : MeasB K b β) (j : Pt K b → Fin M) : Measurable fun Z : Fin M → 𝒵 => bZ β Z j :=
  Measurable.of_eval fun m => Measurable.of_eval fun i => (hβ m).comp ((measurable_pull j).prodMk (measurable_pi_apply i))

lemma measurable_ObsJ (hβ : MeasB K b β) (j : Pt K b → Fin M) : Measurable fun ω : Om M H 𝒵 => ObsJ β ω j := by
  have h : Measurable fun ω : Om M H 𝒵 => (bZ β ω.1 j, ω.2) := ((measurable_bZ hβ j).comp measurable_fst).prodMk measurable_snd
  exact (Measurable.of_discrete (f := fun w : (Md K → Fin M → Bool) × ((Fin M → Bool) × (Fin M → Dec M H)) =>
    (Ob j w.2.1 fun i => visR1 j w.2.1 w.1 i (w.2.2 i) : OS K b M H))).comp h

lemma measurable_RmJ (hβ : MeasB K b β) (j : Pt K b → Fin M) : Measurable fun Z : Fin M → 𝒵 => RmJ β Z j :=
  (Measurable.of_discrete (f := fun B : Md K → Fin M → Bool => (∑ k, rskB j B k) / K)).comp (measurable_bZ hβ j)

lemma measurable_tauB (hβ : MeasB K b β) : Measurable (tauB β : (Pt K b → 𝒵) → Pt K b → Bool) :=
  Measurable.of_eval fun t => (hβ (some t.1)).comp (measurable_id.prodMk (measurable_pi_apply t))

lemma swap_le (hb : 0 < b) (Z : Fin M → 𝒵) (Y : Fin M → Bool) {j : Pt K b → Fin M} (hj : Function.Injective j)
    (G : OS K b M H → ℝ≥0∞) (hG : ∀ o, G o ≤ 1) :
    (∫⁻ c, G (Ob j Y fun i => visR1 j Y (bZ β Z j) i (c i)) ∂(Measure.pi fun _ : Fin M => decLaw M H)
      ≤ ∫⁻ d, G (Ob j Y fun i => visI1 j Y (tauB β fun t => Z (j t)) i (d i)) ∂(Measure.pi fun _ : Fin M => visLaw K H)
        + ENNReal.ofReal (epsH K M H)) ∧
    (∫⁻ d, G (Ob j Y fun i => visI1 j Y (tauB β fun t => Z (j t)) i (d i)) ∂(Measure.pi fun _ : Fin M => visLaw K H)
      ≤ ∫⁻ c, G (Ob j Y fun i => visR1 j Y (bZ β Z j) i (c i)) ∂(Measure.pi fun _ : Fin M => decLaw M H)
        + ENNReal.ofReal (epsH K M H)) := by
  have tv := vis_tv (H := H) hb Y (bZ β Z j) hj (τ := tauB β fun t => Z (j t)) fun t => rfl
  have m1 : Measurable fun (c : Fin M → Dec M H) i => visR1 j Y (bZ β Z j) i (c i) := Measurable.of_discrete
  have m2 : Measurable fun (d : Fin M → Vis K H) i => visI1 j Y (tauB β fun t => Z (j t)) i (d i) := Measurable.of_discrete
  have p1 := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun _ : Fin M => decLaw M H) m1.aemeasurable).2 inferInstance
  have p2 := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun _ : Fin M => visLaw K H) m2.aemeasurable).2 inferInstance
  have mG : Measurable fun v : Fin M → Vis K H => G (Ob j Y v) := Measurable.of_discrete
  have a := tv.lintegral_le mG fun v => hG _
  have b' := tv.symm.lintegral_le mG fun v => hG _
  rw [lintegral_map mG m1, lintegral_map mG m2] at a b'
  exact ⟨a, b'⟩

variable (P : Measure 𝒵) [IsProbabilityMeasure P]

lemma lint_ω {f : Om M H 𝒵 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂LamO M H P = ∫⁻ Z, ∫⁻ Y, ∫⁻ c, f (Z, Y, c) ∂(Measure.pi fun _ : Fin M => decLaw M H)
      ∂(Measure.pi fun _ : Fin M => coin) ∂(Measure.pi fun _ : Fin M => P) := by
  unfold LamO
  rw [lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun Z => ?_
  exact lintegral_prod (fun y => f (Z, y)) Measurable.of_discrete.aemeasurable

lemma lint_sd (f : Sd K M H → ℝ≥0∞) :
    ∫⁻ y, f y ∂sdLaw K M H = ∫⁻ Y, ∫⁻ d, f (Y, d) ∂(Measure.pi fun _ : Fin M => visLaw K H)
      ∂(Measure.pi fun _ : Fin M => coin) := by
  unfold sdLaw
  exact lintegral_prod f Measurable.of_discrete.aemeasurable

theorem real_le (hb : 0 < b) (hβ : MeasB K b β) {j : Pt K b → Fin M} (hj : Function.Injective j)
    {Ψ Ψ' : OS K b M H → ℝ → ℝ≥0∞} (mΨ : ∀ o, Measurable (Ψ o)) (mΨ' : ∀ o, Measurable (Ψ' o)) (h1 : ∀ o r, Ψ o r ≤ 1)
    {t : ℝ} (hΨ : ∀ o r r', |r - r'| ≤ t → Ψ o r ≤ Ψ' o r')
    (mR : Measurable (Rbar (ellB β) P : (Pt K b → 𝒵) → ℝ)) :
    ∫⁻ ω, Ψ (ObsJ β ω j) (RmJ β ω.1 j) ∂LamO M H P
      ≤ ∫⁻ s, ∫⁻ y, Ψ' (ObsI j (tauB β s) y) (Rbar (ellB β) P s) ∂sdLaw K M H ∂sampleLaw K b P
        + (Measure.pi fun _ : Fin M => P) {Z | t < |RmJ β Z j - Rbar (ellB β) P (fun t => Z (j t))|}
        + ENNReal.ofReal (epsH K M H) := by
  have jm : ∀ Φ : OS K b M H → ℝ → ℝ≥0∞, (∀ o, Measurable (Φ o)) → Measurable fun q : OS K b M H × ℝ => Φ q.1 q.2 :=
    fun Φ h => measurable_from_prod_countable_right h
  have mf : Measurable fun ω : Om M H 𝒵 => Ψ (ObsJ β ω j) (RmJ β ω.1 j) :=
    (jm Ψ mΨ).comp ((measurable_ObsJ hβ j).prodMk ((measurable_RmJ hβ j).comp measurable_fst))
  let bad : Set (Fin M → 𝒵) := {Z | t < |RmJ β Z j - Rbar (ellB β) P (fun t => Z (j t))|}
  have mbad : MeasurableSet bad :=
    measurableSet_lt measurable_const (measurable_norm.comp ((measurable_RmJ hβ j).sub (mR.comp (measurable_pull j))))
  let Q : (Pt K b → 𝒵) → ℝ≥0∞ := fun s => ∫⁻ y, Ψ' (ObsI j (tauB β s) y) (Rbar (ellB β) P s) ∂sdLaw K M H
  have mQ : Measurable Q := by
    have : Measurable fun q : (Pt K b → 𝒵) × Sd K M H => Ψ' (ObsI j (tauB β q.1) q.2) (Rbar (ellB β) P q.1) := by
      refine measurable_from_prod_countable_left fun y => ?_
      exact (jm Ψ' mΨ').comp (((Measurable.of_discrete (f := fun τ : Pt K b → Bool => ObsI j τ y)).comp (measurable_tauB hβ)).prodMk mR)
    exact this.lintegral_prod_right'
  have step : ∀ Z : Fin M → 𝒵, ∫⁻ Y, ∫⁻ c, Ψ (ObsJ β (Z, Y, c) j) (RmJ β Z j) ∂(Measure.pi fun _ : Fin M => decLaw M H)
      ∂(Measure.pi fun _ : Fin M => coin) ≤ Q (fun t => Z (j t)) + bad.indicator 1 Z + ENNReal.ofReal (epsH K M H) := by
    intro Z
    calc ∫⁻ Y, ∫⁻ c, Ψ (ObsJ β (Z, Y, c) j) (RmJ β Z j) ∂(Measure.pi fun _ : Fin M => decLaw M H) ∂(Measure.pi fun _ : Fin M => coin)
        ≤ ∫⁻ Y, (∫⁻ d, Ψ (ObsI j (tauB β fun t => Z (j t)) (Y, d)) (RmJ β Z j) ∂(Measure.pi fun _ : Fin M => visLaw K H)
            + ENNReal.ofReal (epsH K M H)) ∂(Measure.pi fun _ : Fin M => coin) :=
          lintegral_mono fun Y => (swap_le hb Z Y hj (fun o => Ψ o (RmJ β Z j)) fun o => h1 _ _).1
      _ = ∫⁻ y, Ψ (ObsI j (tauB β fun t => Z (j t)) y) (RmJ β Z j) ∂sdLaw K M H + ENNReal.ofReal (epsH K M H) := by
          rw [lintegral_add_right _ measurable_const, lint_sd]; simp
      _ ≤ _ := by
          gcongr
          by_cases hZ : Z ∈ bad
          · refine le_trans ?_ le_add_self
            rw [indicator_of_mem hZ]
            calc _ ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂sdLaw K M H := lintegral_mono fun y => h1 _ _
              _ = _ := by simp
          · refine le_trans ?_ le_self_add
            exact lintegral_mono fun y => hΨ _ _ _ (not_lt.1 hZ)
  calc ∫⁻ ω, Ψ (ObsJ β ω j) (RmJ β ω.1 j) ∂LamO M H P
      = ∫⁻ Z, ∫⁻ Y, ∫⁻ c, Ψ (ObsJ β (Z, Y, c) j) (RmJ β Z j) ∂(Measure.pi fun _ : Fin M => decLaw M H)
          ∂(Measure.pi fun _ : Fin M => coin) ∂(Measure.pi fun _ : Fin M => P) := lint_ω P mf
    _ ≤ ∫⁻ Z, (Q (fun t => Z (j t)) + bad.indicator 1 Z + ENNReal.ofReal (epsH K M H)) ∂(Measure.pi fun _ : Fin M => P) :=
        lintegral_mono step
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (measurable_one.indicator mbad),
          lintegral_indicator_one mbad]
        have := (mp_comp_inj P hj).lintegral_comp mQ
        have e : ∫⁻ Z, Q (fun t => Z (j t)) ∂(Measure.pi fun _ : Fin M => P) = ∫⁻ s, Q s ∂sampleLaw K b P := this
        rw [e]; simp [Q, bad]

theorem ideal_le (hb : 0 < b) (hβ : MeasB K b β) {j : Pt K b → Fin M} (hj : Function.Injective j)
    {Φ : OS K b M H → ℝ≥0∞} (h1 : ∀ o, Φ o ≤ 1) :
    ∫⁻ s, ∫⁻ y, Φ (ObsI j (tauB β s) y) ∂sdLaw K M H ∂sampleLaw K b P
      ≤ ∫⁻ ω, Φ (ObsJ β ω j) ∂LamO M H P + ENNReal.ofReal (epsH K M H) := by
  have mf : Measurable fun ω : Om M H 𝒵 => Φ (ObsJ β ω j) :=
    (Measurable.of_discrete (f := Φ)).comp (measurable_ObsJ hβ j)
  let Q : (Pt K b → 𝒵) → ℝ≥0∞ := fun s => ∫⁻ y, Φ (ObsI j (tauB β s) y) ∂sdLaw K M H
  have mQ : Measurable Q := by
    have : Measurable fun q : (Pt K b → 𝒵) × Sd K M H => Φ (ObsI j (tauB β q.1) q.2) :=
      measurable_from_prod_countable_left fun y =>
        (Measurable.of_discrete (f := fun τ : Pt K b → Bool => Φ (ObsI j τ y))).comp (measurable_tauB hβ)
    exact this.lintegral_prod_right'
  have e : ∫⁻ Z, Q (fun t => Z (j t)) ∂(Measure.pi fun _ : Fin M => P) = ∫⁻ s, Q s ∂sampleLaw K b P :=
    (mp_comp_inj P hj).lintegral_comp mQ
  show ∫⁻ s, Q s ∂sampleLaw K b P ≤ _
  rw [← e, lint_ω P mf]
  calc ∫⁻ Z, Q (fun t => Z (j t)) ∂(Measure.pi fun _ : Fin M => P)
      ≤ ∫⁻ Z, (∫⁻ Y, ∫⁻ c, Φ (ObsJ β (Z, Y, c) j) ∂(Measure.pi fun _ : Fin M => decLaw M H)
          ∂(Measure.pi fun _ : Fin M => coin) + ENNReal.ofReal (epsH K M H)) ∂(Measure.pi fun _ : Fin M => P) := by
        refine lintegral_mono fun Z => ?_
        show ∫⁻ y, Φ (ObsI j (tauB β fun t => Z (j t)) y) ∂sdLaw K M H ≤ _
        rw [lint_sd]
        calc _ ≤ ∫⁻ Y, (∫⁻ c, Φ (ObsJ β (Z, Y, c) j) ∂(Measure.pi fun _ : Fin M => decLaw M H)
              + ENNReal.ofReal (epsH K M H)) ∂(Measure.pi fun _ : Fin M => coin) :=
              lintegral_mono fun Y => (swap_le hb Z Y hj Φ h1).2
          _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
    _ = _ := by rw [lintegral_add_right _ measurable_const]; simp

end
end PriceOfTable.BW
