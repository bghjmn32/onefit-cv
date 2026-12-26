import BB.Data
import BB.Lift
/-! # Averaging over the prior -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal

namespace PriceOfTable.BB

section Avg
variable {N K b : ℕ} {G : Type*} [AddCommGroup G] [MeasurableSpace G]

/-- The hidden quantity `ω`: the normal coordinates and the code book of the population. -/
abbrev Hid (N : ℕ) (G : Type*) := (Crd N → ℝ) × Book N G

/-- The prior: all hidden coordinates are independent standard normal and all keys are
independent with law `m`. -/
noncomputable def prior (N : ℕ) (m : Measure G) : Measure (Hid N G) := (stdG (Crd N)).prod (bookLaw N m)

instance (m : Measure G) [IsProbabilityMeasure m] : IsProbabilityMeasure (prior N m) := by
  unfold prior; infer_instance

/-- The learning rule of the member `ω`. -/
noncomputable def memR (K : ℕ) (enc : ℝ → G) (θ : ℝ) (π : HPar) (ω : Hid N G) :
    BBRule (Fin N) (Lab N G) (Out N G) := padRule enc θ (lam K θ π ω.1) ω.2

/-- The population of the member `ω`: the identifier is uniform and the label is the
corresponding row of the code book. It does not depend on the parameters `π`. -/
noncomputable def memP (ω : Hid N G) : Measure (Fin N × Lab N G) := padPop ω.2

variable [MeasurableAdd₂ G] [MeasurableSub₂ G]

omit [MeasurableSub₂ G] in
lemma measurable_obs_hid {enc : ℝ → G} (henc : Measurable enc) (θ : ℝ) (π : HPar) (i : Pt K b → Fin N) :
    Measurable fun ω : Hid N G => obs (memR K enc θ π ω) (dat i ω.2) := by
  have mt : Measurable fun γ : Crd N → ℝ => tab θ (lam K θ π γ) i := by
    refine Measurable.of_eval fun p => ?_
    unfold tab hid
    by_cases h : i p ∈ page i p.1
    · simp only [ite_eq_left h]; exact measurable_const
    · simp only [ite_eq_right h]; exact measurable_lam _ _ _ _ _
  have ms := measurable_shft henc (fun A x => measurable_lam (N := N) K θ π A x) i
  have e : (fun ω : Hid N G => obs (memR K enc θ π ω) (dat i ω.2))
      = fun ω => dcd enc θ i (tab θ (lam K θ π ω.1) i) (shft enc (lam K θ π ω.1) i + ω.2) := by
    funext ω; exact obs_eq_dcd enc θ _ ω.2 i
  rw [e]
  exact (measurable_dcd henc θ i).comp ((mt.comp measurable_fst).prodMk
    ((ms.comp measurable_fst).add measurable_snd))

omit [MeasurableAdd₂ G] [MeasurableSub₂ G] [MeasurableSpace G] [AddCommGroup G] in
lemma measurable_tgt_hid [NeZero N] (hK : 1 ≤ K) (θ : ℝ) (π : HPar) (i : Pt K b → Fin N) :
    Measurable fun γ : Crd N → ℝ => tgt θ (lam K θ π γ) i := by
  simp only [tgt_lam hK]
  exact (measurable_dot _).const_add θ

variable (m : Measure G) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]

omit [MeasurableSub₂ G] in
lemma pad_mem {enc : ℝ → G} (henc : Measurable enc) (θ : ℝ) (π : HPar) (i : Pt K b → Fin N) :
    (prior N m).map (fun ω => (ω.1, obs (memR K enc θ π ω) (dat i ω.2)))
      = (prior N m).map (fun ω => (ω.1, dcd enc θ i (tab θ (lam K θ π ω.1) i) ω.2)) :=
  one_time_pad m (stdG (Crd N)) henc θ (fun A x => measurable_lam (N := N) K θ π A x) i

omit [MeasurableSub₂ G] in
lemma obs_law {enc : ℝ → G} (henc : Measurable enc) (θ : ℝ) (π : HPar) {i : Pt K b → Fin N}
    (hi : Function.Injective i) :
    (prior N m).map (fun ω => obs (memR K enc θ π ω) (dat i ω.2))
      = (((stdG (Crd N)).map fun γ p => θ + tV π i p ⬝ᵥ γ).prod (bookLaw N m)).map
          fun q => dcd enc θ i q.1 q.2 := by
  have h := pad_mem m henc θ π i
  have mt : Measurable fun γ : Crd N → ℝ => fun p : Pt K b => θ + tV π i p ⬝ᵥ γ :=
    Measurable.of_eval fun p => (measurable_dot _).const_add θ
  have mo := measurable_obs_hid (N := N) (K := K) (b := b) henc θ π i
  have md : Measurable fun ω : Hid N G => dcd enc θ i (tab θ (lam K θ π ω.1) i) ω.2 := by
    simp only [tab_lam hi]
    exact (measurable_dcd henc θ i).comp ((mt.comp measurable_fst).prodMk measurable_snd)
  have h2 := congrArg (Measure.map Prod.snd) h
  rw [Measure.map_map measurable_snd (measurable_fst.prodMk mo),
    Measure.map_map measurable_snd (measurable_fst.prodMk md)] at h2
  refine h2.trans ?_
  have h3 := Measure.map_prod_map (stdG (Crd N)) (bookLaw N m) mt measurable_id
  rw [Measure.map_id] at h3
  rw [prior, h3, Measure.map_map (measurable_dcd henc θ i) (mt.prodMap measurable_id)]
  congr 1
  funext ω
  simp only [Function.comp, tab_lam hi, Prod.map, id]

omit [MeasurableSub₂ G] in
theorem obs_law_eq {enc : ℝ → G} (henc : Measurable enc) (θ : ℝ) {π π' : HPar} {i : Pt K b → Fin N}
    (hi : Function.Injective i) (hG : ∀ p q, tV π i p ⬝ᵥ tV π i q = tV π' i p ⬝ᵥ tV π' i q) :
    (prior N m).map (fun ω => obs (memR K enc θ π ω) (dat i ω.2))
      = (prior N m).map (fun ω => obs (memR K enc θ π' ω) (dat i ω.2)) := by
  rw [obs_law m henc θ π hi, obs_law m henc θ π' hi]
  congr 2
  have h := map_dot_eq_of_gram (tV π i) (tV π' i) hG
  have ms : Measurable fun (t : Pt K b → ℝ) p => θ + t p := by fun_prop
  have m1 : ∀ π₁ : HPar, Measurable fun γ : Crd N → ℝ => fun p => tV π₁ i p ⬝ᵥ γ := fun π₁ =>
    Measurable.of_eval fun p => measurable_dot _
  have h2 := congrArg (Measure.map fun (t : Pt K b → ℝ) p => θ + t p) h
  rwa [Measure.map_map ms (m1 π), Measure.map_map ms (m1 π')] at h2

theorem joint_law [NeZero N] {enc : ℝ → G} (henc : Measurable enc) {dec : G → ℝ}
    (hdec : Measurable dec) (hed : ∀ r, dec (enc r) = r) (θ : ℝ) {π : HPar} {i : Pt K b → Fin N}
    (hi : Function.Injective i) (hK : 2 ≤ K) (hb : 1 ≤ b)
    (h0 : π.a0 ^ 2 + π.a1 ^ 2 + π.a1 ^ 2 * mu K b + π.β * π.a0 = 0) :
    ∃ (g : ObsSpace K b (Fin N) (Lab N G) (Out N G) → ℝ) (v : ℝ≥0), Measurable g ∧
      √((π.a0 ^ 2 + π.a1 ^ 2 + π.a1 ^ 2 * mu K b) / ((K : ℝ) * b))
        - √((π.a0 ^ 2 + π.a1 ^ 2 + (π.β ^ 2 + π.g ^ 2)) / N) ≤ √v ∧
      (prior N m).map (fun ω => (obs (memR K enc θ π ω) (dat i ω.2), tgt θ (lam K θ π ω.1) i))
        = gaussTarget ((prior N m).map fun ω => obs (memR K enc θ π ω) (dat i ω.2)) g v := by
  have hK1 : 1 ≤ K := by omega
  obtain ⟨c, v, hv, hlaw⟩ := target_gauss (tV π i) (tgtV π i) (idV π i) (dltV π i)
    (fun _ => ((K : ℝ) * b)⁻¹) (fun q => by rw [tV_idV hi hK hb, h0, mul_zero]) (tgtV_eq hK1 hb i)
  have mt : Measurable fun γ : Crd N → ℝ => fun p : Pt K b => θ + tV π i p ⬝ᵥ γ :=
    Measurable.of_eval fun p => (measurable_dot _).const_add θ
  have mt0 : Measurable fun γ : Crd N → ℝ => fun p : Pt K b => tV π i p ⬝ᵥ γ :=
    Measurable.of_eval fun p => measurable_dot _
  have mr : Measurable fun γ : Crd N → ℝ => θ + tgtV π i ⬝ᵥ γ := (measurable_dot _).const_add θ
  set f : (Pt K b → ℝ) → ℝ := fun t => θ + ∑ s, c s * (t s - θ) with hf
  have mf : Measurable f := by fun_prop
  have hlaw' : (stdG (Crd N)).map (fun γ => ((fun p : Pt K b => θ + tV π i p ⬝ᵥ γ), θ + tgtV π i ⬝ᵥ γ))
      = gaussTarget ((stdG (Crd N)).map fun γ p => θ + tV π i p ⬝ᵥ γ) f v := by
    have ms : Measurable fun q : (Pt K b → ℝ) × ℝ => ((fun p => θ + q.1 p), θ + q.2) := by fun_prop
    have ms1 : Measurable fun (t : Pt K b → ℝ) p => θ + t p := by fun_prop
    have mc : Measurable fun t : Pt K b → ℝ => ∑ s, c s * t s := by fun_prop
    have h1 := congrArg (Measure.map fun q : (Pt K b → ℝ) × ℝ => ((fun p => θ + q.1 p), θ + q.2)) hlaw
    rw [Measure.map_map ms (mt0.prodMk (measurable_dot _)), gaussTarget,
      Measure.map_map ms (measurable_gaussShift mc)] at h1
    refine h1.trans ?_
    have h2 := Measure.map_prod_map ((stdG (Crd N)).map fun γ p => tV π i p ⬝ᵥ γ) (gaussianReal 0 v)
      ms1 measurable_id
    have h3 : ((stdG (Crd N)).map fun γ p => tV π i p ⬝ᵥ γ).map (fun (t : Pt K b → ℝ) p => θ + t p)
        = (stdG (Crd N)).map fun γ p => θ + tV π i p ⬝ᵥ γ := by
      rw [Measure.map_map ms1 mt0]; rfl
    rw [Measure.map_id, h3] at h2
    have : IsProbabilityMeasure ((stdG (Crd N)).map fun γ p => tV π i p ⬝ᵥ γ) :=
      (Measure.isProbabilityMeasure_map_iff mt0.aemeasurable).2 inferInstance
    rw [gaussTarget, h2, Measure.map_map (measurable_gaussShift mf) (ms1.prodMap measurable_id)]
    congr 1
    funext q
    refine Prod.ext rfl ?_
    simp only [Function.comp, Prod.map, id, hf, add_sub_cancel_left]
    ring
  have mrd := measurable_tblOf (X := Fin N) (K := K) (b := b) (measurable_evLoss (N := N) hdec)
  have hlift := lift_target (stdG (Crd N)) (bookLaw N m) mt mr mf hlaw'
    (Ψ := fun q => dcd enc θ i q.1 q.2) (measurable_dcd henc θ i) mrd
    (fun t z => tblOf_dcd hed θ hi t z)
  refine ⟨fun o => f (tblOf (evLoss dec) o), v, mf.comp mrd, ?_, ?_⟩
  · refine le_trans ?_ hv
    rw [idV_idV hi hK hb]
    exact sub_le_sub_left (Real.sqrt_le_sqrt (dltV_sq hi hK hb)) _
  ·
    have hpad := pad_mem m henc θ π i
    have mo := measurable_obs_hid (N := N) (K := K) (b := b) henc θ π i
    have md : Measurable fun ω : Hid N G => dcd enc θ i (tab θ (lam K θ π ω.1) i) ω.2 := by
      simp only [tab_lam hi]
      exact (measurable_dcd henc θ i).comp ((mt.comp measurable_fst).prodMk measurable_snd)
    have msw : Measurable fun q : (Crd N → ℝ) × ObsSpace K b (Fin N) (Lab N G) (Out N G) =>
        (q.2, θ + tgtV π i ⬝ᵥ q.1) := measurable_snd.prodMk (mr.comp measurable_fst)
    have h1 := congrArg (Measure.map fun q : (Crd N → ℝ) × ObsSpace K b (Fin N) (Lab N G) (Out N G) =>
      (q.2, θ + tgtV π i ⬝ᵥ q.1)) hpad
    rw [Measure.map_map msw (measurable_fst.prodMk mo),
      Measure.map_map msw (measurable_fst.prodMk md)] at h1
    simp only [tgt_lam hK1]
    refine h1.trans ?_
    have h2 := congrArg (Measure.map Prod.fst) h1
    have ma : Measurable fun ω : Hid N G => ((fun q : (Crd N → ℝ) × ObsSpace K b (Fin N) (Lab N G) (Out N G) =>
      (q.2, θ + tgtV π i ⬝ᵥ q.1)) ∘ fun ω : Hid N G => (ω.1, obs (memR K enc θ π ω) (dat i ω.2))) ω :=
      msw.comp (measurable_fst.prodMk mo)
    have mb : Measurable fun ω : Hid N G => ((fun q : (Crd N → ℝ) × ObsSpace K b (Fin N) (Lab N G) (Out N G) =>
      (q.2, θ + tgtV π i ⬝ᵥ q.1)) ∘ fun ω : Hid N G => (ω.1, dcd enc θ i (tab θ (lam K θ π ω.1) i) ω.2)) ω :=
      msw.comp (measurable_fst.prodMk md)
    rw [Measure.map_map measurable_fst ma, Measure.map_map measurable_fst mb] at h2
    have h3 : (prior N m).map (fun ω => obs (memR K enc θ π ω) (dat i ω.2))
        = (prior N m).map fun ω => dcd enc θ i (tab θ (lam K θ π ω.1) i) ω.2 := h2
    rw [h3]
    simp only [tab_lam hi]
    exact hlift

end Avg
end PriceOfTable.BB
