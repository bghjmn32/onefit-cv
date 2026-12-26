import OpenInterp.LawI
/-! # The analyst sees all labels and the whole `K × n` table of predictions: reduction to the held-out residuals

On the good event the table of predictions is a function of the labels and of the held-out residuals, and the labels are
independent of residuals and target. So the labels move into the independent seed. Off the good event nothing is assumed
about the rule; there the table of residuals is read as `0`. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal

namespace OpenInterp
open PriceOfTable TwoStepNetwork OpenPrice

variable {K b q N : ℕ} {𝒰 : Type*} [MeasurableSpace 𝒰]

/-! ## The constants -/

namespace IPrm
variable {π : IPrm}

lemma sh_pos (h : 0 < π.s₀) : 0 < π.sh := Real.sinh_pos_iff.2 h
lemma ch_pos : 0 < π.ch := Real.cosh_pos _

lemma lam_pos (h : π.Valid K b) : 0 < π.lam0 K b :=
  mul_pos h.θ_pos (mul_pos (sh_pos h.s₀_pos) (pow_pos ch_pos _))

lemma lam_lt (h : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) : π.lam0 K b < 1 := by
  have h1 := h.norm
  have h2 : 0 < π.A * Lr K b * π.s₀ := mul_pos (mul_pos h.A_pos (Lr_pos hK hb)) h.s₀_pos
  linarith

lemma En_nonneg : 0 ≤ π.En K b := by
  unfold En c2
  have : (1 : ℝ) ≤ Real.cosh (2 * π.s₀) ^ ((K - 1) * b) := one_le_pow₀ (Real.one_le_cosh _)
  linarith

lemma D_pos (h : π.Valid K b) : 0 < π.D K b := by
  unfold D
  have h1 := h.σ₀_pos
  have h2 := h.θ_pos
  have h3 := En_nonneg (π := π) (K := K) (b := b)
  positivity

lemma C_nonneg : 0 ≤ π.C K b := by
  have h1 : 0 < π.c2 := Real.cosh_pos _
  have h2 : 0 < π.ch := ch_pos
  unfold C Gn Lr
  positivity

lemma om_pos (h : 0 < π.θ) {p : ℕ} (hp : 1 ≤ p) : 0 < π.om p := by
  have : (0 : ℝ) < p := by exact_mod_cast hp
  exact Real.sqrt_pos.2 (by positivity)

lemma om_sq (h : 0 < π.θ) (p : ℕ) : π.om p ^ 2 = 2 * π.θ / p := by
  unfold om; exact Real.sq_sqrt (by positivity)

lemma nu_sq (h : 0 < π.A) (p : ℕ) (ϑ : ℝ) :
    π.nuH K b p ϑ ^ 2 / 2 = π.A * (1 + eps p * ϑ / (2 * (1 - π.lam0 K b))) ^ 2 := by
  unfold nuH; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

end IPrm

/-! ## What the two families have in common -/

/-- A family member: `pt` builds a data point from its draws, `out` gives held-out residuals and target on the good event. -/
structure Fam (ω : ℝ) (pt : ℝ × ℝ × (Fin q → ℝ) → Feat N × ℝ)
    (out : (Pt K b → ℝ) → (Fin q → Pt K b → ℝ) → (Pt K b → ℝ) × ℝ) : Prop where
  meas : Measurable pt
  inj : Inj pt
  label : ∀ z, (pt z).2 = z.1
  mout : Measurable fun c : (Pt K b → ℝ) × (Fin q → Pt K b → ℝ) => gd c.2 (out c.1 c.2)
  flow : ∀ (t : Pt K b → Bool) (g : Pt K b → ℝ) (ζ : Fin q → Pt K b → ℝ), Good ζ →
    AllFit ω (mkI pt (t, g, ζ)) ∧ predTab ω (mkI pt (t, g, ζ)) = tabOf (lab t) (out g ζ).1 ∧
      Rbar (flowRule N ω) ((ptLaw q).map pt) (mkI pt (t, g, ζ)) = (out g ζ).2

section Families
variable {π : IPrm}

/-- Residuals and target of the hard family are measurable in location, normal numbers and signs together. -/
lemma measurable_outH (h1 : SolFacts) (hπ : π.Valid K b) {p : ℕ} (hp : 1 ≤ p) :
    Measurable fun c : ℝ × (Pt K b → ℝ) × (Fin p → Pt K b → ℝ) =>
      gd c.2.2 (π.outH c.1 c.2.1 c.2.2 : (Pt K b → ℝ) × ℝ) := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hA := hπ.A_pos
  have h := measurable_gd (K := K) (b := b) (q := p) (X := ℝ × (Pt K b → ℝ))
    (F := fun x ζ => (π.outH x.1 x.2 ζ : (Pt K b → ℝ) × ℝ)) fun ζ hζ =>
      (continuous_out h1 (div_pos hπ.θ_pos p0) hζ
        (A := fun x : ℝ × (Pt K b → ℝ) => π.A * (1 + eps p * x.1 / (2 * (1 - π.lam0 K b))) ^ 2)
        (r := fun x j => 1 - eps p * π.σ₀ * x.2 j) (m := fun _ => 1) (v := fun _ => (eps p * π.σ₀) ^ 2)
        (by fun_prop) (fun x => by positivity) (by fun_prop) continuous_const continuous_const).measurable
  exact h.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

/-- Residuals and target of the easy family are measurable in location, normal numbers and signs together. -/
lemma measurable_outE (h1 : SolFacts) (hπ : π.Valid K b) {p : ℕ} (hp : 1 ≤ p) :
    Measurable fun c : ℝ × (Pt K b → ℝ) × (Fin (p ^ 2) → Pt K b → ℝ) =>
      gd c.2.2 (π.outE c.1 c.2.1 c.2.2 : (Pt K b → ℝ) × ℝ) := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h := measurable_gd (K := K) (b := b) (q := p ^ 2) (X := ℝ × (Pt K b → ℝ))
    (F := fun x ζ => (π.outE x.1 x.2 ζ : (Pt K b → ℝ) × ℝ)) fun ζ hζ =>
      (continuous_out h1 (div_pos hπ.θ_pos (pow_pos p0 2)) hζ (A := fun _ : ℝ × (Pt K b → ℝ) => 0)
        (r := fun x j => π.lam0 K b - eps p * (x.1 + √(π.D K b) * x.2 j)) (m := fun x => π.lam0 K b - eps p * x.1)
        (v := fun _ => (eps p * √(π.D K b)) ^ 2)
        continuous_const (fun x => le_rfl) (by fun_prop) (by fun_prop) continuous_const).measurable
  exact h.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

theorem famH (h1 : SolFacts) (h2 : FlowH) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p) (ϑ : ℝ) :
    Fam (K := K) (b := b) (π.om p) (ptH p (p ^ 2) (π.nuH K b p ϑ) (eps p * π.σ₀)) (π.outH ϑ) where
  meas := measurable_ptH _ _ _ _
  inj := inj_ptH _ _ _ (mul_pos (eps_pos hp) hπ.σ₀_pos).ne'
  label := fun _ => rfl
  mout := (measurable_outH h1 hπ hp).comp (measurable_const.prodMk measurable_id)
  flow := fun t g ζ hζ => by
    have h := h2 K b p (p ^ 2) (π.om p) (π.nuH K b p ϑ) (eps p * π.σ₀) hK hb (IPrm.om_pos hπ.θ_pos hp) (lab t) g ζ
      (lab_signs t) hζ
    have e : π.om p ^ 2 / 2 = π.θ / p := by rw [IPrm.om_sq hπ.θ_pos]; ring
    simp only [IPrm.nu_sq hπ.A_pos, e] at h
    exact h

theorem famE (h1 : SolFacts) (h3 : FlowE) (hπ : π.Valid K b) (hK : 2 ≤ K) (hb : 1 ≤ b) {p : ℕ} (hp : 1 ≤ p) (ϑ : ℝ) :
    Fam (K := K) (b := b) (π.om p) (ptE p (p ^ 2) (π.lam0 K b - eps p * ϑ) (eps p * √(π.D K b)) (1 / p)) (π.outE ϑ) where
  meas := measurable_ptE _ _ _ _ _
  inj := inj_ptE _ _ _ (mul_pos (eps_pos hp) (Real.sqrt_pos.2 (IPrm.D_pos hπ))).ne' (by
    have : (0 : ℝ) < p := by exact_mod_cast hp
    positivity)
  label := fun _ => rfl
  mout := (measurable_outE h1 hπ hp).comp (measurable_const.prodMk measurable_id)
  flow := fun t g ζ hζ => by
    have p0 : (0 : ℝ) < p := by exact_mod_cast hp
    have h := h3 K b p (p ^ 2) (π.om p) (π.lam0 K b - eps p * ϑ) (eps p * √(π.D K b)) (1 / p) hK hb
      (IPrm.om_pos hπ.θ_pos hp) (by positivity) (lab t) g ζ (lab_signs t) hζ
    have e : π.om p ^ 2 * (1 / p) / 2 = π.θ / (p : ℝ) ^ 2 := by rw [IPrm.om_sq hπ.θ_pos]; field_simp
    have er : (fun j => π.lam0 K b - eps p * ϑ - eps p * √(π.D K b) * g j)
        = fun j => π.lam0 K b - eps p * (ϑ + √(π.D K b) * g j) := by funext j; ring
    simp only [e, er] at h
    exact h

end Families

/-! ## Events of the sample -/

section Events
variable {ω : ℝ} {pt : ℝ × ℝ × (Fin q → ℝ) → Feat N × ℝ}
  {out : (Pt K b → ℝ) → (Fin q → Pt K b → ℝ) → (Pt K b → ℝ) × ℝ}

lemma Fam.prob (F : Fam ω pt out) : IsProbabilityMeasure ((ptLaw q).map pt) :=
  (Measure.isProbabilityMeasure_map_iff F.meas.aemeasurable).2 inferInstance

/-- On the good event the held-out losses are the squared residuals. -/
lemma Fam.loss (F : Fam ω pt out) (t : Pt K b → Bool) (g : Pt K b → ℝ) {ζ : Fin q → Pt K b → ℝ} (hζ : Good ζ) :
    lossTable (flowRule N ω) (mkI pt (t, g, ζ)) = fun i => (out g ζ).1 i ^ 2 := by
  funext i
  have h := congrFun (congrFun (F.flow t g ζ hζ).2.1 i.1) i
  have h2 : (mkI pt (t, g, ζ) i).2 = lab t i := F.label _
  have h3 : lab t i ^ 2 = 1 := sg_sq _
  show ((mkI pt (t, g, ζ) i).2 - predTab ω (mkI pt (t, g, ζ)) i.1 i) ^ 2 = _
  rw [h, h2]
  unfold tabOf
  rw [ite_eq_left rfl]
  calc (lab t i - lab t i * (1 - (out g ζ).1 i)) ^ 2 = lab t i ^ 2 * (out g ζ).1 i ^ 2 := by ring
    _ = _ := by rw [h3, one_mul]

lemma mp_signs : MeasurePreserving (fun w : Src K b q => w.2.2) (srcI K b q) (Measure.pi fun _ => colLaw K b) := by
  unfold srcI drawI; exact measurePreserving_snd.comp measurePreserving_snd

lemma bad_small {δ : ℝ} (hG : 1 - δ ≤ (Measure.pi fun _ : Fin q => colLaw K b).real {ζ | Good ζ}) :
    (srcI K b q).real {w | ¬ Good w.2.2} ≤ δ := by
  have e := mp_signs.measureReal_preimage (measurableSet_good (K := K) (b := b) (q := q)).compl.nullMeasurableSet
  have e' : (srcI K b q).real {w | ¬ Good w.2.2} = (Measure.pi fun _ : Fin q => colLaw K b).real {ζ | Good ζ}ᶜ := e
  rw [e', probReal_compl_eq_one_sub measurableSet_good]; linarith

/-- Training succeeds with large probability. -/
lemma Fam.fit (F : Fam ω pt out) {δ : ℝ} (hG : 1 - δ ≤ (Measure.pi fun _ : Fin q => colLaw K b).real {ζ | Good ζ}) :
    1 - δ ≤ (sampleLaw K b ((ptLaw q).map pt)).real {x | AllFit ω x} := by
  rw [real_sample F.meas F.inj]
  refine hG.trans ?_
  rw [← mp_signs.measureReal_preimage (measurableSet_good (K := K) (b := b) (q := q)).nullMeasurableSet]
  exact measureReal_mono fun w hw => (F.flow w.1 w.2.1 w.2.2 hw).1

/-- An event of the sample that on the good event says that a function of the draws lies in a set. -/
theorem Fam.event (F : Fam ω pt out) {β : Type*} [MeasurableSpace β] [Zero β] {f : (Pt K b → ℝ) → (Fin q → Pt K b → ℝ) → β}
    (mf : Measurable fun c : (Pt K b → ℝ) × (Fin q → Pt K b → ℝ) => gd c.2 (f c.1 c.2)) {δ : ℝ}
    (hG : 1 - δ ≤ (Measure.pi fun _ : Fin q => colLaw K b).real {ζ | Good ζ}) {T : Set β} (mT : MeasurableSet T)
    {S : Set (Pt K b → Feat N × ℝ)} (h : ∀ t g ζ, Good ζ → (mkI pt (t, g, ζ) ∈ S ↔ f g ζ ∈ T)) :
    |(sampleLaw K b ((ptLaw q).map pt)).real S - ((drawI K b q).map fun c => gd c.2 (f c.1 c.2)).real T| ≤ δ := by
  have hB := bad_small hG
  have mp : MeasurePreserving Prod.snd (srcI K b q) (drawI K b q) := by unfold srcI; exact measurePreserving_snd
  rw [real_sample F.meas F.inj, map_measureReal_apply mf mT, ← mp.measureReal_preimage (mf mT).nullMeasurableSet]
  have h1 : (srcI K b q).real (mkI pt ⁻¹' S)
      ≤ (srcI K b q).real (Prod.snd ⁻¹' ((fun c : (Pt K b → ℝ) × (Fin q → Pt K b → ℝ) => gd c.2 (f c.1 c.2)) ⁻¹' T))
        + (srcI K b q).real {w | ¬ Good w.2.2} := by
    refine (measureReal_mono fun w hw => ?_).trans (measureReal_union_le _ _)
    by_cases hζ : Good w.2.2
    · refine Or.inl ?_
      show gd w.2.2 (f w.2.1 w.2.2) ∈ T
      rw [gd_good hζ]; exact (h w.1 w.2.1 w.2.2 hζ).1 hw
    · exact Or.inr hζ
  have h2 : (srcI K b q).real (Prod.snd ⁻¹' ((fun c : (Pt K b → ℝ) × (Fin q → Pt K b → ℝ) => gd c.2 (f c.1 c.2)) ⁻¹' T))
      ≤ (srcI K b q).real (mkI pt ⁻¹' S) + (srcI K b q).real {w | ¬ Good w.2.2} := by
    refine (measureReal_mono fun w hw => ?_).trans (measureReal_union_le _ _)
    by_cases hζ : Good w.2.2
    · have hw' : gd w.2.2 (f w.2.1 w.2.2) ∈ T := hw
      rw [gd_good hζ] at hw'
      exact Or.inl ((h w.1 w.2.1 w.2.2 hζ).2 hw')
    · exact Or.inr hζ
  rw [abs_le]; constructor <;> linarith

end Events

/-! ## Confidence sets -/

section Sets
variable {ω : ℝ} {pt : ℝ × ℝ × (Fin q → ℝ) → Feat N × ℝ}
  {out : (Pt K b → ℝ) → (Fin q → Pt K b → ℝ) → (Pt K b → ℝ) × ℝ}

/-- A confidence set read as a set of ((held-out residuals, (labels, seed)), value). -/
def seedSet (S : Set (Obs K b 𝒰 × ℝ)) : Set (((Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) × ℝ) :=
  {q | ((lab q.1.2.1, tabOf (lab q.1.2.1) q.1.1, q.1.2.2), q.2) ∈ S}

/-- The same set without the table `0`. -/
def holeSet (S : Set (Obs K b 𝒰 × ℝ)) : Set (((Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) × ℝ) :=
  {q | q ∈ seedSet S ∧ q.1.1 ≠ 0}

lemma measurableSet_seedSet {S : Set (Obs K b 𝒰 × ℝ)} (hS : MeasurableSet S) : MeasurableSet (seedSet S) := by
  have m1 : Measurable fun q : ((Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) × ℝ => lab q.1.2.1 :=
    measurable_lab.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have m2 : Measurable fun q : ((Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) × ℝ => q.1.1 := measurable_fst.comp measurable_fst
  have m3 : Measurable fun q : ((Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) × ℝ => tabOf (lab q.1.2.1) q.1.1 := by
    refine Measurable.of_eval fun k => Measurable.of_eval fun i => ?_
    have a1 := (measurable_pi_apply i).comp m1
    have a2 := (measurable_pi_apply i).comp m2
    unfold tabOf
    by_cases h : i.1 = k
    · simp only [h, ite_true]; exact a1.mul (measurable_const.sub a2)
    · simp only [h, ite_false]; exact a1
  have m4 : Measurable fun q : ((Pt K b → ℝ) × ((Pt K b → Bool) × 𝒰)) × ℝ => q.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  exact ((m1.prodMk (m3.prodMk m4)).prodMk measurable_snd) hS

lemma measurableSet_holeSet {S : Set (Obs K b 𝒰 × ℝ)} (hS : MeasurableSet S) : MeasurableSet (holeSet S) :=
  (measurableSet_seedSet hS).inter ((measurable_fst.comp measurable_fst) (measurableSet_singleton 0).compl)

/-- Coverage: from the sample to the draws. Off the good event nothing is known, so the table `0` counts as covered. -/
theorem Fam.cov (F : Fam ω pt out) (ν : Measure 𝒰) [IsProbabilityMeasure ν] {S : Set (Obs K b 𝒰 × ℝ)} (hS : MeasurableSet S) :
    ENNReal.ofReal (covI ω ((ptLaw q).map pt) ν S) ≤ ((drawI K b q).prod ((coins K b).prod ν))
      {z | (((gd z.1.2 (out z.1.1 z.1.2)).1, z.2), (gd z.1.2 (out z.1.1 z.1.2)).2) ∈ seedSet S
        ∨ (gd z.1.2 (out z.1.1 z.1.2)).1 = 0} := by
  have hP := F.prob
  have m1 : Measurable fun z : ((Pt K b → ℝ) × (Fin q → Pt K b → ℝ)) × ((Pt K b → Bool) × 𝒰) => gd z.1.2 (out z.1.1 z.1.2) :=
    F.mout.comp measurable_fst
  have mS : MeasurableSet {z : ((Pt K b → ℝ) × (Fin q → Pt K b → ℝ)) × ((Pt K b → Bool) × 𝒰) |
      (((gd z.1.2 (out z.1.1 z.1.2)).1, z.2), (gd z.1.2 (out z.1.1 z.1.2)).2) ∈ seedSet S
        ∨ (gd z.1.2 (out z.1.1 z.1.2)).1 = 0} :=
    ((((measurable_fst.comp m1).prodMk measurable_snd).prodMk (measurable_snd.comp m1)) (measurableSet_seedSet hS)).union
      ((measurable_fst.comp m1) (measurableSet_singleton 0))
  unfold covI
  rw [ofReal_measureReal, measure_seed ν F.meas F.inj, ← (mp_mvLab ν).measure_preimage mS.nullMeasurableSet]
  refine measure_mono fun w hw => ?_
  obtain ⟨⟨t, g, ζ⟩, u⟩ := w
  by_cases hζ : Good ζ
  · refine Or.inl ?_
    show ((lab t, tabOf (lab t) (gd ζ (out g ζ)).1, u), (gd ζ (out g ζ)).2) ∈ S
    rw [gd_good hζ]
    obtain ⟨-, h1, h2⟩ := F.flow t g ζ hζ
    have h3 : labels (mkI pt (t, g, ζ)) = lab t := funext fun i => F.label _
    rw [← h1, ← h2, ← h3]
    exact hw
  · refine Or.inr ?_
    show (gd ζ (out g ζ)).1 = 0
    rw [gd_bad hζ]; rfl

/-- Expected width: from the draws to the sample. The table `0` is given the width `0`. -/
theorem Fam.wid (F : Fam ω pt out) (ν : Measure 𝒰) [IsProbabilityMeasure ν] {S : Set (Obs K b 𝒰 × ℝ)} :
    ∫⁻ z, volume {r : ℝ | (((gd z.1.2 (out z.1.1 z.1.2)).1, z.2), r) ∈ holeSet S} ∂((drawI K b q).prod ((coins K b).prod ν))
      ≤ widI ω ((ptLaw q).map pt) ν S := by
  unfold widI
  rw [lintegral_seed ν F.meas F.inj, ← (mp_mvLab ν).lintegral_comp_emb mvLab.measurableEmbedding]
  refine lintegral_mono fun w => ?_
  obtain ⟨⟨t, g, ζ⟩, u⟩ := w
  show volume {r : ℝ | (((gd ζ (out g ζ)).1, (t, u)), r) ∈ holeSet S}
    ≤ volume {r : ℝ | ((labels (mkI pt (t, g, ζ)), predTab ω (mkI pt (t, g, ζ)), u), r) ∈ S}
  by_cases hζ : Good ζ
  · refine measure_mono fun r hr => ?_
    have hr' : ((lab t, tabOf (lab t) (gd ζ (out g ζ)).1, u), r) ∈ S := hr.1
    rw [gd_good hζ] at hr'
    have h3 : labels (mkI pt (t, g, ζ)) = lab t := funext fun i => F.label _
    show ((labels (mkI pt (t, g, ζ)), predTab ω (mkI pt (t, g, ζ)), u), r) ∈ S
    rw [h3, (F.flow t g ζ hζ).2.1]
    exact hr'
  · have e : {r : ℝ | (((gd ζ (out g ζ)).1, (t, u)), r) ∈ holeSet S} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun r hr => hr.2 ?_
      show (gd ζ (out g ζ)).1 = 0
      rw [gd_bad hζ]; rfl
    rw [e, measure_empty]
    exact zero_le

end Sets

end OpenInterp
