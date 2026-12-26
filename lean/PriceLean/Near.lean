import PriceLean.Second
import PriceLean.Mix
/-! # The extremal rule: distance to the Gaussian reference law -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b N : ℕ}

/-- Reference table: law of the whole loss table given the discrete part `δ`. -/
noncomputable def condTable (π : Par) (δ : Pt K b → Disc N) : Measure (Pt K b → ℝ) :=
  (gaussCoord (Pt K b) (Coord N)).map fun γ p => π.θ + lin (tabV π δ p) γ

lemma measurable_linFam {τ : Type*} [Fintype τ] (u : τ → Pt K b → Coord N → ℝ) :
    Measurable fun (γ : Pt K b → Coord N → ℝ) (t : τ) => lin (u t) γ :=
  Measurable.of_eval fun t => measurable_lin (u t)

lemma measurable_addConst (θ : ℝ) : Measurable fun (t : Pt K b → ℝ) (p : Pt K b) => θ + t p := by
  fun_prop

lemma condTable_eq_map (π : Par) (δ : Pt K b → Disc N) : condTable π δ
    = ((gaussCoord (Pt K b) (Coord N)).map fun γ p => lin (tabV π δ p) γ).map
        (fun t p => π.θ + t p) := by
  unfold condTable
  rw [Measure.map_map (measurable_addConst _) (measurable_linFam _)]; rfl

instance (π : Par) (δ : Pt K b → Disc N) : IsProbabilityMeasure (condTable π δ) := by
  rw [condTable_eq_map]
  have : IsProbabilityMeasure ((gaussCoord (Pt K b) (Coord N)).map fun γ p => lin (tabV π δ p) γ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_linFam _).aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (measurable_addConst _).aemeasurable).2 inferInstance

lemma condTable_congr {π π' : Par} {δ δ' : Pt K b → Disc N} (hθ : π.θ = π'.θ)
    (h : ∀ p q, ip (tabV π δ p) (tabV π δ q) = ip (tabV π' δ' p) (tabV π' δ' q)) :
    condTable π δ = condTable π' δ' := by
  rw [condTable_eq_map, condTable_eq_map, map_lin_eq_of_ip_eq (tabV π δ) (tabV π' δ') h, hθ]

theorem condTable_same (hK : 2 ≤ K) (hb : 1 ≤ b) {π π' : Par} {δ δ' : Pt K b → Disc N}
    (hδ : Good δ) (hδ' : Good δ') {D c c' B B' A : ℝ} (hπ : Calib K b π D c B A)
    (hπ' : Calib K b π' D c' B' A) (hθ : π.θ = π'.θ) (ht : c + 2 * B = c' + 2 * B') :
    condTable π δ = condTable π' δ' :=
  condTable_congr hθ fun p q => by
    rw [ip_tabV hδ hK hb hπ, ip_tabV hδ' hK hb hπ', tcov_same ht]

lemma collision_real [NeZero N] :
    (discAll K b N).real {δ | Good δ}ᶜ ≤ ((K * b : ℕ) : ℝ) ^ 2 / N := by
  have h := collision (K := K) (b := b) (N := N)
  have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e : ({δ | Good δ}ᶜ : Set (Pt K b → Disc N)) = {δ | ¬ Good δ} := rfl
  rw [e, measureReal_def]
  refine (ENNReal.toReal_mono ?_ h).trans (le_of_eq ?_)
  · exact ENNReal.div_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hN
  · rw [ENNReal.toReal_div]; simp

section Laws
variable [NeZero N] {π : Par} {D c B A : ℝ}

lemma tableLaw_mix (π : Par) : tableLaw K b (hashRule K N) (pop N π)
    = ((discAll K b N).prod (gaussCoord (Pt K b) (Coord N))).map
        (fun q => lossTable (hashRule K N) (sample π q.1 q.2)) := by
  unfold tableLaw
  rw [sampleLaw_pop, Measure.map_map measurable_lossTable (measurable_sample π)]; rfl

/-- The total variation distance between the law of the whole loss table and that of the
reference table is at most `n²/N`. -/
theorem table_near (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) {δ₀ : Pt K b → Disc N}
    (h₀ : Good δ₀) :
    TVLe (tableLaw K b (hashRule K N) (pop N π)) (condTable π δ₀) (((K * b : ℕ) : ℝ) ^ 2 / N) := by
  rw [tableLaw_mix]
  refine tvLe_mixture _ _ (measurable_lossTable.comp (measurable_sample π)) _
    (G := {δ | Good δ}) (.of_discrete) collision_real fun δ hδ => ?_
  rw [← condTable_same hK hb hδ h₀ hπ hπ rfl rfl]
  unfold condTable
  congr 1
  funext γ p
  exact lossTable_sample π δ γ p

lemma cond_joint (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (hB : 1 + c + B = 0)
    {δ : Pt K b → Disc N} (hδ : Good δ) :
    (gaussCoord (Pt K b) (Coord N)).map (fun γ => (lossTable (hashRule K N) (sample π δ γ),
        Rbar (hashRule K N) (pop N π) (sample π δ γ)))
      = gaussTarget (condTable π δ) Rhat (Real.toNNReal ((1 + c) * D / ((K : ℝ) * b))) := by
  have h0 : ∀ p, ip (tabV π δ p) (errV π δ) = 0 := fun p => by
    rw [ip_tabV_errV hδ hK hb hπ, hB]; simp
  have h := map_lin_prod_eq (tabV π δ) (errV π δ) h0
  rw [ip_errV_errV hδ hK hb hπ] at h
  set v := Real.toNNReal ((1 + c) * D / ((K : ℝ) * b))
  have m1 := measurable_addConst (K := K) (b := b) π.θ
  have m2 : Measurable fun γ : Pt K b → Coord N → ℝ => ((fun t => lin (tabV π δ t) γ), lin (errV π δ) γ) :=
    (measurable_linFam _).prodMk (measurable_lin _)
  have m3 : Measurable fun x : (Pt K b → ℝ) × ℝ => ((fun p => π.θ + x.1 p), x.2) :=
    (m1.comp measurable_fst).prodMk measurable_snd
  have m4 := measurable_gaussShift (𝒯 := Pt K b → ℝ) (g := Rhat) measurable_Rhat
  unfold gaussTarget
  have e1 : (condTable π δ).prod (gaussianReal 0 v)
      = (((gaussCoord (Pt K b) (Coord N)).map fun γ p => lin (tabV π δ p) γ).prod
          (gaussianReal 0 v)).map (fun x => ((fun p => π.θ + x.1 p), x.2)) := by
    rw [condTable_eq_map]
    have := Measure.map_prod_map ((gaussCoord (Pt K b) (Coord N)).map fun γ p => lin (tabV π δ p) γ)
      (gaussianReal 0 v) m1 measurable_id
    rw [Measure.map_id] at this
    exact this
  rw [e1, ← h, Measure.map_map m3 m2, Measure.map_map m4 (m3.comp m2)]
  congr 1
  funext γ
  have e2 : lossTable (hashRule K N) (sample π δ γ) = fun p => π.θ + lin (tabV π δ p) γ :=
    funext fun p => lossTable_sample π δ γ p
  have e3 := Rbar_sample (N := N) (by omega : 1 ≤ K) hb π δ γ
  rw [e2] at e3
  rw [e2, e3]; rfl

/-- On the hard population the joint law of (table, target) is within `n²/N` in total variation
of the law with target `R̂` plus a Gaussian independent of the table. -/
theorem joint_near (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (hB : 1 + c + B = 0)
    {δ₀ : Pt K b → Disc N} (h₀ : Good δ₀) :
    TVLe (jointLaw K b (hashRule K N) (pop N π))
      (gaussTarget (condTable π δ₀) Rhat (Real.toNNReal ((1 + c) * D / ((K : ℝ) * b))))
      (((K * b : ℕ) : ℝ) ^ 2 / N) := by
  have mJ : Measurable fun x : Pt K b → Pnt N =>
      (lossTable (hashRule K N) x, Rbar (hashRule K N) (pop N π) x) :=
    measurable_lossTable.prodMk (measurable_Rbar hb π)
  have e : jointLaw K b (hashRule K N) (pop N π)
      = ((discAll K b N).prod (gaussCoord (Pt K b) (Coord N))).map
        (fun q => (lossTable (hashRule K N) (sample π q.1 q.2),
          Rbar (hashRule K N) (pop N π) (sample π q.1 q.2))) := by
    unfold jointLaw
    rw [sampleLaw_pop, Measure.map_map mJ (measurable_sample π)]; rfl
  rw [e]
  have := isProbabilityMeasure_gaussTarget (condTable π δ₀) (measurable_Rhat (K := K) (b := b))
    (Real.toNNReal ((1 + c) * D / ((K : ℝ) * b)))
  refine tvLe_mixture _ _ (mJ.comp (measurable_sample π)) _
    (G := {δ | Good δ}) (.of_discrete) collision_real fun δ hδ => ?_
  rw [← condTable_same hK hb hδ h₀ hπ hπ rfl rfl]
  exact cond_joint hK hb hπ hB hδ

end Laws
end PriceOfTable
