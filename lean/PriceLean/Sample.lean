import PriceLean.Pop
/-! # The extremal rule: law of the sample and linear representation -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b N : ℕ}

/-- Builds the whole sample from the discrete part `δ` and the normal coordinates `γ`. -/
def sample (π : Par) (δ : Pt K b → Disc N) (γ : Pt K b → Coord N → ℝ) : Pt K b → Pnt N :=
  fun a => point π (δ a) (γ a)

lemma measurable_sample (π : Par) : Measurable
    fun q : (Pt K b → Disc N) × (Pt K b → Coord N → ℝ) => sample π q.1 q.2 := by
  refine Measurable.of_eval fun a => ?_
  have h : Measurable fun q : (Pt K b → Disc N) × (Pt K b → Coord N → ℝ) => (q.1 a, q.2 a) := by
    fun_prop
  exact (measurable_point π).comp h

theorem sampleLaw_pop [NeZero N] (π : Par) : sampleLaw K b (pop N π)
    = ((discAll K b N).prod (gaussCoord (Pt K b) (Coord N))).map fun q => sample π q.1 q.2 := by
  have h1 : sampleLaw K b (pop N π) = (Measure.pi fun _ : Pt K b => (discLaw N).prod (coordLaw N)).map
      (fun x i => (fun q : Disc N × (Coord N → ℝ) => point π q.1 q.2) (x i)) := by
    have inst : ∀ _ : Pt K b, SigmaFinite (((discLaw N).prod (coordLaw N)).map
        fun q => point π q.1 q.2) := fun _ => by
      have : IsProbabilityMeasure (pop N π) := inferInstance
      unfold pop at this; infer_instance
    rw [Measure.pi_map_pi (hμ := inst) fun _ => (measurable_point π).aemeasurable]
    rfl
  have h2 := measurePreserving_arrowProdEquivProdArrow (Disc N) (Coord N → ℝ) (Pt K b)
    (fun _ => discLaw N) (fun _ => coordLaw N)
  have h3 := (h2.symm (MeasurableEquiv.arrowProdEquivProdArrow (Disc N) (Coord N → ℝ) (Pt K b))).map_eq
  rw [h1, ← h3, Measure.map_map]
  · rfl
  · exact Measurable.of_eval fun a => (measurable_point π).comp (measurable_pi_apply a)
  · exact MeasurableEquiv.measurable _

/-- Coefficient vector of `J_p`. -/
noncomputable def jV (π : Par) (δ : Pt K b → Disc N) (p : Pt K b) : Pt K b → Coord N → ℝ :=
  π.r0 • unitVec p (Sum.inl false) + (π.ap • hPlusV δ p + π.am • hMinusV δ p)

/-- Coefficient vector of `η_a`. -/
noncomputable def eV (π : Par) (a : Pt K b) : Pt K b → Coord N → ℝ :=
  π.r1 • unitVec a (Sum.inl false) + π.r2 • unitVec a (Sum.inl true)

/-- Coefficient vector of entry `p` of the loss table (minus `θ`). -/
noncomputable def tabV (π : Par) (δ : Pt K b → Disc N) (p : Pt K b) : Pt K b → Coord N → ℝ :=
  jV π δ p + (((K - 1) * b : ℕ) : ℝ)⁻¹ • ∑ a ∈ outFold K b p.1, eV π a

/-- Coefficient vector of target minus estimate, `R̄ - R̂`. -/
noncomputable def errV (π : Par) (δ : Pt K b → Disc N) : Pt K b → Coord N → ℝ :=
  (-((K : ℝ) * b)⁻¹) • ∑ p, jV π δ p

lemma lin_hv (δ : Pt K b → Disc N) (E : Finset (Pt K b)) (γ : Pt K b → Coord N → ℝ) :
    lin (hv δ E) γ = sgn δ E * ((√K)⁻¹ * ∑ a ∈ E, γ a (Sum.inr (key δ E))) := by
  unfold hv; rw [lin_smul, lin_sum]; simp only [lin_unitVec]; ring

lemma lin_qv (δ : Pt K b → Disc N) (p a : Pt K b) (γ : Pt K b → Coord N → ℝ) :
    lin (qv δ p a) γ = sgn δ {p, a} * ((√2)⁻¹ * (γ p (Sum.inr (key δ {p, a}))
      - γ a (Sum.inr (key δ {p, a})))) := by
  unfold qv; rw [lin_smul, lin_add, lin_smul]; simp only [lin_unitVec]; ring

lemma kerF_sample (π : Par) (δ : Pt K b → Disc N) (γ : Pt K b → Coord N → ℝ) (p : Pt K b) :
    kerF δ (sample π δ γ) p = lin (π.ap • hPlusV δ p + π.am • hMinusV δ p) γ := by
  unfold hPlusV hMinusV
  simp only [lin_add, lin_smul, lin_sum, lin_hv, lin_qv]
  rfl

lemma lin_eV (π : Par) (δ : Pt K b → Disc N) (γ : Pt K b → Coord N → ℝ) (a : Pt K b) :
    lin (eV π a) γ = etaOf (sample π δ γ a) := by
  unfold eV; simp only [lin_add, lin_smul, lin_unitVec]; rfl

lemma resid_sample [NeZero N] (hb : 1 ≤ b) (π : Par) (δ : Pt K b → Disc N)
    (γ : Pt K b → Coord N → ℝ) (p : Pt K b) :
    resid (hashRule K N) (pop N π) (sample π δ γ) p = lin (jV π δ p) γ := by
  rw [resid_eq hb]
  have h : disc (sample π δ γ) = δ := rfl
  have hy : yOf (sample π δ γ p) = π.θ + π.r0 * γ p (Sum.inl false) := rfl
  rw [h, kerF_sample, hy]
  simp only [jV, lin_add, lin_smul, lin_unitVec]; ring

lemma lossTable_sample (π : Par) (δ : Pt K b → Disc N) (γ : Pt K b → Coord N → ℝ) (p : Pt K b) :
    lossTable (hashRule K N) (sample π δ γ) p = π.θ + lin (tabV π δ p) γ := by
  rw [lossTable_eq]
  have h : disc (sample π δ γ) = δ := rfl
  have hy : yOf (sample π δ γ p) = π.θ + π.r0 * γ p (Sum.inl false) := rfl
  rw [h, kerF_sample, hy]
  simp only [tabV, jV, lin_add, lin_smul, lin_sum, lin_unitVec, lin_eV π δ γ, div_eq_inv_mul]; ring

theorem Rhat_sub_Rbar {Z : Type*} [MeasurableSpace Z] (hK : 1 ≤ K) (hb : 1 ≤ b) (ℓ : Rule Z)
    (P : Measure Z) (x : Pt K b → Z) :
    Rhat (lossTable ℓ x) - Rbar ℓ P x = (∑ p, resid ℓ P x p) / ((K : ℝ) * b) := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have e : ∑ p : Pt K b, foldRisk ℓ P x p.1 = b * ∑ k, foldRisk ℓ P x k := by
    rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
  unfold Rhat Rbar resid
  rw [Finset.sum_sub_distrib, e]
  field_simp

lemma Rbar_sample [NeZero N] (hK : 1 ≤ K) (hb : 1 ≤ b) (π : Par) (δ : Pt K b → Disc N)
    (γ : Pt K b → Coord N → ℝ) :
    Rbar (hashRule K N) (pop N π) (sample π δ γ)
      = Rhat (lossTable (hashRule K N) (sample π δ γ)) + lin (errV π δ) γ := by
  have h := Rhat_sub_Rbar hK hb (hashRule K N) (pop N π) (sample π δ γ)
  simp only [resid_sample hb] at h
  unfold errV
  rw [lin_smul, lin_sum]
  rw [div_eq_inv_mul] at h
  linarith

end PriceOfTable
