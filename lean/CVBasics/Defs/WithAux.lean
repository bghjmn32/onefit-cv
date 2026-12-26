import CVBasics.Defs.CVTest

/-! # Randomness that the learner does not read -/

open MeasureTheory ProbabilityTheory Finset

namespace CVBasics.CVProblem
variable {K b : ℕ} {𝒵 𝒰 H : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
variable {Aux : Type*} [MeasurableSpace Aux]

/-- Adds a random component that the learner does not read: seed `𝒰 × Aux` with law `ν ⊗ νaux`,
of which the learner reads the first component only. -/
noncomputable def withAux (P₀ : CVProblem K b 𝒵 𝒰 H) (Aux : Type*) [MeasurableSpace Aux]
    (νaux : Measure Aux) [IsProbabilityMeasure νaux] : CVProblem K b 𝒵 (𝒰 × Aux) H where
  μ := P₀.μ
  ν := P₀.ν.prod νaux
  learner :=
    { fit := fun t z u => P₀.learner.fit t z u.1
      fitDel := fun t j z u => P₀.learner.fitDel t j z u.1
      fit_reads := fun t u => P₀.learner.fit_reads t u.1
      fitDel_reads := fun t j u => P₀.learner.fitDel_reads t j u.1
      fitDel_of_not_mem := fun t j z u h => P₀.learner.fitDel_of_not_mem t j z u.1 h }
  loss := P₀.loss
  measurable_fit t := (P₀.measurable_fit t).comp
    (f := fun p : ((Slot K b → 𝒵) × (𝒰 × Aux)) × 𝒵 => ((p.1.1, p.1.2.1), p.2)) (by fun_prop)
  measurable_fitDel t j := (P₀.measurable_fitDel t j).comp
    (f := fun p : ((Slot K b → 𝒵) × (𝒰 × Aux)) × 𝒵 => ((p.1.1, p.1.2.1), p.2)) (by fun_prop)

/-- Forgets the additional component. -/
def auxProj (ω : Sample K b 𝒵 (𝒰 × Aux)) : Sample K b 𝒵 𝒰 := (ω.1, ω.2.1)

variable (P₀ : CVProblem K b 𝒵 𝒰 H) (νaux : Measure Aux) [IsProbabilityMeasure νaux]

lemma measurable_auxProj : Measurable (auxProj (K := K) (b := b) (𝒵 := 𝒵) (𝒰 := 𝒰) (Aux := Aux)) := by
  unfold auxProj; fun_prop

theorem measurePreserving_auxProj :
    MeasurePreserving auxProj (P₀.withAux Aux νaux).law P₀.law := by
  unfold auxProj law sampleLaw withAux
  exact (MeasurePreserving.id _).prod (measurePreserving_fst (μ := P₀.ν) (ν := νaux))

theorem integral_comp_auxProj (G : Sample K b 𝒵 𝒰 → ℝ) (hG : AEStronglyMeasurable G P₀.law) :
    ∫ ω, G (auxProj ω) ∂(P₀.withAux Aux νaux).law = ∫ ω, G ω ∂P₀.law := by
  have hmp := P₀.measurePreserving_auxProj νaux
  rw [← hmp.map_eq] at hG ⊢
  rw [integral_map hmp.measurable.aemeasurable hG]

@[simp] lemma withAux_foldLoss (t : Fin K) (ω : Sample K b 𝒵 (𝒰 × Aux)) (x : 𝒵) :
    (P₀.withAux Aux νaux).foldLoss t ω x = P₀.foldLoss t (auxProj ω) x := rfl
@[simp] lemma withAux_foldLossDel (t : Fin K) (j : Slot K b) (ω : Sample K b 𝒵 (𝒰 × Aux)) (x : 𝒵) :
    (P₀.withAux Aux νaux).foldLossDel t j ω x = P₀.foldLossDel t j (auxProj ω) x := rfl
@[simp] lemma withAux_e (i : Slot K b) (ω : Sample K b 𝒵 (𝒰 × Aux)) :
    (P₀.withAux Aux νaux).e i ω = P₀.e i (auxProj ω) := rfl
@[simp] lemma withAux_eDel (i j : Slot K b) (ω : Sample K b 𝒵 (𝒰 × Aux)) :
    (P₀.withAux Aux νaux).eDel i j ω = P₀.eDel i j (auxProj ω) := rfl
@[simp] lemma withAux_R (t : Fin K) (ω : Sample K b 𝒵 (𝒰 × Aux)) :
    (P₀.withAux Aux νaux).R t ω = P₀.R t (auxProj ω) := rfl
@[simp] lemma withAux_RDel (t : Fin K) (j : Slot K b) (ω : Sample K b 𝒵 (𝒰 × Aux)) :
    (P₀.withAux Aux νaux).RDel t j ω = P₀.RDel t j (auxProj ω) := rfl
@[simp] lemma withAux_RHat (ω : Sample K b 𝒵 (𝒰 × Aux)) :
    (P₀.withAux Aux νaux).RHat ω = P₀.RHat (auxProj ω) := rfl
@[simp] lemma withAux_RBar (ω : Sample K b 𝒵 (𝒰 × Aux)) :
    (P₀.withAux Aux νaux).RBar ω = P₀.RBar (auxProj ω) := rfl
@[simp] lemma withAux_F (ω : Sample K b 𝒵 (𝒰 × Aux)) :
    (P₀.withAux Aux νaux).F ω = P₀.F (auxProj ω) := rfl
@[simp] lemma withAux_J (i : Slot K b) (ω : Sample K b 𝒵 (𝒰 × Aux)) :
    (P₀.withAux Aux νaux).J i ω = P₀.J i (auxProj ω) := rfl
@[simp] lemma withAux_Δ (i j : Slot K b) (ω : Sample K b 𝒵 (𝒰 × Aux)) :
    (P₀.withAux Aux νaux).Δ i j ω = P₀.Δ i j (auxProj ω) := rfl
@[simp] lemma withAux_DStar (ω : Sample K b 𝒵 (𝒰 × Aux)) :
    (P₀.withAux Aux νaux).DStar ω = P₀.DStar (auxProj ω) := rfl

lemma measurable_F : Measurable P₀.F := by
  have h1 : Measurable P₀.RHat := by
    show Measurable (fun ω => ((K * b : ℕ) : ℝ)⁻¹ * ∑ i, P₀.e i ω)
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => P₀.measurable_e i)
  have h2 : Measurable P₀.RBar := by
    have hR := P₀.measurable_R
    show Measurable (fun ω => (K : ℝ)⁻¹ * ∑ t, P₀.R t ω)
    fun_prop
  show Measurable (fun ω => Real.sqrt (K * b) * (P₀.RHat ω - P₀.RBar ω))
  exact measurable_const.mul (h1.sub h2)

lemma measurable_DStar : Measurable P₀.DStar := by
  have h : ∀ t : Fin K, Measurable (Function.uncurry fun (ω : Sample K b 𝒵 𝒰) (x : 𝒵) =>
      (P₀.foldLoss t ω x - P₀.R t ω) ^ 2) := fun t =>
    ((P₀.measurable_foldLoss t).sub ((P₀.measurable_R t).comp measurable_fst)).pow_const 2
  have hc : ∀ t, Measurable (P₀.condVar t) := by
    intro t
    show Measurable (fun ω => ∫ x, (P₀.foldLoss t ω x - P₀.R t ω) ^ 2 ∂P₀.μ)
    exact (h t).stronglyMeasurable.integral_prod_right'.measurable
  show Measurable (fun ω => (K : ℝ)⁻¹ * ∑ t, P₀.condVar t ω)
  fun_prop

theorem sSq_withAux : (P₀.withAux Aux νaux).sSq = P₀.sSq :=
  P₀.integral_comp_auxProj νaux (fun ω => P₀.F ω ^ 2) ((P₀.measurable_F.pow_const 2).aestronglyMeasurable)

theorem D_withAux : (P₀.withAux Aux νaux).D = P₀.D :=
  P₀.integral_comp_auxProj νaux P₀.DStar P₀.measurable_DStar.aestronglyMeasurable

theorem C_withAux : (P₀.withAux Aux νaux).C = P₀.C := by
  unfold C
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  exact P₀.integral_comp_auxProj νaux (fun ω => P₀.J p.1 ω * P₀.J p.2 ω)
    ((P₀.measurable_J p.1).mul (P₀.measurable_J p.2)).aestronglyMeasurable

end CVBasics.CVProblem
