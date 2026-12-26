import CVNet.NetData
import CVNet.Multistep.Switch
/-! # Moments of regression samples -/

open MeasureTheory Finset

namespace CVNet

/-- A regression sample: features and a real response. -/
abbrev Sq (d : ℕ) := EuclideanSpace ℝ (Fin d) × ℝ

/-- Features that are sub-Gaussian in every direction, `E exp(⟨x, u⟩² / C₁²) ≤ 2` for `‖u‖ ≤ 1`;
the response is arbitrary. -/
def SubGx {d : ℕ} (C₁ : ℝ) (P : Measure (Sq d)) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 → ∫⁻ z, ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2)) ∂P ≤ 2

/-- Keeps the features and sets the label to a constant. -/
def tag {d : ℕ} (z : Sq d) : Smp d := (z.1, true)
theorem measurable_tag {d : ℕ} : Measurable (tag (d := d)) := measurable_fst.prodMk measurable_const

theorem isProb_tag {d : ℕ} (P : Measure (Sq d)) [IsProbabilityMeasure P] : IsProbabilityMeasure (P.map tag) :=
  (Measure.isProbabilityMeasure_map_iff measurable_tag.aemeasurable).mpr inferInstance

theorem SubGx.tag {d : ℕ} {C₁ : ℝ} {P : Measure (Sq d)} (h : SubGx C₁ P) : SubG C₁ (P.map tag) := by
  intro u hu
  have hm : Measurable fun z : Smp d => ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2)) := by fun_prop
  rw [lintegral_map hm measurable_tag]
  exact h u hu

theorem sampleLaw_tag {d K b : ℕ} (P : Measure (Sq d)) [IsProbabilityMeasure P] :
    sampleLaw K b (P.map tag) = (sampleLaw K b P).map fun (x : Pt K b → Sq d) (s : Pt K b) => CVNet.tag (x s) := by
  have := isProb_tag P
  exact (Measure.pi_map_pi (μ := fun _ : Pt K b => P) (f := fun _ => CVNet.tag) fun _ => measurable_tag.aemeasurable).symm

theorem measurable_rdLx (d m H : ℕ) (ϑ : Par d m H) : Measurable fun z : Sq d => rdL d m H z.1 ϑ := by
  have h := (measurable_rdL d m H ϑ).comp (measurable_tag (d := d))
  exact h

theorem subGx_dir {m H : ℕ} {C₁ D : ℝ} {r : ℕ} (hD : ∀ (d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ ϑ : Par d m H,
      Integrable (fun z : Smp d => ‖rdL d m H z.1 ϑ‖ ^ r) P ∧ ∫ z, ‖rdL d m H z.1 ϑ‖ ^ r ∂P ≤ D * ‖ϑ‖ ^ r)
    {d : ℕ} {P : Measure (Sq d)} [IsProbabilityMeasure P] (hP : SubGx C₁ P) (ϑ : Par d m H) :
    Integrable (fun z : Sq d => ‖rdL d m H z.1 ϑ‖ ^ r) P ∧ ∫ z : Sq d, ‖rdL d m H z.1 ϑ‖ ^ r ∂P ≤ D * ‖ϑ‖ ^ r := by
  have := isProb_tag P
  have h1 := hD d (P.map tag) hP.tag ϑ
  have hm : AEStronglyMeasurable (fun z : Smp d => ‖rdL d m H z.1 ϑ‖ ^ r) (P.map tag) :=
    ((measurable_rdL d m H ϑ).norm.pow_const r).aestronglyMeasurable
  refine ⟨(integrable_map_measure hm measurable_tag.aemeasurable).mp h1.1, ?_⟩
  have h2 := h1.2
  rw [integral_map measurable_tag.aemeasurable hm] at h2
  exact h2

theorem subGx_op {m H : ℕ} {C₀ C₁ D : ℝ} {r : ℕ} (hD : ∀ (K b d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P], 1 ≤ K → 1 ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → SubG C₁ P →
        Integrable (fun x : Pt K b → Smp d => stackNorm (fun z : Smp d => rdL d m H z.1) x ^ r) (sampleLaw K b P) ∧
        ∫ x, stackNorm (fun z : Smp d => rdL d m H z.1) x ^ r ∂sampleLaw K b P ≤ D * √((K : ℝ) * b) ^ r)
    {K b d : ℕ} {P : Measure (Sq d)} [IsProbabilityMeasure P] (hK : 1 ≤ K) (hb : 1 ≤ b) (hd : (d : ℝ) ≤ C₀ * ((K : ℝ) * b)) (hP : SubGx C₁ P) :
    Integrable (fun x : Pt K b → Sq d => stackNorm (fun z : Sq d => rdL d m H z.1) x ^ r) (sampleLaw K b P) ∧
      ∫ x, stackNorm (fun z : Sq d => rdL d m H z.1) x ^ r ∂sampleLaw K b P ≤ D * √((K : ℝ) * b) ^ r := by
  have := isProb_tag P
  have h1 := hD K b d (P.map tag) hK hb hd hP.tag
  have hm : AEStronglyMeasurable (fun x : Pt K b → Smp d => stackNorm (fun z : Smp d => rdL d m H z.1) x ^ r) (sampleLaw K b (P.map tag)) :=
    ((measurable_stackNorm_of (fun z : Smp d => rdL d m H z.1) fun ϑ => (measurable_rdL d m H ϑ).norm).pow_const r).aestronglyMeasurable
  have htag : Measurable fun (x : Pt K b → Sq d) (s : Pt K b) => CVNet.tag (x s) :=
    Measurable.of_eval fun s => measurable_tag.comp (measurable_pi_apply s)
  rw [sampleLaw_tag] at h1 hm
  refine ⟨(integrable_map_measure hm htag.aemeasurable).mp h1.1, ?_⟩
  have h2 := h1.2
  rw [integral_map htag.aemeasurable hm] at h2
  exact h2

end CVNet
