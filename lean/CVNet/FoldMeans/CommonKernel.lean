import CVNet.FoldMeans.Checkpoints
/-! # One conditional law for all populations and learners

`gaussian_checkpoints_kernel`: for every event `S` about the array of all signed residuals of all
`T` checkpoints there is ONE measurable function `g` of the `K` Gram matrices such that, whatever
the number of columns, the covariance `Γ`, the learners, the seed and the target,

  `P(residuals ∈ S, target ∈ B) = E[ g(Gram matrices) ; target ∈ B ]`   for all measurable `B`.

So `g(Gram)` is the conditional probability of `S` given (Gram matrices, target) in every setting at
once.  `T = 1` is the statement that the table given its `K` fold means has one fixed law. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace CVTable

section general
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K m : ℕ}

/-- One function of the second moments serves as conditional probability of `S` under every
rotation-invariant law. -/
theorem common_conditional (W : Submodule ℝ V) {S : Set (Data K m V)} (hS : MeasurableSet S) :
    ∃ g : Moments K m V → ℝ≥0∞, Measurable g ∧
      ∀ {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure (Data K m V × Θ)) [IsProbabilityMeasure ρ],
        (∀ O : Fin K → fixer W, ρ.map (fun q => (rotAll O q.1, q.2)) = ρ) →
        ∀ B : Set Θ, MeasurableSet B →
          ρ (S ×ˢ B) = ∫⁻ q in {q | q.2 ∈ B}, g (moments W q.1) ∂ρ := by
  obtain ⟨g, hg, hgE⟩ := exists_factor (K := K) (m := m) W hS
  refine ⟨g, hg, fun {Θ} _ ρ _ hρ B hB => ?_⟩
  have hBm : MeasurableSet {q : Data K m V × Θ | q.2 ∈ B} := measurable_snd hB
  rw [measure_rect W ρ hρ hS hB, ← lintegral_indicator hBm]
  refine lintegral_congr fun q => ?_
  by_cases hq : q.2 ∈ B
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (by exact hq), hgE, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (by exact hq), zero_mul]

end general

/-- **The residual table given its Gram matrices has one law**, the same for every population, every
family of `T` second-moment learners, every seed and jointly with every target. -/
theorem gaussian_checkpoints_kernel {K b T : ℕ} {S : Set (Data K T (Rows b))}
    (hS : MeasurableSet S) :
    ∃ g : (Fin K → Fin T → Fin T → ℝ) → ℝ≥0∞, Measurable g ∧
      ∀ {m : ℕ} (Γ : Matrix (Fin m) (Fin m) ℝ) {Ω : Type*} [MeasurableSpace Ω]
        (A : Fin T → Learner (⊥ : Submodule ℝ (Rows b)) K m Ω)
        (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Type*} [MeasurableSpace Θ]
        (θ : Moments K m (Rows b) × Ω → Θ), Measurable θ → ∀ B : Set Θ, MeasurableSet B →
          ((gaussData K b 0 Γ).prod P) {q | residuals A q ∈ S ∧ θ (moments ⊥ q.1, q.2) ∈ B}
            = ∫⁻ q in {q | θ (moments ⊥ q.1, q.2) ∈ B}, g (gramK (residuals A q))
                ∂((gaussData K b 0 Γ).prod P) := by
  obtain ⟨g, hg, H⟩ := common_conditional (⊥ : Submodule ℝ (Rows b)) hS
  have hlift : Measurable fun G : Fin K → Fin T → Fin T → ℝ =>
      ((fun k s t => b * G k s t, fun _ _ => 0) : Moments K T (Rows b)) := by
    refine Measurable.prodMk ?_ measurable_const
    refine Measurable.of_eval fun k => Measurable.of_eval fun s => Measurable.of_eval fun t => ?_
    have h0 : Measurable fun p : Fin K → Fin T → Fin T → ℝ => p k s t :=
      (measurable_pi_apply t).comp ((measurable_pi_apply s).comp (measurable_pi_apply k))
    exact h0.const_mul (b : ℝ)
  refine ⟨fun G => g (fun k s t => b * G k s t, fun _ _ => 0), hg.comp hlift, ?_⟩
  intro m Γ Ω _ A P _ Θ _ θ hθ B hB
  have hE : ∀ E : Data K T (Rows b), moments (⊥ : Submodule ℝ (Rows b)) E
      = (fun k s t => b * gramK E k s t, fun _ _ => 0) := by
    intro E
    refine Prod.ext ?_ ?_
    · funext k s t; exact inner_eq_gramK E k s t
    · funext k s; simp [moments]
  have hf : Measurable fun q : Data K m (Rows b) × Ω => (residuals A q, θ (moments ⊥ q.1, q.2)) :=
    (measurable_residuals A).prodMk (hθ.comp measurable_state)
  have : IsProbabilityMeasure (((gaussData K b 0 Γ).prod P).map
      (fun q => (residuals A q, θ (moments ⊥ q.1, q.2)))) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have h := H (((gaussData K b 0 Γ).prod P).map
      (fun q => (residuals A q, θ (moments ⊥ q.1, q.2))))
    (residuals_invariant A _ (fun O _ => gaussData_rot Γ O) P θ hθ) B hB
  have hBm : MeasurableSet {q : Data K T (Rows b) × Θ | q.2 ∈ B} := measurable_snd hB
  have hgm : Measurable fun q : Data K T (Rows b) × Θ =>
      g (moments (⊥ : Submodule ℝ (Rows b)) q.1) :=
    hg.comp (measurable_moments.comp measurable_fst)
  rw [Measure.map_apply hf (hS.prod hB), setLIntegral_map hBm hgm hf] at h
  simp only [hE] at h
  exact h

end CVTable

#print axioms CVTable.common_conditional
#print axioms CVTable.gaussian_checkpoints_kernel
