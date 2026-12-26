import CVNet.NonemptyClass
import CVNet.DataMoments.StackMeasurable
import CVNet.DeployedModel
/-! # The single-sample moment condition: automatic for a fixed population, and an example

`RowHyp` bounds the moments of the readout of one sample by constants that do not depend on the sample size.
* `rowHyp_fixed`: when the population and the readout map do not change with the sample size, the condition follows from the standing
  assumptions `GDHyp`; the bound is `Rp q = E ‖read z‖^q`. So for a fixed network and a fixed population nothing is added.
  The condition matters only for families in which the network or the population grows with the sample size.
* `exists_deployed_inst`: for every table `κ` and every `b ≥ 2` there is an example that satisfies all the hypotheses of the statements
  on the deployed model, has `s² ≥ 1/16`, and really trains on the data. The hypotheses do not contradict each other. -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

omit [MeasurableSpace Z] [MeasurableSpace Θ] [BorelSpace Θ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The readout of one sample is bounded by the norm of the stacked readout. -/
lemma norm_read_le_stack (read : Z → Θ →L[ℝ] E) (x : Pt K b → Z) (p : Pt K b) : ‖read (x p)‖ ≤ stackNorm read x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (stackNorm_nonneg _ _) fun ϑ => le_trans (Real.le_sqrt_of_sq_le ?_) (stack_le read x ϑ)
  exact Finset.single_le_sum (f := fun s => ‖read (x s) ϑ‖ ^ 2) (fun s _ => sq_nonneg _) (Finset.mem_univ p)

omit [MeasurableSpace Θ] [BorelSpace Θ] in
/-- The operator norm of the readout is measurable. -/
lemma measurable_norm_read {read : Z → Θ →L[ℝ] E} (h : ∀ ϑ, Measurable fun z => read z ϑ) : Measurable fun z => ‖read z‖ := by
  have e : (fun z => ‖read z‖) = fun z => stackNorm read (fun _ : Pt 1 1 => z) := by
    funext z
    refine le_antisymm (norm_read_le_stack read (fun _ : Pt 1 1 => z) (0, 0)) ?_
    refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
    rintro _ ⟨ϑ, hϑ, rfl⟩
    have h1 : ‖ϑ‖ ≤ 1 := by simpa using hϑ
    have h2 : ‖read z ϑ‖ ≤ ‖read z‖ := ((read z).le_opNorm ϑ).trans (mul_le_of_le_one_right (norm_nonneg _) h1)
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    simpa using pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [e]
  exact (feat_measurable_stackNorm read fun ϑ => (h ϑ).norm).comp (Measurable.of_eval fun _ => measurable_id)

/-- Under the standing assumptions the readout of one sample has moments of every order. -/
theorem GDHyp.row_int {S : GDSpec Z Θ E K b} {P : Measure Z} [IsProbabilityMeasure P] {T : ℕ} {A C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ}
    (h : GDHyp S P T A C₀ C M c Cp) (p : Pt K b) (q : ℕ) : Integrable (fun z => ‖S.read z‖ ^ q) P := by
  have mp : MeasurePreserving (fun x : Pt K b → Z => x p) (sampleLaw K b P) P := measurePreserving_eval (fun _ : Pt K b => P) p
  have m := (measurable_norm_read S.meas_read).pow_const q
  rw [← mp.integrable_comp m.aestronglyMeasurable]
  refine (h.op_int q).mono' (m.comp mp.measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  show ‖‖S.read (x p)‖ ^ q‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_read_le_stack S.read x p) q

/-- **For a fixed population and a fixed readout map the moment condition follows from the standing assumptions**, with a bound
`Rp q = E ‖read z‖^q` in which the sample size does not appear. -/
theorem rowHyp_fixed {S : GDSpec Z Θ E K b} {P : Measure Z} [IsProbabilityMeasure P] {T : ℕ} {A C₀ C M : ℝ} {c : ℕ} {Cp : ℕ → ℝ}
    (h : GDHyp S P T A C₀ C M c Cp) (hK : 1 ≤ K) (hb : 1 ≤ b) {rd : Z → Θ →L[ℝ] E} (hrd : S.read = rd) :
    RowHyp S P fun q => ∫ z, ‖rd z‖ ^ q ∂P := by
  subst hrd
  exact ⟨fun q => h.row_int (⟨0, hK⟩, ⟨0, hb⟩) q, fun q => le_rfl⟩

end

/-- **The hypotheses on the deployed model hold together.** For every table of constants `κ` and every `b ≥ 2` there is an instance with
folds of size `b` that is balanced, has readout moments bounded by `1`, has true variance at least `1/16`, and, if at least one step is
taken, whose loss at a point changes whenever a point of another fold is deleted from training. -/
theorem exists_deployed_inst (κ : Const) (b : ℕ) (hb : 2 ≤ b) :
    ∃ I : Inst.{u} κ, I.b = b ∧ I.Balanced ∧ RowHyp I.S I.P (fun _ => 1) ∧ (1 / 16 : ℝ) ≤ I.cv.s2 I.P ∧
      (0 < κ.T → ∀ (x : I.Ω) (p q : Pt κ.K I.b), p.1 ≠ q.1 → I.cv.delTable x p q ≠ 0) := by
  refine ⟨Witness.toyInst κ b hb, rfl, (Witness.toyInst κ b hb).balanced_fullBatch (fun _ _ => rfl) (fun _ _ _ => rfl), ⟨fun q => ?_, fun q => ?_⟩,
    Witness.toy_s2_ge Witness.lineIso κ.two_le_K hb κ.T, fun hT x p q hpq => Witness.toy_delTable_ne Witness.lineIso κ.two_le_K hb hT x p q hpq⟩
  · exact integrable_const (‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ PUnit.{u + 1})‖ ^ q)
  · show ∫ _z, ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ PUnit.{u + 1})‖ ^ q ∂Witness.fair ≤ 1
    rw [integral_const, probReal_univ, one_smul]
    exact pow_le_one₀ (norm_nonneg _) ContinuousLinearMap.norm_id_le

end CVNet
