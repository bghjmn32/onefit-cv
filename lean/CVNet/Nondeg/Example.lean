import CVNet.Nondeg.TanhVariance
/-! # Ingredients of a concrete example: noisy labels from an arbitrary teacher -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace CVNet

/-- A flip variable, true with probability `ρ`. -/
noncomputable def flipLaw (ρ : ℝ) : Measure Bool :=
  ENNReal.ofReal ρ • Measure.dirac true + ENNReal.ofReal (1 - ρ) • Measure.dirac false

section flip
variable {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
include h0 h1

theorem nd_isProb_flip : IsProbabilityMeasure (flipLaw ρ) :=
  ⟨by
    simp only [flipLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0 (by linarith)]
    simp⟩

theorem nd_integral_flip (f : Bool → ℝ) : ∫ y, f y ∂flipLaw ρ = ρ * f true + (1 - ρ) * f false := by
  have f1 : IsFiniteMeasure (ENNReal.ofReal ρ • Measure.dirac true) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have f2 : IsFiniteMeasure (ENNReal.ofReal (1 - ρ) • Measure.dirac false) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold flipLaw
  rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
    smul_eq_mul]
end flip

/-- Teacher labels with flips: `y = y₀(x) xor ε` with `ε` independent of `x` and true with
probability `ρ`; `y₀` is any measurable function of the features. -/
noncomputable def teacherLaw {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (y₀ : EuclideanSpace ℝ (Fin d) → Bool)
    (ρ : ℝ) : Measure (Smp d) := (μ.prod (flipLaw ρ)).map fun p => (p.1, xor (y₀ p.1) p.2)

section teacher
variable {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
  {y₀ : EuclideanSpace ℝ (Fin d) → Bool} (hy : Measurable y₀) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
include hy h0 h1

omit [IsProbabilityMeasure μ] h0 h1 in
theorem nd_measurable_teacher : Measurable fun p : EuclideanSpace ℝ (Fin d) × Bool => ((p.1, xor (y₀ p.1) p.2) : Smp d) :=
  measurable_fst.prodMk ((measurable_of_countable fun q : Bool × Bool => xor q.1 q.2).comp
    ((hy.comp measurable_fst).prodMk measurable_snd))

theorem nd_isProb_teacher : IsProbabilityMeasure (teacherLaw μ y₀ ρ) := by
  have := nd_isProb_flip h0 h1
  exact (Measure.isProbabilityMeasure_map_iff (nd_measurable_teacher hy).aemeasurable).mpr inferInstance

theorem nd_labelProb_teacher : LabelProb (fun x => if y₀ x then 1 - ρ else ρ) (teacherLaw μ y₀ ρ) := by
  have := nd_isProb_flip h0 h1
  have hπm : Measurable fun x => if y₀ x then 1 - ρ else ρ :=
    (measurable_of_countable fun e : Bool => if e then 1 - ρ else ρ).comp hy
  have hπ : BM fun x => if y₀ x then 1 - ρ else ρ := ⟨hπm, 1, fun x => by
    show |if y₀ x then 1 - ρ else ρ| ≤ 1
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith⟩
  refine ⟨hπm, fun x => ?_, fun x => ?_, fun h hh => ?_⟩
  · show 0 ≤ if y₀ x then 1 - ρ else ρ
    split_ifs <;> linarith
  · show (if y₀ x then 1 - ρ else ρ) ≤ 1
    split_ifs <;> linarith
  · have bl : BM fun z : Smp d => h z.1 * lab01 z.2 :=
      (hh.comp measurable_fst).mul ⟨nd_measurable_lab01.comp measurable_snd, 1, fun z => nd_abs_lab01_le z.2⟩
    have br : BM fun z : Smp d => h z.1 * (if y₀ z.1 then 1 - ρ else ρ) :=
      (hh.comp measurable_fst).mul (hπ.comp measurable_fst)
    have hT := nd_measurable_teacher (d := d) hy
    unfold teacherLaw
    rw [integral_map hT.aemeasurable bl.1.aestronglyMeasurable, integral_map hT.aemeasurable br.1.aestronglyMeasurable,
      integral_prod _ (bl.comp hT).integrable, integral_prod _ (br.comp hT).integrable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ∫ e, h x * lab01 (xor (y₀ x) e) ∂flipLaw ρ = ∫ _e, h x * (if y₀ x then 1 - ρ else ρ) ∂flipLaw ρ
    rw [nd_integral_flip h0 h1, integral_const, probReal_univ, one_smul]
    cases y₀ x <;> simp [lab01] <;> ring

theorem nd_noisyLabel_teacher : NoisyLabel (ρ * (1 - ρ)) (teacherLaw μ y₀ ρ) := by
  refine ⟨_, nd_labelProb_teacher μ hy h0 h1, Filter.Eventually.of_forall fun z => ?_⟩
  show ρ * (1 - ρ) ≤ (if y₀ z.1 then 1 - ρ else ρ) * (1 - if y₀ z.1 then 1 - ρ else ρ)
  split_ifs
  · exact le_of_eq (by ring)
  · exact le_rfl

omit [IsProbabilityMeasure μ] in
theorem nd_subG_teacher {C₁ : ℝ} (h : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp ((inner ℝ x u) ^ 2 / C₁ ^ 2)) ∂μ ≤ 2) : SubG C₁ (teacherLaw μ y₀ ρ) := by
  have := nd_isProb_flip h0 h1
  intro u hu
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (Real.exp ((inner ℝ x u) ^ 2 / C₁ ^ 2)) := by
    fun_prop
  have h3 := lintegral_map (μ := μ.prod (flipLaw ρ))
    (f := fun z : Smp d => ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2))) (hm.comp measurable_fst)
    (nd_measurable_teacher hy)
  have h2 := lintegral_map (μ := μ.prod (flipLaw ρ)) hm measurable_fst
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h2
  exact h3.trans_le (h2.symm.trans_le (h u hu))

end teacher

/-- The initial value with an output bias only: the network output is constantly `c`. -/
noncomputable def biasInit (d m H : ℕ) (c : ℝ) : Par d m H :=
  WithLp.toLp 2 (0, EuclideanSpace.single (.inr (.inr (.inr ()))) c)

theorem nd_norm_biasInit (d m H : ℕ) (c : ℝ) : ‖biasInit d m H c‖ = |c| := by
  unfold biasInit
  rw [WithLp.norm_toLp_snd, PiLp.norm_single, Real.norm_eq_abs]

theorem nd_netOut_biasInit (d m H : ℕ) (c : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    netOut (rdL d m H ξ (biasInit d m H c)) = c := by
  have h : (rdL d m H ξ (biasInit d m H c)).snd = EuclideanSpace.single (.inr (.inr (.inr ()))) c := rfl
  unfold netOut
  rw [h]
  simp

theorem nd_one_sub_two_prob1 (c : ℝ) (hc : 0 < c) : 0 < 2 * prob1 c - 1 := by
  have h1 : Real.exp (-c) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have h2 := Real.exp_pos (-c)
  have h3 : (2 : ℝ)⁻¹ < prob1 c := by
    unfold prob1
    exact (inv_lt_inv₀ (by norm_num) (by linarith)).mpr (by linarith)
  linarith

end CVNet
