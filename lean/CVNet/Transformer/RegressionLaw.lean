import CVNet.Unbounded.RegressionVariance
import CVNet.Transformer.BinaryNoise
/-! # Regression data: arbitrary inputs, bounded signal, Gaussian noise -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet

section
variable {X : Type*} [MeasurableSpace X]

/-- Law of the regression data: `ξ ~ μ`, `y = f ξ + ε`, with `ε ~ N(0, v)` independent of `ξ`. -/
noncomputable def regLawX (μ : Measure X) (f : X → ℝ) (v : NNReal) : Measure (X × ℝ) :=
  (μ.prod (gaussianReal 0 v)).map fun w : X × ℝ => (w.1, f w.1 + w.2)

variable {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} {v : NNReal}

theorem measurable_regX (hf : Measurable f) : Measurable fun w : X × ℝ => (w.1, f w.1 + w.2) :=
  measurable_fst.prodMk ((hf.comp measurable_fst).add measurable_snd)

theorem isProb_regX (hf : Measurable f) : IsProbabilityMeasure (regLawX μ f v) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_regX hf).aemeasurable).mpr inferInstance

theorem regLawX_fst (hf : Measurable f) : (regLawX μ f v).map Prod.fst = μ := by
  unfold regLawX
  rw [Measure.map_map measurable_fst (measurable_regX hf)]
  have h1 : (Prod.fst ∘ fun w : X × ℝ => (w.1, f w.1 + w.2)) = Prod.fst := rfl
  rw [h1, Measure.map_fst_prod, measure_univ, one_smul]

theorem regX_mom (hf : Measurable f) {G : ℝ} (hG : ∀ t, |f t| ≤ G) (q : ℕ) :
    Integrable (fun z : X × ℝ => |z.2| ^ q) (regLawX μ f v) ∧
      ∫ z, |z.2| ^ q ∂regLawX μ f v ≤ 2 ^ q * (G ^ q + ∫ t, |t| ^ q ∂gaussianReal 0 v) := by
  have hm : AEStronglyMeasurable (fun z : X × ℝ => |z.2| ^ q) (regLawX μ f v) := (measurable_snd.abs.pow_const q).aestronglyMeasurable
  have hsnd : Integrable (fun w : X × ℝ => |w.2| ^ q) (μ.prod (gaussianReal 0 v)) := (gauss_pow v q).comp_snd _
  have hsnd' : ∫ w : X × ℝ, |w.2| ^ q ∂μ.prod (gaussianReal 0 v) = ∫ t, |t| ^ q ∂gaussianReal 0 v := by
    have h := integral_fun_snd (μ := μ) (ν := gaussianReal 0 v) (fun t : ℝ => |t| ^ q)
    rw [h, probReal_univ, one_smul]
  have hb : ∀ w : X × ℝ, |f w.1 + w.2| ^ q ≤ 2 ^ q * (G ^ q + |w.2| ^ q) := fun w => by
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) q).trans ((add_pow_le_two _ _ (abs_nonneg _) (abs_nonneg _) q).trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add_left (pow_le_pow_left₀ (abs_nonneg _) (hG _) q) _) (by positivity)
  have hdom : Integrable (fun w : X × ℝ => 2 ^ q * (G ^ q + |w.2| ^ q)) (μ.prod (gaussianReal 0 v)) := ((integrable_const _).add hsnd).const_mul _
  have hint : Integrable (fun w : X × ℝ => |f w.1 + w.2| ^ q) (μ.prod (gaussianReal 0 v)) := by
    refine hdom.mono' (((measurable_snd.comp (measurable_regX hf)).abs.pow_const q).aestronglyMeasurable) (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb w
  refine ⟨(integrable_map_measure hm (measurable_regX hf).aemeasurable).mpr hint, ?_⟩
  have h3 : ∫ z, |z.2| ^ q ∂regLawX μ f v = ∫ w : X × ℝ, |f w.1 + w.2| ^ q ∂μ.prod (gaussianReal 0 v) :=
    integral_map (measurable_regX hf).aemeasurable hm
  rw [h3]
  refine (integral_mono hint hdom hb).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (integrable_const _) hsnd, hsnd', integral_const, probReal_univ, one_smul]

theorem measurable_residX (hf : Measurable f) : Measurable fun z : X × ℝ => z.2 - f z.1 := measurable_snd.sub (hf.comp measurable_fst)

theorem regLawX_noise (hf : Measurable f) : (regLawX μ f v).map (fun z : X × ℝ => z.2 - f z.1) = gaussianReal 0 v := by
  unfold regLawX
  rw [Measure.map_map (measurable_residX hf) (measurable_regX hf)]
  have h1 : ((fun z : X × ℝ => z.2 - f z.1) ∘ fun w : X × ℝ => (w.1, f w.1 + w.2)) = Prod.snd := by
    funext w
    show f w.1 + w.2 - f w.1 = w.2
    ring
  rw [h1, Measure.map_snd_prod, measure_univ, one_smul]

theorem regX_s2_ge_of_env {K b N J : ℕ} {R : ℝ} {Y : (Pt K b → X × ℝ) → ℝ} (hf : Measurable f) {A : CVArray (X × ℝ) K b}
    (hA : ∀ x k, ∃ F : X → ℝ, ∀ ζ, A.φ x k ∅ ζ = (ζ.2 - F ζ.1) ^ 2)
    (E : Env A (regLawX μ f v) N J R Y) (hN : 2 ≤ N) (hJ : 2 ≤ J) (hK : 2 ≤ K) (hb : 2 ≤ b) : 2 * (v : ℝ) ^ 2 ≤ A.s2 (regLawX μ f v) := by
  have hP : IsProbabilityMeasure (regLawX μ f v) := isProb_regX hf
  set e : X × ℝ → ℝ := fun z => z.2 - f z.1 with he
  have hem : Measurable e := measurable_residX hf
  obtain ⟨t0, t1, t2⟩ := gauss_test_self v
  have hψ : Measurable fun t : ℝ => t ^ 2 - (v : ℝ) := by fun_prop
  have hg : Measurable fun z => e z ^ 2 - (v : ℝ) := hψ.comp hem
  have hg0 : ∫ z, (e z ^ 2 - (v : ℝ)) ∂regLawX μ f v = 0 := by
    rw [← t0, ← regLawX_noise (μ := μ) (v := v) hf]
    exact (integral_map (f := fun t : ℝ => t ^ 2 - (v : ℝ)) hem.aemeasurable hψ.aestronglyMeasurable).symm
  have hg2 : Integrable (fun z => (e z ^ 2 - (v : ℝ)) ^ 2) (regLawX μ f v) := by
    rw [← regLawX_noise (μ := μ) (v := v) hf] at t1
    exact (integrable_map_measure (hψ.pow_const 2).aestronglyMeasurable hem.aemeasurable).mp t1
  have hg2v : ∫ z, (e z ^ 2 - (v : ℝ)) ^ 2 ∂regLawX μ f v = 2 * (v : ℝ) ^ 2 := by
    rw [← t2, ← regLawX_noise (μ := μ) (v := v) hf]
    exact (integral_map (f := fun t : ℝ => (t ^ 2 - (v : ℝ)) ^ 2) hem.aemeasurable (hψ.pow_const 2).aestronglyMeasurable).symm
  have hin : ∀ x k, ∫ ζ, A.φ x k ∅ ζ * (e ζ ^ 2 - (v : ℝ)) ∂regLawX μ f v = 2 * (v : ℝ) ^ 2 := by
    intro x k
    obtain ⟨F, hF⟩ := hA x k
    have hi := E.int_phi_mul hN hg hg2 x k
    have hr : AEMeasurable (fun w : X × ℝ => ((w.1, f w.1 + w.2) : X × ℝ)) (μ.prod (gaussianReal 0 v)) := (measurable_regX hf).aemeasurable
    have hi' : Integrable (fun w : X × ℝ => A.φ x k ∅ (w.1, f w.1 + w.2) * (e (w.1, f w.1 + w.2) ^ 2 - (v : ℝ))) (μ.prod (gaussianReal 0 v)) :=
      (integrable_map_measure hi.1 hr).mp hi
    have h1 : ∫ ζ, A.φ x k ∅ ζ * (e ζ ^ 2 - (v : ℝ)) ∂regLawX μ f v
        = ∫ w : X × ℝ, A.φ x k ∅ (w.1, f w.1 + w.2) * (e (w.1, f w.1 + w.2) ^ 2 - (v : ℝ)) ∂μ.prod (gaussianReal 0 v) :=
      integral_map hr hi.1
    rw [h1, integral_prod _ hi']
    have h2 : ∀ ξ : X, ∫ t, A.φ x k ∅ (ξ, f ξ + t) * (e (ξ, f ξ + t) ^ 2 - (v : ℝ)) ∂gaussianReal 0 v = 2 * (v : ℝ) ^ 2 := fun ξ => by
      rw [← gauss_test v (f ξ - F ξ)]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      show A.φ x k ∅ (ξ, f ξ + t) * ((f ξ + t - f ξ) ^ 2 - (v : ℝ)) = _
      rw [hF]
      show (f ξ + t - F ξ) ^ 2 * _ = _
      ring
    simp only [h2]
    rw [integral_const, probReal_univ, one_smul]
  have h := E.s2_ge_test hN hJ hK hb hg hg2 hg0
  simp only [hin] at h
  rw [hg2v] at h
  have hKr : (K : ℝ) ≠ 0 := by have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
                               linarith
  have h3 : (∑ _k : Fin K, ∫ _x : Pt K b → X × ℝ, 2 * (v : ℝ) ^ 2 ∂sampleLaw K b (regLawX μ f v)) / K = 2 * (v : ℝ) ^ 2 := by
    simp only [integral_const, probReal_univ, one_smul]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [h3] at h
  linarith

end

theorem tokSubG_regLawX {X : Type*} [MeasurableSpace X] {N d : ℕ} {C₁ : ℝ} {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} {v : NNReal}
    (hf : Measurable f) {feat : X → Tok N d} (hfe : Measurable feat) (h : TokSubG C₁ μ feat) :
    TokSubG C₁ (regLawX μ f v) fun z => feat z.1 := by
  intro p u hu
  have h0 : Measurable fun x : X => feat x p := (measurable_pi_apply p).comp hfe
  have hm0 : Measurable fun w : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (Real.exp ((inner ℝ w u) ^ 2 / C₁ ^ 2)) := by fun_prop
  have hm : Measurable fun x : X => ENNReal.ofReal (Real.exp ((inner ℝ (feat x p) u) ^ 2 / C₁ ^ 2)) := hm0.comp h0
  have h3 : ∫⁻ x, ENNReal.ofReal (Real.exp ((inner ℝ (feat x p) u) ^ 2 / C₁ ^ 2)) ∂(regLawX μ f v).map Prod.fst
      = ∫⁻ z, ENNReal.ofReal (Real.exp ((inner ℝ (feat z.1 p) u) ^ 2 / C₁ ^ 2)) ∂regLawX μ f v := lintegral_map hm measurable_fst
  rw [regLawX_fst hf] at h3
  exact h3.symm.trans_le (h p u hu)

end CVNet
