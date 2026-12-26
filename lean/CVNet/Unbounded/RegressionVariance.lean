import CVNet.Unbounded.RegressionLaw
import CVNet.Unbounded.VarianceLower
import CVNet.Unbounded.GaussianMoments
/-! # Regression: the true variance is bounded away from zero -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

theorem gauss_int_pow (v : NNReal) (q : ℕ) : Integrable (fun t : ℝ => t ^ q) (gaussianReal 0 v) :=
  (gauss_pow v q).mono' (by fun_prop) (ae_of_all _ fun t => by rw [norm_pow, Real.norm_eq_abs])

theorem gauss_test (v : NNReal) (a : ℝ) : ∫ t, (a + t) ^ 2 * (t ^ 2 - v) ∂gaussianReal 0 v = 2 * (v : ℝ) ^ 2 := by
  obtain ⟨m1, m2, m3, m4⟩ := gauss_moments v
  have i1 : Integrable (fun t : ℝ => t) (gaussianReal 0 v) := by simpa using gauss_int_pow v 1
  have i2 := gauss_int_pow v 2
  have i3 := gauss_int_pow v 3
  have i4 := gauss_int_pow v 4
  have h : ∀ t : ℝ, (a + t) ^ 2 * (t ^ 2 - v) = (t ^ 4 + 2 * a * t ^ 3) + (a ^ 2 - v) * t ^ 2 - (2 * a * v * t + a ^ 2 * v) := fun t => by ring
  simp only [h]
  have j1 : Integrable (fun t : ℝ => t ^ 4 + 2 * a * t ^ 3) (gaussianReal 0 v) := i4.add (i3.const_mul _)
  have j2 : Integrable (fun t : ℝ => (t ^ 4 + 2 * a * t ^ 3) + (a ^ 2 - v) * t ^ 2) (gaussianReal 0 v) := j1.add (i2.const_mul _)
  have j3 : Integrable (fun t : ℝ => 2 * a * v * t + a ^ 2 * v) (gaussianReal 0 v) := (i1.const_mul _).add (integrable_const _)
  rw [integral_sub j2 j3, integral_add j1 (i2.const_mul _), integral_add i4 (i3.const_mul _), integral_add (i1.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const_mul, m1, m2, m3, m4, integral_const, probReal_univ, one_smul]
  ring

theorem gauss_test_self (v : NNReal) : ∫ t, (t ^ 2 - (v : ℝ)) ∂gaussianReal 0 v = 0 ∧
    Integrable (fun t : ℝ => (t ^ 2 - (v : ℝ)) ^ 2) (gaussianReal 0 v) ∧ ∫ t, (t ^ 2 - (v : ℝ)) ^ 2 ∂gaussianReal 0 v = 2 * (v : ℝ) ^ 2 := by
  obtain ⟨-, m2, -, m4⟩ := gauss_moments v
  have i2 := gauss_int_pow v 2
  have i4 := gauss_int_pow v 4
  have h : ∀ t : ℝ, (t ^ 2 - (v : ℝ)) ^ 2 = t ^ 4 - (2 * v * t ^ 2 - (v : ℝ) ^ 2) := fun t => by ring
  have j : Integrable (fun t : ℝ => 2 * (v : ℝ) * t ^ 2 - (v : ℝ) ^ 2) (gaussianReal 0 v) := (i2.const_mul _).sub (integrable_const _)
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_sub i2 (integrable_const _), m2, integral_const, probReal_univ, one_smul, sub_self]
  · simp only [h]; exact i4.sub j
  · simp only [h]
    rw [integral_sub i4 j, integral_sub (i2.const_mul _) (integrable_const _), integral_const_mul, m2, m4, integral_const, probReal_univ, one_smul]
    ring

section
variable {d p : ℕ} {u : Fin p → EuclideanSpace ℝ (Fin d)} {f : (Fin p → ℝ) → ℝ} {v : NNReal}

theorem measurable_resid (hf : Measurable f) : Measurable fun z : Sq d => z.2 - f (fun i => inner ℝ (u i) z.1) := by
  have h1 : Measurable fun z : Sq d => fun i => (inner ℝ (u i) z.1 : ℝ) :=
    Measurable.of_eval fun i => (by fun_prop : Continuous fun z : Sq d => (inner ℝ (u i) z.1 : ℝ)).measurable
  exact measurable_snd.sub (hf.comp h1)

theorem regLaw_noise (hf : Measurable f) :
    (regLaw u f v).map (fun z : Sq d => z.2 - f (fun i => inner ℝ (u i) z.1)) = gaussianReal 0 v := by
  unfold regLaw
  rw [Measure.map_map (measurable_resid hf) (measurable_reg hf)]
  have h1 : ((fun z : Sq d => z.2 - f (fun i => inner ℝ (u i) z.1)) ∘ fun w : EuclideanSpace ℝ (Fin d) × ℝ =>
      (w.1, f (fun i => inner ℝ (u i) w.1) + w.2)) = Prod.snd := by
    funext w
    show f (fun i => inner ℝ (u i) w.1) + w.2 - f (fun i => inner ℝ (u i) w.1) = w.2
    ring
  rw [h1, Measure.map_snd_prod, measure_univ, one_smul]

theorem reg_s2_ge_of_env {K b N J : ℕ} {R : ℝ} {Y : (Pt K b → Sq d) → ℝ} (hf : Measurable f) {A : CVArray (Sq d) K b}
    (hA : ∀ x k, ∃ F : EuclideanSpace ℝ (Fin d) → ℝ, ∀ ζ, A.φ x k ∅ ζ = (ζ.2 - F ζ.1) ^ 2)
    (E : Env A (regLaw u f v) N J R Y) (hN : 2 ≤ N) (hJ : 2 ≤ J) (hK : 2 ≤ K) (hb : 2 ≤ b) : 2 * (v : ℝ) ^ 2 ≤ A.s2 (regLaw u f v) := by
  have hP : IsProbabilityMeasure (regLaw u f v) := isProb_reg hf
  set e : Sq d → ℝ := fun z => z.2 - f (fun i => inner ℝ (u i) z.1) with he
  have hem : Measurable e := measurable_resid hf
  obtain ⟨t0, t1, t2⟩ := gauss_test_self v
  have hψ : Measurable fun t : ℝ => t ^ 2 - (v : ℝ) := by fun_prop
  have hg : Measurable fun z => e z ^ 2 - (v : ℝ) := hψ.comp hem
  have hg0 : ∫ z, (e z ^ 2 - (v : ℝ)) ∂regLaw u f v = 0 := by
    rw [← t0, ← regLaw_noise (u := u) (v := v) hf]
    exact (integral_map (f := fun t : ℝ => t ^ 2 - (v : ℝ)) hem.aemeasurable hψ.aestronglyMeasurable).symm
  have hg2 : Integrable (fun z => (e z ^ 2 - (v : ℝ)) ^ 2) (regLaw u f v) := by
    rw [← regLaw_noise (u := u) (v := v) hf] at t1
    exact (integrable_map_measure (hψ.pow_const 2).aestronglyMeasurable hem.aemeasurable).mp t1
  have hg2v : ∫ z, (e z ^ 2 - (v : ℝ)) ^ 2 ∂regLaw u f v = 2 * (v : ℝ) ^ 2 := by
    rw [← t2, ← regLaw_noise (u := u) (v := v) hf]
    exact (integral_map (f := fun t : ℝ => (t ^ 2 - (v : ℝ)) ^ 2) hem.aemeasurable (hψ.pow_const 2).aestronglyMeasurable).symm
  have hin : ∀ x k, ∫ ζ, A.φ x k ∅ ζ * (e ζ ^ 2 - (v : ℝ)) ∂regLaw u f v = 2 * (v : ℝ) ^ 2 := by
    intro x k
    obtain ⟨F, hF⟩ := hA x k
    have hi := E.int_phi_mul hN hg hg2 x k
    have hr : AEMeasurable (fun w : EuclideanSpace ℝ (Fin d) × ℝ => ((w.1, f (fun i => inner ℝ (u i) w.1) + w.2) : Sq d))
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 v)) := (measurable_reg hf).aemeasurable
    have hi' : Integrable (fun w : EuclideanSpace ℝ (Fin d) × ℝ => A.φ x k ∅ (w.1, f (fun i => inner ℝ (u i) w.1) + w.2)
        * (e (w.1, f (fun i => inner ℝ (u i) w.1) + w.2) ^ 2 - (v : ℝ))) ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 v)) :=
      (integrable_map_measure hi.1 hr).mp hi
    have h1 : ∫ ζ, A.φ x k ∅ ζ * (e ζ ^ 2 - (v : ℝ)) ∂regLaw u f v
        = ∫ w : EuclideanSpace ℝ (Fin d) × ℝ, A.φ x k ∅ (w.1, f (fun i => inner ℝ (u i) w.1) + w.2)
          * (e (w.1, f (fun i => inner ℝ (u i) w.1) + w.2) ^ 2 - (v : ℝ)) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 v) :=
      integral_map hr hi.1
    rw [h1, integral_prod _ hi']
    have h2 : ∀ ξ : EuclideanSpace ℝ (Fin d), ∫ t, A.φ x k ∅ (ξ, f (fun i => inner ℝ (u i) ξ) + t)
        * (e (ξ, f (fun i => inner ℝ (u i) ξ) + t) ^ 2 - (v : ℝ)) ∂gaussianReal 0 v = 2 * (v : ℝ) ^ 2 := fun ξ => by
      rw [← gauss_test v (f (fun i => inner ℝ (u i) ξ) - F ξ)]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      show A.φ x k ∅ (ξ, f (fun i => inner ℝ (u i) ξ) + t) * ((f (fun i => inner ℝ (u i) ξ) + t - f (fun i => inner ℝ (u i) ξ)) ^ 2 - (v : ℝ)) = _
      rw [hF]
      show (f (fun i => inner ℝ (u i) ξ) + t - F ξ) ^ 2 * _ = _
      ring
    simp only [h2]
    rw [integral_const, probReal_univ, one_smul]
  have h := E.s2_ge_test hN hJ hK hb hg hg2 hg0
  simp only [hin] at h
  rw [hg2v] at h
  have hKr : (K : ℝ) ≠ 0 := by have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
                               linarith
  have h3 : (∑ _k : Fin K, ∫ _x : Pt K b → Sq d, 2 * (v : ℝ) ^ 2 ∂sampleLaw K b (regLaw u f v)) / K = 2 * (v : ℝ) ^ 2 := by
    simp only [integral_const, probReal_univ, one_smul]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [h3] at h
  linarith

theorem netSq_s2_ge {m H K b : ℕ} (T : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hf : Measurable f) {G : ℝ} (hG : ∀ t, |f t| ≤ G) {A C₀ : ℝ}
    (q : HistHP d m H K b) (hq : q.Bdd T A C₀) : 2 * (v : ℝ) ^ 2 ≤ ((netSq q).toCV T).s2 (regLaw u f v) := by
  have hP : IsProbabilityMeasure (regLaw u f v) := isProb_reg hf
  have hn : 0 < (K : ℝ) * b := NormalApprox.npos hK hb
  set D : ℝ := max (max C₀ ((d : ℝ) / ((K : ℝ) * b))) 1 with hD
  have hD0 : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdD : (d : ℝ) ≤ D * ((K : ℝ) * b) := (div_le_iff₀ hn).mp ((le_max_right _ _).trans (le_max_left _ _))
  have hq' : q.Bdd T A D := ⟨fun k => (hq.init_le k).trans ((le_max_left _ _).trans (le_max_left _ _)), hq.α_le, hq.β_le, hq.γ_le, hq.wt_le⟩
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := netSq_inst K T m H hK A D 2 hD0 two_pos fun r => 2 ^ r * (G ^ r + ∫ t, |t| ^ r ∂gaussianReal 0 v)
  subst hKκ
  subst hTκ
  have h := hyp b d hb hdD (regLaw u f v) (subGx_of_gauss (regLaw_fst hf)) (reg_mom hf hG) q hq'
  set I := netSqInst κ hb (regLaw u f v) q h with hI
  obtain ⟨R, -, hR⟩ := MInstP.env.{0} κ.hist.resp 2 2 (by norm_num) one_pos
  have E := hR I.toMInstP
  rw [I.toMInstP_cv] at E
  exact reg_s2_ge_of_env hf (fun x k => ⟨fun ξ => netOut (rdL d m H ξ ((netSq q).theta x k ∅ κ.T)), fun ζ => rfl⟩) E le_rfl le_rfl hK hb

end

theorem two_layer_tanh_squared_noise (K T m : ℕ) (hK : 2 ≤ K) (lr r₀ C₀ G : ℝ) {v : NNReal} (hv : 0 < v) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (b d p : ℕ), N ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (u : Fin p → EuclideanSpace ℝ (Fin d)) (f : (Fin p → ℝ) → ℝ), Measurable f → (∀ t, |f t| ≤ G) →
        ∀ init : Fin K → Par d m 0, (∀ k, ‖init k‖ ≤ r₀) →
          BarsOK ((netSq (gdHist (b := b) init lr)).toCV T) (regLaw u f v) ((netSq (gdHist (b := b) init lr)).dfold T) τ z α η := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  obtain ⟨N, hN⟩ := two_layer_tanh_squared K T m hK lr r₀ C₀ G v hv' hz hτ hη
  refine ⟨max N 2, fun b d p hb hd u f hf hG init hi => ?_⟩
  refine hN b d p ((le_max_left _ _).trans hb) hd u f hf hG init hi ?_
  refine le_trans ?_ (netSq_s2_ge T hK ((le_max_right _ _).trans hb) hf hG (gdHist init lr) (gdHist_bdd init lr T hi))
  nlinarith [sq_nonneg (v : ℝ)]

end CVNet
