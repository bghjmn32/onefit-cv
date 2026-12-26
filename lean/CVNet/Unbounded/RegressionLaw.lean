import CVNet.Unbounded.TanhSquared
/-! # A regression law: a bounded function of projections plus Gaussian noise -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

section
variable {d p : ℕ}

/-- Law of the regression data: `x ~ N(0, I_d)`, `y = f(⟨u_1, x⟩, …, ⟨u_p, x⟩) + ε`, with `ε ~
N(0, v)` independent of `x`. -/
noncomputable def regLaw (u : Fin p → EuclideanSpace ℝ (Fin d)) (f : (Fin p → ℝ) → ℝ) (v : NNReal) : Measure (Sq d) :=
  ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 v)).map
    fun w : EuclideanSpace ℝ (Fin d) × ℝ => (w.1, f (fun i => inner ℝ (u i) w.1) + w.2)

variable {u : Fin p → EuclideanSpace ℝ (Fin d)} {f : (Fin p → ℝ) → ℝ} {v : NNReal}

theorem measurable_reg (hf : Measurable f) :
    Measurable fun w : EuclideanSpace ℝ (Fin d) × ℝ => (w.1, f (fun i => inner ℝ (u i) w.1) + w.2) := by
  have h1 : Measurable fun w : EuclideanSpace ℝ (Fin d) × ℝ => fun i => (inner ℝ (u i) w.1 : ℝ) :=
    Measurable.of_eval fun i => (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) × ℝ => (inner ℝ (u i) w.1 : ℝ)).measurable
  exact measurable_fst.prodMk ((hf.comp h1).add measurable_snd)

theorem isProb_reg (hf : Measurable f) : IsProbabilityMeasure (regLaw u f v) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_reg hf).aemeasurable).mpr inferInstance

theorem regLaw_fst (hf : Measurable f) : (regLaw u f v).map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  unfold regLaw
  rw [Measure.map_map measurable_fst (measurable_reg hf)]
  have h1 : (Prod.fst ∘ fun w : EuclideanSpace ℝ (Fin d) × ℝ => (w.1, f (fun i => inner ℝ (u i) w.1) + w.2)) = Prod.fst := rfl
  rw [h1, Measure.map_fst_prod, measure_univ, one_smul]

theorem subGx_of_gauss {P : Measure (Sq d)} (h : P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d))) : SubGx 2 P := by
  intro w hw
  have h1 := nd_gaussFeat_subG d (C₁ := 2) two_pos w hw
  have h2 : gaussFeat d (2 / 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    unfold gaussFeat
    have h3 : (fun x : EuclideanSpace ℝ (Fin d) => (2 / 2 : ℝ) • x) = id := by funext x; simp
    rw [h3, Measure.map_id]
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (Real.exp ((inner ℝ x w) ^ 2 / 2 ^ 2)) := by fun_prop
  rw [h2, ← h, lintegral_map hm measurable_fst] at h1
  exact h1

theorem gauss_pow (v : NNReal) (q : ℕ) : Integrable (fun t : ℝ => |t| ^ q) (gaussianReal 0 v) := by
  have h1 : MemLp (id : ℝ → ℝ) (q : ENNReal) (gaussianReal 0 v) := memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top q)
  exact h1.integrable_norm_pow'

theorem reg_mom (hf : Measurable f) {G : ℝ} (hG : ∀ t, |f t| ≤ G) (q : ℕ) :
    Integrable (fun z : Sq d => |z.2| ^ q) (regLaw u f v) ∧
      ∫ z, |z.2| ^ q ∂regLaw u f v ≤ 2 ^ q * (G ^ q + ∫ t, |t| ^ q ∂gaussianReal 0 v) := by
  have hm : AEStronglyMeasurable (fun z : Sq d => |z.2| ^ q) (regLaw u f v) := (measurable_snd.abs.pow_const q).aestronglyMeasurable
  have hsnd : Integrable (fun w : EuclideanSpace ℝ (Fin d) × ℝ => |w.2| ^ q) ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 v)) :=
    (gauss_pow v q).comp_snd _
  have hsnd' : ∫ w : EuclideanSpace ℝ (Fin d) × ℝ, |w.2| ^ q ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 v)
      = ∫ t, |t| ^ q ∂gaussianReal 0 v := by
    have h := integral_fun_snd (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) (ν := gaussianReal 0 v) (fun t : ℝ => |t| ^ q)
    rw [h, probReal_univ, one_smul]
  have hb : ∀ w : EuclideanSpace ℝ (Fin d) × ℝ, |f (fun i => inner ℝ (u i) w.1) + w.2| ^ q ≤ 2 ^ q * (G ^ q + |w.2| ^ q) := fun w => by
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) q).trans ((add_pow_le_two _ _ (abs_nonneg _) (abs_nonneg _) q).trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add_left (pow_le_pow_left₀ (abs_nonneg _) (hG _) q) _) (by positivity)
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) × ℝ => 2 ^ q * (G ^ q + |w.2| ^ q))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 v)) := ((integrable_const _).add hsnd).const_mul _
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin d) × ℝ => |f (fun i => inner ℝ (u i) w.1) + w.2| ^ q)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 v)) := by
    refine hdom.mono' (((measurable_snd.comp (measurable_reg (u := u) hf)).abs.pow_const q).aestronglyMeasurable) (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb w
  refine ⟨(integrable_map_measure hm (measurable_reg hf).aemeasurable).mpr hint, ?_⟩
  have h3 : ∫ z, |z.2| ^ q ∂regLaw u f v = ∫ w : EuclideanSpace ℝ (Fin d) × ℝ, |f (fun i => inner ℝ (u i) w.1) + w.2| ^ q
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 v) := integral_map (measurable_reg hf).aemeasurable hm
  rw [h3]
  refine (integral_mono hint hdom hb).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (integrable_const _) hsnd, hsnd', integral_const, probReal_univ, one_smul]

end

theorem two_layer_tanh_squared (K T m : ℕ) (hK : 2 ≤ K) (lr r₀ C₀ G : ℝ) (v : NNReal) {σ : ℝ} (hσ : 0 < σ) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ (b d p : ℕ), N ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (u : Fin p → EuclideanSpace ℝ (Fin d)) (f : (Fin p → ℝ) → ℝ), Measurable f → (∀ t, |f t| ≤ G) →
        ∀ init : Fin K → Par d m 0, (∀ k, ‖init k‖ ≤ r₀) → σ ^ 2 ≤ ((netSq (gdHist (b := b) init lr)).toCV T).s2 (regLaw u f v) →
          BarsOK ((netSq (gdHist (b := b) init lr)).toCV T) (regLaw u f v) ((netSq (gdHist (b := b) init lr)).dfold T) τ z α η := by
  have hC : 0 < max (max C₀ r₀) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨N, hN⟩ := (tanh_network_squared K T m 0 hK (max |lr| 1) (max (max C₀ r₀) 1) 2 hC two_pos
    fun q => 2 ^ q * (G ^ q + ∫ t, |t| ^ q ∂gaussianReal 0 v)).2 σ hσ z α hz τ hτ η hη
  refine ⟨N, fun b d p hb hd u f hf hG init hi hs => ?_⟩
  have := isProb_reg (u := u) (v := v) hf
  exact hN b d hb (hd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))) (regLaw u f v)
    (subGx_of_gauss (regLaw_fst hf)) (reg_mom hf hG) (gdHist init lr)
    (gdHist_bdd init lr T fun k => (hi k).trans ((le_max_right _ _).trans (le_max_left _ _))) hs

end CVNet
