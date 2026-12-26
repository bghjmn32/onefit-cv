import PriceLean.BridgeCov
/-! # Contributions of many independent features are asymptotically Gaussian -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

attribute [local fun_prop] measurable_lin

/-- Conditions on the kernel. -/
structure Kern (V : (Pt K b → ℝ) → Pt K b → ℝ) (S : Pt K b → Pt K b → ℝ) : Prop where
  meas : Measurable V
  two : ∀ p, MemLp (fun g => V g p) 2 (stdG (Pt K b))
  mean : ∀ p, ∫ g, V g p ∂stdG (Pt K b) = 0
  mul : ∀ p q, ∫ g, V g p * V g q ∂stdG (Pt K b) = S p q

lemma kern_brV (hK : 2 ≤ K) (hb : 1 ≤ b) (s : ℕ) : Kern (brV K b s) (brS K b (brC K s)) where
  meas := measurable_brV s
  two p := (allLp_brV s p).two
  mean := brV_mean s
  mul := brV_mul hK hb s

section
variable {V : (Pt K b → ℝ) → Pt K b → ℝ} {S : Pt K b → Pt K b → ℝ} {κ : Type*} [Fintype κ]
  {gv : Pt K b → Pt K b → κ → ℝ}

/-- Joint law of the `m` feature coordinates. -/
noncomputable def genLaw (V : (Pt K b → ℝ) → Pt K b → ℝ) (lam : ℝ) (m : ℕ) : Measure (Pt K b → ℝ) :=
  (gaussCoord (Pt K b) (Fin m)).map fun h p => lam * ((√m)⁻¹ * ∑ j, V (fun q => h q j) p)

/-- The limit law. -/
noncomputable def genLim (gv : Pt K b → Pt K b → κ → ℝ) (lam : ℝ) : Measure (Pt K b → ℝ) :=
  (gaussCoord (Pt K b) κ).map fun γ p => lam * lin (gv p) γ

lemma measurable_genLaw (hV : Measurable V) (lam : ℝ) (m : ℕ) : Measurable fun (h : Pt K b → Fin m → ℝ) p =>
    lam * ((√m)⁻¹ * ∑ j, V (fun q => h q j) p) := by
  have h1 : ∀ j p, Measurable fun h : Pt K b → Fin m → ℝ => V (fun q => h q j) p := fun j p =>
    (measurable_pi_apply p).comp (hV.comp (by fun_prop))
  fun_prop

lemma measurable_genLim (gv : Pt K b → Pt K b → κ → ℝ) (lam : ℝ) :
    Measurable fun (γ : Pt K b → κ → ℝ) p => lam * lin (gv p) γ := by fun_prop

lemma isProb_genLaw (hV : Measurable V) (lam : ℝ) (m : ℕ) : IsProbabilityMeasure (genLaw V lam m) := by
  unfold genLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_genLaw hV lam m).aemeasurable).2 inferInstance

instance (gv : Pt K b → Pt K b → κ → ℝ) (lam : ℝ) : IsProbabilityMeasure (genLim gv lam) := by
  unfold genLim
  exact (Measure.isProbabilityMeasure_map_iff (measurable_genLim gv lam).aemeasurable).2 inferInstance

/-- `genLaw` as a probability measure. -/
noncomputable def genLawP (hV : Measurable V) (lam : ℝ) (m : ℕ) : ProbabilityMeasure (Pt K b → ℝ) :=
  ⟨genLaw V lam m, isProb_genLaw hV lam m⟩

/-- `genLim` as a probability measure. -/
noncomputable def genLimP (gv : Pt K b → Pt K b → κ → ℝ) (lam : ℝ) : ProbabilityMeasure (Pt K b → ℝ) :=
  ⟨genLim gv lam, inferInstance⟩

theorem Kern.exists_gv (h : Kern V S) (p0 : Pt K b) :
    ∃ (d : ℕ) (gv : Pt K b → Pt K b → Fin d → ℝ), ∀ p q, ip (gv p) (gv q) = S p q := by
  have ps := posSemidef_covariance (μ := stdG (Pt K b)) (Z := fun p g => V g p) h.two
  obtain ⟨d, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 ps
  refine ⟨d, fun p a i => if a = p0 then v i p else 0, fun p q => ?_⟩
  have e := congrFun (congrFun hv p) q
  have c : cov[fun g => V g p, fun g => V g q; stdG (Pt K b)] = S p q := by
    rw [covariance_eq_sub (h.two p) (h.two q), h.mean p, zero_mul, sub_zero]
    exact h.mul p q
  have e' : S p q = ∑ i, v i p * v i q := by
    rw [← c]
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using e
  rw [e']
  unfold ip
  rw [Finset.sum_eq_single p0]
  · simp
  · intro a _ ha; simp [ha]
  · intro ha; exact absurd (Finset.mem_univ _) ha

lemma multivariate_gen (hg : ∀ p q, ip (gv p) (gv q) = S p q) : (Matrix.of S).PosSemidef ∧ multivariateGaussian 0 (Matrix.of S)
    = (gaussCoord (Pt K b) κ).map fun γ => WithLp.toLp 2 fun p => lin (gv p) γ := by
  have ps : (Matrix.of S).PosSemidef := by
    have h := posSemidef_covariance (Z := fun p => lin (gv p)) fun p => memLp_lin _
    convert h using 1
    ext p q
    simp only [Matrix.of_apply, covariance_lin, hg]
  refine ⟨ps, ?_⟩
  set ν := (gaussCoord (Pt K b) κ).map fun γ => WithLp.toLp 2 fun p => lin (gv p) γ with hν
  have mlin : Measurable fun (γ : Pt K b → κ → ℝ) p => lin (gv p) γ := by fun_prop
  have e : ν = ((gaussCoord (Pt K b) κ).map fun γ p => lin (gv p) γ).map
      (EuclideanSpace.equiv (Pt K b) ℝ).symm := by
    rw [Measure.map_map (by fun_prop) mlin]; rfl
  have g1 : IsGaussian ((gaussCoord (Pt K b) κ).map fun γ p => lin (gv p) γ) :=
    (hasGaussianLaw_lin fun p => gv p).isGaussian_map
  have g2 : IsGaussian ν := by rw [e]; infer_instance
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    ext p
    have h1 : (∫ x, x ∂ν) p = ∫ x, x p ∂ν :=
      ((EuclideanSpace.proj p : EuclideanSpace ℝ (Pt K b) →L[ℝ] ℝ).integral_comp_comm
        IsGaussian.integrable_id).symm
    have h2 : ∫ x : EuclideanSpace ℝ (Pt K b), x p ∂ν = ∫ γ, lin (gv p) γ ∂gaussCoord (Pt K b) κ := by
      rw [hν, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
    rw [h1, h2, integral_lin]; rfl
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Pt K b) ℝ).toBasis fun p q => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_multivariateGaussian ps, hν]
    have := covarianceBilin_apply_basisFun (μ := gaussCoord (Pt K b) κ)
      (X := fun p => lin (gv p)) (fun p => memLp_lin _) p q
    simp only [OrthonormalBasis.coe_toBasis]
    rw [this, covariance_lin, hg]
    simp

theorem gen_clt (h : Kern V S) (hg : ∀ p q, ip (gv p) (gv q) = S p q) (lam : ℝ) :
    Tendsto (genLawP h.meas lam) atTop (𝓝 (genLimP gv lam)) := by
  obtain ⟨ps, meq⟩ := multivariate_gen hg
  let Q : Measure (ℕ → Pt K b → ℝ) := Measure.infinitePi fun _ => stdG (Pt K b)
  have ev : ∀ j : ℕ, MeasurePreserving (fun ω : ℕ → Pt K b → ℝ => ω j) Q (stdG (Pt K b)) := fun j =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => stdG (Pt K b)) j
  have mV : Measurable fun g : Pt K b → ℝ => WithLp.toLp 2 fun p => V g p :=
    (EuclideanSpace.equiv (Pt K b) ℝ).symm.continuous.measurable.comp h.meas
  have mVp : ∀ p, Measurable fun g : Pt K b → ℝ => V g p := fun p =>
    (measurable_pi_apply p).comp h.meas
  have tr : ∀ f : (Pt K b → ℝ) → ℝ, Measurable f → ∫ ω, f (ω 0) ∂Q = ∫ g, f g ∂stdG (Pt K b) := by
    intro f hf
    have := integral_map (μ := Q) (ev 0).measurable.aemeasurable (f := f) hf.aestronglyMeasurable
    rw [(ev 0).map_eq] at this
    exact this.symm
  let X : ℕ → (ℕ → Pt K b → ℝ) → EuclideanSpace ℝ (Pt K b) := fun j ω => WithLp.toLp 2 fun p => V (ω j) p
  have mX : ∀ j, Measurable (X j) := fun j => mV.comp (ev j).measurable
  have hX : MemLp (X 0) 2 Q := MemLp.of_eval_piLp fun p =>
    (h.two p).comp_measurePreserving (ev 0)
  have hmean : Q[X 0] = 0 := by
    ext p
    have h1 : (∫ ω, X 0 ω ∂Q) p = ∫ ω, X 0 ω p ∂Q :=
      ((EuclideanSpace.proj p : EuclideanSpace ℝ (Pt K b) →L[ℝ] ℝ).integral_comp_comm
        (hX.integrable one_le_two)).symm
    rw [h1]
    exact (tr _ (mVp p)).trans (h.mean p)
  have hcov : ∀ p q, cov[fun ω => X 0 ω p, fun ω => X 0 ω q; Q] = Matrix.of S p q := by
    intro p q
    have h1 : MemLp (fun ω => X 0 ω p) 2 Q := (h.two p).comp_measurePreserving (ev 0)
    have h2 : MemLp (fun ω => X 0 ω q) 2 Q := (h.two q).comp_measurePreserving (ev 0)
    rw [covariance_eq_sub h1 h2]
    have e1 : ∫ ω, X 0 ω p ∂Q = 0 := (tr _ (mVp p)).trans (h.mean p)
    have e2 : Q[(fun ω => X 0 ω p) * fun ω => X 0 ω q] = S p q :=
      (tr _ ((mVp p).mul (mVp q))).trans (h.mul p q)
    rw [e1, e2, zero_mul, sub_zero]; rfl
  have hind : iIndepFun X Q :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (g : Pt K b → ℝ) => WithLp.toLp 2 fun p => V g p) fun _ => mV
  have hid : ∀ j, IdentDistrib (X j) (X 0) Q Q := fun j =>
    (IdentDistrib.mk (ev j).measurable.aemeasurable (ev 0).measurable.aemeasurable
      ((ev j).map_eq.trans (ev 0).map_eq.symm)).comp mV
  have hY : HasLaw id (multivariateGaussian 0 (Matrix.of S)) (multivariateGaussian 0 (Matrix.of S)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have base := tendstoInDistribution_inv_sqrt_smul_sum hY hmean hcov hX hind hid
  have c := (base.continuous_comp (g := fun (v : EuclideanSpace ℝ (Pt K b)) (p : Pt K b) => lam * v p)
    (by fun_prop)).tendsto
  have eR : (multivariateGaussian 0 (Matrix.of S)).map
      ((fun (v : EuclideanSpace ℝ (Pt K b)) (p : Pt K b) => lam * v p) ∘ id) = genLim gv lam := by
    rw [meq, Measure.map_map (by fun_prop) (by
      exact (EuclideanSpace.equiv (Pt K b) ℝ).symm.continuous.measurable.comp (by fun_prop))]
    rfl
  have eL : ∀ m : ℕ, Q.map ((fun (v : EuclideanSpace ℝ (Pt K b)) (p : Pt K b) => lam * v p) ∘
      fun ω => (√(m : ℝ))⁻¹ • ∑ k ∈ Finset.range m, X k ω) = genLaw V lam m := by
    intro m
    have mR : Measurable fun (ω : ℕ → Pt K b → ℝ) (i : Fin m) => ω i := Measurable.of_eval fun i => (ev i).measurable
    have law2 : Q.map (fun (ω : ℕ → Pt K b → ℝ) (i : Fin m) => ω i) = gaussCoord (Fin m) (Pt K b) := by
      have ind : iIndepFun (fun (i : ℕ) (ω : ℕ → Pt K b → ℝ) => ω i) Q :=
        iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
      have ind' : iIndepFun (fun (i : Fin m) (ω : ℕ → Pt K b → ℝ) => ω i) Q := ind.precomp Fin.val_injective
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin m => (ev i).measurable.aemeasurable).1 ind']
      simp only [(ev _).map_eq]
      rfl
    have mj : ∀ (j : Fin m) p, Measurable fun t : Fin m → Pt K b → ℝ => V (t j) p := fun j p =>
      (mVp p).comp (measurable_pi_apply j)
    have mP : Measurable fun (t : Fin m → Pt K b → ℝ) p => lam * ((√(m : ℝ))⁻¹ * ∑ j, V (t j) p) := by fun_prop
    have e1 : genLaw V lam m = (gaussCoord (Fin m) (Pt K b)).map
        fun t p => lam * ((√(m : ℝ))⁻¹ * ∑ j, V (t j) p) := by
      rw [← gaussCoord_swap (Pt K b) (Fin m), Measure.map_map mP (by fun_prop)]
      rfl
    rw [e1, ← law2, Measure.map_map mP mR]
    congr 1
    funext ω p
    simp only [Function.comp, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, X]
    rw [Finset.sum_range (fun k => V (ω k) p)]
  have hc : Tendsto (genLawP h.meas lam) atTop
      (𝓝 (((multivariateGaussian 0 (Matrix.of S)).map
        ((fun (v : EuclideanSpace ℝ (Pt K b)) (p : Pt K b) => lam * v p) ∘ id)).toProbabilityMeasure)) := by
    refine c.congr fun m => Subtype.ext ?_
    exact eL m
  have eR' : (((multivariateGaussian 0 (Matrix.of S)).map
      ((fun (v : EuclideanSpace ℝ (Pt K b)) (p : Pt K b) => lam * v p) ∘ id)).toProbabilityMeasure)
      = genLimP gv lam := Subtype.ext eR
  rwa [eR'] at hc

end

end PriceOfTable
