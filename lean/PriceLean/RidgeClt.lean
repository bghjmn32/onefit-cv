import PriceLean.RidgeDC
import PriceLean.Gauss
import PriceLean.Smooth
/-! # Quadratic forms of many independent features are asymptotically Gaussian -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

attribute [local fun_prop] measurable_lin

/-- Contribution of one feature coordinate to entry `p`. -/
noncomputable def quadV (K b : ℕ) (g : Pt K b → ℝ) (p : Pt K b) : ℝ :=
  twoBody K b (fun _ => (0 : ℝ)) (fun x y => x * y) g p

/-- Its covariance. -/
noncomputable def quadS (K b : ℕ) (p q : Pt K b) : ℝ :=
  if p = q then 1 / (((K - 1) * b : ℕ) : ℝ) else if p.1 = q.1 then 0 else 1 / (((K - 1) * b : ℕ) : ℝ) ^ 2

lemma integral_sq_gauss : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv : Var[fun x : ℝ => x; gaussianReal 0 1] = 1 := by rw [variance_fun_id_gaussianReal]; simp
  rwa [variance_of_integral_eq_zero (by fun_prop) (by simp)] at hv

lemma degen_mul : Degen (gaussianReal 0 1) (fun _ => (0 : ℝ)) (fun x y => x * y) where
  A2 := memLp_const 0
  A0 := by simp
  k2 := memLp_tensor (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  symm := mul_comm
  k0 z' := by rw [integral_mul_const]; simp

lemma degen_mul_sq : ∫ q : ℝ × ℝ, (q.1 * q.2) ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 1 := by
  simp only [mul_pow]
  rw [integral_prod_mul (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 2), integral_sq_gauss, one_mul]

theorem Degen.same {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {A : Z → ℝ}
    {k : Z → Z → ℝ} (h : Degen P A k) {p q : Pt K b} (hne : p ≠ q) (hpq : p.1 = q.1) :
    ∫ x, twoBody K b A k x p * twoBody K b A k x q ∂sampleLaw K b P = 0 := by
  have ne : ∀ {p a : Pt K b}, a ∈ outFold K b p.1 → p ≠ a := by
    rintro p a ha rfl; exact notMem_outFold p ha
  rw [h.expand p q, h.AA hne, Finset.sum_eq_zero fun a ha => h.Ak (ne ha) (Or.inl hne),
    Finset.sum_eq_zero fun a ha => h.Ak (ne ha) (Or.inl hne.symm),
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun a' ha' =>
      h.kk (ne ha) (ne ha') (Or.inl ⟨hne, ne (by rw [hpq]; exact ha')⟩)]
  simp

lemma quadV_mul (hK : 2 ≤ K) (hb : 1 ≤ b) (p q : Pt K b) :
    ∫ g, quadV K b g p * quadV K b g q ∂stdG (Pt K b) = quadS K b p q := by
  show ∫ g, quadV K b g p * quadV K b g q ∂sampleLaw K b (gaussianReal 0 1) = quadS K b p q
  unfold quadV quadS
  by_cases h : p = q
  · subst h
    simp only [← pow_two]
    rw [degen_mul.sq hK hb p, degen_mul_sq]
    simp
  · by_cases h' : p.1 = q.1
    · rw [degen_mul.same h h']; simp [h, h']
    · rw [degen_mul.cross h', degen_mul_sq]; simp [h, h']

lemma quadV_memLp (p : Pt K b) : MemLp (fun g => quadV K b g p) 2 (stdG (Pt K b)) := by
  have ne : ∀ {a : Pt K b}, a ∈ outFold K b p.1 → p ≠ a := by
    rintro a ha rfl; exact notMem_outFold p ha
  have h : MemLp (fun g : Pt K b → ℝ => ∑ a ∈ outFold K b p.1, g p * g a) 2 (sampleLaw K b (gaussianReal 0 1)) :=
    memLp_finsetSum _ fun a ha => degen_mul.memk (ne ha)
  have h2 := (memLp_const (0 : ℝ)).sub (h.mul_const (((K - 1) * b : ℕ) : ℝ)⁻¹)
  exact h2

lemma measurable_quadV : Measurable fun (g : Pt K b → ℝ) p => quadV K b g p := by
  unfold quadV twoBody; fun_prop

lemma quadV_mean (p : Pt K b) : ∫ g, quadV K b g p ∂stdG (Pt K b) = 0 := by
  have ne : ∀ {a : Pt K b}, a ∈ outFold K b p.1 → p ≠ a := by
    rintro a ha rfl; exact notMem_outFold p ha
  have z : ∀ a ∈ outFold K b p.1, ∫ g : Pt K b → ℝ, g p * g a ∂sampleLaw K b (gaussianReal 0 1) = 0 := by
    intro a ha
    refine integral_zero_of_update ((degen_mul.memk (ne ha)).integrable one_le_two) p fun x => ?_
    simp only [Function.update_self, Function.update_of_ne (ne ha).symm, integral_mul_const]
    simp
  show ∫ g, twoBody K b (fun _ => (0 : ℝ)) (fun x y => x * y) g p ∂sampleLaw K b (gaussianReal 0 1) = 0
  unfold twoBody
  simp only [zero_sub]
  rw [integral_neg, integral_div,
    integral_finsetSum _ fun a ha => (degen_mul.memk (ne ha)).integrable one_le_two,
    Finset.sum_eq_zero z]
  simp

/-- Coefficients of the limiting Gaussian vector at entry `p`: the sum over `a` outside the fold
of the paired coordinates `(γ_{pa} + γ_{ap})/√2`, divided by `L`. -/
noncomputable def gvec (K b : ℕ) (p : Pt K b) : Pt K b → Pt K b → ℝ :=
  ((((K - 1) * b : ℕ) : ℝ)⁻¹ * (√2)⁻¹) • ∑ a ∈ outFold K b p.1, (unitVec p a + unitVec a p)

lemma ip_gvec (hK : 2 ≤ K) (hb : 1 ≤ b) (p q : Pt K b) : ip (gvec K b p) (gvec K b q) = quadS K b p q := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have s2 : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have e : ∀ a ∈ outFold K b p.1, ∑ a' ∈ outFold K b q.1,
      ip (unitVec p a + unitVec a p) (unitVec q a' + unitVec a' q)
      = if p = q then (2 : ℝ) else if a = q ∧ p.1 ≠ q.1 then 2 else 0 := by
    intro a ha
    have t : ∀ a' : Pt K b, ip (unitVec p a + unitVec a p) (unitVec q a' + unitVec a' q)
        = (if p = q ∧ a = a' then (2 : ℝ) else 0) + (if p = a' ∧ a = q then 2 else 0) := by
      intro a'
      have c1 : (a = q ∧ p = a') = (p = a' ∧ a = q) := propext and_comm
      have c2 : (a = a' ∧ p = q) = (p = q ∧ a = a') := propext and_comm
      simp only [ip_add_left, ip_add_right, ip_unitVec_left, unitVec, c1, c2]
      split_ifs <;> norm_num
    simp only [t, Finset.sum_add_distrib]
    by_cases h : p = q
    · subst h
      have hpa : a ≠ p := by rintro rfl; exact notMem_outFold _ ha
      simp [hpa, ha]
    · by_cases h' : p.1 = q.1
      · have : ∀ a' ∈ outFold K b q.1, (if p = a' ∧ a = q then (2 : ℝ) else 0) = 0 := by
          rintro a' ha' ; rw [ite_eq_right]; rintro ⟨rfl, _⟩
          rw [← h'] at ha'; exact notMem_outFold _ ha'
        rw [Finset.sum_eq_zero this]; simp [h, h']
      · have mp : p ∈ outFold K b q.1 := by simp [outFold, h']
        by_cases haq : a = q
        · subst haq; simp [h, h', mp]
        · simp [h, haq]
  unfold gvec
  rw [ip_smul_left, ip_smul_right, ip_sum_left]
  simp only [ip_sum_right]
  rw [Finset.sum_congr rfl e]
  unfold quadS
  by_cases h : p = q
  · subst h
    simp only [ite_true, Finset.sum_const, card_outFold, nsmul_eq_mul]
    calc _ = (√2 : ℝ)⁻¹ * (√2)⁻¹ * 2 * (((((K - 1) * b : ℕ) : ℝ)⁻¹ * (((K - 1) * b : ℕ) : ℝ)) * (((K - 1) * b : ℕ) : ℝ)⁻¹) := by ring
      _ = _ := by rw [s2, inv_mul_cancel₀ hL]; ring
  · by_cases h' : p.1 = q.1
    · simp [h, h']
    · have h'' : ¬ q.1 = p.1 := fun hh => h' hh.symm
      have mq : q ∈ outFold K b p.1 := by simp [outFold, h'']
      simp only [h, h', ite_false, ne_eq, not_false_eq_true, and_true, Finset.sum_ite_eq', mq, ite_true]
      calc _ = (√2 : ℝ)⁻¹ * (√2)⁻¹ * 2 * ((((K - 1) * b : ℕ) : ℝ)⁻¹ * (((K - 1) * b : ℕ) : ℝ)⁻¹) := by ring
        _ = _ := by rw [s2]; ring

lemma gaussCoord_swap (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (gaussCoord ι κ).map (fun (h : ι → κ → ℝ) c i => h i c) = gaussCoord κ ι := by
  classical
  have h := map_lin_eq_of_ip_eq (ι := ι) (κ := κ) (ι' := κ) (κ' := ι) (τ := κ × ι)
    (fun t => unitVec t.2 t.1) (fun t => unitVec t.1 t.2) (fun s t => by
      simp only [ip_unitVec_left, unitVec, and_comm])
  simp only [lin_unitVec] at h
  have h2 := congrArg (Measure.map fun (f : κ × ι → ℝ) c i => f (c, i)) h
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)] at h2
  have e : ((fun (f : κ × ι → ℝ) c i => f (c, i)) ∘ fun (γ : κ → ι → ℝ) (t : κ × ι) => γ t.1 t.2) = id := rfl
  rw [e, Measure.map_id] at h2
  exact h2

/-- Joint law of the `m` feature coordinates. -/
noncomputable def quadLaw (K b : ℕ) (lam : ℝ) (m : ℕ) : Measure (Pt K b → ℝ) :=
  (gaussCoord (Pt K b) (Fin m)).map fun h p => lam * ((√m)⁻¹ * ∑ j, quadV K b (fun q => h q j) p)

/-- The limit law. -/
noncomputable def quadLim (K b : ℕ) (lam : ℝ) : Measure (Pt K b → ℝ) :=
  (gaussCoord (Pt K b) (Pt K b)).map fun γ p => lam * lin (gvec K b p) γ

lemma measurable_quadLaw (lam : ℝ) (m : ℕ) : Measurable fun (h : Pt K b → Fin m → ℝ) p =>
    lam * ((√m)⁻¹ * ∑ j, quadV K b (fun q => h q j) p) := by
  unfold quadV twoBody; fun_prop

lemma measurable_quadLim (lam : ℝ) : Measurable fun (γ : Pt K b → Pt K b → ℝ) p => lam * lin (gvec K b p) γ := by
  unfold lin; fun_prop

instance (lam : ℝ) (m : ℕ) : IsProbabilityMeasure (quadLaw K b lam m) := by
  unfold quadLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_quadLaw lam m).aemeasurable).2 inferInstance

instance (lam : ℝ) : IsProbabilityMeasure (quadLim K b lam) := by
  unfold quadLim
  exact (Measure.isProbabilityMeasure_map_iff (measurable_quadLim lam).aemeasurable).2 inferInstance

/-- `quadLaw` as a probability measure. -/
noncomputable def quadLawP (K b : ℕ) (lam : ℝ) (m : ℕ) : ProbabilityMeasure (Pt K b → ℝ) :=
  ⟨quadLaw K b lam m, inferInstance⟩

/-- `quadLim` as a probability measure. -/
noncomputable def quadLimP (K b : ℕ) (lam : ℝ) : ProbabilityMeasure (Pt K b → ℝ) :=
  ⟨quadLim K b lam, inferInstance⟩

/-- Limiting covariance matrix. -/
noncomputable def quadM (K b : ℕ) : Matrix (Pt K b) (Pt K b) ℝ := Matrix.of fun p q => quadS K b p q

lemma quadM_posSemidef (hK : 2 ≤ K) (hb : 1 ≤ b) : (quadM K b).PosSemidef := by
  have h := posSemidef_covariance (Z := fun p => lin (gvec K b p)) fun p => memLp_lin _
  convert h using 1
  ext p q
  simp only [quadM, Matrix.of_apply, covariance_lin, ip_gvec hK hb]

lemma multivariate_eq (hK : 2 ≤ K) (hb : 1 ≤ b) : multivariateGaussian 0 (quadM K b)
    = (gaussCoord (Pt K b) (Pt K b)).map fun γ => WithLp.toLp 2 fun p => lin (gvec K b p) γ := by
  set ν := (gaussCoord (Pt K b) (Pt K b)).map fun γ => WithLp.toLp 2 fun p => lin (gvec K b p) γ with hν
  have mlin : Measurable fun (γ : Pt K b → Pt K b → ℝ) p => lin (gvec K b p) γ := by unfold lin; fun_prop
  have e : ν = ((gaussCoord (Pt K b) (Pt K b)).map fun γ p => lin (gvec K b p) γ).map
      (EuclideanSpace.equiv (Pt K b) ℝ).symm := by
    rw [Measure.map_map (by fun_prop) mlin]; rfl
  have g1 : IsGaussian ((gaussCoord (Pt K b) (Pt K b)).map fun γ p => lin (gvec K b p) γ) :=
    (hasGaussianLaw_lin fun p => gvec K b p).isGaussian_map
  have g2 : IsGaussian ν := by rw [e]; infer_instance
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    ext p
    have h1 : (∫ x, x ∂ν) p = ∫ x, x p ∂ν :=
      ((EuclideanSpace.proj p : EuclideanSpace ℝ (Pt K b) →L[ℝ] ℝ).integral_comp_comm
        IsGaussian.integrable_id).symm
    have h2 : ∫ x : EuclideanSpace ℝ (Pt K b), x p ∂ν = ∫ γ, lin (gvec K b p) γ ∂gaussCoord (Pt K b) (Pt K b) := by
      rw [hν, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
    rw [h1, h2, integral_lin]; rfl
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Pt K b) ℝ).toBasis fun p q => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_multivariateGaussian (quadM_posSemidef hK hb), hν]
    have := covarianceBilin_apply_basisFun (μ := gaussCoord (Pt K b) (Pt K b))
      (X := fun p => lin (gvec K b p)) (fun p => memLp_lin _) p q
    simp only [OrthonormalBasis.coe_toBasis]
    rw [this, covariance_lin, ip_gvec hK hb]
    simp [quadM]

theorem quad_clt (hK : 2 ≤ K) (hb : 1 ≤ b) (lam : ℝ) :
    Tendsto (quadLawP K b lam) atTop (𝓝 (quadLimP K b lam)) := by
  let Q : Measure (ℕ → Pt K b → ℝ) := Measure.infinitePi fun _ => stdG (Pt K b)
  have ev : ∀ j : ℕ, MeasurePreserving (fun ω : ℕ → Pt K b → ℝ => ω j) Q (stdG (Pt K b)) := fun j =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => stdG (Pt K b)) j
  have mV : Measurable fun g : Pt K b → ℝ => WithLp.toLp 2 fun p => quadV K b g p :=
    (EuclideanSpace.equiv (Pt K b) ℝ).symm.continuous.measurable.comp measurable_quadV
  have mVp : ∀ p, Measurable fun g : Pt K b → ℝ => quadV K b g p := fun p =>
    (measurable_pi_apply p).comp measurable_quadV
  have tr : ∀ f : (Pt K b → ℝ) → ℝ, Measurable f → ∫ ω, f (ω 0) ∂Q = ∫ g, f g ∂stdG (Pt K b) := by
    intro f hf
    have := integral_map (μ := Q) (ev 0).measurable.aemeasurable (f := f) hf.aestronglyMeasurable
    rw [(ev 0).map_eq] at this
    exact this.symm
  let X : ℕ → (ℕ → Pt K b → ℝ) → EuclideanSpace ℝ (Pt K b) := fun j ω => WithLp.toLp 2 fun p => quadV K b (ω j) p
  have mX : ∀ j, Measurable (X j) := fun j => mV.comp (ev j).measurable
  have hX : MemLp (X 0) 2 Q := MemLp.of_eval_piLp fun p =>
    (quadV_memLp p).comp_measurePreserving (ev 0)
  have hmean : Q[X 0] = 0 := by
    ext p
    have h1 : (∫ ω, X 0 ω ∂Q) p = ∫ ω, X 0 ω p ∂Q :=
      ((EuclideanSpace.proj p : EuclideanSpace ℝ (Pt K b) →L[ℝ] ℝ).integral_comp_comm
        (hX.integrable one_le_two)).symm
    rw [h1]
    exact (tr _ (mVp p)).trans (quadV_mean p)
  have hcov : ∀ p q, cov[fun ω => X 0 ω p, fun ω => X 0 ω q; Q] = quadM K b p q := by
    intro p q
    have h1 : MemLp (fun ω => X 0 ω p) 2 Q := (quadV_memLp p).comp_measurePreserving (ev 0)
    have h2 : MemLp (fun ω => X 0 ω q) 2 Q := (quadV_memLp q).comp_measurePreserving (ev 0)
    rw [covariance_eq_sub h1 h2]
    have e1 : ∫ ω, X 0 ω p ∂Q = 0 := (tr _ (mVp p)).trans (quadV_mean p)
    have e2 : Q[(fun ω => X 0 ω p) * fun ω => X 0 ω q] = quadS K b p q :=
      (tr _ ((mVp p).mul (mVp q))).trans (quadV_mul hK hb p q)
    rw [e1, e2, zero_mul, sub_zero]; rfl
  have hind : iIndepFun X Q :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (g : Pt K b → ℝ) => WithLp.toLp 2 fun p => quadV K b g p) fun _ => mV
  have hid : ∀ j, IdentDistrib (X j) (X 0) Q Q := fun j =>
    (IdentDistrib.mk (ev j).measurable.aemeasurable (ev 0).measurable.aemeasurable
      ((ev j).map_eq.trans (ev 0).map_eq.symm)).comp mV
  have hY : HasLaw id (multivariateGaussian 0 (quadM K b)) (multivariateGaussian 0 (quadM K b)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have base := tendstoInDistribution_inv_sqrt_smul_sum hY hmean hcov hX hind hid
  have c := (base.continuous_comp (g := fun (v : EuclideanSpace ℝ (Pt K b)) (p : Pt K b) => lam * v p)
    (by fun_prop)).tendsto
  have eR : (multivariateGaussian 0 (quadM K b)).map
      ((fun (v : EuclideanSpace ℝ (Pt K b)) (p : Pt K b) => lam * v p) ∘ id) = quadLim K b lam := by
    rw [multivariate_eq hK hb, Measure.map_map (by fun_prop) (by
      exact (EuclideanSpace.equiv (Pt K b) ℝ).symm.continuous.measurable.comp (by fun_prop))]
    rfl
  have eL : ∀ m : ℕ, Q.map ((fun (v : EuclideanSpace ℝ (Pt K b)) (p : Pt K b) => lam * v p) ∘
      fun ω => (√(m : ℝ))⁻¹ • ∑ k ∈ Finset.range m, X k ω) = quadLaw K b lam m := by
    intro m
    have mR : Measurable fun (ω : ℕ → Pt K b → ℝ) (i : Fin m) => ω i := Measurable.of_eval fun i => (ev i).measurable
    have law2 : Q.map (fun (ω : ℕ → Pt K b → ℝ) (i : Fin m) => ω i) = gaussCoord (Fin m) (Pt K b) := by
      have ind : iIndepFun (fun (i : ℕ) (ω : ℕ → Pt K b → ℝ) => ω i) Q :=
        iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
      have ind' : iIndepFun (fun (i : Fin m) (ω : ℕ → Pt K b → ℝ) => ω i) Q := ind.precomp Fin.val_injective
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin m => (ev i).measurable.aemeasurable).1 ind']
      simp only [(ev _).map_eq]
      rfl
    have mP : Measurable fun (t : Fin m → Pt K b → ℝ) p => lam * ((√(m : ℝ))⁻¹ * ∑ j, quadV K b (t j) p) := by
      unfold quadV twoBody; fun_prop
    have e1 : quadLaw K b lam m = (gaussCoord (Fin m) (Pt K b)).map
        fun t p => lam * ((√(m : ℝ))⁻¹ * ∑ j, quadV K b (t j) p) := by
      rw [← gaussCoord_swap (Pt K b) (Fin m), Measure.map_map mP (by fun_prop)]
      rfl
    rw [e1, ← law2, Measure.map_map mP mR]
    congr 1
    funext ω p
    simp only [Function.comp, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, X]
    rw [Finset.sum_range (fun k => quadV K b (ω k) p)]
  have hc : Tendsto (quadLawP K b lam) atTop
      (𝓝 (((multivariateGaussian 0 (quadM K b)).map
        ((fun (v : EuclideanSpace ℝ (Pt K b)) (p : Pt K b) => lam * v p) ∘ id)).toProbabilityMeasure)) := by
    refine c.congr fun m => Subtype.ext ?_
    exact eL m
  have eR' : (((multivariateGaussian 0 (quadM K b)).map
      ((fun (v : EuclideanSpace ℝ (Pt K b)) (p : Pt K b) => lam * v p) ∘ id)).toProbabilityMeasure)
      = quadLimP K b lam := Subtype.ext eR
  rwa [eR'] at hc

end PriceOfTable
