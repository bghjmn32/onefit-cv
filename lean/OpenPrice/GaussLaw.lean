import OpenPrice.Cov
import PriceLean.Gauss
import PriceLean.Smooth
/-! # Gaussian laws given by their inner products, and the central limit theorem for sums over columns -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OpenPrice
open PriceOfTable TwoStepNetwork

section Lin
variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-- Law of the vector `(∑_c u_{i,c} x_c)_i` with independent standard normal `x_c`. -/
noncomputable def linG (u : ι → κ → ℝ) : Measure (ι → ℝ) := (stdG κ).map fun x i => ∑ c, u i c * x c

omit [Fintype ι] in
lemma measurable_linG (u : ι → κ → ℝ) : Measurable fun (x : κ → ℝ) i => ∑ c, u i c * x c := by fun_prop

instance (u : ι → κ → ℝ) : IsProbabilityMeasure (linG u) := by
  unfold linG
  exact (Measure.isProbabilityMeasure_map_iff (measurable_linG u).aemeasurable).2 inferInstance

lemma lin_unit (u : κ → ℝ) (γ : Unit → κ → ℝ) : lin (fun _ => u) γ = ∑ c, u c * γ () c := by
  unfold lin; simp

lemma ip_unit (u v : κ → ℝ) : ip (fun _ : Unit => u) (fun _ => v) = ∑ c, u c * v c := by unfold ip; simp

lemma gaussCoord_unit : (gaussCoord Unit κ).map (fun γ => γ ()) = stdG κ :=
  (measurePreserving_eval (fun _ : Unit => Measure.pi fun _ : κ => gaussianReal 0 1) ()).map_eq

/-- `linG` as a probability measure. -/
noncomputable def linGP (u : ι → κ → ℝ) : ProbabilityMeasure (ι → ℝ) := ⟨linG u, inferInstance⟩

omit [Fintype ι] in
lemma linG_eq (u : ι → κ → ℝ) : linG u = (gaussCoord Unit κ).map fun γ i => lin (fun _ => u i) γ := by
  unfold linG
  rw [← gaussCoord_unit, Measure.map_map (measurable_linG u) (measurable_pi_apply ())]
  congr 1
  funext γ i
  exact (lin_unit (u i) γ).symm

/-- A centred Gaussian law is determined by its covariance. -/
theorem linG_congr {u : ι → κ → ℝ} {u' : ι → κ' → ℝ} (h : ∀ i j, ∑ c, u i c * u j c = ∑ c, u' i c * u' j c) :
    linG u = linG u' := by
  rw [linG_eq, linG_eq]
  exact map_lin_eq_of_ip_eq _ _ fun i j => by rw [ip_unit, ip_unit, h]

end Lin

section CLT
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma multivariate_linG [DecidableEq ι] {u : ι → κ → ℝ} {S : ι → ι → ℝ} (hg : ∀ i j, ∑ c, u i c * u j c = S i j) :
    (Matrix.of S).PosSemidef ∧ multivariateGaussian 0 (Matrix.of S)
      = (gaussCoord Unit κ).map fun γ => WithLp.toLp 2 fun i => lin (fun _ => u i) γ := by
  have hg' : ∀ i j, ip (fun _ : Unit => u i) (fun _ => u j) = S i j := fun i j => by rw [ip_unit, hg]
  have ps : (Matrix.of S).PosSemidef := by
    have h := posSemidef_covariance (Z := fun i => lin (fun _ : Unit => u i)) fun i => memLp_lin _
    convert h using 1
    ext i j
    simp only [Matrix.of_apply, covariance_lin, hg']
  refine ⟨ps, ?_⟩
  have ml : ∀ i, Measurable (lin fun _ : Unit => u i) := fun i => measurable_lin _
  set ν := (gaussCoord Unit κ).map fun γ => WithLp.toLp 2 fun i => lin (fun _ => u i) γ with hν
  have mlin : Measurable fun (γ : Unit → κ → ℝ) i => lin (fun _ => u i) γ := Measurable.of_eval ml
  have e : ν = ((gaussCoord Unit κ).map fun γ i => lin (fun _ => u i) γ).map (EuclideanSpace.equiv ι ℝ).symm := by
    rw [Measure.map_map (by fun_prop) mlin]; rfl
  have g1 : IsGaussian ((gaussCoord Unit κ).map fun γ i => lin (fun _ => u i) γ) :=
    (hasGaussianLaw_lin fun i => fun _ => u i).isGaussian_map
  have g2 : IsGaussian ν := by rw [e]; infer_instance
  have mT : Measurable fun γ : Unit → κ → ℝ => WithLp.toLp 2 fun i => lin (fun _ => u i) γ :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp mlin
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    ext i
    have h1 : (∫ x, x ∂ν) i = ∫ x, x i ∂ν :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_comm IsGaussian.integrable_id).symm
    have h2 : ∫ x : EuclideanSpace ℝ ι, x i ∂ν = ∫ γ, lin (fun _ => u i) γ ∂gaussCoord Unit κ := by
      rw [hν, integral_map mT.aemeasurable (by fun_prop)]
    rw [h1, h2, integral_lin]; rfl
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_multivariateGaussian ps, hν]
    have := covarianceBilin_apply_basisFun (μ := gaussCoord Unit κ)
      (X := fun i => lin (fun _ => u i)) (fun i => memLp_lin _) i j
    simp only [OrthonormalBasis.coe_toBasis]
    rw [this, covariance_lin, hg']
    simp

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- Law of the scaled sum of `p` independent copies of `X`. -/
noncomputable def sumLaw (X : Ω → ι → ℝ) (p : ℕ) : Measure (ι → ℝ) :=
  (Measure.pi fun _ : Fin p => ν).map fun ω i => (√(p : ℝ))⁻¹ * ∑ j, X (ω j) i

omit [Fintype ι] in
lemma measurable_sumLaw {X : Ω → ι → ℝ} (mX : Measurable X) (p : ℕ) :
    Measurable fun (ω : Fin p → Ω) i => (√(p : ℝ))⁻¹ * ∑ j, X (ω j) i := by
  have h1 : ∀ j i, Measurable fun ω : Fin p → Ω => X (ω j) i := fun j i =>
    (measurable_pi_apply i).comp (mX.comp (measurable_pi_apply j))
  fun_prop

omit [Fintype ι] in
lemma isProb_sumLaw {X : Ω → ι → ℝ} (mX : Measurable X) (p : ℕ) : IsProbabilityMeasure (sumLaw ν X p) := by
  unfold sumLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sumLaw mX p).aemeasurable).2 inferInstance

/-- `sumLaw` as a probability measure. -/
noncomputable def sumLawP {X : Ω → ι → ℝ} (mX : Measurable X) (p : ℕ) : ProbabilityMeasure (ι → ℝ) :=
  ⟨sumLaw ν X p, isProb_sumLaw ν mX p⟩

/-- **Central limit theorem** for the scaled sum of independent copies of a centred square integrable vector. -/
theorem clt_pi {X : Ω → ι → ℝ} (mX : Measurable X) (h2 : ∀ i, MemLp (fun ω => X ω i) 2 ν) (h0 : ∀ i, ∫ ω, X ω i ∂ν = 0)
    {u : ι → κ → ℝ} (hu : ∀ i j, ∑ c, u i c * u j c = ∫ ω, X ω i * X ω j ∂ν) :
    Tendsto (sumLawP ν mX) atTop (𝓝 (linGP u)) := by
  classical
  obtain ⟨ps, meq⟩ := multivariate_linG (S := fun i j => ∫ ω, X ω i * X ω j ∂ν) hu
  set S : ι → ι → ℝ := fun i j => ∫ ω, X ω i * X ω j ∂ν with hS
  let Q : Measure (ℕ → Ω) := Measure.infinitePi fun _ => ν
  have ev : ∀ j : ℕ, MeasurePreserving (fun ω : ℕ → Ω => ω j) Q ν := fun j =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j
  have mV : Measurable fun g : Ω => WithLp.toLp 2 fun i => X g i :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp mX
  have mVp : ∀ i, Measurable fun g : Ω => X g i := fun i => (measurable_pi_apply i).comp mX
  have tr : ∀ f : Ω → ℝ, Measurable f → ∫ ω, f (ω 0) ∂Q = ∫ g, f g ∂ν := by
    intro f hf
    have := integral_map (μ := Q) (ev 0).measurable.aemeasurable (f := f) hf.aestronglyMeasurable
    rw [(ev 0).map_eq] at this
    exact this.symm
  let Z : ℕ → (ℕ → Ω) → EuclideanSpace ℝ ι := fun j ω => WithLp.toLp 2 fun i => X (ω j) i
  have mZ : ∀ j, Measurable (Z j) := fun j => mV.comp (ev j).measurable
  have hX : MemLp (Z 0) 2 Q := MemLp.of_eval_piLp fun i => (h2 i).comp_measurePreserving (ev 0)
  have hmean : Q[Z 0] = 0 := by
    ext i
    have h1 : (∫ ω, Z 0 ω ∂Q) i = ∫ ω, Z 0 ω i ∂Q :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_comm (hX.integrable one_le_two)).symm
    rw [h1]
    exact (tr _ (mVp i)).trans (h0 i)
  have hcov : ∀ i j, cov[fun ω => Z 0 ω i, fun ω => Z 0 ω j; Q] = Matrix.of S i j := by
    intro i j
    have h1 : MemLp (fun ω => Z 0 ω i) 2 Q := (h2 i).comp_measurePreserving (ev 0)
    have h3 : MemLp (fun ω => Z 0 ω j) 2 Q := (h2 j).comp_measurePreserving (ev 0)
    rw [covariance_eq_sub h1 h3]
    have e1 : ∫ ω, Z 0 ω i ∂Q = 0 := (tr _ (mVp i)).trans (h0 i)
    have e2 : Q[(fun ω => Z 0 ω i) * fun ω => Z 0 ω j] = S i j := tr _ ((mVp i).mul (mVp j))
    rw [e1, e2, zero_mul, sub_zero]; rfl
  have hind : iIndepFun Z Q :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (g : Ω) => WithLp.toLp 2 fun i => X g i) fun _ => mV
  have hid : ∀ j, IdentDistrib (Z j) (Z 0) Q Q := fun j =>
    (IdentDistrib.mk (ev j).measurable.aemeasurable (ev 0).measurable.aemeasurable
      ((ev j).map_eq.trans (ev 0).map_eq.symm)).comp mV
  have hY : HasLaw id (multivariateGaussian 0 (Matrix.of S)) (multivariateGaussian 0 (Matrix.of S)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have base := tendstoInDistribution_inv_sqrt_smul_sum hY hmean hcov hX hind hid
  have c := (base.continuous_comp (g := fun (v : EuclideanSpace ℝ ι) (i : ι) => v i) (by fun_prop)).tendsto
  have ml : ∀ i, Measurable (lin fun _ : Unit => u i) := fun i => measurable_lin _
  have mlin : Measurable fun (γ : Unit → κ → ℝ) i => lin (fun _ => u i) γ := Measurable.of_eval ml
  have eR : (multivariateGaussian 0 (Matrix.of S)).map ((fun (v : EuclideanSpace ℝ ι) (i : ι) => v i) ∘ id) = linG u := by
    have mT : Measurable fun γ : Unit → κ → ℝ => WithLp.toLp 2 fun i => lin (fun _ => u i) γ :=
      (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp mlin
    rw [meq, Measure.map_map (by fun_prop) mT, linG_eq]
    rfl
  have eL : ∀ m : ℕ, Q.map ((fun (v : EuclideanSpace ℝ ι) (i : ι) => v i) ∘
      fun ω => (√(m : ℝ))⁻¹ • ∑ k ∈ Finset.range m, Z k ω) = sumLaw ν X m := by
    intro m
    have mR : Measurable fun (ω : ℕ → Ω) (i : Fin m) => ω i := Measurable.of_eval fun i => (ev i).measurable
    have law2 : Q.map (fun (ω : ℕ → Ω) (i : Fin m) => ω i) = Measure.pi fun _ : Fin m => ν := by
      have ind : iIndepFun (fun (i : ℕ) (ω : ℕ → Ω) => ω i) Q :=
        iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
      have ind' : iIndepFun (fun (i : Fin m) (ω : ℕ → Ω) => ω i) Q := ind.precomp Fin.val_injective
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin m => (ev i).measurable.aemeasurable).1 ind']
      simp only [(ev _).map_eq]
    unfold sumLaw
    rw [← law2, Measure.map_map (measurable_sumLaw mX m) mR]
    congr 1
    funext ω i
    simp only [Function.comp, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Z]
    rw [Finset.sum_range (fun k => X (ω k) i)]
  have hc : Tendsto (sumLawP ν mX) atTop
      (𝓝 (((multivariateGaussian 0 (Matrix.of S)).map
        ((fun (v : EuclideanSpace ℝ ι) (i : ι) => v i) ∘ id)).toProbabilityMeasure)) := by
    refine c.congr fun m => Subtype.ext ?_
    exact eL m
  have eR' : (((multivariateGaussian 0 (Matrix.of S)).map
      ((fun (v : EuclideanSpace ℝ ι) (i : ι) => v i) ∘ id)).toProbabilityMeasure)
      = linGP u := Subtype.ext eR
  rwa [eR'] at hc

end CLT

/-! ## Laws of standard normal vectors with split index sets -/

section Split
variable {α β : Type*} [Fintype α] [Fintype β]

/-- One coordinate and the others. -/
lemma mp_opt : MeasurePreserving (fun x : Option α → ℝ => (x none, fun a => x (some a))) (stdG (Option α))
    ((gaussianReal 0 1).prod (stdG α)) := by
  have h := Measure.pi_map_piOptionEquivProd (ι := α) (β := fun _ => ℝ) fun _ => gaussianReal 0 1
  have h1 : MeasurePreserving (MeasurableEquiv.piOptionEquivProd fun _ : Option α => ℝ).symm
      ((stdG α).prod (gaussianReal 0 1)) (stdG (Option α)) := ⟨MeasurableEquiv.measurable _, h⟩
  exact (Measure.measurePreserving_swap (μ := stdG α) (ν := gaussianReal 0 1)).comp h1.symm

/-- Two blocks of coordinates. -/
lemma mp_sum : MeasurePreserving (fun x : α ⊕ β → ℝ => ((fun a => x (.inl a)), fun c => x (.inr c))) (stdG (α ⊕ β))
    ((stdG α).prod (stdG β)) :=
  measurePreserving_sumPiEquivProdPi fun _ => gaussianReal 0 1

end Split

/-! ## Fair coins -/

section Coins
variable {K b : ℕ}

/-- Law of one column of signs. -/
noncomputable def colLaw (K b : ℕ) : Measure (Pt K b → ℝ) := Measure.pi fun _ => signCoin

instance : IsProbabilityMeasure (colLaw K b) := by unfold colLaw; infer_instance

lemma signCoin_eq : signCoin = ∑ t : Bool, (2⁻¹ : ℝ≥0∞) • Measure.dirac (sg t) := by
  simp [signCoin, sg]

/-- A column of signs is a uniform pattern. -/
lemma colLaw_eq : colLaw K b = ∑ σ : Typ K b, (Fintype.card (Typ K b) : ℝ≥0∞)⁻¹ • Measure.dirac (sv σ) := by
  refine (Measure.pi_eq fun s hs => ?_)
  have e : ∀ i, signCoin (s i) = ∑ t : Bool, 2⁻¹ * (s i).indicator 1 (sg t) := fun i => by
    rw [signCoin_eq]
    simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hs i)]
  simp only [e]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  · rw [Fintype.card_fun, Fintype.card_bool]
    push_cast
    rw [ENNReal.inv_pow]
  · by_cases hσ : sv σ ∈ Set.univ.pi s
    · rw [indicator_of_mem hσ, Pi.one_apply]
      exact (Finset.prod_eq_one fun i _ => by rw [indicator_of_mem (show sg (σ i) ∈ s i from hσ i (mem_univ i))]; rfl).symm
    · rw [indicator_of_notMem hσ]
      obtain ⟨i, hi⟩ : ∃ i, sg (σ i) ∉ s i := by
        by_contra hh; push Not at hh; exact hσ fun i _ => hh i
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi 1)).symm

lemma integral_col (f : (Pt K b → ℝ) → ℝ) : ∫ s, f s ∂colLaw K b = Av fun σ => f (sv σ) := by
  rw [colLaw_eq, integral_finsetSum_measure fun σ _ => (integrable_dirac (by simp)).smul_measure (by simp)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  unfold Av
  rw [← Finset.mul_sum, div_eq_inv_mul]

lemma col_signs : ∀ᵐ s ∂colLaw K b, ∀ j, s j = 1 ∨ s j = -1 := by
  rw [ae_all_iff]
  intro j
  exact (measurePreserving_eval (fun _ : Pt K b => signCoin) j).quasiMeasurePreserving.ae signCoin_ae

lemma measurable_hit (σ : Typ K b) : Measurable (hit σ) := by
  unfold hit
  exact (measurable_const.indicator (measurableSet_singleton _)).sub measurable_const

lemma hit_bound (σ : Typ K b) (s : Pt K b → ℝ) : |hit σ s| ≤ 1 := by
  have hN : (1 : ℝ) ≤ Fintype.card (Typ K b) := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card (Typ K b) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN
  have h0 : (0 : ℝ) ≤ (Fintype.card (Typ K b) : ℝ)⁻¹ := by positivity
  unfold hit
  by_cases h : s ∈ ({sv σ} : Set (Pt K b → ℝ))
  · rw [indicator_of_mem h, abs_le]; constructor <;> linarith
  · rw [indicator_of_notMem h, abs_le]; constructor <;> linarith

/-- Indicators minus probabilities have mean zero. -/
lemma Av_hit (σ : Typ K b) : Av (fun τ => hit σ (sv τ)) = 0 := by
  have h := sum_hit (K := K) (b := b) (s := sv σ) (fun j => sg_cases _) fun _ => 1
  have e : ∀ τ : Typ K b, hit σ (sv τ) = hit τ (sv σ) := fun τ => by
    unfold hit
    congr 1
    by_cases h : σ = τ
    · rw [h]
    · rw [Set.indicator_of_notMem, Set.indicator_of_notMem]
      · intro hh; exact h (sv_inj (Set.mem_singleton_iff.1 hh))
      · intro hh; exact h (sv_inj (Set.mem_singleton_iff.1 hh)).symm
  simp only [mul_one, Av_const, sub_self] at h
  unfold Av
  simp only [e, h, zero_div]

/-- All pattern indicators of one column. -/
noncomputable def hits (s : Pt K b → ℝ) (σ : Typ K b) : ℝ := hit σ s

lemma measurable_hits : Measurable (hits : (Pt K b → ℝ) → Typ K b → ℝ) := Measurable.of_eval fun σ => measurable_hit σ

/-- Coefficients of the Gaussian limit of the counts. -/
noncomputable def cntCo (σ τ : Typ K b) : ℝ := (√(Fintype.card (Typ K b) : ℝ))⁻¹ * hit σ (sv τ)

/-- The counts are asymptotically normal. -/
theorem counts_clt : Tendsto (sumLawP (colLaw K b) measurable_hits) atTop (𝓝 (linGP cntCo)) := by
  have hN := card_Typ_pos (K := K) (b := b)
  refine clt_pi (colLaw K b) measurable_hits (fun σ => ?_) (fun σ => ?_) fun σ σ' => ?_
  · exact MemLp.of_bound (measurable_hit σ).aestronglyMeasurable 1 (ae_of_all _ fun s => hit_bound σ s)
  · rw [integral_col]
    exact Av_hit σ
  · rw [integral_col]
    unfold Av cntCo hits
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hs : (√(Fintype.card (Typ K b) : ℝ))⁻¹ * (√(Fintype.card (Typ K b) : ℝ))⁻¹ = (Fintype.card (Typ K b) : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hN.le]
    rw [div_eq_mul_inv, ← hs]; ring

lemma sumLaw_eq (p : ℕ) : sumLaw (colLaw K b) hits p = (Measure.pi fun _ : Fin p => colLaw K b).map cnt := rfl

lemma Av_mono {φ ψ : Typ K b → ℝ} (h : ∀ σ, φ σ ≤ ψ σ) : Av φ ≤ Av ψ := by
  unfold Av; exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => h σ) card_Typ_pos.le

/-- **Exponential moments of the counts are bounded in the number of features.** -/
lemma exp_cnt (p : ℕ) (σ : Typ K b) {c : ℝ} (hc : |c| ≤ 1) : ∫ ζ, Real.exp (c * cnt ζ σ) ∂(Measure.pi fun _ : Fin p => colLaw K b) ≤ Real.exp 1 := by
  have e : ∀ ζ : Fin p → Pt K b → ℝ, Real.exp (c * cnt ζ σ) = ∏ u, Real.exp (c * eps p * hit σ (ζ u)) := fun ζ => by
    rw [← Real.exp_sum, ← Finset.mul_sum]; unfold cnt eps; rw [mul_assoc]
  have e2 : ∫ ζ, Real.exp (c * cnt ζ σ) ∂(Measure.pi fun _ : Fin p => colLaw K b) = (Av fun τ => Real.exp (c * eps p * hit σ (sv τ))) ^ p := by
    simp only [e]
    have := integral_fintype_prod_eq_pow (ι := Fin p) (μ := colLaw K b) fun s => Real.exp (c * eps p * hit σ s)
    rw [Fintype.card_fin, integral_col] at this
    exact this
  rw [e2]
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; rw [pow_zero]; exact Real.one_le_exp zero_le_one
  have hp : (0 : ℝ) < p := by exact_mod_cast h
  have hx : (c * eps p) ^ 2 ≤ 1 / p := by
    rw [mul_pow, eps_sq]
    have h1 : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one c).2 hc
    exact mul_le_of_le_one_left (by positivity) h1
  have hp1 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp]; exact_mod_cast h
  have b1 : ∀ τ : Typ K b, Real.exp (c * eps p * hit σ (sv τ)) ≤ (1 + 1 / p) + c * eps p * hit σ (sv τ) := fun τ => by
    have h2 : (c * eps p * hit σ (sv τ)) ^ 2 ≤ 1 / p := by
      rw [mul_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hit_bound σ _))).trans hx
    have h3 : |c * eps p * hit σ (sv τ)| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (h2.trans hp1)
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h3)).2
    linarith
  have b2 : Av (fun τ : Typ K b => Real.exp (c * eps p * hit σ (sv τ))) ≤ Real.exp (1 / p) := by
    refine (Av_mono b1).trans ?_
    rw [Av_add, Av_const, Av_mul_left, Av_hit, mul_zero, add_zero]
    linarith [Real.add_one_le_exp (1 / (p : ℝ))]
  have b0 : 0 ≤ Av (fun τ : Typ K b => Real.exp (c * eps p * hit σ (sv τ))) := by unfold Av; positivity
  refine (pow_le_pow_left₀ b0 b2 p).trans (le_of_eq ?_)
  rw [← Real.exp_natCast_mul, mul_one_div_cancel hp.ne']

lemma cnt_bound {p : ℕ} (ζ : Fin p → Pt K b → ℝ) (σ : Typ K b) : |cnt ζ σ| ≤ eps p * p := by
  unfold cnt eps
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine (Finset.sum_le_sum fun u _ => hit_bound σ (ζ u)).trans ?_
  simp

lemma integrable_exp_cnt (p : ℕ) : Integrable (fun ζ : Fin p → Pt K b → ℝ => Real.exp ‖cnt ζ‖) (Measure.pi fun _ : Fin p => colLaw K b) := by
  refine Integrable.of_bound (Real.measurable_exp.comp (measurable_sumLaw (X := hits) measurable_hits p).norm).aestronglyMeasurable
    (Real.exp (eps p * p)) (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (pi_norm_le_iff_of_nonneg (by unfold eps; positivity)).2 fun σ => cnt_bound ζ σ

lemma integral_exp_cnt (p : ℕ) : ∫ ζ, Real.exp ‖cnt ζ‖ ∂(Measure.pi fun _ : Fin p => colLaw K b) ≤ Fintype.card (Typ K b) * (2 * Real.exp 1) := by
  have i1 : ∀ (c : ℝ), |c| ≤ 1 → ∀ σ : Typ K b, Integrable (fun ζ => Real.exp (c * cnt ζ σ)) (Measure.pi fun _ : Fin p => colLaw K b) := fun c hc σ => by
    have h1 : Measurable fun ζ : Fin p → Pt K b → ℝ => cnt ζ σ :=
      (measurable_pi_apply σ).comp (measurable_sumLaw (X := hits) measurable_hits p)
    refine Integrable.of_bound (Real.measurable_exp.comp (h1.const_mul c)).aestronglyMeasurable
      (Real.exp (eps p * p)) (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (cnt_bound ζ σ)
  have a1 : |(1 : ℝ)| ≤ 1 := by simp
  have a2 : |(-1 : ℝ)| ≤ 1 := by simp
  have i2 : ∀ σ : Typ K b, Integrable (fun ζ => Real.exp (1 * cnt ζ σ) + Real.exp (-1 * cnt ζ σ)) (Measure.pi fun _ : Fin p => colLaw K b) :=
    fun σ => (i1 1 a1 σ).add (i1 (-1) a2 σ)
  calc ∫ ζ, Real.exp ‖cnt ζ‖ ∂(Measure.pi fun _ : Fin p => colLaw K b)
      ≤ ∫ ζ, ∑ σ : Typ K b, (Real.exp (1 * cnt ζ σ) + Real.exp (-1 * cnt ζ σ)) ∂(Measure.pi fun _ : Fin p => colLaw K b) :=
        integral_mono (integrable_exp_cnt p) (integrable_finsetSum _ fun σ _ => i2 σ)
          fun ζ => exp_norm_le (cnt ζ)
    _ = ∑ σ : Typ K b, (∫ ζ, Real.exp (1 * cnt ζ σ) ∂(Measure.pi fun _ : Fin p => colLaw K b) + ∫ ζ, Real.exp (-1 * cnt ζ σ) ∂(Measure.pi fun _ : Fin p => colLaw K b)) := by
        rw [integral_finsetSum _ fun σ _ => i2 σ]
        exact Finset.sum_congr rfl fun σ _ => integral_add (i1 1 a1 σ) (i1 (-1) a2 σ)
    _ ≤ ∑ _σ : Typ K b, (2 * Real.exp 1) := Finset.sum_le_sum fun σ _ => by
        have t1 := exp_cnt p σ a1
        have t2 := exp_cnt p σ a2
        linarith
    _ = _ := by simp

end Coins

/-! ## Exact second moments of linear forms in the counts -/

section Second
variable {K b : ℕ}

/-- Linear form in the counts. -/
noncomputable def lf {p : ℕ} (φ : (Pt K b → ℝ) → ℝ) (ζ : Fin p → Pt K b → ℝ) : ℝ := ∑ σ, cnt ζ σ * φ (sv σ)
/-- Contribution of one column of signs. -/
noncomputable def lfc (φ : (Pt K b → ℝ) → ℝ) (s : Pt K b → ℝ) : ℝ := ∑ σ, hit σ s * φ (sv σ)

lemma lf_eq {p : ℕ} (φ : (Pt K b → ℝ) → ℝ) (ζ : Fin p → Pt K b → ℝ) : lf φ ζ = eps p * ∑ u, lfc φ (ζ u) := by
  unfold lf lfc cnt eps
  simp only [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]

variable (φ ψ : (Pt K b → ℝ) → ℝ)

lemma measurable_lfc : Measurable (lfc φ) := by
  unfold lfc; exact Finset.measurable_sum _ fun σ _ => (measurable_hit σ).mul_const _

lemma lfc_sv (τ : Typ K b) : lfc φ (sv τ) = φ (sv τ) + -(Av fun σ => φ (sv σ)) := sum_hit (fun _ => sg_cases _) φ

lemma lfc_bound (s : Pt K b → ℝ) : |lfc φ s| ≤ ∑ σ : Typ K b, |φ (sv σ)| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hit_bound σ s))

lemma integral_lfc : ∫ s, lfc φ s ∂colLaw K b = 0 := by
  rw [integral_col]; simp only [lfc_sv]; rw [Av_add, Av_const, add_neg_cancel]

lemma integral_lfc_mul : ∫ s, lfc φ s * lfc ψ s ∂colLaw K b = acov (fun σ => φ (sv σ)) fun σ => ψ (sv σ) := by
  rw [integral_col]
  simp only [lfc_sv]
  unfold acov
  have e : ∀ σ : Typ K b, (φ (sv σ) + -(Av fun σ => φ (sv σ))) * (ψ (sv σ) + -(Av fun σ => ψ (sv σ)))
      = φ (sv σ) * ψ (sv σ) + (-(Av fun σ => ψ (sv σ)) * φ (sv σ) + (-(Av fun σ => φ (sv σ)) * ψ (sv σ)
        + (Av fun σ => φ (sv σ)) * Av fun σ => ψ (sv σ))) := fun σ => by ring
  simp only [e]
  rw [Av_add, Av_add, Av_add, Av_mul_left, Av_mul_left, Av_const]
  ring

lemma measurable_lf (p : ℕ) : Measurable (lf (p := p) φ) := by
  unfold lf
  exact Finset.measurable_sum _ fun σ _ => ((measurable_pi_apply σ).comp (measurable_sumLaw (X := hits) measurable_hits p)).mul_const _

/-- **Second moments of linear forms in the counts**, exact for every number of features. -/
lemma integral_lf_mul {p : ℕ} (hp : 0 < p) :
    ∫ ζ, lf φ ζ * lf ψ ζ ∂(Measure.pi fun _ : Fin p => colLaw K b) = acov (fun σ => φ (sv σ)) fun σ => ψ (sv σ) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have e : ∀ ζ : Fin p → Pt K b → ℝ, lf φ ζ * lf ψ ζ = eps p ^ 2 * ∑ u, ∑ u', lfc φ (ζ u) * lfc ψ (ζ u') := fun ζ => by
    rw [lf_eq, lf_eq, ← Finset.sum_mul_sum]; ring
  have ii : ∀ u u' : Fin p, Integrable (fun ζ : Fin p → Pt K b → ℝ => lfc φ (ζ u) * lfc ψ (ζ u')) (Measure.pi fun _ : Fin p => colLaw K b) :=
    fun u u' => by
      refine Integrable.of_bound (((measurable_lfc φ).comp (measurable_pi_apply u)).mul
        ((measurable_lfc ψ).comp (measurable_pi_apply u'))).aestronglyMeasurable
        ((∑ σ : Typ K b, |φ (sv σ)|) * ∑ σ : Typ K b, |ψ (sv σ)|) (ae_of_all _ fun ζ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (lfc_bound φ _) (lfc_bound ψ _) (abs_nonneg _) (Finset.sum_nonneg fun σ _ => abs_nonneg _)
  have e1 : ∀ u u' : Fin p, ∫ ζ, lfc φ (ζ u) * lfc ψ (ζ u') ∂(Measure.pi fun _ : Fin p => colLaw K b)
      = if u = u' then acov (fun σ => φ (sv σ)) fun σ => ψ (sv σ) else 0 := fun u u' => by
    have := integral_pi_mul (ι := Fin p) (colLaw K b) (measurable_lfc φ) (measurable_lfc ψ) (integral_lfc φ) u u'
    rwa [integral_lfc_mul] at this
  have e2 : ∀ u : Fin p, ∫ ζ, ∑ u', lfc φ (ζ u) * lfc ψ (ζ u') ∂(Measure.pi fun _ : Fin p => colLaw K b)
      = acov (fun σ => φ (sv σ)) fun σ => ψ (sv σ) := fun u => by
    rw [integral_finsetSum _ fun u' _ => ii u u']
    simp only [e1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [e]
  rw [integral_const_mul, integral_finsetSum _ fun u _ => integrable_finsetSum _ fun u' _ => ii u u']
  simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [eps_sq]
  field_simp

end Second

end OpenPrice
