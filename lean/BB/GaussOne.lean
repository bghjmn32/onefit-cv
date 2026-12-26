import PriceLean.Gauss
import PriceLean.Width
/-! # Linear forms in independent standard normal coordinates with one index -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal

namespace PriceOfTable.BB

variable {κ : Type*} [Fintype κ]

/-- Law of independent standard normal coordinates. -/
noncomputable def stdG (κ : Type*) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (stdG κ) := by unfold stdG; infer_instance

lemma measurable_dot (u : κ → ℝ) : Measurable fun γ : κ → ℝ => u ⬝ᵥ γ := by
  unfold dotProduct; fun_prop

lemma hasGaussianLaw_dot {τ : Type*} [Fintype τ] (u : τ → κ → ℝ) :
    HasGaussianLaw (fun γ => fun t => u t ⬝ᵥ γ) (stdG κ) := by
  let L : (κ → ℝ) →ₗ[ℝ] (τ → ℝ) :=
    { toFun := fun γ t => u t ⬝ᵥ γ
      map_add' := fun x y => by ext t; exact dotProduct_add _ _ _
      map_smul' := fun r x => by ext t; exact dotProduct_smul _ _ _ }
  exact (hasGaussianLaw_inner (κ := κ)).map_fun L.toContinuousLinearMap

lemma hasGaussianLaw_dot1 (u : κ → ℝ) : HasGaussianLaw (fun γ => u ⬝ᵥ γ) (stdG κ) :=
  (hasGaussianLaw_dot (fun _ : Unit => u)).eval ()

lemma memLp_dot (u : κ → ℝ) : MemLp (fun γ => u ⬝ᵥ γ) 2 (stdG κ) := (hasGaussianLaw_dot1 u).memLp_two

lemma integral_dot (u : κ → ℝ) : ∫ γ, u ⬝ᵥ γ ∂stdG κ = 0 := by
  have h : ∀ c, ∫ γ, γ c ∂stdG κ = 0 := fun c => by
    have h2 := (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) c).map_eq
    have : ∫ γ, γ c ∂stdG κ = ∫ x, x ∂((stdG κ).map fun γ => γ c) := by
      rw [integral_map (measurable_pi_apply c).aemeasurable (by fun_prop)]
    rw [this]
    have h' : (stdG κ).map (fun γ => γ c) = gaussianReal 0 1 := h2
    rw [h', integral_id_gaussianReal]
  have hi : ∀ c, Integrable (fun γ : κ → ℝ => u c * γ c) (stdG κ) := fun c => by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) c)
    exact (this.integrable (by norm_num)).const_mul _
  unfold dotProduct
  rw [integral_finsetSum _ fun c _ => hi c]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [integral_const_mul, h, mul_zero]

lemma variance_dot (u : κ → ℝ) : Var[fun γ => u ⬝ᵥ γ; stdG κ] = u ⬝ᵥ u := by
  have h0 : ∀ c, MemLp (fun x : ℝ => u c * x) 2 (gaussianReal 0 1) := fun c =>
    (memLp_id_gaussianReal 2).const_mul _
  have e : (fun γ : κ → ℝ => u ⬝ᵥ γ) = ∑ c, fun γ : κ → ℝ => (fun y => u c * y) (γ c) := by
    ext γ; simp [dotProduct]
  rw [e, stdG, variance_sum_pi h0]
  unfold dotProduct
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [variance_const_mul, variance_fun_id_gaussianReal]; simp [sq]

lemma integral_dot_sq (u : κ → ℝ) : ∫ γ, (u ⬝ᵥ γ) ^ 2 ∂stdG κ = u ⬝ᵥ u := by
  rw [← variance_dot u, variance_of_integral_eq_zero (measurable_dot u).aemeasurable (integral_dot u)]

lemma integral_dot_mul (u v : κ → ℝ) : ∫ γ, (u ⬝ᵥ γ) * (v ⬝ᵥ γ) ∂stdG κ = u ⬝ᵥ v := by
  have e : ∀ γ : κ → ℝ, (u ⬝ᵥ γ) * (v ⬝ᵥ γ)
      = (1 / 4) * (((u + v) ⬝ᵥ γ) ^ 2 - ((u - v) ⬝ᵥ γ) ^ 2) := fun γ => by
    rw [add_dotProduct, sub_dotProduct]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub (memLp_dot _).integrable_sq (memLp_dot _).integrable_sq,
    integral_dot_sq, integral_dot_sq]
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm v u]; ring

lemma covariance_dot (u v : κ → ℝ) :
    cov[fun γ => u ⬝ᵥ γ, fun γ => v ⬝ᵥ γ; stdG κ] = u ⬝ᵥ v := by
  rw [covariance_eq_sub (memLp_dot u) (memLp_dot v), integral_dot, integral_dot]
  simp only [Pi.mul_apply, integral_dot_mul]; ring

lemma map_dot (w : κ → ℝ) :
    (stdG κ).map (fun γ => w ⬝ᵥ γ) = gaussianReal 0 (Real.toNNReal (w ⬝ᵥ w)) := by
  have := (hasGaussianLaw_dot1 w).map_eq_gaussianReal
  rw [integral_dot] at this
  rw [this]; congr 2; exact variance_dot w

lemma dual_dot {τ : Type*} [Fintype τ] [DecidableEq τ] (L : StrongDual ℝ (τ → ℝ)) (w : τ → κ → ℝ)
    (γ : κ → ℝ) : L (fun t => w t ⬝ᵥ γ) = (∑ t, L (Pi.single t 1) • w t) ⬝ᵥ γ := by
  rw [sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]
  have : (fun t => w t ⬝ᵥ γ) = ∑ t, (w t ⬝ᵥ γ) • (Pi.single t 1 : τ → ℝ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem map_dot_eq_of_gram {κ' τ : Type*} [Fintype κ'] [Fintype τ] (u : τ → κ → ℝ) (u' : τ → κ' → ℝ)
    (h : ∀ s t, u s ⬝ᵥ u t = u' s ⬝ᵥ u' t) :
    (stdG κ).map (fun γ t => u t ⬝ᵥ γ) = (stdG κ').map (fun γ t => u' t ⬝ᵥ γ) := by
  classical
  have hu := hasGaussianLaw_dot u
  have hu' := hasGaussianLaw_dot u'
  apply Measure.ext_of_charFunDual
  ext L
  rw [hu.charFunDual_map_eq_fun, hu'.charFunDual_map_eq_fun]
  simp only [dual_dot]
  have q : (∑ t, L (Pi.single t 1) • u t) ⬝ᵥ (∑ t, L (Pi.single t 1) • u t)
      = (∑ t, L (Pi.single t 1) • u' t) ⬝ᵥ (∑ t, L (Pi.single t 1) • u' t) := by
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, h]
  rw [integral_dot, integral_dot, variance_dot, variance_dot, q]

theorem map_dot_prod {τ : Type*} [Fintype τ] (u : τ → κ → ℝ) (w : κ → ℝ) (h : ∀ t, u t ⬝ᵥ w = 0) :
    (stdG κ).map (fun γ => ((fun t => u t ⬝ᵥ γ), w ⬝ᵥ γ))
      = ((stdG κ).map (fun γ t => u t ⬝ᵥ γ)).prod (gaussianReal 0 (Real.toNNReal (w ⬝ᵥ w))) := by
  have hj : HasGaussianLaw (fun γ => ((fun t => u t ⬝ᵥ γ), (fun _ : Unit => w ⬝ᵥ γ))) (stdG κ) := by
    let L : (Option τ → ℝ) →ₗ[ℝ] (τ → ℝ) × (Unit → ℝ) :=
      { toFun := fun x => (fun t => x (some t), fun _ => x none)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (hasGaussianLaw_dot (fun o : Option τ => o.elim w u)).map_fun L.toContinuousLinearMap
  have hind := hj.indepFun_of_covariance_eval (X := fun t γ => u t ⬝ᵥ γ)
    (Y := fun (_ : Unit) γ => w ⬝ᵥ γ) (fun t _ => by rw [← h t]; exact covariance_dot (u t) w)
  have hind2 : IndepFun (fun γ t => u t ⬝ᵥ γ) (fun γ => w ⬝ᵥ γ) (stdG κ) :=
    hind.comp measurable_id (measurable_pi_apply ())
  have m1 : Measurable (fun γ : κ → ℝ => fun t => u t ⬝ᵥ γ) := Measurable.of_eval fun t => measurable_dot (u t)
  rw [(indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable (measurable_dot w).aemeasurable).1 hind2,
    map_dot]

lemma exists_proj {τ : Type*} [Fintype τ] (u : τ → κ → ℝ) (w : κ → ℝ) :
    ∃ c : τ → ℝ, ∀ t, u t ⬝ᵥ (w - ∑ s, c s • u s) = 0 := by
  let e := WithLp.toLp 2 (V := κ → ℝ)
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    (Submodule.span ℝ (Set.range fun t => e (u t))).exists_add_mem_mem_orthogonal (e w)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  refine ⟨c, fun t => ?_⟩
  have h1 := (Submodule.mem_orthogonal' _ z).1 hz (e (u t)) (Submodule.subset_span ⟨t, rfl⟩)
  have h2 : z = e (w - ∑ s, c s • u s) := by
    have : z = e w - y := by rw [hyz]; abel
    rw [this, ← hc]
    ext x
    simp [e]
  rw [h2] at h1
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa [e] using h1

lemma dot_sq_le (u v : κ → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa [dotProduct, sq] using this

lemma dot_self_nonneg (u : κ → ℝ) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma abs_dot_le (u v : κ → ℝ) : |u ⬝ᵥ v| ≤ √(u ⬝ᵥ u) * √(v ⬝ᵥ v) := by
  rw [← Real.sqrt_mul (dot_self_nonneg u)]
  exact Real.abs_le_sqrt (dot_sq_le u v)

theorem target_gauss {τ : Type*} [Fintype τ] (u : τ → κ → ℝ) (w a δ : κ → ℝ) (d : τ → ℝ)
    (ha : ∀ t, u t ⬝ᵥ a = 0) (hw : w = a + ∑ s, d s • u s + δ) :
    ∃ (c : τ → ℝ) (v : ℝ≥0), √(a ⬝ᵥ a) - √(δ ⬝ᵥ δ) ≤ √v ∧
      (stdG κ).map (fun γ => ((fun t => u t ⬝ᵥ γ), w ⬝ᵥ γ))
        = gaussTarget ((stdG κ).map (fun γ t => u t ⬝ᵥ γ)) (fun t => ∑ s, c s * t s) v := by
  obtain ⟨c, hc⟩ := exists_proj u w
  set r := w - ∑ s, c s • u s with hr
  refine ⟨c, Real.toNNReal (r ⬝ᵥ r), ?_, ?_⟩
  · rw [Real.coe_toNNReal _ (dot_self_nonneg r)]
    -- `⟨a, r⟩ = ‖a‖² + ⟨a, δ⟩`
    have h1 : a ⬝ᵥ r = a ⬝ᵥ a + a ⬝ᵥ δ := by
      have ha' : ∀ t, a ⬝ᵥ u t = 0 := fun t => by rw [dotProduct_comm]; exact ha t
      rw [hr, hw]
      simp only [dotProduct_sub, dotProduct_add, dotProduct_sum, dotProduct_smul, ha', smul_zero,
        Finset.sum_const_zero, add_zero, sub_zero]
    have h2 := (abs_le.1 (abs_dot_le a r)).2
    have h3 := (abs_le.1 (abs_dot_le a δ)).1
    set A := √(a ⬝ᵥ a)
    set R := √(r ⬝ᵥ r)
    set D := √(δ ⬝ᵥ δ)
    have hA : a ⬝ᵥ a = A * A := (Real.mul_self_sqrt (dot_self_nonneg a)).symm
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hD0 : 0 ≤ D := Real.sqrt_nonneg _
    rcases hA0.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have : A * (A - D) ≤ A * R := by nlinarith
      exact le_of_mul_le_mul_left this h0
  · have m1 : Measurable (fun γ : κ → ℝ => ((fun t => u t ⬝ᵥ γ), r ⬝ᵥ γ)) :=
      (Measurable.of_eval fun t => measurable_dot (u t)).prodMk (measurable_dot r)
    have mg : Measurable fun t : τ → ℝ => ∑ s, c s * t s := by fun_prop
    rw [gaussTarget, ← map_dot_prod u r hc, Measure.map_map (measurable_gaussShift mg) m1]
    congr 1
    funext γ
    refine Prod.ext rfl ?_
    simp only [Function.comp, hr, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    ring

end PriceOfTable.BB
