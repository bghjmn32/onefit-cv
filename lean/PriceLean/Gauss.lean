import Mathlib
/-! # Linear forms in independent standard normal coordinates -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Law of independent standard normal coordinates. -/
noncomputable def gaussCoord (ι κ : Type*) [Fintype ι] [Fintype κ] : Measure (ι → κ → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (gaussCoord ι κ) := by unfold gaussCoord; infer_instance

/-- Linear forms. -/
def lin (u : ι → κ → ℝ) (γ : ι → κ → ℝ) : ℝ := ∑ a, ∑ c, u a c * γ a c

/-- Inner product of coefficient vectors. -/
def ip (u v : ι → κ → ℝ) : ℝ := ∑ a, ∑ c, u a c * v a c

lemma ip_comm (u v : ι → κ → ℝ) : ip u v = ip v u := by simp only [ip, mul_comm]
lemma ip_add_left (u v w : ι → κ → ℝ) : ip (u + v) w = ip u w + ip v w := by
  simp only [ip, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma ip_smul_left (t : ℝ) (u v : ι → κ → ℝ) : ip (t • u) v = t * ip u v := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
lemma ip_add_right (u v w : ι → κ → ℝ) : ip u (v + w) = ip u v + ip u w := by
  rw [ip_comm, ip_add_left, ip_comm v, ip_comm w]
lemma ip_smul_right (t : ℝ) (u v : ι → κ → ℝ) : ip u (t • v) = t * ip u v := by
  rw [ip_comm, ip_smul_left, ip_comm]
lemma ip_sum_left {τ : Type*} (s : Finset τ) (u : τ → ι → κ → ℝ) (v : ι → κ → ℝ) :
    ip (∑ t ∈ s, u t) v = ∑ t ∈ s, ip (u t) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip]
  | insert a s ha ih => rw [Finset.sum_insert ha, ip_add_left, ih, Finset.sum_insert ha]
lemma ip_sum_right {τ : Type*} (s : Finset τ) (u : ι → κ → ℝ) (v : τ → ι → κ → ℝ) :
    ip u (∑ t ∈ s, v t) = ∑ t ∈ s, ip u (v t) := by
  rw [ip_comm, ip_sum_left]; simp only [ip_comm]

lemma lin_add (u v γ : ι → κ → ℝ) : lin (u + v) γ = lin u γ + lin v γ := ip_add_left u v γ
lemma lin_smul (t : ℝ) (u γ : ι → κ → ℝ) : lin (t • u) γ = t * lin u γ := ip_smul_left t u γ
lemma lin_sum {τ : Type*} (s : Finset τ) (u : τ → ι → κ → ℝ) (γ : ι → κ → ℝ) :
    lin (∑ t ∈ s, u t) γ = ∑ t ∈ s, lin (u t) γ := ip_sum_left s u γ

/-- Coordinate vector. -/
def unitVec [DecidableEq ι] [DecidableEq κ] (a : ι) (c : κ) : ι → κ → ℝ :=
  fun a' c' => if a' = a ∧ c' = c then 1 else 0

lemma ip_unitVec_left [DecidableEq ι] [DecidableEq κ] (a : ι) (c : κ) (v : ι → κ → ℝ) :
    ip (unitVec a c) v = v a c := by
  unfold ip unitVec
  rw [Finset.sum_eq_single a, Finset.sum_eq_single c]
  · simp
  · intro c' _ h; simp [h]
  · simp
  · intro a' _ h; simp [h]
  · simp

lemma lin_unitVec [DecidableEq ι] [DecidableEq κ] (a : ι) (c : κ) (γ : ι → κ → ℝ) :
    lin (unitVec a c) γ = γ a c := ip_unitVec_left a c γ

lemma measurable_lin (u : ι → κ → ℝ) : Measurable (lin u) := by unfold lin; fun_prop

lemma hasGaussianLaw_inner : HasGaussianLaw (fun x : κ → ℝ => fun c => x c)
    (Measure.pi fun _ : κ => gaussianReal 0 1) := by
  refine iIndepFun.hasGaussianLaw (fun c => ?_) ?_
  · have h : (Measure.pi fun _ : κ => gaussianReal 0 1).map (fun x => x c) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) c).map_eq
    exact ⟨(measurable_pi_apply c).aemeasurable, by rw [h]; infer_instance⟩
  · exact iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)

lemma hasGaussianLaw_id : HasGaussianLaw (fun γ : ι → κ → ℝ => fun a => γ a) (gaussCoord ι κ) := by
  refine iIndepFun.hasGaussianLaw (fun a => ?_) ?_
  · have h : (gaussCoord ι κ).map (fun x => x a) = Measure.pi fun _ : κ => gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 1) a).map_eq
    refine ⟨(measurable_pi_apply a).aemeasurable, ?_⟩
    rw [h]
    have := (hasGaussianLaw_inner (κ := κ)).isGaussian_map
    simpa using this
  · exact iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)

lemma hasGaussianLaw_lin {τ : Type*} [Fintype τ] (u : τ → ι → κ → ℝ) :
    HasGaussianLaw (fun γ => fun t => lin (u t) γ) (gaussCoord ι κ) := by
  let L : (ι → κ → ℝ) →ₗ[ℝ] (τ → ℝ) :=
    { toFun := fun γ t => lin (u t) γ
      map_add' := fun x y => by ext t; simp [lin, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext t; simp only [lin, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  exact hasGaussianLaw_id.map_fun L.toContinuousLinearMap

lemma memLp_lin (u : ι → κ → ℝ) : MemLp (lin u) 2 (gaussCoord ι κ) :=
  ((hasGaussianLaw_lin (fun _ : Unit => u)).eval ()).memLp_two

lemma integrable_lin (u : ι → κ → ℝ) : Integrable (lin u) (gaussCoord ι κ) :=
  (memLp_lin u).integrable (by norm_num)

lemma integral_coord (a : ι) (c : κ) : ∫ γ, γ a c ∂(gaussCoord ι κ) = 0 := by
  have h1 := measurePreserving_eval (fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 1) a
  have h2 := measurePreserving_eval (fun _ : κ => gaussianReal 0 1) c
  have h := (h2.comp h1).map_eq
  have mc : Measurable (fun γ : ι → κ → ℝ => γ a c) :=
    (measurable_pi_apply c).comp (measurable_pi_apply a)
  have : ∫ γ, γ a c ∂(gaussCoord ι κ) = ∫ x, x ∂((gaussCoord ι κ).map (fun γ => γ a c)) := by
    rw [integral_map mc.aemeasurable (by fun_prop)]
  rw [this]
  have h' : (gaussCoord ι κ).map (fun γ => γ a c) = gaussianReal 0 1 := h
  rw [h', integral_id_gaussianReal]

lemma memLp_coord (a : ι) (c : κ) : MemLp (fun γ : ι → κ → ℝ => γ a c) 2 (gaussCoord ι κ) := by
  classical
  have e : (fun γ : ι → κ → ℝ => γ a c) = lin (unitVec a c) := by ext γ; rw [lin_unitVec]
  rw [e]; exact memLp_lin _

lemma integral_lin (u : ι → κ → ℝ) : ∫ γ, lin u γ ∂(gaussCoord ι κ) = 0 := by
  unfold lin
  have hi : ∀ a c, Integrable (fun γ : ι → κ → ℝ => u a c * γ a c) (gaussCoord ι κ) := fun a c =>
    ((memLp_coord a c).integrable (by norm_num)).const_mul _
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun c _ => hi a c]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_finsetSum _ fun c _ => hi a c]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [integral_const_mul, integral_coord, mul_zero]

lemma variance_lin (u : ι → κ → ℝ) : Var[lin u; gaussCoord ι κ] = ip u u := by
  have h0 : ∀ a c, MemLp (fun x : ℝ => u a c * x) 2 (gaussianReal 0 1) := fun a c =>
    (memLp_id_gaussianReal 2).const_mul _
  have h1 : ∀ a, MemLp (fun x : κ → ℝ => ∑ c, u a c * x c) 2 (Measure.pi fun _ => gaussianReal 0 1) :=
    fun a => memLp_finsetSum _ fun c _ =>
      (h0 a c).comp_measurePreserving (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) c)
  have e : lin u = ∑ a, fun γ : ι → κ → ℝ => (fun x : κ → ℝ => ∑ c, u a c * x c) (γ a) := by
    ext γ; simp [lin]
  rw [e, gaussCoord, variance_sum_pi h1]
  unfold ip
  refine Finset.sum_congr rfl fun a _ => ?_
  have e2 : (fun x : κ → ℝ => ∑ c, u a c * x c) = ∑ c, fun x : κ → ℝ => (fun y => u a c * y) (x c) := by
    ext x; simp
  rw [e2, variance_sum_pi (h0 a)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [variance_const_mul, variance_fun_id_gaussianReal]; simp [sq]

lemma integral_lin_sq (u : ι → κ → ℝ) : ∫ γ, lin u γ ^ 2 ∂(gaussCoord ι κ) = ip u u := by
  rw [← variance_lin u, variance_of_integral_eq_zero (measurable_lin u).aemeasurable (integral_lin u)]

theorem integral_lin_mul (u v : ι → κ → ℝ) :
    ∫ γ, lin u γ * lin v γ ∂(gaussCoord ι κ) = ip u v := by
  have e : ∀ γ, lin u γ * lin v γ
      = (1 / 4) * (lin (u + v) γ ^ 2 - lin (u + (-1 : ℝ) • v) γ ^ 2) := fun γ => by
    rw [lin_add, lin_add, lin_smul]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub (memLp_lin _).integrable_sq (memLp_lin _).integrable_sq,
    integral_lin_sq, integral_lin_sq]
  simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right, ip_comm v u]; ring

lemma covariance_lin (u v : ι → κ → ℝ) : cov[lin u, lin v; gaussCoord ι κ] = ip u v := by
  rw [covariance_eq_sub (memLp_lin u) (memLp_lin v), integral_lin, integral_lin]
  simp only [Pi.mul_apply, integral_lin_mul]; ring

lemma integrable_lin_mul (u v : ι → κ → ℝ) :
    Integrable (fun γ => lin u γ * lin v γ) (gaussCoord ι κ) :=
  (memLp_lin u).integrable_mul (memLp_lin v)

lemma dual_lin {τ : Type*} [Fintype τ] [DecidableEq τ] (L : StrongDual ℝ (τ → ℝ))
    (u : τ → ι → κ → ℝ) (γ : ι → κ → ℝ) :
    L (fun t => lin (u t) γ) = lin (∑ t, L (Pi.single t 1) • u t) γ := by
  rw [lin_sum]
  simp only [lin_smul]
  have : (fun t => lin (u t) γ) = ∑ t, lin (u t) γ • (Pi.single t 1 : τ → ℝ) := by
    ext s; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem map_lin_eq_of_ip_eq {ι' κ' τ : Type*} [Fintype ι'] [Fintype κ'] [Fintype τ]
    (u : τ → ι → κ → ℝ) (u' : τ → ι' → κ' → ℝ) (h : ∀ s t, ip (u s) (u t) = ip (u' s) (u' t)) :
    (gaussCoord ι κ).map (fun γ t => lin (u t) γ) = (gaussCoord ι' κ').map (fun γ t => lin (u' t) γ) := by
  classical
  have hu := hasGaussianLaw_lin u
  have hu' := hasGaussianLaw_lin u'
  apply Measure.ext_of_charFunDual
  ext L
  rw [hu.charFunDual_map_eq_fun, hu'.charFunDual_map_eq_fun]
  simp only [dual_lin]
  have v1 : Var[fun γ => lin (∑ t, L (Pi.single t 1) • u t) γ; gaussCoord ι κ] = _ := variance_lin _
  have v2 : Var[fun γ => lin (∑ t, L (Pi.single t 1) • u' t) γ; gaussCoord ι' κ'] = _ := variance_lin _
  have q : ip (∑ t, L (Pi.single t 1) • u t) (∑ t, L (Pi.single t 1) • u t)
      = ip (∑ t, L (Pi.single t 1) • u' t) (∑ t, L (Pi.single t 1) • u' t) := by
    simp only [ip_sum_left, ip_sum_right, ip_smul_left, ip_smul_right, h]
  rw [integral_lin, integral_lin, v1, v2, q]

theorem map_lin_prod_eq {τ : Type*} [Fintype τ] (u : τ → ι → κ → ℝ) (w : ι → κ → ℝ)
    (h : ∀ t, ip (u t) w = 0) :
    (gaussCoord ι κ).map (fun γ => ((fun t => lin (u t) γ), lin w γ))
      = ((gaussCoord ι κ).map (fun γ t => lin (u t) γ)).prod
          (gaussianReal 0 (Real.toNNReal (ip w w))) := by
  have hj : HasGaussianLaw (fun γ => ((fun t => lin (u t) γ), (fun _ : Unit => lin w γ)))
      (gaussCoord ι κ) := by
    let L : (Option τ → ℝ) →ₗ[ℝ] (τ → ℝ) × (Unit → ℝ) :=
      { toFun := fun x => (fun t => x (some t), fun _ => x none)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (hasGaussianLaw_lin (fun o : Option τ => o.elim w u)).map_fun L.toContinuousLinearMap
  have hind := hj.indepFun_of_covariance_eval (X := fun t γ => lin (u t) γ)
    (Y := fun (_ : Unit) γ => lin w γ) (fun t _ => by
      have := covariance_lin (u t) w
      rw [h t] at this; exact this)
  have hind2 : IndepFun (fun γ t => lin (u t) γ) (fun γ => lin w γ) (gaussCoord ι κ) :=
    hind.comp measurable_id (measurable_pi_apply ())
  have m1 : Measurable (fun γ : ι → κ → ℝ => fun t => lin (u t) γ) :=
    Measurable.of_eval fun t => measurable_lin (u t)
  rw [(indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable (measurable_lin w).aemeasurable).1 hind2]
  congr 1
  have g1 : HasGaussianLaw (fun γ => lin w γ) (gaussCoord ι κ) :=
    (hasGaussianLaw_lin (fun _ : Unit => w)).eval ()
  have := g1.map_eq_gaussianReal
  rw [integral_lin] at this
  rw [this]; congr 2; exact variance_lin w

end PriceOfTable
