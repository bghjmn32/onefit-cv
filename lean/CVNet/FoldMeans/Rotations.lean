import Mathlib
/-! # Rotation invariance ⇒ resampling

`W` is a subspace of a finite-dimensional real inner product space `V` (`V = ℝ^b`, one coordinate
per row of a fold).  `fixer W` is the group of isometries of `V` that fix `W` pointwise.

Main result `invariant_resample`: if the joint law of `K` vectors `e_1,…,e_K ∈ V` and a statistic
`s` does not change when every `e_k` is rotated by its own element of `fixer W`, then
`(e_1,…,e_K,s)` has the same law as the vector in which the component of each `e_k` orthogonal to
`W` keeps its length and gets a fresh, independent, uniformly distributed direction. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace CVTable

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Isometries of `V` that fix the subspace `W` pointwise. -/
def fixer (W : Submodule ℝ V) : Subgroup (unitary (V →L[ℝ] V)) where
  carrier := {O | ∀ w ∈ W, (O : V →L[ℝ] V) w = w}
  mul_mem' := by
    intro A B hA hB w hw
    change (A : V →L[ℝ] V) ((B : V →L[ℝ] V) w) = w
    rw [hB w hw, hA w hw]
  one_mem' := by intro w _; rfl
  inv_mem' := by
    intro A hA w hw
    have h1 : ((A⁻¹ * A : unitary (V →L[ℝ] V)) : V →L[ℝ] V) w = w := by
      rw [inv_mul_cancel]; rfl
    have h2 : ((A⁻¹ : unitary (V →L[ℝ] V)) : V →L[ℝ] V) ((A : V →L[ℝ] V) w) = w := h1
    rwa [hA w hw] at h2

variable {W : Submodule ℝ V}

/-- The action of `fixer W` on `V`. -/
def act (O : fixer W) (x : V) : V := ((O : unitary (V →L[ℝ] V)) : V →L[ℝ] V) x

lemma act_fix (O : fixer W) {w : V} (hw : w ∈ W) : act O w = w := O.2 w hw

lemma act_mul (O R : fixer W) (x : V) : act (O * R) x = act O (act R x) := rfl

lemma act_sub (O : fixer W) (x y : V) : act O (x - y) = act O x - act O y := map_sub _ _ _
lemma act_add (O : fixer W) (x y : V) : act O (x + y) = act O x + act O y := map_add _ _ _
lemma act_smul (O : fixer W) (c : ℝ) (x : V) : act O (c • x) = c • act O x := map_smul _ _ _

lemma act_norm (O : fixer W) (x : V) : ‖act O x‖ = ‖x‖ := Unitary.norm_map _ _

lemma act_inner (O : fixer W) (x y : V) : ⟪act O x, act O y⟫ = ⟪x, y⟫ := Unitary.inner_map_map _ _ _

lemma continuous_act : Continuous fun p : fixer W × V => act p.1 p.2 := by
  unfold act
  have h1 : Continuous fun p : fixer W × V => ((p.1 : unitary (V →L[ℝ] V)) : V →L[ℝ] V) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)
  exact h1.clm_apply continuous_snd

instance : CompactSpace (fixer W) := by
  have hcl : IsClosed (fixer W : Set (unitary (V →L[ℝ] V))) := by
    have h : (fixer W : Set (unitary (V →L[ℝ] V)))
        = ⋂ w ∈ W, {O : unitary (V →L[ℝ] V) | (O : V →L[ℝ] V) w = w} := by
      ext O; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact Iff.rfl
    rw [h]
    refine isClosed_biInter fun w _ => isClosed_eq ?_ continuous_const
    exact continuous_subtypeVal.clm_apply continuous_const
  exact isCompact_iff_compactSpace.mp hcl.isCompact

/-- The component of `x` orthogonal to `W`. -/
def perp (W : Submodule ℝ V) (x : V) : V := x - W.starProjection x

/-- Keep the `W`-component of `x` and the length of its orthogonal component; take the direction
of the orthogonal component from `g`. -/
def redirect (W : Submodule ℝ V) (x g : V) : V :=
  W.starProjection x + (‖perp W x‖ / ‖perp W g‖) • perp W g

lemma proj_act (O : fixer W) (x : V) : W.starProjection (act O x) = W.starProjection x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (W.starProjection_apply_mem x)
  intro w hw
  have h : act O x - W.starProjection x = act O (x - W.starProjection x) := by
    rw [act_sub, act_fix O (W.starProjection_apply_mem x)]
  calc ⟪act O x - W.starProjection x, w⟫ = ⟪act O (x - W.starProjection x), act O w⟫ := by
        rw [h, act_fix O hw]
    _ = 0 := by rw [act_inner]; exact Submodule.starProjection_inner_eq_zero x w hw

lemma perp_act (O : fixer W) (x : V) : perp W (act O x) = act O (perp W x) := by
  unfold perp
  rw [proj_act, act_sub, act_fix O (W.starProjection_apply_mem x)]

lemma redirect_act (O : fixer W) (x g : V) : redirect W x (act O g) = act O (redirect W x g) := by
  unfold redirect
  rw [perp_act, act_norm, act_add, act_smul, act_fix O (W.starProjection_apply_mem x)]

lemma proj_perp (x : V) : W.starProjection (perp W x) = 0 := by
  unfold perp
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem x), sub_self]

lemma perp_inner {w : V} (hw : w ∈ W) (x : V) : ⟪perp W x, w⟫ = 0 :=
  Submodule.starProjection_inner_eq_zero x w hw

lemma proj_add_perp (x : V) : W.starProjection x + perp W x = x := by unfold perp; abel

lemma proj_redirect (x g : V) : W.starProjection (redirect W x g) = W.starProjection x := by
  unfold redirect
  rw [map_add, map_smul, proj_perp, smul_zero, add_zero,
    Submodule.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem x)]

lemma perp_redirect (x g : V) :
    perp W (redirect W x g) = (‖perp W x‖ / ‖perp W g‖) • perp W g := by
  have h := proj_redirect (W := W) x g
  unfold perp at *
  rw [h]
  unfold redirect perp
  abel

/-- Two vectors with the same `W`-component and equally long orthogonal components are exchanged by
an isometry fixing `W`. -/
lemma exists_act_eq {x y : V} (hP : W.starProjection x = W.starProjection y)
    (hQ : ‖perp W x‖ = ‖perp W y‖) : ∃ O : fixer W, act O x = y := by
  set R : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (perp W x - perp W y))ᗮ.reflection with hR
  have hfix : ∀ w ∈ W, R w = w := by
    intro w hw
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, perp_inner hw,
      perp_inner hw, sub_self]
  refine ⟨⟨Unitary.linearIsometryEquiv.symm R, fun w hw => hfix w hw⟩, ?_⟩
  change R x = y
  calc R x = R (W.starProjection x + perp W x) := by rw [proj_add_perp]
    _ = R (W.starProjection x) + R (perp W x) := map_add _ _ _
    _ = W.starProjection y + perp W y := by
        rw [hfix _ (W.starProjection_apply_mem x), hP, hR, Submodule.reflection_sub hQ]
    _ = y := proj_add_perp y

variable [MeasurableSpace V] [BorelSpace V]

lemma measurable_act : Measurable fun p : fixer W × V => act p.1 p.2 := continuous_act.measurable

lemma measurable_act_right (O : fixer W) : Measurable (act O) :=
  measurable_act.comp (measurable_const.prodMk measurable_id)

lemma measurable_act_left (x : V) : Measurable fun O : fixer W => act O x :=
  measurable_act.comp (measurable_id.prodMk measurable_const)

lemma measurable_perp : Measurable (perp W) :=
  (continuous_id.sub (W.starProjection.continuous)).measurable

lemma measurable_redirect : Measurable fun p : V × V => redirect W p.1 p.2 := by
  unfold redirect
  have h1 : Measurable fun p : V × V => W.starProjection p.1 :=
    W.starProjection.continuous.measurable.comp measurable_fst
  have h2 : Measurable fun p : V × V => perp W p.1 := measurable_perp.comp measurable_fst
  have h3 : Measurable fun p : V × V => perp W p.2 := measurable_perp.comp measurable_snd
  exact h1.add ((h2.norm.div h3.norm).smul h3)

lemma measurable_redirect_right (x : V) : Measurable (redirect W x) :=
  measurable_redirect.comp (measurable_const.prodMk measurable_id)

/-- A right-invariant probability measure on the compact group `fixer W`. -/
def haarR (W : Submodule ℝ V) : Measure (fixer W) :=
  (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (fixer W))).inv

instance : IsProbabilityMeasure (haarR W) := by
  have h : IsProbabilityMeasure
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (fixer W))) :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (fixer W)))⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr h

instance : (haarR W).IsMulRightInvariant := by unfold haarR; infer_instance

lemma stdGaussian_act (O : fixer W) : (stdGaussian V).map (act O) = stdGaussian V :=
  stdGaussian_map (Unitary.linearIsometryEquiv (O : unitary (V →L[ℝ] V)))

lemma ae_perp_ne_zero {x : V} (hx : perp W x ≠ 0) :
    ∀ᵐ g ∂(stdGaussian V), perp W g ≠ 0 := by
  set L : StrongDual ℝ V := innerSL ℝ (perp W x) with hL
  have hLn : ‖L‖ = ‖perp W x‖ := by rw [hL]; exact innerSL_apply_norm _ _
  have hmap : (stdGaussian V).map L = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have hv : (‖L‖ ^ 2).toNNReal ≠ 0 := by
    rw [hLn]
    simpa using hx
  have h0 : (stdGaussian V) (L ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0), hmap]
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    exact measure_singleton 0
  have hsub : {g : V | ¬ perp W g ≠ 0} ⊆ L ⁻¹' {0} := by
    intro g hg
    have hg' : perp W g = 0 := not_not.mp hg
    change ⟪perp W x, g⟫ = 0
    rw [← proj_add_perp (W := W) g, hg', add_zero]
    exact perp_inner (W.starProjection_apply_mem g) x
  exact measure_mono_null hsub h0

/-- The orbit of `x` under a uniformly distributed isometry fixing `W`: `W`-component and length
kept, direction uniform (= direction of a standard Gaussian vector). -/
lemma orbit_law (x : V) :
    (haarR W).map (fun O => act O x) = (stdGaussian V).map (redirect W x) := by
  have hred : Measurable (redirect W x) := measurable_redirect_right x
  ext A hA
  rw [Measure.map_apply (measurable_act_left x) hA, Measure.map_apply hred hA]
  set B : Set (fixer W × V) := {p | act p.1 (redirect W x p.2) ∈ A} with hBdef
  have hB : MeasurableSet B :=
    (measurable_act.comp (measurable_fst.prodMk (hred.comp measurable_snd))) hA
  have h1 : ((haarR W).prod (stdGaussian V)) B = (stdGaussian V) (redirect W x ⁻¹' A) := by
    rw [Measure.prod_apply hB]
    have h : ∀ O : fixer W, (stdGaussian V) (Prod.mk O ⁻¹' B)
        = (stdGaussian V) (redirect W x ⁻¹' A) := by
      intro O
      have e1 : Prod.mk O ⁻¹' B = (act O) ⁻¹' (redirect W x ⁻¹' A) := by
        ext g; simp [hBdef, redirect_act]
      rw [e1, ← Measure.map_apply (measurable_act_right O) (hred hA), stdGaussian_act O]
    simp [h]
  have h2 : ((haarR W).prod (stdGaussian V)) B = (haarR W) ((fun O => act O x) ⁻¹' A) := by
    rw [Measure.prod_apply_symm hB]
    have hex : ∀ᵐ g ∂(stdGaussian V), ∃ R : fixer W, act R x = redirect W x g := by
      by_cases hx : perp W x = 0
      · refine Filter.Eventually.of_forall fun g => ?_
        refine exists_act_eq (proj_redirect x g).symm ?_
        rw [perp_redirect, hx]; simp
      · filter_upwards [ae_perp_ne_zero hx] with g hg
        refine exists_act_eq (proj_redirect x g).symm ?_
        rw [perp_redirect, norm_smul, norm_div, norm_norm, norm_norm,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg)]
    have h : ∀ᵐ g ∂(stdGaussian V), (haarR W) ((fun O => (O, g)) ⁻¹' B)
        = (haarR W) ((fun O => act O x) ⁻¹' A) := by
      filter_upwards [hex] with g ⟨R, hR⟩
      have e2 : (fun O => (O, g)) ⁻¹' B = (fun O => O * R) ⁻¹' ((fun O => act O x) ⁻¹' A) := by
        ext O; simp [hBdef, ← hR, act_mul]
      rw [e2, measure_preimage_mul_right]
    rw [lintegral_congr_ae h]; simp
  rw [← h2, h1]

/-- **Rotation invariance gives resampling.** -/
theorem invariant_resample {K : ℕ} {T : Type*} [MeasurableSpace T] (W : Submodule ℝ V)
    (ρ : Measure ((Fin K → V) × T)) [IsProbabilityMeasure ρ]
    (hρ : ∀ O : Fin K → fixer W, ρ.map (fun q => (fun k => act (O k) (q.1 k), q.2)) = ρ) :
    (ρ.prod (Measure.pi fun _ : Fin K => stdGaussian V)).map
      (fun r => (fun k => redirect W (r.1.1 k) (r.2 k), r.1.2)) = ρ := by
  have hΦ : Measurable fun r : ((Fin K → V) × T) × (Fin K → V) =>
      ((fun k => redirect W (r.1.1 k) (r.2 k), r.1.2) : (Fin K → V) × T) := by
    refine Measurable.prodMk (Measurable.of_eval fun k => ?_) (measurable_snd.comp measurable_fst)
    exact measurable_redirect.comp
      (((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  have hΨ : Measurable fun r : ((Fin K → V) × T) × (Fin K → fixer W) =>
      ((fun k => act (r.2 k) (r.1.1 k), r.1.2) : (Fin K → V) × T) := by
    refine Measurable.prodMk (Measurable.of_eval fun k => ?_) (measurable_snd.comp measurable_fst)
    have hh : Measurable fun r : ((Fin K → V) × T) × (Fin K → fixer W) =>
        ((r.2 k, r.1.1 k) : fixer W × V) :=
      ((measurable_pi_apply k).comp measurable_snd).prodMk
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst))
    exact measurable_act.comp hh
  ext A hA
  rw [Measure.map_apply hΦ hA, Measure.prod_apply (hΦ hA)]
  have key : ∀ q : (Fin K → V) × T,
      (Measure.pi fun _ : Fin K => stdGaussian V) (Prod.mk q ⁻¹'
        ((fun r : ((Fin K → V) × T) × (Fin K → V) =>
          ((fun k => redirect W (r.1.1 k) (r.2 k), r.1.2) : (Fin K → V) × T)) ⁻¹' A))
      = (Measure.pi fun _ : Fin K => haarR W) (Prod.mk q ⁻¹'
        ((fun r : ((Fin K → V) × T) × (Fin K → fixer W) =>
          ((fun k => act (r.2 k) (r.1.1 k), r.1.2) : (Fin K → V) × T)) ⁻¹' A)) := by
    intro q
    have h3 : (Measure.pi fun _ : Fin K => haarR W).map (fun O k => act (O k) (q.1 k))
        = (Measure.pi fun _ : Fin K => stdGaussian V).map (fun g k => redirect W (q.1 k) (g k)) := by
      have ha := Measure.pi_map_pi (μ := fun _ : Fin K => haarR W)
        (f := fun k O => act O (q.1 k)) (fun k => (measurable_act_left (q.1 k)).aemeasurable)
      have hb := Measure.pi_map_pi (μ := fun _ : Fin K => stdGaussian V)
        (f := fun k g => redirect W (q.1 k) g)
        (fun k => (measurable_redirect_right (q.1 k)).aemeasurable)
      rw [ha, hb]
      congr 1
      funext k
      exact orbit_law (q.1 k)
    have hA' : MeasurableSet ((fun e : Fin K → V => (e, q.2)) ⁻¹' A) :=
      (measurable_id.prodMk measurable_const) hA
    have hm1 : Measurable fun (O : Fin K → fixer W) k => act (O k) (q.1 k) :=
      Measurable.of_eval fun k => (measurable_act_left (q.1 k)).comp (measurable_pi_apply k)
    have hm2 : Measurable fun (g : Fin K → V) k => redirect W (q.1 k) (g k) :=
      Measurable.of_eval fun k => (measurable_redirect_right (q.1 k)).comp (measurable_pi_apply k)
    have h4 := congrArg (fun μ => μ ((fun e : Fin K → V => (e, q.2)) ⁻¹' A)) h3
    beta_reduce at h4
    rw [Measure.map_apply hm1 hA', Measure.map_apply hm2 hA'] at h4
    exact h4.symm
  simp_rw [key]
  rw [← Measure.prod_apply (hΨ hA), Measure.prod_apply_symm (hΨ hA)]
  have h5 : ∀ O : Fin K → fixer W, ρ ((fun q => (q, O)) ⁻¹'
      ((fun r : ((Fin K → V) × T) × (Fin K → fixer W) =>
          ((fun k => act (r.2 k) (r.1.1 k), r.1.2) : (Fin K → V) × T)) ⁻¹' A)) = ρ A := by
    intro O
    have hm : Measurable fun q : (Fin K → V) × T =>
        ((fun k => act (O k) (q.1 k), q.2) : (Fin K → V) × T) :=
      hΨ.comp (measurable_id.prodMk measurable_const)
    conv_rhs => rw [← hρ O, Measure.map_apply hm hA]
    rfl
  simp [h5]

end CVTable
