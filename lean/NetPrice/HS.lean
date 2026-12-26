import Mathlib
/-! # Averaged cross-covariance of two readouts -/

open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace

namespace NetPrice

section Sq
variable {V F G : Type*} [MeasurableSpace V] (ν : Measure V)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Square integrable. -/
def Sq (f : V → F) : Prop := AEStronglyMeasurable f ν ∧ Integrable (fun w => ‖f w‖ ^ 2) ν

variable {ν}

theorem Sq.clm {f : V → F} (h : Sq ν f) (L : F →L[ℝ] G) : Sq ν fun w => L (f w) := by
  have h1 : AEStronglyMeasurable (fun w => L (f w)) ν := L.continuous.comp_aestronglyMeasurable h.1
  refine ⟨h1, (h.2.const_mul (‖L‖ ^ 2)).mono' (h1.norm.pow 2) (Filter.Eventually.of_forall fun w => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

theorem Sq.smul {φ : V → ℝ} {f : V → F} (hφ : Sq ν φ) (h : Sq ν f) : Integrable (fun w => φ w • f w) ν := by
  refine (hφ.2.add h.2).mono' (hφ.1.smul h.1) (Filter.Eventually.of_forall fun w => ?_)
  rw [norm_smul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖φ w‖ - ‖f w‖), sq_nonneg ‖φ w‖, sq_nonneg ‖f w‖]

theorem Sq.mul {φ ψ : V → ℝ} (hφ : Sq ν φ) (h : Sq ν ψ) : Integrable (fun w => φ w * ψ w) ν := hφ.smul h

theorem Sq.sq {φ : V → ℝ} (hφ : Sq ν φ) : Integrable (fun w => φ w ^ 2) ν := by
  have := hφ.2
  simpa only [Real.norm_eq_abs, sq_abs] using this

end Sq

section HS
variable {V Z Θ E : Type*} [MeasurableSpace V] [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (ν : Measure V) (read : Z → Θ →L[ℝ] E) (u v : V → Θ)

/-- `∫ ⟨e_β, read z' v⟩ u dν`. -/
noncomputable def Iv (β : Fin (Module.finrank ℝ E)) (z' : Z) : Θ :=
  ∫ w, ⟪stdOrthonormalBasis ℝ E β, read z' (v w)⟫ • u w ∂ν

/-- Squared Hilbert–Schmidt norm of the cross-covariance, as a function of `(z, z')`. -/
noncomputable def K2 (z z' : Z) : ℝ := ∑ β, ‖read z (Iv ν read u v β z')‖ ^ 2

omit [MeasurableSpace Z] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace E] [BorelSpace E] in
theorem K2_nonneg (z z' : Z) : 0 ≤ K2 ν read u v z z' := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [MeasurableSpace E] [BorelSpace E] in
theorem dual_sq (b : E →L[ℝ] ℝ) : √(∑ β, b (stdOrthonormalBasis ℝ E β) ^ 2) ≤ ‖b‖ := by
  set e := stdOrthonormalBasis ℝ E
  set y : E := ∑ β, b (e β) • e β with hy
  have h1 : ‖y‖ ^ 2 = ∑ β, b (e β) ^ 2 := by
    rw [← e.sum_sq_norm_inner_right y]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hy, inner_sum]
    simp only [inner_smul_right, e.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Real.norm_eq_abs, sq_abs]
  have h2 : b y = ∑ β, b (e β) ^ 2 := by
    rw [hy, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, smul_eq_mul, sq]
  have h3 : ‖y‖ ^ 2 ≤ ‖b‖ * ‖y‖ := by
    rw [h1, ← h2]
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact b.le_opNorm y)
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  rcases (norm_nonneg y).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

variable {ν read u v}

omit [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] in
theorem cross_le (hu : Sq ν u) (hv : Sq ν v) (z z' : Z) (a b : E →L[ℝ] ℝ) :
    |∫ w, a (read z (u w)) * b (read z' (v w)) ∂ν| ≤ ‖a‖ * ‖b‖ * √(K2 ν read u v z z') := by
  set e := stdOrthonormalBasis ℝ E with he
  have hcΘ : CompleteSpace Θ := FiniteDimensional.completeSpace ℝ Θ
  have hb : ∀ y : E, b y = ∑ β, b (e β) * ⟪e β, y⟫ := by
    intro y
    conv_lhs => rw [← e.sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, smul_eq_mul, e.repr_apply_apply, mul_comm]
  have sv : ∀ β, Sq ν fun w => ⟪e β, read z' (v w)⟫ := fun β =>
    hv.clm ((innerSL ℝ (e β)).comp (read z'))
  have su : Sq ν fun w => a (read z (u w)) := hu.clm (a.comp (read z))
  have h1 : ∫ w, a (read z (u w)) * b (read z' (v w)) ∂ν
      = ∑ β, b (e β) * a (read z (Iv ν read u v β z')) := by
    have h2 : ∀ w, a (read z (u w)) * b (read z' (v w))
        = ∑ β, b (e β) * (⟪e β, read z' (v w)⟫ * a (read z (u w))) := by
      intro w
      rw [hb (read z' (v w)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    simp only [h2]
    rw [integral_finsetSum _ fun β _ => ((sv β).mul su).const_mul _]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_const_mul]
    congr 1
    have h3 := (a.comp (read z)).integral_comp_comm ((sv β).smul hu)
    unfold Iv
    rw [← he]
    change _ = (a.comp (read z)) (∫ w, ⟪e β, read z' (v w)⟫ • u w ∂ν)
    rw [← h3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]
  rw [h1]
  calc |∑ β, b (e β) * a (read z (Iv ν read u v β z'))|
      ≤ ∑ β, |b (e β) * a (read z (Iv ν read u v β z'))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ β, ‖a‖ * (|b (e β)| * ‖read z (Iv ν read u v β z')‖) := by
        refine Finset.sum_le_sum fun β _ => ?_
        rw [abs_mul]
        have := a.le_opNorm (read z (Iv ν read u v β z'))
        rw [Real.norm_eq_abs] at this
        calc |b (e β)| * |a (read z (Iv ν read u v β z'))|
            ≤ |b (e β)| * (‖a‖ * ‖read z (Iv ν read u v β z')‖) :=
              mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = _ := by ring
    _ = ‖a‖ * ∑ β, |b (e β)| * ‖read z (Iv ν read u v β z')‖ := by rw [Finset.mul_sum]
    _ ≤ ‖a‖ * (√(∑ β, |b (e β)| ^ 2) * √(∑ β, ‖read z (Iv ν read u v β z')‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (norm_nonneg _)
    _ ≤ ‖a‖ * (‖b‖ * √(∑ β, ‖read z (Iv ν read u v β z')‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (norm_nonneg _)
        simp only [sq_abs]
        exact dual_sq b
    _ = _ := by unfold K2; ring

theorem measurable_K2 [SFinite ν] (hj : Measurable fun q : Z × Θ => read q.1 q.2) (hu : Measurable u)
    (hv : Measurable v) : Measurable fun r : Z × Z => K2 ν read u v r.1 r.2 := by
  unfold K2
  refine Finset.measurable_fun_sum _ fun β _ => ?_
  have h1 : Measurable fun q : Z × V => ⟪stdOrthonormalBasis ℝ E β, read q.1 (v q.2)⟫ • u q.2 := by
    have h2 : Measurable fun q : Z × V => read q.1 (v q.2) :=
      hj.comp (measurable_fst.prodMk (hv.comp measurable_snd))
    have h3 : Measurable fun q : Z × V => ⟪stdOrthonormalBasis ℝ E β, read q.1 (v q.2)⟫ :=
      measurable_const.inner h2
    exact h3.smul (hu.comp measurable_snd)
  have h4 : Measurable fun z' : Z => Iv ν read u v β z' :=
    (h1.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have h5 : Measurable fun r : Z × Z => read r.1 (Iv ν read u v β r.2) :=
    hj.comp (measurable_fst.prodMk (h4.comp measurable_snd))
  exact h5.norm.pow_const 2

omit [MeasurableSpace Θ] [BorelSpace Θ] [MeasurableSpace E] [BorelSpace E] in
theorem K2_mean (P : Measure Z) (hu : Sq ν u) (hv : Sq ν v)
    {c₂ cn cd : ℝ} (hc₂ : 0 ≤ c₂) (hcd : 0 < cd)
    (hr1 : ∀ ϑ : Θ, Integrable (fun z => ‖read z ϑ‖ ^ 2) P)
    (hr2 : ∀ ϑ : Θ, ∫ z, ‖read z ϑ‖ ^ 2 ∂P ≤ c₂ * ‖ϑ‖ ^ 2)
    (hn : ∫ w, ‖u w‖ ^ 2 ∂ν ≤ cn) (hd : ∀ ϑ : Θ, ∫ w, ⟪ϑ, v w⟫ ^ 2 ∂ν ≤ cd * ‖ϑ‖ ^ 2) :
    ∫⁻ z', ∫⁻ z, ENNReal.ofReal (K2 ν read u v z z') ∂P ∂P ≤ ENNReal.ofReal (c₂ ^ 2 * (cn * cd)) := by
  set e := stdOrthonormalBasis ℝ E with he
  set f := stdOrthonormalBasis ℝ Θ with hf
  have hcΘ : CompleteSpace Θ := FiniteDimensional.completeSpace ℝ Θ
  have hcE : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set wm : Fin (Module.finrank ℝ Θ) → Θ := fun m => ∫ w, ⟪f m, u w⟫ • v w ∂ν with hwm
  have sf : ∀ m, Sq ν fun w => ⟪f m, u w⟫ := fun m => hu.clm (innerSL ℝ (f m))
  have sv : ∀ (z' : Z) β, Sq ν fun w => ⟪e β, read z' (v w)⟫ := fun z' β =>
    hv.clm ((innerSL ℝ (e β)).comp (read z'))
  have sw : ∀ ϑ : Θ, Sq ν fun w => ⟪ϑ, v w⟫ := fun ϑ => hv.clm (innerSL ℝ ϑ)
  have hid : ∀ z' : Z, ∑ β, ‖Iv ν read u v β z'‖ ^ 2 = ∑ m, ‖read z' (wm m)‖ ^ 2 := by
    intro z'
    have h1 : ∀ β m, ⟪f m, Iv ν read u v β z'⟫ = ⟪e β, read z' (wm m)⟫ := by
      intro β m
      have a1 := (innerSL ℝ (f m)).integral_comp_comm ((sv z' β).smul hu)
      have a2 := ((innerSL ℝ (e β)).comp (read z')).integral_comp_comm ((sf m).smul hv)
      have b1 : ⟪f m, Iv ν read u v β z'⟫ = (innerSL ℝ (f m)) (∫ w, ⟪e β, read z' (v w)⟫ • u w ∂ν) := by
        rw [innerSL_apply_apply]; rfl
      have b2 : ⟪e β, read z' (wm m)⟫
          = ((innerSL ℝ (e β)).comp (read z')) (∫ w, ⟪f m, u w⟫ • v w ∂ν) := by
        rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [b1, b2, ← a1, ← a2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      ring
    have h2 : ∀ β, ‖Iv ν read u v β z'‖ ^ 2 = ∑ m, ⟪e β, read z' (wm m)⟫ ^ 2 := by
      intro β
      rw [← f.sum_sq_norm_inner_right (Iv ν read u v β z')]
      exact Finset.sum_congr rfl fun m _ => by rw [h1, Real.norm_eq_abs, sq_abs]
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← e.sum_sq_norm_inner_right (read z' (wm m))]
    exact Finset.sum_congr rfl fun β _ => by rw [Real.norm_eq_abs, sq_abs]
  have hH : ∑ m, ‖wm m‖ ^ 2 ≤ cn * cd := by
    have h1 : ∀ m, ‖wm m‖ ^ 2 = ∫ w, ⟪f m, u w⟫ * ⟪wm m, v w⟫ ∂ν := by
      intro m
      have a1 := (innerSL ℝ (wm m)).integral_comp_comm ((sf m).smul hv)
      have b1 : ‖wm m‖ ^ 2 = (innerSL ℝ (wm m)) (∫ w, ⟪f m, u w⟫ • v w ∂ν) := by
        rw [innerSL_apply_apply, ← real_inner_self_eq_norm_sq]
      rw [b1, ← a1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [map_smul, smul_eq_mul, innerSL_apply_apply]
    have h2 : ∑ m, ‖wm m‖ ^ 2 = ∫ w, ∑ m, ⟪f m, u w⟫ * ⟪wm m, v w⟫ ∂ν := by
      rw [integral_finsetSum _ fun m _ => (sf m).mul (sw (wm m))]
      exact Finset.sum_congr rfl fun m _ => h1 m
    have i1 : Integrable (fun w => cd / 2 * ‖u w‖ ^ 2) ν := hu.2.const_mul _
    have i2 : Integrable (fun w => 1 / (2 * cd) * ∑ m, ⟪wm m, v w⟫ ^ 2) ν :=
      (integrable_finsetSum _ fun m _ => (sw (wm m)).sq).const_mul _
    have h3 : ∫ w, ∑ m, ⟪f m, u w⟫ * ⟪wm m, v w⟫ ∂ν
        ≤ ∫ w, (cd / 2 * ‖u w‖ ^ 2 + 1 / (2 * cd) * ∑ m, ⟪wm m, v w⟫ ^ 2) ∂ν := by
      refine integral_mono (integrable_finsetSum _ fun m _ => (sf m).mul (sw (wm m))) (i1.add i2) fun w => ?_
      simp only
      rw [← f.sum_sq_norm_inner_right (u w), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      have : 0 ≤ 1 / (2 * cd) * (cd * ⟪f m, u w⟫ - ⟪wm m, v w⟫) ^ 2 := by positivity
      have e1 : 1 / (2 * cd) * (cd * ⟪f m, u w⟫ - ⟪wm m, v w⟫) ^ 2
          = cd / 2 * ⟪f m, u w⟫ ^ 2 + 1 / (2 * cd) * ⟪wm m, v w⟫ ^ 2 - ⟪f m, u w⟫ * ⟪wm m, v w⟫ := by
        field_simp; ring
      linarith
    have h4 : ∫ w, ∑ m, ⟪wm m, v w⟫ ^ 2 ∂ν ≤ cd * ∑ m, ‖wm m‖ ^ 2 := by
      rw [integral_finsetSum _ fun m _ => (sw (wm m)).sq, Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ => hd (wm m)
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, ← h2] at h3
    have h5 : 1 / (2 * cd) * ∫ w, ∑ m, ⟪wm m, v w⟫ ^ 2 ∂ν ≤ 1 / (2 * cd) * (cd * ∑ m, ‖wm m‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 1 / (2 * cd) * (cd * ∑ m, ‖wm m‖ ^ 2) = (∑ m, ‖wm m‖ ^ 2) / 2 := by field_simp
    have h7 : cd / 2 * ∫ w, ‖u w‖ ^ 2 ∂ν ≤ cd / 2 * cn := mul_le_mul_of_nonneg_left hn (by positivity)
    nlinarith
  have hin : ∀ z' : Z, ∫⁻ z, ENNReal.ofReal (K2 ν read u v z z') ∂P
      ≤ ENNReal.ofReal (c₂ * ∑ m, ‖read z' (wm m)‖ ^ 2) := by
    intro z'
    unfold K2
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun β _ => hr1 _)
      (Filter.Eventually.of_forall fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_finsetSum _ fun β _ => hr1 _, ← hid z', Finset.mul_sum]
    exact Finset.sum_le_sum fun β _ => hr2 _
  calc ∫⁻ z', ∫⁻ z, ENNReal.ofReal (K2 ν read u v z z') ∂P ∂P
      ≤ ∫⁻ z', ENNReal.ofReal (c₂ * ∑ m, ‖read z' (wm m)‖ ^ 2) ∂P := lintegral_mono hin
    _ = ENNReal.ofReal (∫ z', c₂ * ∑ m, ‖read z' (wm m)‖ ^ 2 ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_finsetSum _ fun m _ => hr1 _).const_mul _)
          (Filter.Eventually.of_forall fun z =>
            mul_nonneg hc₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_finsetSum _ fun m _ => hr1 _]
        have h1 : ∑ m, ∫ z, ‖read z (wm m)‖ ^ 2 ∂P ≤ c₂ * ∑ m, ‖wm m‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ => hr2 _
        calc c₂ * ∑ m, ∫ z, ‖read z (wm m)‖ ^ 2 ∂P ≤ c₂ * (c₂ * (cn * cd)) :=
              mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hH hc₂)) hc₂
          _ = _ := by ring

end HS
end NetPrice
