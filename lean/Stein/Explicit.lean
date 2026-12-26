import Stein.Differences

/-! # Normal approximation with explicit bounds on first and second differences -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
namespace Chatterjee
variable {n : ℕ} {E : Type*} [MeasurableSpace E]
variable {μ : I n → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
variable {f : (I n → E) → ℝ} {a : I n → ℝ} {c : I n → I n → ℝ}

lemma coordinate_bound {m : ℕ} {ν : Fin m → Measure E} [∀ i, IsProbabilityMeasure (ν i)]
    (j : Fin m) {F : (Fin m → E) → ℝ} {C : ℝ} (hf : MemLp F 2 (Measure.pi ν))
    (h : ∀ z y, |F z - F (Function.update z j y)| ≤ C) :
    (∫ z, (F z - condExpExceptCoord (μs:=ν) j F z)^2 ∂Measure.pi ν) ≤ C^2 := by
  have hp : MeasurePreserving (fun p : E × (Fin m → E) => Function.update p.2 j p.1)
      ((ν j).prod (Measure.pi ν)) (Measure.pi ν) :=
    ⟨(measurable_update' (a:=j)).comp measurable_swap, map_update_prod_pi j⟩
  have hi := (hf.comp_measurePreserving hp).integrable one_le_two
  have hg := (hf.sub (memLp_condExpExceptCoord j F hf)).integrable_sq
  refine le_trans (integral_mono_ae hg (integrable_const (C^2)) ?_) (by simp)
  filter_upwards [hi.prod_left_ae] with z hz
  change (F z - ∫ y, F (Function.update z j y) ∂ν j)^2 ≤ C^2
  change Integrable (fun y => F (Function.update z j y)) (ν j) at hz
  have he : F z - (∫ y, F (Function.update z j y) ∂ν j) =
      ∫ y, F z - F (Function.update z j y) ∂ν j := by
    rw [integral_sub (integrable_const _) hz]; simp
  rw [he]
  apply sq_le_sq.mpr
  apply le_trans _ (le_abs_self C)
  refine abs_integral_le_integral_abs.trans ?_
  exact le_trans (integral_mono (((integrable_const _).sub hz).abs) (integrable_const C)
    (fun y => h z y)) (by simp)

theorem interactions_bound (hf : MemLp f 4 (Measure.pi μ))
    (ha : ∀ i u x, |diff f i u x| ≤ a i)
    (hc : ∀ j i, j ≠ i → ∀ v u x, |mixed f j i v u x| ≤ c j i) :
    interactions μ f ≤ 2 * ∑ j, (rowCost a c j)^2 := by
  have hp : MeasurePreserving join (Measure.pi (marg μ)) (P μ) :=
    measurePreserving_piCongrLeft (α := fun _ => E) (both μ) finSumFinEquiv.symm
  let k := fun j : Fin (n+n) => (finSumFinEquiv.symm j).elim id id
  have hj (j : Fin (n+n)) (z : Fin (n+n) → E) (y : E) :
      |T f (join z) - T f (join (Function.update z j y))| ≤ rowCost a c (k j) := by
    apply T_change ha hc
    intro t ht
    obtain ⟨l,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).symm.surjective t
    have hh : l ≠ j := by intro he; subst l; exact ht rfl
    simp only [join,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply,
      Function.update_of_ne hh]
  unfold interactions
  refine le_trans (b := ∑ j : Fin (n+n), (rowCost a c (k j))^2) ?_ ?_
  · exact sum_le_sum fun j _ =>
      coordinate_bound j ((T_lp hf).comp_measurePreserving hp) (hj j)
  · rw [← Equiv.sum_comp finSumFinEquiv (fun j => (rowCost a c (k j))^2),
      Fintype.sum_sum_type, two_mul]
    simp only [k,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,id_eq,le_refl]

lemma third_bound (hf : MemLp f 3 (Measure.pi μ)) (ha : ∀ i u x, |diff f i u x| ≤ a i) :
    third μ f ≤ ∑ i, a i ^ 3 := by
  apply sum_le_sum
  intro i _
  exact le_trans (integral_mono (cube_int hf ∅ i) (integrable_const (a i ^ 3))
    (fun z => pow_le_pow_left₀ (abs_nonneg _) (D_bound ha ∅ i z) 3)) (by simp)

theorem mixed_normal_approx (hf : MemLp f 4 (Measure.pi μ)) (hfm : Measurable f)
    (h0 : (∫ x, f x ∂Measure.pi μ) = 0) (h1 : variance f (Measure.pi μ) = 1)
    (ha : ∀ i u x, |diff f i u x| ≤ a i)
    (hd : ∀ j i, j ≠ i → ∀ v u x, |mixed f j i v u x| ≤ c j i)
    {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ) {C L M : ℝ}
    (hb : ∀ x, |φ x| ≤ C) (hl : ∀ x, |deriv φ x| ≤ L)
    (hm : ∀ x, |iteratedDeriv 2 φ x| ≤ M) :
    |(∫ x, test φ (f x) ∂Measure.pi μ) - ∫ x, test φ x ∂gaussianReal 0 1| ≤
      L * Real.sqrt (2 * ∑ j, (rowCost a c j)^2) + M / 4 * ∑ i, a i ^ 3 := by
  have hL := (abs_nonneg _).trans (hl 0)
  have hM := (abs_nonneg _).trans (hm 0)
  exact (second_order hf hfm h0 h1 hc hb hl hm).trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (interactions_bound hf ha hd)) hL)
    (mul_le_mul_of_nonneg_left (third_bound (hf.mono_exponent (by norm_num)) ha) (by positivity)))
end Chatterjee
