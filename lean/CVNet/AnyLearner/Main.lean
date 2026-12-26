import CVNet.AnyLearner.SteinKernel
import CVNet.AnyLearner.Tails
import CVNet.AnyLearner.Studentized.Main
import CVNet.Interval
/-! # Intervals for the cross-validated error of an arbitrary learner

The learner enters only through the interface `CVArray.DeletionTables`: bounded losses, a true
variance bounded below, and, outside a rare event, deletion tables of first and second order whose
operator norms are at most `ℓ`. The constants depend on the number of folds, the loss bound, the
lower bound of the true variance and the constant of the rare event only. -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

/-- Constant for the stability of the variance estimate on the good event. -/
noncomputable def stableConst (K : ℕ) (A₀ : ℝ) : ℝ :=
  8 * (2 * A₀ ^ 2 + 2 * K) * (12 * A₀ ^ 2 + 6 * K) + 32 * (6 + 3 * K) * (24 + 9 * K)

/-- All radii of the leave-one-out structure are at most `radiusConst · ℓ² / √n`. -/
noncomputable def radiusConst (K : ℕ) (A₀ Cω : ℝ) : ℝ :=
  1 + steinConst K A₀ Cω + ((1 + K) * Cω + 4 * K) + (2 * A₀ + K * (3 + 2 * A₀)) + varianceConst K A₀ Cω
    + stableConst K A₀

theorem stableConst_nonneg (K : ℕ) (A₀ : ℝ) : 0 ≤ stableConst K A₀ := by unfold stableConst; positivity

theorem radiusConst_bounds {K : ℕ} {A₀ Cω : ℝ} (hA : 0 ≤ A₀) (hC : 0 ≤ Cω) :
    1 ≤ radiusConst K A₀ Cω ∧ steinConst K A₀ Cω + 1 ≤ radiusConst K A₀ Cω
      ∧ (1 + K) * Cω + 4 * K ≤ radiusConst K A₀ Cω ∧ 2 * A₀ + K * (3 + 2 * A₀) ≤ radiusConst K A₀ Cω
      ∧ varianceConst K A₀ Cω ≤ radiusConst K A₀ Cω ∧ stableConst K A₀ ≤ radiusConst K A₀ Cω := by
  have h1 := steinConst_nonneg (K := K) (A₀ := A₀) hC
  have h2 := varianceConst_nonneg (K := K) (A₀ := A₀) hC
  have h3 := stableConst_nonneg K A₀
  have h4 : 0 ≤ (1 + (K : ℝ)) * Cω + 4 * K := by positivity
  have h5 : 0 ≤ 2 * A₀ + K * (3 + 2 * A₀) := by positivity
  unfold radiusConst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

theorem secondMoment_W (hn : 0 < (K : ℝ) * b) :
    AnyLearner.secondMoment P (NormalApprox.W A P) = A.s2 P := by
  unfold AnyLearner.secondMoment CVArray.s2 sampleLaw
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show NormalApprox.W A P x ^ 2 = _
  rw [NormalApprox.W, mul_pow, Real.sq_sqrt hn.le]

variable [IsProbabilityMeasure P]

/-- The Stein kernel of the leave-one-out structure is the Stein factor of the library. -/
theorem steinKernel_eq_Lam (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Z) :
    AnyLearner.steinKernel (fun i x => A.J P x i ∅) (NormalApprox.W A P) (NormalApprox.Wd A P) x
      = NormalApprox.Lam A P x := by
  have hn := NormalApprox.npos hK hb
  have hs := (Real.sqrt_pos.mpr hn).ne'
  unfold AnyLearner.steinKernel NormalApprox.Lam
  rw [NormalApprox.card_pt, ← Real.mul_self_sqrt hn.le]
  have e : ∀ i, A.J P x i ∅ * (NormalApprox.W A P x - NormalApprox.Wd A P i x)
      = (√((K : ℝ) * b))⁻¹ * (A.J P x i ∅ * (A.J P x i ∅ + NormalApprox.TT A P i x)) := by
    intro i
    rw [NormalApprox.W_sub_Wd A P hK hb i x]; ring
  simp only [e]
  rw [← Finset.mul_sum, Real.mul_self_sqrt hn.le]
  rw [show ∀ s : ℝ, (√((K : ℝ) * b))⁻¹ * s / √((K : ℝ) * b) = s / (√((K : ℝ) * b) * √((K : ℝ) * b)) from
    fun s => by field_simp, Real.mul_self_sqrt hn.le]

end CVArray

namespace CVArray.DeletionTables
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ)
include T

theorem s2_le (hK : 2 ≤ K) (hb : 2 ≤ b) : A.s2 P ≤ K * A₀ ^ 2 := by
  have h := (s2_decomp hK (by omega : 1 ≤ b) P A T.bdd).2
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  unfold CVArray.Dn
  rw [div_le_iff₀ hK0]
  have h1 : ∀ k ∈ (univ : Finset (Fin K)), ∫ x, A.condVar P x k ∅ ∂sampleLaw K b P ≤ A₀ ^ 2 := by
    intro k _
    refine (integral_mono (A.bm_condVar P T.bdd k ∅).integrable (integrable_const (A₀ ^ 2))
      fun x => (A.condVar_le P T.bdd x k ∅).2).trans (le_of_eq ?_)
    simp
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  simp [mul_comm]

/-- **The variance estimate is stable under the deletion of one observation.** -/
theorem sum_Vhat_sub_sq_le (hK : 2 ≤ K) (hb : 2 ≤ b) {x : Pt K b → Z} (hx : x ∈ T.good) :
    ∑ r, (A.Vhat x - A.VhatDel r x) ^ 2 ≤ stableConst K A₀ * ℓ ^ 4 / ((K : ℝ) * b) := by
  have hn := T.size_pos hK hb
  obtain ⟨h1, h2⟩ := T.stable_parts hK hb hx
  have hl2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
  have h3 : ∀ r, (A.Vhat x - A.VhatDel r x) ^ 2
      ≤ 2 * (A.Dhat x - withinForm (A.lossDel x r)) ^ 2
        + 2 * (Qform (center (A.delTable x)) - Qform (center (A.tableDel x r))) ^ 2 := by
    intro r
    unfold CVArray.Vhat CVArray.VhatDel
    nlinarith [sq_nonneg ((A.Dhat x - withinForm (A.lossDel x r))
      - (Qform (center (A.delTable x)) - Qform (center (A.tableDel x r))))]
  refine (Finset.sum_le_sum fun r _ => h3 r).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two) (mul_le_mul_of_nonneg_left h2 zero_le_two)).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hn.le
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have a1 : 2 * A₀ ^ 2 + 2 * K * ℓ ^ 2 ≤ (2 * A₀ ^ 2 + 2 * K) * ℓ ^ 2 := by nlinarith [sq_nonneg A₀]
  have a2 : 6 * A₀ ^ 2 + 3 * (2 * A₀ ^ 2 + 2 * K * ℓ ^ 2) ≤ (12 * A₀ ^ 2 + 6 * K) * ℓ ^ 2 := by
    nlinarith [sq_nonneg A₀]
  have a3 : (2 * A₀ ^ 2 + 2 * K * ℓ ^ 2) * (6 * A₀ ^ 2 + 3 * (2 * A₀ ^ 2 + 2 * K * ℓ ^ 2))
      ≤ ((2 * A₀ ^ 2 + 2 * K) * ℓ ^ 2) * ((12 * A₀ ^ 2 + 6 * K) * ℓ ^ 2) :=
    mul_le_mul a1 a2 (by positivity) (by positivity)
  unfold stableConst
  linear_combination 8 * a3

/-- **The leave-one-out structure of the cross-validated error.** -/
theorem leaveOneOut (hK : 2 ≤ K) (hb : 2 ≤ b) (hc : 0 < c₀) (hA : 1 ≤ A₀) :
    AnyLearner.LeaveOneOut P (fun i x => A.J P x i ∅) (NormalApprox.W A P) (NormalApprox.Wd A P) T.tame
      (2 * K * A₀) c₀ (radiusConst K A₀ Cω * ℓ ^ 2 / √((K : ℝ) * b)) := by
  have hC := T.Cω_nonneg hK hb
  have hA0 : 0 ≤ A₀ := zero_le_one.trans hA
  have hn4 := four_le_size hK hb
  have hn := T.size_pos hK hb
  have hs := Real.sqrt_pos.mpr hn
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hl2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := radiusConst_bounds (K := K) hA0 hC
  have hS := A.secondMoment_W P hn
  refine
    { c₀_pos := hc
      r_pos := by have := zero_lt_one.trans_le g1; positivity
      meas_J := fun i => A.measurable_J P i ∅
      abs_J_le := fun i x => (A.abs_J_le P T.bdd x i ∅).trans (by nlinarith)
      centered := ?_
      F_eq := fun x => by
        rw [NormalApprox.card_pt, NormalApprox.W_eq A P hK hb x, inv_mul_eq_div]
      bm_F' := fun i => (BM.sum _ fun j _ => A.bm_J P T.bdd j {i}).const_mul _
      F'_free := fun i x z => NormalApprox.Wd_update A P i x z
      s2_ge := by rw [hS]; exact T.nondeg
      s2_le := by
        rw [hS]
        refine (T.s2_le hK hb).trans ?_
        nlinarith [sq_nonneg A₀, mul_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K) (sq_nonneg A₀)]
      kernel := ?_
      meas_G := T.measurable_tame
      bad := ?_
      close := fun x hx i => (T.abs_W_sub_le hK hb hx i).trans ?_ }
  · intro i x
    have bφ := A.bm_phi T.bdd x i.1 ∅
    simp only [A.J_update_self]
    rw [integral_sub bφ.integrable (integrable_const _)]
    simp [CVArray.risk]
  · simp only [A.steinKernel_eq_Lam P hK hb, hS]
    have bL : BM fun x => NormalApprox.Lam A P x - A.s2 P := (NormalApprox.BM_Lam A P T.bdd).sub (BM.const _)
    have h1 := integral_abs_le_of_sq (μ := sampleLaw K b P) bL (s := √((K : ℝ) * b) / ℓ ^ 2) (by positivity)
    have h2 := T.integral_Lam_sub_sq hK hb
    refine (show _ ≤ _ from h1).trans ?_
    have h3 : √((K : ℝ) * b) / ℓ ^ 2 * ∫ x, (NormalApprox.Lam A P x - A.s2 P) ^ 2 ∂sampleLaw K b P
        ≤ steinConst K A₀ Cω * ℓ ^ 2 / √((K : ℝ) * b) := by
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
      have hl0 : ℓ ≠ 0 := (zero_lt_one.trans_le T.one_le).ne'
      rw [show steinConst K A₀ Cω * ℓ ^ 4 / ((K : ℝ) * b)
        = steinConst K A₀ Cω * ℓ ^ 4 / (√((K : ℝ) * b) * √((K : ℝ) * b)) by rw [Real.mul_self_sqrt hn.le]]
      field_simp
    have h4 : 1 / (√((K : ℝ) * b) / ℓ ^ 2) = 1 * ℓ ^ 2 / √((K : ℝ) * b) := by rw [one_div_div, one_mul]
    rw [h4]
    have h5 : steinConst K A₀ Cω * ℓ ^ 2 / √((K : ℝ) * b) + 1 * ℓ ^ 2 / √((K : ℝ) * b)
        ≤ radiusConst K A₀ Cω * ℓ ^ 2 / √((K : ℝ) * b) := by
      rw [← add_div, ← add_mul]; gcongr
    have h6 : 0 ≤ radiusConst K A₀ Cω * ℓ ^ 2 / √((K : ℝ) * b) := by
      have := zero_lt_one.trans_le g1; positivity
    linarith
  · rw [NormalApprox.card_pt]
    have h1 := T.prob_tame hK hb (zero_lt_one.trans_le hA) hC
    have hs1 : 1 ≤ √((K : ℝ) * b) := Real.one_le_sqrt.mpr (by linarith)
    have hC0 : 0 ≤ (1 + (K : ℝ)) * Cω + 4 * K := by positivity
    refine (mul_le_mul_of_nonneg_left (show _ ≤ _ from h1) hs.le).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hs]
    set n : ℝ := (K : ℝ) * b
    calc √n * ((1 + K) * Cω + 4 * K) * √n = ((1 + K) * Cω + 4 * K) * 1 * (√n * √n) := by ring
      _ = ((1 + K) * Cω + 4 * K) * 1 * n ^ 1 := by rw [Real.mul_self_sqrt hn.le, pow_one]
      _ ≤ radiusConst K A₀ Cω * ℓ ^ 2 * n ^ 7 := by
          have h2 : n ^ 1 ≤ n ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have h3 := zero_lt_one.trans_le g1
          gcongr
  · gcongr

/-- Mean squared error of the variance estimate, in terms of the common radius. -/
theorem mse_le_radius (hK : 2 ≤ K) (hb : 2 ≤ b) (hA : 0 ≤ A₀) :
    ∫ x, (A.Vhat x - AnyLearner.secondMoment P (NormalApprox.W A P)) ^ 2 ∂(Measure.pi fun _ : Pt K b => P)
      ≤ (radiusConst K A₀ Cω * ℓ ^ 2 / √((K : ℝ) * b)) ^ 2 := by
  have hn := T.size_pos hK hb
  have g := radiusConst_bounds (K := K) hA (T.Cω_nonneg hK hb)
  rw [A.secondMoment_W P hn]
  refine (show _ ≤ _ from T.integral_Vhat_sub_sq hK hb).trans ?_
  rw [div_pow, Real.sq_sqrt hn.le]
  refine div_le_div_of_nonneg_right ?_ hn.le
  have h1 := g.1
  have h2 := g.2.2.2.2.1
  set R := radiusConst K A₀ Cω
  have h3 : R ≤ R ^ 2 := by nlinarith
  calc varianceConst K A₀ Cω * ℓ ^ 4 ≤ R * ℓ ^ 4 := by gcongr
    _ ≤ R ^ 2 * ℓ ^ 4 := by gcongr
    _ = _ := by ring

/-- Stability of the variance estimate, in terms of the common radius. -/
theorem stable_le_radius (hK : 2 ≤ K) (hb : 2 ≤ b) (hA : 0 ≤ A₀) {x : Pt K b → Z} (hx : x ∈ T.good) :
    ∑ i, (A.Vhat x - A.VhatDel i x) ^ 2 ≤ (radiusConst K A₀ Cω * ℓ ^ 2 / √((K : ℝ) * b)) ^ 2 := by
  have hn := T.size_pos hK hb
  have g := radiusConst_bounds (K := K) hA (T.Cω_nonneg hK hb)
  refine (T.sum_Vhat_sub_sq_le hK hb hx).trans ?_
  rw [div_pow, Real.sq_sqrt hn.le]
  refine div_le_div_of_nonneg_right ?_ hn.le
  have h1 := g.1
  have h2 := g.2.2.2.2.2
  set R := radiusConst K A₀ Cω
  have h3 : R ≤ R ^ 2 := by nlinarith
  calc stableConst K A₀ * ℓ ^ 4 ≤ R * ℓ ^ 4 := by gcongr
    _ ≤ R ^ 2 * ℓ ^ 4 := by gcongr
    _ = _ := by ring

/-- The radius is not exponentially small in `ℓ²`. -/
theorem log_radius_le (hK : 2 ≤ K) (hb : 2 ≤ b) {R m : ℝ} (hR : 1 ≤ R) (hm : 1 ≤ m) :
    Real.log (1 / (R * ℓ ^ 2 / √((K : ℝ) * b))) ≤ (m * ℓ) ^ 2 := by
  have hn4 := four_le_size hK hb
  have hn := T.size_pos hK hb
  have hs := Real.sqrt_pos.mpr hn
  have hs2 := Real.sq_sqrt hn.le
  have hs1 : 1 ≤ √((K : ℝ) * b) := Real.one_le_sqrt.mpr (by linarith)
  have hl2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
  set s := √((K : ℝ) * b)
  have h1 : 1 / (R * ℓ ^ 2 / s) ≤ Real.exp 1 * ((K : ℝ) * b) := by
    rw [one_div_div, div_le_iff₀ (by positivity)]
    have h2 : s ≤ (K : ℝ) * b := by rw [← hs2]; nlinarith
    have h3 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h4 : (1 : ℝ) ≤ R * ℓ ^ 2 := by nlinarith
    calc s ≤ (K : ℝ) * b := h2
      _ ≤ Real.exp 1 * ((K : ℝ) * b) := le_mul_of_one_le_left hn.le h3
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h4
  refine (Real.log_le_log (by positivity) h1).trans (T.log_le.trans ?_)
  rw [mul_pow]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hm)

end CVArray.DeletionTables

/-- `√n r² + r` with `r = C ℓ² / √n`. -/
theorem rate_simplify {C ℓ s : ℝ} (hC : 1 ≤ C) (hℓ : 1 ≤ ℓ) (hs : 0 < s) :
    s * (C * ℓ ^ 2 / s) ^ 2 + C * ℓ ^ 2 / s ≤ 2 * C ^ 2 * ℓ ^ 4 / s := by
  have h1 : s * (C * ℓ ^ 2 / s) ^ 2 = C ^ 2 * ℓ ^ 4 / s := by field_simp
  have h2 : C * ℓ ^ 2 / s ≤ C ^ 2 * ℓ ^ 4 / s := by
    have h3 : C ≤ C ^ 2 := by nlinarith
    have h4 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
    have h5 : 0 ≤ C := by linarith
    gcongr
  rw [h1]
  calc _ ≤ C ^ 2 * ℓ ^ 4 / s + C ^ 2 * ℓ ^ 4 / s := by linarith
    _ = _ := by ring

/-- **Normal approximation of the cross-validated error, for every learner.** On the class described
by the interface, uniformly in `t`,
`|P(√n (R̂ - R̄) / s ≤ t) - Φ(t)| ≤ C ℓ⁴ / √n`,
with `C` depending on the number of folds, the loss bound, the lower bound of the true variance and
the constant of the rare event only: not on the learner, the data law, the dimension or `n`. -/
theorem any_learner_normal (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ → ∀ t : ℝ,
        |(sampleLaw K b P).real {x | √((K : ℝ) * b) * (A.Rhat x - A.Rbar P x) / √(A.s2 P) ≤ t}
          - (gaussianReal 0 1).real (Set.Iic t)| ≤ C * ℓ ^ 4 / √((K : ℝ) * b) := by
  set A₁ := max A₀ 1 with hA₁
  set C₁ := max Cω 0 with hC₁
  obtain ⟨C, hC0, hC⟩ := AnyLearner.normal_approximation.{0, u} (2 * K * A₁) c₀
  refine ⟨C * (2 * radiusConst K A₁ C₁ ^ 2), by positivity, ?_⟩
  intro Z _ P _ b A ℓ hb T₀ t
  have T := T₀.weaken (le_max_left A₀ 1) (le_max_left Cω 0)
  have hn := T.size_pos hK hb
  have hs := Real.sqrt_pos.mpr hn
  have hA1 : 1 ≤ A₁ := le_max_right _ _
  have h := hC (Pt K b) Z P _ _ _ _ _ (T.leaveOneOut hK hb hc hA1) t
  rw [A.secondMoment_W P hn, NormalApprox.card_pt] at h
  refine (show _ ≤ _ from h).trans ?_
  have g1 := (radiusConst_bounds (K := K) (zero_le_one.trans hA1) (le_max_right Cω 0)).1
  refine (mul_le_mul_of_nonneg_left (rate_simplify g1 T.one_le hs) hC0).trans (le_of_eq ?_)
  ring

/-- **Coverage of the interval, for every learner.** `V̂` is the library's variance estimate `D̂ + Q(P_b d)`: it
uses the held-out losses and the table `d` of their changes when the model is refitted without one training
point; it does not use `P`. For tables that are read off approximately instead of refitted see
`any_learner_interval_read`. On the class described by the interface, uniformly over the levels,
`|P(|√n (R̂ - R̄)| ≤ z √V̂) - (1 - α)| ≤ C ℓ⁴ / √n`. -/
theorem any_learner_interval (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ → ∀ z α : ℝ, IsTwoSided z α →
        |A.cover P z - (1 - α)| ≤ C * ℓ ^ 4 / √((K : ℝ) * b) := by
  set A₁ := max A₀ 1 with hA₁
  set C₁ := max Cω 0 with hC₁
  have hA1 : 1 ≤ A₁ := le_max_right _ _
  obtain ⟨C, hC0, hC⟩ := AnyLearner.studentized_coverage_fixed.{0, u} (2 * K * A₁) c₀
  set R := radiusConst K A₁ C₁ with hR
  set m := 4 * A₁ * √K with hm
  have g := radiusConst_bounds (K := K) (zero_le_one.trans hA1) (le_max_right Cω 0)
  have hK1 : 1 ≤ √(K : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ K))
  have hm1 : 1 ≤ m := by rw [hm]; nlinarith
  have hR1 : 1 ≤ R := g.1
  refine ⟨C * (R ^ 2 + m * R + m ^ 4 * R ^ 2) + 1, by positivity, ?_⟩
  intro Z _ P _ b A ℓ hb T₀ z α hz
  have T := T₀.weaken (le_max_left A₀ 1) (le_max_left Cω 0)
  have hn4 := four_le_size hK hb
  have hn := T.size_pos hK hb
  have hs := Real.sqrt_pos.mpr hn
  have hs2 := Real.sq_sqrt hn.le
  have hℓ := T.one_le
  have hs1 : 1 ≤ √((K : ℝ) * b) := Real.one_le_sqrt.mpr (by linarith)
  set s := √((K : ℝ) * b) with hsd
  -- the statement is void when `ℓ⁴` exceeds `√n`
  rcases le_total (ℓ ^ 4) s with hsmall | hbig
  swap
  · have h1 : 0 ≤ A.cover P z ∧ A.cover P z ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have h2 : 0 ≤ 1 - α ∧ 1 - α ≤ 1 := by rw [← hz.2]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
    have h3 : |A.cover P z - (1 - α)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h4 : 1 ≤ ℓ ^ 4 / s := (one_le_div hs).mpr hbig
    refine h3.trans (h4.trans ?_)
    rw [div_le_div_iff_of_pos_right hs]
    refine le_mul_of_one_le_left (by positivity) ?_
    have : 0 ≤ C * (R ^ 2 + m * R + m ^ 4 * R ^ 2) := by positivity
    linarith
  have h := hC (Pt K b) Z P _ _ _ _ A.Vhat A.VhatDel _ (m * ℓ) (T.leaveOneOut hK hb hc hA1)
    ((A.bm_Dhat T.bdd).add (A.bm_Qcenter T.bdd)) (fun i => A.bm_VhatDel T.bdd i)
    (fun i x w => A.VhatDel_update i x w) (T.mse_le_radius hK hb (zero_le_one.trans hA1))
    (fun x hx => T.abs_W_le hK hb hx)
    (fun x hx => T.stable_le_radius hK hb (zero_le_one.trans hA1) (T.tame_subset hx))
    (one_le_mul_of_one_le_of_one_le hm1 hℓ) (T.log_radius_le hK hb hR1 hm1) z α hz
  rw [NormalApprox.card_pt] at h
  refine (show |A.cover P z - (1 - α)| ≤ _ from h).trans ?_
  have e1 : s * (R * ℓ ^ 2 / s) ^ 2 = R ^ 2 * ℓ ^ 4 / s := by field_simp
  have e2 : m * ℓ * (R * ℓ ^ 2 / s) ≤ m * R * ℓ ^ 4 / s := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have h3 : ℓ ^ 3 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
    calc m * ℓ * (R * ℓ ^ 2) = m * R * ℓ ^ 3 := by ring
      _ ≤ _ := by gcongr
  have e3 : (m * ℓ) ^ 4 * (R * ℓ ^ 2 / s) ^ 2 ≤ m ^ 4 * R ^ 2 * ℓ ^ 4 / s := by
    have h3 : (m * ℓ) ^ 4 * (R * ℓ ^ 2 / s) ^ 2 = m ^ 4 * R ^ 2 * ℓ ^ 4 / s * (ℓ ^ 4 / s) := by ring
    rw [h3]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hs).mpr hsmall)
  rw [e1]
  have h5 : 0 ≤ ℓ ^ 4 / s := by positivity
  calc _ ≤ C * (R ^ 2 * ℓ ^ 4 / s + m * R * ℓ ^ 4 / s + m ^ 4 * R ^ 2 * ℓ ^ 4 / s) := by gcongr
    _ = C * (R ^ 2 + m * R + m ^ 4 * R ^ 2) * ℓ ^ 4 / s := by ring
    _ ≤ (C * (R ^ 2 + m * R + m ^ 4 * R ^ 2) + 1) * ℓ ^ 4 / s := by
        rw [add_mul, add_div, one_mul]; linarith

/-- The same statement for the interval `R̂ ± z √(V̂ / n)` itself (`V̂` replaced by `0` when it is
negative): it contains the target `R̄`, the average true risk of the `K` fitted models, with
probability `1 - α + O(ℓ⁴ / √n)`. -/
theorem any_learner_ci (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ)
      (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b → A.DeletionTables P A₀ c₀ Cω ℓ → ∀ z α : ℝ, IsTwoSided z α →
        |(sampleLaw K b P).real {x | A.Rbar P x ∈ A.ci z x} - (1 - α)| ≤ C * ℓ ^ 4 / √((K : ℝ) * b) := by
  obtain ⟨C, hC0, hC⟩ := any_learner_interval.{u} K hK A₀ c₀ Cω hc
  refine ⟨C, hC0, ?_⟩
  intro Z _ P _ b A ℓ hb T z α hz
  rw [← A.cover_eq_ci P (NormalApprox.npos hK hb) z]
  exact hC Z P b A ℓ hb T z α hz

end CVNet
