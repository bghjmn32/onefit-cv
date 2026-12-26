import CVNet.StableTraining.ConvexTraining
import CVNet.StableTraining.TangentInterval
/-! # Bounded learning time: no convexity is needed

If the step sizes of the run sum to at most `H` and the decay factors are at most one, then training
amplifies perturbations by at most `H exp(2 A² ϱ² H)` in total, however many steps the run is divided
into. The losses need not be convex in the readout: networks of fixed width with smooth bounded
activations and trained hidden weights are of this form. -/

open MeasureTheory ProbabilityTheory Finset Module

set_option linter.unusedSectionVars false

namespace CVNet
universe u v w

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- A sum of the operators `X_s† G_s X_s` is bounded by the stacked operator norm of the `X_s`. -/
theorem norm_sum_sandwich_le {ι : Type*} (J : Finset ι) (X : ι → Θ →L[ℝ] E) (G : ι → E →L[ℝ] E) {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hG : ∀ s ∈ J, ‖G s‖ ≤ a) (hX : ∀ v : Θ, ∑ s ∈ J, ‖X s v‖ ^ 2 ≤ R * ‖v‖ ^ 2) :
    ‖∑ s ∈ J, (ContinuousLinearMap.adjoint (X s)) ∘L (G s) ∘L (X s)‖ ≤ a * R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨V, hV⟩ : ∃ V : Θ, V = (∑ s ∈ J, (ContinuousLinearMap.adjoint (X s)) ∘L (G s) ∘L (X s)) v := ⟨_, rfl⟩
  rw [← hV]
  have h1 : ‖V‖ ^ 2 ≤ ∑ s ∈ J, a * (‖X s v‖ * ‖X s V‖) := by
    have h2 : (inner ℝ V V : ℝ) = ∑ s ∈ J, (inner ℝ (G s (X s v)) (X s V) : ℝ) := by
      have h3 : V = ∑ s ∈ J, (ContinuousLinearMap.adjoint (X s)) (G s (X s v)) := by
        rw [hV, _root_.sum_apply]; rfl
      calc (inner ℝ V V : ℝ) = inner ℝ (∑ s ∈ J, (ContinuousLinearMap.adjoint (X s)) (G s (X s v))) V := by rw [← h3]
        _ = _ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun s _ => ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [← real_inner_self_eq_norm_sq, h2]
    refine Finset.sum_le_sum fun s hs => (real_inner_le_norm _ _).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hG s hs) (norm_nonneg _))) (norm_nonneg _)
  rw [← Finset.mul_sum] at h1
  have h3 : ∑ s ∈ J, ‖X s v‖ * ‖X s V‖ ≤ R * ‖v‖ * ‖V‖ := by
    have h4 : (∑ s ∈ J, ‖X s v‖ * ‖X s V‖) ^ 2 ≤ (R * ‖v‖ * ‖V‖) ^ 2 := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      refine (mul_le_mul (hX v) (hX V) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    exact le_of_sq_le_sq h4 (by positivity)
  rcases (norm_nonneg V).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h5 : ‖V‖ * ‖V‖ ≤ a * R * ‖v‖ * ‖V‖ := by
      calc ‖V‖ * ‖V‖ = ‖V‖ ^ 2 := (sq _).symm
        _ ≤ a * (R * ‖v‖ * ‖V‖) := h1.trans (mul_le_mul_of_nonneg_left h3 ha)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h5 h0

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- **Learning time at most `H`**: over `T` steps the step sizes sum to at most `H`, and no step expands the parameters
through the decay factor. -/
structure BoundedTime (T : ℕ) (H : ℝ) : Prop where
  keep_le : ∀ t < T, |S.keep t| ≤ 1
  sum_lr : ∑ t ∈ range T, S.lr t ≤ H

/-- One linearised step expands by at most `exp (2 A² ϱ² lr_t)`. -/
theorem norm_stepLin_le_exp {S : GDSpec Z Θ E K b} {T : ℕ} {A ϱ H : ℝ} (hS : S.PlainGD A) (hT : S.BoundedTime T H)
    (hK : 2 ≤ K) {x : Pt K b → Z} (hx : S.BoundedStack ϱ x) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t < T) :
    ‖S.stepLin x k B t‖ ≤ Real.exp (2 * A ^ 2 * ϱ ^ 2 * S.lr t) := by
  have hη := hS.lr_nonneg t
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hL0 : 0 ≤ ((K : ℝ) - 1) * b := mul_nonneg (by linarith) hb0
  have hR : 0 ≤ ϱ ^ 2 * ((K : ℝ) * b) := by positivity
  have hnL : (((K : ℝ) - 1) * b)⁻¹ * (A ^ 2 * (ϱ ^ 2 * ((K : ℝ) * b))) ≤ 2 * A ^ 2 * ϱ ^ 2 := by
    rcases hL0.eq_or_lt with h0 | h0
    · rw [← h0, inv_zero, zero_mul]; positivity
    · rw [inv_mul_le_iff₀ h0]
      have h1 : (K : ℝ) * b ≤ 2 * (((K : ℝ) - 1) * b) := by nlinarith
      have h2 : 0 ≤ A ^ 2 * ϱ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have h := norm_sum_sandwich_le (trainPts k B) (fun s => S.read (x s))
    (fun s => S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k B t))) (sq_nonneg A) hR
    (fun s _ => by
      rw [norm_smul, Real.norm_eq_abs, sq]
      exact mul_le_mul (hS.wt_le k t s) (hS.norm_fderiv_grad_le _ _) (norm_nonneg _) (hS.nonneg (x s)))
    (fun v => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans (hx v))
  have e : S.stepLin x k B t = S.keep t • ContinuousLinearMap.id ℝ Θ - (S.lr t * (((K : ℝ) - 1) * b)⁻¹) •
      ∑ s ∈ trainPts k B, (ContinuousLinearMap.adjoint (S.read (x s))) ∘L
        (S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k B t))) ∘L (S.read (x s)) := by
    unfold stepLin
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖S.keep t • ContinuousLinearMap.id ℝ Θ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hT.keep_le t ht)).trans ContinuousLinearMap.norm_id_le
  have h2 : 0 ≤ S.lr t * (((K : ℝ) - 1) * b)⁻¹ := mul_nonneg hη (inv_nonneg.2 hL0)
  have h3 : S.lr t * (((K : ℝ) - 1) * b)⁻¹ * (A ^ 2 * (ϱ ^ 2 * ((K : ℝ) * b))) ≤ S.lr t * (2 * A ^ 2 * ϱ ^ 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnL hη
  have h4 := (norm_smul_le (S.lr t * (((K : ℝ) - 1) * b)⁻¹) (∑ s ∈ trainPts k B, (ContinuousLinearMap.adjoint (S.read (x s))) ∘L
        (S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k B t))) ∘L (S.read (x s))))
  rw [Real.norm_of_nonneg h2] at h4
  refine (add_le_add h1 (h4.trans ((mul_le_mul_of_nonneg_left h h2).trans h3))).trans ?_
  have := Real.add_one_le_exp (2 * A ^ 2 * ϱ ^ 2 * S.lr t)
  linarith

/-- Products of linearised steps are bounded by the exponential of the learning time. -/
theorem norm_transition_le_exp {S : GDSpec Z Θ E K b} {T : ℕ} {A ϱ H : ℝ} (hS : S.PlainGD A) (hT : S.BoundedTime T H)
    (hK : 2 ≤ K) {x : Pt K b → Z} (hx : S.BoundedStack ϱ x) (k : Fin K) (B : Finset (Pt K b)) (e : ℕ) :
    ∀ t ≤ T, ‖S.transition x k B e t‖ ≤ Real.exp (2 * A ^ 2 * ϱ ^ 2 * ∑ u ∈ range t, S.lr u) := by
  have hc : 0 ≤ 2 * A ^ 2 * ϱ ^ 2 := by positivity
  have h0 : ∀ t, 0 ≤ 2 * A ^ 2 * ϱ ^ 2 * ∑ u ∈ range t, S.lr u := fun t =>
    mul_nonneg hc (Finset.sum_nonneg fun u _ => hS.lr_nonneg u)
  intro t
  induction t with
  | zero => intro _; exact ContinuousLinearMap.norm_id_le.trans (Real.one_le_exp (h0 0))
  | succ t ih =>
    intro ht
    by_cases h : e ≤ t
    · simp only [transition, h, ite_true]
      rw [Finset.sum_range_succ, mul_add, Real.exp_add, mul_comm (Real.exp _)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_stepLin_le_exp hS hT hK hx k B (by omega)) (ih (by omega)) (norm_nonneg _) (Real.exp_pos _).le)
    · simp only [transition, h, ite_false]
      exact ContinuousLinearMap.norm_id_le.trans (Real.one_le_exp (h0 (t + 1)))

/-- **Training for a bounded learning time has bounded amplification**, whatever the number of steps and without convexity. -/
theorem BoundedTime.boundedAmplification {S : GDSpec Z Θ E K b} {T : ℕ} {A ϱ H : ℝ} (hT : S.BoundedTime T H) (hS : S.PlainGD A)
    (hK : 2 ≤ K) {x : Pt K b → Z} (hx : S.BoundedStack ϱ x) (k : Fin K) :
    S.BoundedAmplification T (max 1 (H * Real.exp (2 * A ^ 2 * ϱ ^ 2 * H))) x k := by
  have hc : 0 ≤ 2 * A ^ 2 * ϱ ^ 2 := by positivity
  have hsum : ∀ t ≤ T, ∑ u ∈ range t, S.lr u ≤ H := fun t ht =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ht) fun u _ _ => hS.lr_nonneg u).trans hT.sum_lr
  refine ⟨fun _ e => S.lr e * Real.exp (2 * A ^ 2 * ϱ ^ 2 * H), fun _ e => mul_nonneg (hS.lr_nonneg e) (Real.exp_pos _).le, ?_, ?_⟩
  · intro B _ t ht e _
    refine mul_le_mul_of_nonneg_left ?_ (hS.lr_nonneg e)
    refine (norm_transition_le_exp hS hT hK hx k B (e + 1) t ht).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (hsum t ht) hc
  · intro t ht
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (hsum t ht) (Real.exp_pos _).le).trans (le_max_right _ _)

/-- **Training for a bounded learning time is stable**: the general hypothesis holds with `Λ = max 1 (H exp(2 A² ϱ² H))`. -/
theorem BoundedTime.stableTraining {S : GDSpec Z Θ E K b} {P : Measure Z} [IsProbabilityMeasure P] {T m : ℕ}
    {A ϱ Cx Cω H : ℝ} (hT : S.BoundedTime T H) (hS : S.PlainGD A) (hK : 2 ≤ K) (hm : finrank ℝ E ≤ m)
    (hr : SubGaussianReading S.read P Cx)
    (hst : (sampleLaw K b P).real {x | ¬ S.BoundedStack ϱ x} ≤ Cω / ((K : ℝ) * b) ^ 8) :
    S.StableTraining P T A ϱ Cx Cω (max 1 (H * Real.exp (2 * A ^ 2 * ϱ ^ 2 * H))) m := by
  refine ⟨hS, hm, hr, le_max_left _ _, (measureReal_mono fun x hx => ?_).trans hst⟩
  intro hstack
  exact hx ⟨hstack, fun k => hT.boundedAmplification hS hK hstack k⟩

end GDSpec

/-- **Coverage for training with a bounded learning time, without convexity, for any number of steps.** The step sizes sum
to at most `H`; the constant depends on `H`, not on the number of steps `T`. The first bound is for the variance estimate that
refits after each deletion, the second for the one read off the stored training runs. -/
theorem bounded_time_interval (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ H : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ), 2 ≤ b →
        S.PlainGD A → S.BoundedTime T H → finrank ℝ E ≤ m → SubGaussianReading S.read P Cx →
        (sampleLaw K b P).real {x | ¬ S.BoundedStack ϱ x} ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P → ∀ z α : ℝ, IsTwoSided z α →
          |(S.toCV T).cover P z - (1 - α)|
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) ∧
            |(sampleLaw K b P).real
                {x | |√((K : ℝ) * b) * ((S.toCV T).Rhat x - (S.toCV T).Rbar P x)| ≤ z * √(S.tangentVhat T x)} - (1 - α)|
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨C₁, hC₁, H₁⟩ := stable_training_interval.{u, v, w} K hK A ϱ Cx Cω c₀ m hc
  obtain ⟨C₂, hC₂, H₂⟩ := stable_training_interval_without_retraining.{u, v, w} K hK A ϱ Cx Cω c₀ m hc
  set Λ := max 1 (H * Real.exp (2 * A ^ 2 * ϱ ^ 2 * H)) with hΛ
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans (le_max_left _ _)
  refine ⟨(C₁ + C₂) * Λ ^ 44, by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T hb hS hT hm hr hst hs2 z α hz
  have hst' := hT.stableTraining hS hK hm hr hst
  have hlog := zero_le_one.trans (one_le_log_size hK hb T).1
  set lg := Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) with hlg
  constructor
  · refine (H₁ Z Θ E P b S T _ hb hst' hs2 z α hz).trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  · refine (H₂ Z Θ E P b S T _ hb hst' hs2 z α hz).trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)

end
end CVNet
