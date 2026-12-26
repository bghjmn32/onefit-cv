import CVNet.StableTraining.DecayEnvelope
import CVNet.StableTraining.StableTrainingInterval
/-! # Convex losses with weight decay: the amplification is bounded automatically

If the training losses are convex in the readout, the sample weights are nonnegative, the parameters
decay by the factor `1 - lr_t λ`, and the step sizes resolve the curvature, then training amplifies
perturbations by at most `max 1 (1 / λ)` in total, for every number of steps. Fitting a linear head on
frozen features with a ridge penalty is of this form. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet
universe u v w

section
variable {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- **Convex training with weight decay `lam`**: gradient descent on
`L⁻¹ ∑_s wt_s ℓ_s(X_s θ) + (lam / 2) ‖θ‖²` with losses `ℓ_s` convex in the readout (the derivative of the
training gradient is symmetric and positive semidefinite), nonnegative sample weights, and step sizes
at most `1 / (lam + 2 A² ϱ²)`. -/
structure ConvexDecay (T : ℕ) (A ϱ lam : ℝ) : Prop where
  lam_pos : 0 < lam
  keep_eq : ∀ t < T, S.keep t = 1 - S.lr t * lam
  wt_nonneg : ∀ k t s, 0 ≤ S.wt k t s
  symm : ∀ z e u v, (inner ℝ (fderiv ℝ (S.grad z) e u) v : ℝ) = inner ℝ u (fderiv ℝ (S.grad z) e v)
  psd : ∀ z e u, 0 ≤ (inner ℝ (fderiv ℝ (S.grad z) e u) u : ℝ)
  step : ∀ t < T, S.lr t * (lam + 2 * A ^ 2 * ϱ ^ 2) ≤ 1

theorem PlainGD.norm_fderiv_grad_le {S : GDSpec Z Θ E K b} {A : ℝ} (h : S.PlainGD A) (z : Z) (e : E) :
    ‖fderiv ℝ (S.grad z) e‖ ≤ A := by
  have := h.grad_le z e 1 (by norm_num)
  rwa [norm_iteratedFDeriv_one] at this

theorem PlainGD.nonneg {S : GDSpec Z Θ E K b} {A : ℝ} (h : S.PlainGD A) (z : Z) : 0 ≤ A :=
  (norm_nonneg _).trans (h.norm_fderiv_grad_le z 0)

/-- One linearised step contracts by the decay factor. -/
theorem norm_stepLin_le {S : GDSpec Z Θ E K b} {T : ℕ} {A ϱ lam : ℝ} (hS : S.PlainGD A) (hc : S.ConvexDecay T A ϱ lam)
    (hK : 2 ≤ K) {x : Pt K b → Z} (hx : S.BoundedStack ϱ x) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t < T) :
    ‖S.stepLin x k B t‖ ≤ 1 - S.lr t * lam := by
  have hη := hS.lr_nonneg t
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hL0 : 0 ≤ ((K : ℝ) - 1) * b := mul_nonneg (by linarith) hb0
  have hR : 0 ≤ ϱ ^ 2 * ((K : ℝ) * b) := by positivity
  -- `n / L ≤ 2`
  have hnL : (((K : ℝ) - 1) * b)⁻¹ * (A ^ 2 * (ϱ ^ 2 * ((K : ℝ) * b))) ≤ 2 * A ^ 2 * ϱ ^ 2 := by
    rcases hL0.eq_or_lt with h0 | h0
    · rw [← h0, inv_zero, zero_mul]; positivity
    · rw [inv_mul_le_iff₀ h0]
      have h1 : (K : ℝ) * b ≤ 2 * (((K : ℝ) - 1) * b) := by nlinarith
      have h2 : 0 ≤ A ^ 2 * ϱ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hstep : S.lr t * (lam + (((K : ℝ) - 1) * b)⁻¹ * (A ^ 2 * (ϱ ^ 2 * ((K : ℝ) * b)))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) hη).trans (hc.step t ht)
  have h := norm_decay_step_le (trainPts k B) (fun s => S.read (x s))
    (fun s => S.wt k t s • fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k B t))) (A := A ^ 2) (R := ϱ ^ 2 * ((K : ℝ) * b))
    (lam := lam) (η := S.lr t) (c := (((K : ℝ) - 1) * b)⁻¹) (sq_nonneg A) hη (inv_nonneg.2 hL0) hR
    (fun s _ u v => by
      simp only [smul_apply, real_inner_smul_left, real_inner_smul_right, hc.symm])
    (fun s _ u => by
      simp only [smul_apply, real_inner_smul_left]
      exact mul_nonneg (hc.wt_nonneg k t s) (hc.psd _ _ u))
    (fun s _ u => by
      have hA := hS.nonneg (x s)
      have h1 : (inner ℝ (fderiv ℝ (S.grad (x s)) (S.read (x s) (S.par x k B t)) u) u : ℝ) ≤ A * ‖u‖ ^ 2 := by
        refine (real_inner_le_norm _ _).trans ?_
        rw [sq, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hS.norm_fderiv_grad_le _ _) (norm_nonneg _))
      have h2 : S.wt k t s ≤ A := (le_abs_self _).trans (hS.wt_le k t s)
      simp only [smul_apply, real_inner_smul_left]
      calc _ ≤ A * (A * ‖u‖ ^ 2) := mul_le_mul h2 h1 (hc.psd _ _ u) hA
        _ = _ := by ring)
    (fun v => by
      refine le_trans ?_ (hx v)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
    hstep
  refine le_trans (le_of_eq ?_) h
  unfold stepLin
  rw [hc.keep_eq t ht]
  congr 3
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

/-- Products of linearised steps decay. -/
theorem norm_transition_le {S : GDSpec Z Θ E K b} {T : ℕ} {A ϱ lam : ℝ} (hS : S.PlainGD A) (hc : S.ConvexDecay T A ϱ lam)
    (hK : 2 ≤ K) {x : Pt K b → Z} (hx : S.BoundedStack ϱ x) (k : Fin K) (B : Finset (Pt K b)) (e : ℕ) :
    ∀ t ≤ T, ‖S.transition x k B e t‖ ≤ ∏ u ∈ Finset.Ico e t, (1 - S.lr u * lam) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [transition, Nat.zero_le, Finset.Ico_eq_empty_of_le, Finset.prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | succ t ih =>
    intro ht
    by_cases h : e ≤ t
    · simp only [transition, h, ite_true]
      rw [Finset.prod_Ico_succ_top h, mul_comm]
      have h1 := norm_stepLin_le hS hc hK hx k B (t := t) (by omega)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul h1 (ih (by omega)) (norm_nonneg _) ((norm_nonneg _).trans h1)
    · simp only [transition, h, ite_false]
      rw [Finset.Ico_eq_empty_of_le (by omega), Finset.prod_empty]
      exact ContinuousLinearMap.norm_id_le

/-- **Convex training with weight decay has bounded amplification**, `Λ = max 1 (1 / lam)`, whatever the
number of steps. -/
theorem ConvexDecay.boundedAmplification {S : GDSpec Z Θ E K b} {T : ℕ} {A ϱ lam : ℝ} (hc : S.ConvexDecay T A ϱ lam)
    (hS : S.PlainGD A) (hK : 2 ≤ K) {x : Pt K b → Z} (hx : S.BoundedStack ϱ x) (k : Fin K) :
    S.BoundedAmplification T (max 1 (1 / lam)) x k := by
  have hlam := hc.lam_pos
  have h1 : ∀ u < T, S.lr u * lam ≤ 1 := by
    intro u hu
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hS.lr_nonneg u)) (hc.step u hu)
    have : 0 ≤ 2 * A ^ 2 * ϱ ^ 2 := by positivity
    linarith
  classical
  refine ⟨fun t e => if e < t ∧ t ≤ T then decayWeight S.lr lam t e else 0, fun t e => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact decayWeight_nonneg (fun u _ => hS.lr_nonneg u) h1 h.2 h.1
    · exact le_rfl
  · intro B _ t ht e he
    simp only [he, ht, and_self, ite_true]
    exact mul_le_mul_of_nonneg_left (norm_transition_le hS hc hK hx k B (e + 1) t ht) (hS.lr_nonneg e)
  · intro t ht
    refine le_trans (le_of_eq ?_) ((sum_decayWeight_le hlam h1 t ht).trans (le_max_right _ _))
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [Finset.mem_range.1 he, ht, and_self, ite_true]

/-- **A convex head trained with weight decay is stable for any number of steps**: the general hypothesis holds with
`Λ = max 1 (1 / lam)` as soon as the readings are sub-Gaussian and the data matrix is bounded. -/
theorem ConvexDecay.stableTraining {S : GDSpec Z Θ E K b} {P : Measure Z} [IsProbabilityMeasure P] {T m : ℕ}
    {A ϱ Cx Cω lam : ℝ} (hc : S.ConvexDecay T A ϱ lam) (hS : S.PlainGD A) (hK : 2 ≤ K) (hm : finrank ℝ E ≤ m)
    (hr : SubGaussianReading S.read P Cx)
    (hst : (sampleLaw K b P).real {x | ¬ S.BoundedStack ϱ x} ≤ Cω / ((K : ℝ) * b) ^ 8) :
    S.StableTraining P T A ϱ Cx Cω (max 1 (1 / lam)) m := by
  refine ⟨hS, hm, hr, le_max_left _ _, (measureReal_mono fun x hx => ?_).trans hst⟩
  intro hstack
  exact hx ⟨hstack, fun k => hc.boundedAmplification hS hK hstack k⟩

end GDSpec

/-- **Coverage for a convex head trained by gradient descent with weight decay, any number of steps.**
On sub-Gaussian readings with a bounded data matrix, the coverage error of the interval is at
most `C max(1, 1/lam)⁴⁴ (log (e n (T + 1)))¹² / √n`, for every number of steps `T`, every schedule of step
sizes below `1 / (lam + 2 A² ϱ²)`, every batch schedule with weights in `[0, A]` and every initial
value. -/
theorem ridge_head_interval (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (lam : ℝ), 2 ≤ b →
        S.PlainGD A → S.ConvexDecay T A ϱ lam → finrank ℝ E ≤ m → SubGaussianReading S.read P Cx →
        (sampleLaw K b P).real {x | ¬ S.BoundedStack ϱ x} ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P → ∀ z α : ℝ, IsTwoSided z α →
          |(S.toCV T).cover P z - (1 - α)|
            ≤ C * max 1 (1 / lam) ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨C, hC, H⟩ := stable_training_interval.{u, v, w} K hK A ϱ Cx Cω c₀ m hc
  refine ⟨C, hC, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T lam hb hS hcd hm hr hst hs2 z α hz
  exact H Z Θ E P b S T _ hb (hcd.stableTraining hS hK hm hr hst) hs2 z α hz

end
end CVNet
