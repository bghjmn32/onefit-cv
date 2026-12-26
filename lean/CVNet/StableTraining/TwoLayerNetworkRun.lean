import CVNet.Nondeg.Adjoint
import CVNet.StableTraining.TangentTable
import CVNet.StableTraining.TwoLayerNetwork
/-! # Two-layer `tanh` networks: the cutoff does not change the run

The gradient with respect to an output weight is at most one, so output weights move by at most the total learning time times
the largest sample weight. Along the whole run they therefore stay in the region where the cutoff is the identity, for every
data set. The network with cutoff and the network itself have the same runs, the same losses and the same tangent passes. -/

open MeasureTheory Finset

namespace CVNet

variable {d m K b : ℕ}

/-- Training settings with learning time at most `H₀`: decay factors in `[-1, 1]`, nonnegative step sizes with sum at most
`H₀`, sample weights at most `W`, initial output weights at most `V₀`. The initial hidden weights are arbitrary. -/
structure TwoSchedule.Bounded (q : TwoSchedule d m K b) (T : ℕ) (V₀ W H₀ : ℝ) : Prop where
  init_le : ∀ k i, |q.init k (.inr i)| ≤ V₀
  keep_le : ∀ t < T, |q.keep t| ≤ 1
  lr_nonneg : ∀ t, 0 ≤ q.lr t
  sum_lr : ∑ t ∈ range T, q.lr t ≤ H₀
  wt_le : ∀ k t s, |q.wt k t s| ≤ W

section forms
variable (c : ℝ → ℝ) (hc : Continuous c) (q : TwoSchedule d m K b) (cost : ℝ) (x : Pt K b → Smp d) (k : Fin K)

theorem twoLayer_gsum (B : Finset (Pt K b)) (t : ℕ) (θ : TwoPar d m) : (twoLayer c hc q cost).gsum x k B t θ
    = (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k B, q.wt k t s •
      (ContinuousLinearMap.adjoint (twoRead d m (x s).1)) (twoGrad c (x s).2 (twoRead d m (x s).1 θ)) := rfl

theorem twoLayer_run_zero (B : Finset (Pt K b)) : (twoLayer c hc q cost).run x k B 0 = (q.init k, 0) := rfl

theorem twoLayer_tan_zero (G : Finset (Pt K b)) (j : Pt K b) : (twoLayer c hc q cost).tan 1 x k G j 0 = (0, 0) := rfl

theorem twoLayer_run_succ (B : Finset (Pt K b)) (t : ℕ) : (twoLayer c hc q cost).run x k B (t + 1)
    = (q.keep t • ((twoLayer c hc q cost).run x k B t).1
        - q.lr t • ((0 : ℝ) • ((twoLayer c hc q cost).run x k B t).2 + (twoLayer c hc q cost).gsum x k B t ((twoLayer c hc q cost).run x k B t).1)
        - (0 : ℝ) • (twoLayer c hc q cost).gsum x k B t ((twoLayer c hc q cost).run x k B t).1,
        (0 : ℝ) • ((twoLayer c hc q cost).run x k B t).2 + (twoLayer c hc q cost).gsum x k B t ((twoLayer c hc q cost).run x k B t).1) := rfl

theorem twoLayer_par_succ (B : Finset (Pt K b)) (t : ℕ) : (twoLayer c hc q cost).par x k B (t + 1)
    = q.keep t • (twoLayer c hc q cost).par x k B t
      - q.lr t • (twoLayer c hc q cost).gsum x k B t ((twoLayer c hc q cost).par x k B t) := by
  unfold GDSpec.par
  rw [twoLayer_run_succ, zero_smul, zero_smul, zero_add, sub_zero]

theorem twoLayer_force (t : ℕ) (j : Pt K b) : (twoLayer c hc q cost).force x k t j = (((K : ℝ) - 1) * b)⁻¹ • q.wt k t j •
    (ContinuousLinearMap.adjoint (twoRead d m (x j).1)) (twoGrad c (x j).2 (twoRead d m (x j).1 ((twoLayer c hc q cost).par x k ∅ t))) := rfl

theorem twoLayer_curv (G : Finset (Pt K b)) (t : ℕ) (ϑ : TwoPar d m) : (twoLayer c hc q cost).curv x k G t ϑ
    = (((K : ℝ) - 1) * b)⁻¹ • ∑ s ∈ GDSpec.trainPts k G, q.wt k t s • (ContinuousLinearMap.adjoint (twoRead d m (x s).1))
      (fderiv ℝ (twoGrad c (x s).2) (twoRead d m (x s).1 ((twoLayer c hc q cost).par x k ∅ t)) (twoRead d m (x s).1 ϑ)) := rfl

theorem twoLayer_tan_succ (G : Finset (Pt K b)) (j : Pt K b) (t : ℕ) : (twoLayer c hc q cost).tan 1 x k G j (t + 1)
    = (q.keep t • ((twoLayer c hc q cost).tan 1 x k G j t).1 - q.lr t • ((0 : ℝ) • ((twoLayer c hc q cost).tan 1 x k G j t).2
        + ((1 : ℝ) • (twoLayer c hc q cost).curv x k G t ((twoLayer c hc q cost).tan 1 x k G j t).1 + (twoLayer c hc q cost).force x k t j))
      - (0 : ℝ) • ((1 : ℝ) • (twoLayer c hc q cost).curv x k G t ((twoLayer c hc q cost).tan 1 x k G j t).1 + (twoLayer c hc q cost).force x k t j),
      (0 : ℝ) • ((twoLayer c hc q cost).tan 1 x k G j t).2
        + ((1 : ℝ) • (twoLayer c hc q cost).curv x k G t ((twoLayer c hc q cost).tan 1 x k G j t).1 + (twoLayer c hc q cost).force x k t j)) := rfl

theorem twoLayer_phi (T : ℕ) (B : Finset (Pt K b)) (ζ : Smp d) : ((twoLayer c hc q cost).toCV T).φ x k B ζ
    = costBrier cost ζ.2 (twoOut c (twoRead d m ζ.1 ((twoLayer c hc q cost).par x k B T))) := rfl

end forms

/-- A `K`-fold procedure is determined by its losses. -/
theorem CVArray.eq_of_phi {Z : Type*} [MeasurableSpace Z] {A A' : CVArray Z K b} (h : ∀ x k B ζ, A.φ x k B ζ = A'.φ x k B ζ) : A = A' := by
  obtain ⟨φ, r, mφ⟩ := A
  obtain ⟨φ', r', mφ'⟩ := A'
  have h1 : φ = φ' := by funext x k B ζ; exact h x k B ζ
  subst h1
  rfl

section
variable {c : ℝ → ℝ} (hc : Continuous c) {q : TwoSchedule d m K b} {cost : ℝ} {T : ℕ} {V₀ W H₀ : ℝ}

/-- An output weight of the batch gradient is at most the largest sample weight. -/
theorem abs_gsum_inr_le (hW : ∀ k t s, |q.wt k t s| ≤ W) (hW0 : 0 ≤ W) (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ)
    (θ : TwoPar d m) (i : Fin m) : |(twoLayer c hc q cost).gsum x k B t θ (.inr i)| ≤ W := by
  have hK : 1 ≤ K := by have := k.isLt; omega
  have hL : 0 ≤ ((K : ℝ) - 1) * b := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact mul_nonneg (by linarith) (Nat.cast_nonneg b)
  have e : (twoLayer c hc q cost).gsum x k B t θ (.inr i)
      = (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k B, q.wt k t s * twoGrad c (x s).2 (twoRead d m (x s).1 θ) (.inr i) := by
    rw [twoLayer_gsum, PiLp.smul_apply, smul_eq_mul]
    have h1 : ∀ (F : Pt K b → TwoPar d m) (J : Finset (Pt K b)), (∑ s ∈ J, F s) (.inr i) = ∑ s ∈ J, F s (.inr i) := by
      intro F J
      exact map_sum (EuclideanSpace.proj (Sum.inr i) : TwoPar d m →L[ℝ] ℝ) F J
    rw [h1]
    refine congrArg (fun r : ℝ => (((K : ℝ) - 1) * b)⁻¹ * r) (Finset.sum_congr rfl fun s _ => ?_)
    rw [PiLp.smul_apply, smul_eq_mul, adjoint_twoRead_inr]
  rw [e, abs_mul, abs_of_nonneg (inv_nonneg.2 hL)]
  have h2 : |∑ s ∈ GDSpec.trainPts k B, q.wt k t s * twoGrad c (x s).2 (twoRead d m (x s).1 θ) (.inr i)| ≤ ((K : ℝ) - 1) * b * W := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => W) fun s _ => ?_).trans ?_)
    · rw [abs_mul]
      calc _ ≤ W * 1 := mul_le_mul (hW k t s) (abs_twoGrad_inr_le _ _ _ _) (abs_nonneg _) hW0
        _ = W := mul_one W
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (nd_card_trainPts_le k B) hW0
  refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hL)).trans ?_
  rcases hL.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using hW0
  · rw [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]

/-- **Output weights stay bounded along every run**, by `V₀ + W ∑ lr`. -/
theorem abs_par_inr_le (hq : q.Bounded T V₀ W H₀) (hW0 : 0 ≤ W) (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) (i : Fin m) :
    ∀ t ≤ T, |(twoLayer c hc q cost).par x k B t (.inr i)| ≤ V₀ + W * ∑ u ∈ range t, q.lr u := by
  intro t
  induction t with
  | zero =>
    intro _
    have h : (twoLayer c hc q cost).par x k B 0 = q.init k := by unfold GDSpec.par; rw [twoLayer_run_zero]
    rw [h]; simpa using hq.init_le k i
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := abs_gsum_inr_le hc hq.wt_le hW0 x k B t ((twoLayer c hc q cost).par x k B t) i (cost := cost)
    have e : (twoLayer c hc q cost).par x k B (t + 1) (.inr i) = q.keep t * (twoLayer c hc q cost).par x k B t (.inr i)
        - q.lr t * (twoLayer c hc q cost).gsum x k B t ((twoLayer c hc q cost).par x k B t) (.inr i) := by
      rw [twoLayer_par_succ, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [e, Finset.sum_range_succ, mul_add, ← add_assoc]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hq.keep_le t (by omega))).trans h1
    · rw [abs_mul, abs_of_nonneg (hq.lr_nonneg t), mul_comm W]
      exact mul_le_mul_of_nonneg_left h2 (hq.lr_nonneg t)

/-- The bound in terms of the learning time. -/
theorem abs_par_inr_le' (hq : q.Bounded T V₀ W H₀) (hW0 : 0 ≤ W) (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) (i : Fin m)
    {t : ℕ} (ht : t ≤ T) : |(twoLayer c hc q cost).par x k B t (.inr i)| ≤ V₀ + W * H₀ := by
  refine (abs_par_inr_le hc hq hW0 x k B i t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hW0))
  refine le_trans ?_ hq.sum_lr
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) fun u _ _ => hq.lr_nonneg u

end

section cutoff
variable {c : ℝ → ℝ} (hc : Continuous c) {q : TwoSchedule d m K b} {cost : ℝ} {T : ℕ} {V₀ W H₀ V : ℝ}
  (hq : q.Bounded T V₀ W H₀) (hW0 : 0 ≤ W) (hV : V₀ + W * H₀ < V) (hcV : ∀ t, |t| < V → c t = t)

/-- Near a readout with output weights in the region where the cutoff is the identity, functions of the readout that depend on the
cutoff through these values agree with those of the network. -/
theorem eventually_outer_lt {e : TwoRd m} (he : ∀ i, |e (.inr i)| < V) : ∀ᶠ e' in nhds e, ∀ i, |e' (.inr i)| < V := by
  refine Filter.eventually_all.2 fun i => ?_
  have h : Continuous fun e' : TwoRd m => |e' (.inr i)| := (EuclideanSpace.proj (Sum.inr i) : TwoRd m →L[ℝ] ℝ).continuous.abs
  exact h.continuousAt.eventually_lt continuousAt_const (he i)

include hq hW0 hV in
theorem par_lt (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t ≤ T) (s : Pt K b) (i : Fin m) :
    |twoRead d m (x s).1 ((twoLayer c hc q cost).par x k B t) (.inr i)| < V :=
  (abs_par_inr_le' hc hq hW0 x k B i ht).trans_lt hV

include hcV

theorem fderiv_twoGrad_eq {e : TwoRd m} (he : ∀ i, |e (.inr i)| < V) (y : Bool) :
    fderiv ℝ (twoGrad c y) e = fderiv ℝ (twoGrad id y) e :=
  Filter.EventuallyEq.fderiv_eq ((eventually_outer_lt he).mono fun _ h => twoGrad_congr (fun i => hcV _ (h i)) y)

theorem fderiv_twoScore_eq {e : TwoRd m} (he : ∀ i, |e (.inr i)| < V) (y : Bool) :
    fderiv ℝ (fun e : TwoRd m => costBrier cost y (twoOut c e)) e = fderiv ℝ (fun e : TwoRd m => costBrier cost y (twoOut id e)) e :=
  Filter.EventuallyEq.fderiv_eq ((eventually_outer_lt he).mono fun _ h => by
    show costBrier cost y (twoOut c _) = _
    rw [twoOut_congr (fun i => hcV _ (h i))])

include hq hW0 hV

/-- **The runs with and without cutoff coincide**, for every data set. -/
theorem run_cutoff_eq (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) :
    ∀ t ≤ T, (twoLayer id continuous_id q cost).run x k B t = (twoLayer c hc q cost).run x k B t := by
  intro t
  induction t with
  | zero => intro _; rw [twoLayer_run_zero, twoLayer_run_zero]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 : (twoLayer id continuous_id q cost).gsum x k B t ((twoLayer c hc q cost).run x k B t).1
        = (twoLayer c hc q cost).gsum x k B t ((twoLayer c hc q cost).run x k B t).1 := by
      rw [twoLayer_gsum, twoLayer_gsum]
      refine congrArg (fun v : TwoPar d m => (((K : ℝ) - 1) * b)⁻¹ • v) (Finset.sum_congr rfl fun s _ => ?_)
      have h3 : ∀ i, c (twoRead d m (x s).1 ((twoLayer c hc q cost).run x k B t).1 (.inr i))
          = twoRead d m (x s).1 ((twoLayer c hc q cost).run x k B t).1 (.inr i) :=
        fun i => hcV _ (par_lt hc hq hW0 hV x k B (by omega) s i)
      rw [twoGrad_congr h3]
    rw [twoLayer_run_succ, twoLayer_run_succ, h1, h2]

theorem par_cutoff_eq (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) {t : ℕ} (ht : t ≤ T) :
    (twoLayer id continuous_id q cost).par x k B t = (twoLayer c hc q cost).par x k B t := by
  unfold GDSpec.par; rw [run_cutoff_eq hc hq hW0 hV hcV x k B t ht]

/-- The `K`-fold procedures with and without cutoff are the same. -/
theorem toCV_cutoff_eq (hT : ∀ (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) (i : Fin m),
      |(twoLayer c hc q cost).par x k B T (.inr i)| < V) :
    (twoLayer id continuous_id q cost).toCV T = (twoLayer c hc q cost).toCV T := by
  refine CVArray.eq_of_phi fun x k B ζ => ?_
  rw [twoLayer_phi, twoLayer_phi, par_cutoff_eq hc hq hW0 hV hcV x k B le_rfl, twoOut_congr (c := c) fun i => hcV _ (hT x k B i)]

/-- The tangent passes with and without cutoff coincide. -/
theorem tan_cutoff_eq (x : Pt K b → Smp d) (k : Fin K) (G : Finset (Pt K b)) (j : Pt K b) :
    ∀ t ≤ T, (twoLayer id continuous_id q cost).tan 1 x k G j t = (twoLayer c hc q cost).tan 1 x k G j t := by
  intro t
  induction t with
  | zero => intro _; rw [twoLayer_tan_zero, twoLayer_tan_zero]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have hp := par_cutoff_eq hc hq hW0 hV hcV x k ∅ (t := t) (by omega) (cost := cost)
    have h2 : (twoLayer id continuous_id q cost).force x k t j = (twoLayer c hc q cost).force x k t j := by
      rw [twoLayer_force, twoLayer_force, hp, twoGrad_congr (c := c) (fun i => hcV _ (par_lt hc hq hW0 hV x k ∅ (by omega) j i))]
    have h4 : ∀ ϑ, (twoLayer id continuous_id q cost).curv x k G t ϑ = (twoLayer c hc q cost).curv x k G t ϑ := by
      intro ϑ
      rw [twoLayer_curv, twoLayer_curv, hp]
      refine congrArg (fun v : TwoPar d m => (((K : ℝ) - 1) * b)⁻¹ • v) (Finset.sum_congr rfl fun s _ => ?_)
      rw [fderiv_twoGrad_eq (c := c) hcV (fun i => par_lt hc hq hW0 hV x k ∅ (by omega) s i)]
    rw [twoLayer_tan_succ, twoLayer_tan_succ, h1, h2, h4]

/-- **The deletion tables read off the stored runs coincide**, with and without cutoff. -/
theorem tangentTable_cutoff_eq (hT : ∀ (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) (i : Fin m),
      |(twoLayer c hc q cost).par x k B T (.inr i)| < V) (x : Pt K b → Smp d) :
    (twoLayer id continuous_id q cost).tangentTable T x = (twoLayer c hc q cost).tangentTable T x := by
  funext i j
  have h : ∀ (c : ℝ → ℝ) (hc : Continuous c), (twoLayer c hc q cost).tangentTable T x i j = if i.1 = j.1 then 0 else
      fderiv ℝ (fun e : TwoRd m => costBrier cost (x i).2 (twoOut c e)) (twoRead d m (x i).1 ((twoLayer c hc q cost).par x i.1 ∅ T))
        (twoRead d m (x i).1 ((twoLayer c hc q cost).tan 1 x i.1 {j} j T).1) := fun _ _ => rfl
  rw [h, h, par_cutoff_eq hc hq hW0 hV hcV x i.1 ∅ le_rfl, tan_cutoff_eq hc hq hW0 hV hcV x i.1 {j} j T le_rfl,
    fderiv_twoScore_eq (c := c) hcV (fun l => hT x i.1 ∅ l)]

end cutoff

end CVNet
