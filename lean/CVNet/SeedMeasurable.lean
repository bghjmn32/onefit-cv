import CVNet.SeedAverage
/-! # Joint measurability of training in the seed and the data

`SeedTraining S₀ S`: a family `S w` of training procedures with the network, the loss and the score of `S₀`, whose initial values, history weights and sample weights are measurable functions of the seed `w`.
Batches drawn at random enter through the sample weights. `SeedTraining.meas`: losses and derivative tables of the whole training run are then jointly measurable in seed, sample and new point.
The trained parameter is a finite composition of maps that are measurable in the observation and continuously differentiable in the parameter. -/

open MeasureTheory Finset

namespace CVNet

section
variable {Ω Z Θ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- A family of training procedures indexed by the seed: network, loss and score are those of `S₀`; initial values, history weights and sample weights are measurable functions of the seed. -/
structure SeedTraining (S₀ : LSpec Z Θ E K b) (S : Ω → LSpec Z Θ E K b) : Prop where
  read : ∀ w, (S w).read = S₀.read
  grad : ∀ w, (S w).grad = S₀.grad
  score : ∀ w, (S w).score = S₀.score
  init : ∀ k, Measurable fun w => (S w).init k
  α : ∀ t τ, Measurable fun w => (S w).α t τ
  β : ∀ t τ, Measurable fun w => (S w).β t τ
  γ : ∀ t τ, Measurable fun w => (S w).γ t τ
  wt : ∀ k t s, Measurable fun w => (S w).wt k t s

namespace LSpec
variable (S : LSpec Z Θ E K b)

theorem measurable_read_uncurry : Measurable fun q : Z × Θ => S.read q.1 q.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (ϑ : Θ) (z : Z) => S.read z ϑ)
    (fun z => (S.read z).continuous) (fun ϑ => S.meas_read ϑ)
  exact h.comp measurable_swap

theorem measurable_adjoint_uncurry : Measurable fun q : Z × E => (ContinuousLinearMap.adjoint (S.read q.1)) q.2 := by
  have hexp : (fun q : Z × E => (ContinuousLinearMap.adjoint (S.read q.1)) q.2) =
      fun q : Z × E => ∑ i, (inner ℝ (S.read q.1 (stdOrthonormalBasis ℝ Θ i)) q.2 : ℝ) • (stdOrthonormalBasis ℝ Θ i) := by
    funext q
    conv_lhs => rw [← (stdOrthonormalBasis ℝ Θ).sum_repr ((ContinuousLinearMap.adjoint (S.read q.1)) q.2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [hexp]
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.smul_const ?_ _
  exact ((S.meas_read _).comp measurable_fst).inner measurable_snd

/-- The gradient of the training loss is jointly measurable in the observation and the parameter. -/
theorem measurable_pgrad (t : ℕ) : Measurable fun q : Z × Θ => S.pgrad t q.1 q.2 := by
  have h0 : Measurable fun q : Z × Θ => (q.1, S.read q.1 q.2) := measurable_fst.prodMk S.measurable_read_uncurry
  have h1 : Measurable fun q : Z × Θ => S.grad t q.1 (S.read q.1 q.2) := (S.meas_grad t).comp h0
  have h2 : Measurable fun q : Z × Θ => (q.1, S.grad t q.1 (S.read q.1 q.2)) := measurable_fst.prodMk h1
  have h3 := S.measurable_adjoint_uncurry.comp h2
  exact h3

theorem differentiable_pgrad {t : ℕ} {z : Z} (hg : Differentiable ℝ (S.grad t z)) : Differentiable ℝ (S.pgrad t z) :=
  (ContinuousLinearMap.adjoint (S.read z)).differentiable.comp (hg.comp (S.read z).differentiable)

/-- The Hessian of the training loss is jointly measurable in the observation, the parameter and the direction. -/
theorem measurable_hess {t : ℕ} (hg : ∀ z, Differentiable ℝ (S.grad t z)) : Measurable fun q : Z × Θ × Θ => S.hess t q.1 q.2.1 q.2.2 :=
  tang_measurable_fderiv_uncurry (S.pgrad t) (S.measurable_pgrad t) fun z => S.differentiable_pgrad (hg z)

theorem measurable_loss_uncurry : Measurable fun q : Z × Θ => S.loss q.1 q.2 := by
  have h0 : Measurable fun q : Z × Θ => (q.1, S.read q.1 q.2) := measurable_fst.prodMk S.measurable_read_uncurry
  have h1 := S.meas_score.comp h0
  exact h1

/-- The directional derivative of the score is jointly measurable in the observation, the parameter and the direction. -/
theorem measurable_inner_gradient (hs : ∀ z, Differentiable ℝ (S.score z)) : Measurable fun q : Z × Θ × Θ => (inner ℝ (gradient (S.loss q.1) q.2.1) q.2.2 : ℝ) := by
  have h := tang_measurable_fderiv_uncurry S.loss S.measurable_loss_uncurry fun z => (hs z).comp (S.read z).differentiable
  have e : (fun q : Z × Θ × Θ => (inner ℝ (gradient (S.loss q.1) q.2.1) q.2.2 : ℝ)) = fun q => fderiv ℝ (S.loss q.1) q.2.1 q.2.2 := funext fun q => by
    unfold gradient
    rw [InnerProductSpace.toDual_symm_apply]
  rw [e]
  exact h

end LSpec

namespace SeedTraining
variable {S₀ : LSpec Z Θ E K b} {S : Ω → LSpec Z Θ E K b} (H : SeedTraining S₀ S)
include H

theorem pgrad_eq (w : Ω) : (S w).pgrad = S₀.pgrad := by
  funext t z θ
  unfold LSpec.pgrad
  rw [H.read w, H.grad w]

theorem hess_eq (w : Ω) : (S w).hess = S₀.hess := by
  funext t z θ ϑ
  unfold LSpec.hess
  rw [H.pgrad_eq w]

theorem loss_eq (w : Ω) : (S w).loss = S₀.loss := by
  funext z θ
  unfold LSpec.loss
  rw [H.read w, H.score w]

/-- The trained parameters are jointly measurable in seed and sample. -/
theorem measurable_theta (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) : Measurable fun q : Ω × (Pt K b → Z) => (S q.1).theta q.2 k B t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero =>
      simp only [LSpec.theta_zero]
      exact (H.init k).comp measurable_fst
    | succ t =>
      simp only [LSpec.theta_succ, H.pgrad_eq]
      have hq : ∀ τ ∈ range (t + 1), Measurable fun q : Ω × (Pt K b → Z) => (S q.1).query q.2 k B τ := fun τ hτ => by
        unfold LSpec.query
        refine Finset.measurable_fun_sum _ fun u hu => ((H.γ τ u).comp measurable_fst).smul (ih u ?_)
        have h1 := mem_range.1 hτ
        have h2 := mem_range.1 hu
        omega
      refine (Finset.measurable_fun_sum _ fun τ hτ => ((H.α t τ).comp measurable_fst).smul (ih τ ?_)).sub
        (Finset.measurable_fun_sum _ fun τ hτ => (((H.β t τ).comp measurable_fst).div_const _).smul (Finset.measurable_fun_sum _ fun s _ => ((H.wt k τ s).comp measurable_fst).smul ?_))
      · have h1 := mem_range.1 hτ
        omega
      · have h1 : Measurable fun q : Ω × (Pt K b → Z) => q.2 s := (measurable_pi_apply s).comp measurable_snd
        have h2 := (S₀.measurable_pgrad τ).comp (h1.prodMk (hq τ hτ))
        exact h2

theorem measurable_query (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) : Measurable fun q : Ω × (Pt K b → Z) => (S q.1).query q.2 k B t := by
  unfold LSpec.query
  exact Finset.measurable_fun_sum _ fun u _ => ((H.γ t u).comp measurable_fst).smul (H.measurable_theta k B u)

/-- The tangents carried along the training run are jointly measurable in seed and sample. -/
theorem measurable_tan (hg : ∀ t z, Differentiable ℝ (S₀.grad t z)) (k : Fin K) (R : Finset (Pt K b)) (j : Pt K b) (t : ℕ) :
    Measurable fun q : Ω × (Pt K b → Z) => (S q.1).tan q.2 k R j t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero =>
      simp only [LSpec.tan_zero]
      exact measurable_const
    | succ t =>
      simp only [LSpec.tan_succ, H.pgrad_eq, H.hess_eq]
      refine (Finset.measurable_fun_sum _ fun τ hτ => ((H.α t τ).comp measurable_fst).smul (ih τ ?_)).sub
        (Finset.measurable_fun_sum _ fun r hr => (((H.β t r).comp measurable_fst).div_const _).smul ((((H.wt k r j).comp measurable_fst).smul ?_).add
          (Finset.measurable_fun_sum _ fun s _ => ((H.wt k r s).comp measurable_fst).smul ?_)))
      · have h1 := mem_range.1 hτ
        omega
      · have h1 : Measurable fun q : Ω × (Pt K b → Z) => q.2 j := (measurable_pi_apply j).comp measurable_snd
        have h2 := (S₀.measurable_pgrad r).comp (h1.prodMk (H.measurable_query k ∅ r))
        exact h2
      · have h1 : Measurable fun q : Ω × (Pt K b → Z) => q.2 s := (measurable_pi_apply s).comp measurable_snd
        have h2 : Measurable fun q : Ω × (Pt K b → Z) => ∑ u ∈ range (r + 1), (S q.1).γ r u • (S q.1).tan q.2 k R j u := by
          refine Finset.measurable_fun_sum _ fun u hu => ((H.γ r u).comp measurable_fst).smul (ih u ?_)
          have h1 := mem_range.1 hr
          have h2 := mem_range.1 hu
          omega
        have h3 := (S₀.measurable_hess (hg r)).comp (h1.prodMk ((H.measurable_query k ∅ r).prodMk h2))
        exact h3

/-- **Training is jointly measurable in the seed and the data.** The training gradient and the score are differentiable in the parameter; initial values, history weights and sample weights are measurable functions of the seed.
Then losses and derivative tables after `T` steps are jointly measurable in seed, sample and new point. -/
theorem meas (hg : ∀ t z, Differentiable ℝ (S₀.grad t z)) (hs : ∀ z, Differentiable ℝ (S₀.score z)) (T : ℕ) :
    SeedMeas (fun w => (S w).toCV T) (fun w => (S w).dfold T) where
  loss k B := by
    show Measurable fun q : (Ω × (Pt K b → Z)) × Z => (S q.1.1).loss q.2 ((S q.1.1).theta q.1.2 k B T)
    simp only [H.loss_eq]
    have h1 : Measurable fun q : (Ω × (Pt K b → Z)) × Z => (S q.1.1).theta q.1.2 k B T := (H.measurable_theta k B T).comp measurable_fst
    have h2 : Measurable fun q : (Ω × (Pt K b → Z)) × Z => (q.2, (S q.1.1).theta q.1.2 k B T) := measurable_snd.prodMk h1
    have h3 := S₀.measurable_loss_uncurry.comp h2
    exact h3
  table a i j := by
    show Measurable fun q : Ω × (Pt K b → Z) => (S q.1).dfold T q.2 a i j
    unfold LSpec.dfold
    split_ifs
    · exact measurable_const
    · simp only [H.loss_eq]
      have h1 : Measurable fun q : Ω × (Pt K b → Z) => q.2 i := (measurable_pi_apply i).comp measurable_snd
      have h2 := (S₀.measurable_inner_gradient hs).comp (h1.prodMk ((H.measurable_theta i.1 ∅ T).prodMk
        (H.measurable_tan hg i.1 (univ.filter fun p : Pt K b => p.1 = j.1 ∧ p.2 ∈ a j.1) j T)))
      exact h2

end SeedTraining
end

end CVNet
