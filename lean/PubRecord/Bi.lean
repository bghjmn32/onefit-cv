import PubRecord.DblHyp
/-! # Two different training rules on two independent samples -/
open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace PubRecord
open CVNet

section
variable {Z Z' Θ E Θ' E' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Θ'] [InnerProductSpace ℝ Θ'] [FiniteDimensional ℝ Θ'] [MeasurableSpace Θ'] [BorelSpace Θ']
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {K b : ℕ}

/-- The two rules share step sizes, momentum, decay and batch weights (networks, dimensions,
gradients, scores and initial values may differ). -/
structure SameOpt (S : GDSpec Z Θ E K b) (S' : GDSpec Z' Θ' E' K b) : Prop where
  keep : S'.keep = S.keep
  mom : S'.mom = S.mom
  lr : S'.lr = S.lr
  ext : S'.ext = S.ext
  wt : S'.wt = S.wt

/-- Runs one rule on each of two blocks; the evaluation loss is `c·ℓ(z₁) + d·ℓ'(z₂)`. -/
noncomputable def bi (S : GDSpec Z Θ E K b) (S' : GDSpec Z' Θ' E' K b) (c d : ℝ) :
    GDSpec (Z × Z') (WithLp 2 (Θ × Θ')) (WithLp 2 (E × E')) K b where
  read z := Two.map (S.read z.1) (S'.read z.2)
  grad z e := WithLp.toLp 2 (S.grad z.1 e.fst, S'.grad z.2 e.snd)
  score z e := c * S.score z.1 e.fst + d * S'.score z.2 e.snd
  init k := WithLp.toLp 2 (S.init k, S'.init k)
  keep := S.keep
  mom := S.mom
  lr := S.lr
  ext := S.ext
  wt := S.wt
  meas_read ϑ := (WithLp.measurable_toLp 2 _).comp
    (((S.meas_read ϑ.fst).comp measurable_fst).prodMk ((S'.meas_read ϑ.snd).comp measurable_snd))
  meas_grad := by
    have h1 : Measurable fun q : (Z × Z') × WithLp 2 (E × E') => S.grad q.1.1 (Two.fstL E E' q.2) :=
      S.meas_grad.comp ((measurable_fst.comp measurable_fst).prodMk ((Two.fstL E E').continuous.measurable.comp measurable_snd))
    have h2 : Measurable fun q : (Z × Z') × WithLp 2 (E × E') => S'.grad q.1.2 (Two.sndL E E' q.2) :=
      S'.meas_grad.comp ((measurable_snd.comp measurable_fst).prodMk ((Two.sndL E E').continuous.measurable.comp measurable_snd))
    exact (WithLp.measurable_toLp 2 _).comp (h1.prodMk h2)
  meas_score := by
    have h1 : Measurable fun q : (Z × Z') × WithLp 2 (E × E') => S.score q.1.1 (Two.fstL E E' q.2) :=
      S.meas_score.comp ((measurable_fst.comp measurable_fst).prodMk ((Two.fstL E E').continuous.measurable.comp measurable_snd))
    have h2 : Measurable fun q : (Z × Z') × WithLp 2 (E × E') => S'.score q.1.2 (Two.sndL E E' q.2) :=
      S'.meas_score.comp ((measurable_snd.comp measurable_fst).prodMk ((Two.sndL E E').continuous.measurable.comp measurable_snd))
    exact (h1.const_mul c).add (h2.const_mul d)

variable {S : GDSpec Z Θ E K b} {S' : GDSpec Z' Θ' E' K b} (hO : SameOpt S S') (c d : ℝ)
include hO

theorem bi_gsum (x : Pt K b → Z × Z') (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) (θ : WithLp 2 (Θ × Θ')) :
    (bi S S' c d).gsum x k B t θ
      = WithLp.toLp 2 (S.gsum (fun p => (x p).1) k B t θ.fst, S'.gsum (fun p => (x p).2) k B t θ.snd) := by
  have h1 : ∀ s : Pt K b, (bi S S' c d).wt k t s • (ContinuousLinearMap.adjoint ((bi S S' c d).read (x s)))
        ((bi S S' c d).grad (x s) ((bi S S' c d).read (x s) θ))
      = WithLp.toLp 2 (S.wt k t s • (ContinuousLinearMap.adjoint (S.read (x s).1)) (S.grad (x s).1 (S.read (x s).1 θ.fst)),
          S'.wt k t s • (ContinuousLinearMap.adjoint (S'.read (x s).2)) (S'.grad (x s).2 (S'.read (x s).2 θ.snd))) := by
    intro s
    show S.wt k t s • (ContinuousLinearMap.adjoint (Two.map (S.read (x s).1) (S'.read (x s).2))) _ = _
    rw [Two.adjoint_map, hO.wt]
    rfl
  unfold GDSpec.gsum
  simp only [h1]
  refine Two.ext' ?_ ?_
  · show (((K : ℝ) - 1) * b)⁻¹ • (∑ s ∈ GDSpec.trainPts k B, _ : WithLp 2 (Θ × Θ')).fst = _
    rw [Two.fst_sum]; rfl
  · show (((K : ℝ) - 1) * b)⁻¹ • (∑ s ∈ GDSpec.trainPts k B, _ : WithLp 2 (Θ × Θ')).snd = _
    rw [Two.snd_sum]; rfl

theorem bi_run (x : Pt K b → Z × Z') (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (bi S S' c d).run x k B t
      = (WithLp.toLp 2 ((S.run (fun p => (x p).1) k B t).1, (S'.run (fun p => (x p).2) k B t).1),
          WithLp.toLp 2 ((S.run (fun p => (x p).1) k B t).2, (S'.run (fun p => (x p).2) k B t).2)) := by
  induction t with
  | zero => exact Prod.ext rfl (Two.ext' rfl rfl)
  | succ t ih =>
    simp only [GDSpec.run]
    rw [ih, bi_gsum hO, hO.keep, hO.mom, hO.lr, hO.ext]
    exact Prod.ext (Two.ext' rfl rfl) (Two.ext' rfl rfl)

theorem bi_par (x : Pt K b → Z × Z') (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (bi S S' c d).par x k B t = WithLp.toLp 2 (S.par (fun p => (x p).1) k B t, S'.par (fun p => (x p).2) k B t) := by
  unfold GDSpec.par
  rw [bi_run hO]

theorem bi_phi (T : ℕ) (x : Pt K b → Z × Z') (k : Fin K) (B : Finset (Pt K b)) (ζ : Z × Z') :
    (bi S S' c d).phi T x k B ζ = c * S.phi T (fun p => (x p).1) k B ζ.1 + d * S'.phi T (fun p => (x p).2) k B ζ.2 := by
  unfold GDSpec.phi
  rw [bi_par hO]
  rfl

end
end PubRecord
