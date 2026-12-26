import CVNet.Compare.Corollaries
/-! # One training rule on two independent samples -/
open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace PubRecord
open CVNet

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {K b : ℕ}

/-- Runs `S` on each of two blocks; the evaluation loss is `c·ℓ(z₁) + d·ℓ(z₂)`. -/
noncomputable def dbl (S : GDSpec Z Θ E K b) (c d : ℝ) : GDSpec (Z × Z) (WithLp 2 (Θ × Θ)) (WithLp 2 (E × E)) K b where
  read z := Two.map (S.read z.1) (S.read z.2)
  grad z e := WithLp.toLp 2 (S.grad z.1 e.fst, S.grad z.2 e.snd)
  score z e := c * S.score z.1 e.fst + d * S.score z.2 e.snd
  init k := WithLp.toLp 2 (S.init k, S.init k)
  keep := S.keep
  mom := S.mom
  lr := S.lr
  ext := S.ext
  wt := S.wt
  meas_read ϑ := (WithLp.measurable_toLp 2 _).comp
    (((S.meas_read ϑ.fst).comp measurable_fst).prodMk ((S.meas_read ϑ.snd).comp measurable_snd))
  meas_grad := by
    have h1 : Measurable fun q : (Z × Z) × WithLp 2 (E × E) => S.grad q.1.1 (Two.fstL E E q.2) :=
      S.meas_grad.comp ((measurable_fst.comp measurable_fst).prodMk ((Two.fstL E E).continuous.measurable.comp measurable_snd))
    have h2 : Measurable fun q : (Z × Z) × WithLp 2 (E × E) => S.grad q.1.2 (Two.sndL E E q.2) :=
      S.meas_grad.comp ((measurable_snd.comp measurable_fst).prodMk ((Two.sndL E E).continuous.measurable.comp measurable_snd))
    exact (WithLp.measurable_toLp 2 _).comp (h1.prodMk h2)
  meas_score := by
    have h1 : Measurable fun q : (Z × Z) × WithLp 2 (E × E) => S.score q.1.1 (Two.fstL E E q.2) :=
      S.meas_score.comp ((measurable_fst.comp measurable_fst).prodMk ((Two.fstL E E).continuous.measurable.comp measurable_snd))
    have h2 : Measurable fun q : (Z × Z) × WithLp 2 (E × E) => S.score q.1.2 (Two.sndL E E q.2) :=
      S.meas_score.comp ((measurable_snd.comp measurable_fst).prodMk ((Two.sndL E E).continuous.measurable.comp measurable_snd))
    exact (h1.const_mul c).add (h2.const_mul d)

variable (S : GDSpec Z Θ E K b) (c d : ℝ)

theorem dbl_gsum (x : Pt K b → Z × Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) (θ : WithLp 2 (Θ × Θ)) :
    (dbl S c d).gsum x k B t θ
      = WithLp.toLp 2 (S.gsum (fun p => (x p).1) k B t θ.fst, S.gsum (fun p => (x p).2) k B t θ.snd) := by
  have h1 : ∀ s : Pt K b, (dbl S c d).wt k t s • (ContinuousLinearMap.adjoint ((dbl S c d).read (x s)))
        ((dbl S c d).grad (x s) ((dbl S c d).read (x s) θ))
      = WithLp.toLp 2 (S.wt k t s • (ContinuousLinearMap.adjoint (S.read (x s).1)) (S.grad (x s).1 (S.read (x s).1 θ.fst)),
          S.wt k t s • (ContinuousLinearMap.adjoint (S.read (x s).2)) (S.grad (x s).2 (S.read (x s).2 θ.snd))) := by
    intro s
    show S.wt k t s • (ContinuousLinearMap.adjoint (Two.map (S.read (x s).1) (S.read (x s).2))) _ = _
    rw [Two.adjoint_map]
    rfl
  unfold GDSpec.gsum
  simp only [h1]
  refine Two.ext' ?_ ?_
  · show (((K : ℝ) - 1) * b)⁻¹ • (∑ s ∈ GDSpec.trainPts k B, _ : WithLp 2 (Θ × Θ)).fst = _
    rw [Two.fst_sum]; rfl
  · show (((K : ℝ) - 1) * b)⁻¹ • (∑ s ∈ GDSpec.trainPts k B, _ : WithLp 2 (Θ × Θ)).snd = _
    rw [Two.snd_sum]; rfl

theorem dbl_run (x : Pt K b → Z × Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (dbl S c d).run x k B t
      = (WithLp.toLp 2 ((S.run (fun p => (x p).1) k B t).1, (S.run (fun p => (x p).2) k B t).1),
          WithLp.toLp 2 ((S.run (fun p => (x p).1) k B t).2, (S.run (fun p => (x p).2) k B t).2)) := by
  induction t with
  | zero => exact Prod.ext rfl (Two.ext' rfl rfl)
  | succ t ih =>
    simp only [GDSpec.run]
    rw [ih, dbl_gsum]
    exact Prod.ext (Two.ext' rfl rfl) (Two.ext' rfl rfl)

theorem dbl_par (x : Pt K b → Z × Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (dbl S c d).par x k B t = WithLp.toLp 2 (S.par (fun p => (x p).1) k B t, S.par (fun p => (x p).2) k B t) := by
  unfold GDSpec.par
  rw [dbl_run]

theorem dbl_phi (T : ℕ) (x : Pt K b → Z × Z) (k : Fin K) (B : Finset (Pt K b)) (ζ : Z × Z) :
    (dbl S c d).phi T x k B ζ = c * S.phi T (fun p => (x p).1) k B ζ.1 + d * S.phi T (fun p => (x p).2) k B ζ.2 := by
  unfold GDSpec.phi
  rw [dbl_par]
  rfl

end

/-- Constants after putting two blocks side by side: folds, steps, growth exponent and
coefficient bounds are unchanged, the others are multiplied by explicit factors. -/
noncomputable def _root_.CVNet.Const.dbl (κ : Const) : Const where
  K := κ.K
  T := κ.T
  c := κ.c
  A := κ.A
  C₀ := 2 * κ.C₀
  C := 2 * κ.C
  M := 2 * κ.M
  Cp q := 2 ^ q * (κ.Cp q + κ.Cp q)
  two_le_K := κ.two_le_K
  one_le_A := κ.one_le_A
  one_le_C₀ := by linarith [κ.one_le_C₀]
  one_le_C := by linarith [κ.one_le_C]
  one_le_M := by linarith [κ.one_le_M]
  one_le_Cp q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [κ.one_le_Cp q])

end PubRecord
