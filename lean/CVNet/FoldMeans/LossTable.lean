import CVNet.FoldMeans.Rotations
/-! # A second-moment learner's loss table carries only its `K` fold means

* `Learner`: any rule that reads the folds through their second-moment matrices (and, if `W` is the
  line of constant vectors, through the fold averages) and an independent seed.
* `Learner.residual_law`: law of (all validation residuals, second moments, seed).
* `Learner.table_from_foldMeans`: the law of (squared-loss table, target) is obtained from the law
  of (`K` fold means, target) by one fixed recipe that knows neither population nor learner.
* `same_foldMeans_same_table`: two settings (different populations, different learners, different
  numbers of features) whose `K` fold means and target agree in law have tables and targets that
  agree in law, so no function of the table can tell them apart. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace CVTable

section general
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {K m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Data: fold `k`, column `j` (features and response are columns), one coordinate per row. -/
abbrev Data (K m : ℕ) (V : Type*) := Fin K → Fin m → V

/-- Second moments of the folds: the matrices `Z_kᵀ Z_k`, and the `W`-components of the columns
(`W = ⊥`: nothing; `W` = constant vectors: the column averages within each fold). -/
abbrev Moments (K m : ℕ) (V : Type*) := (Fin K → Fin m → Fin m → ℝ) × (Fin K → Fin m → V)

/-- The second moments of a data set. -/
def moments (W : Submodule ℝ V) (Z : Data K m V) : Moments K m V :=
  (fun k i j => ⟪Z k i, Z k j⟫, fun k i => W.starProjection (Z k i))

variable [MeasurableSpace V] [BorelSpace V]

/-- A learner that sees the data only through the second moments of the folds and a seed `ω`.
`coef · k` are the coefficients of the validation residual of fold `k` in the columns
(for a regression `y - xᵀŵ_k` they are `(-ŵ_k, 1)`), `offset · k ∈ W` is an intercept. -/
structure Learner (W : Submodule ℝ V) (K m : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  coef : Moments K m V × Ω → Fin K → Fin m → ℝ
  offset : Moments K m V × Ω → Fin K → V
  meas_coef : Measurable coef
  meas_offset : Measurable offset
  offset_mem : ∀ s k, offset s k ∈ W

variable {W : Submodule ℝ V}

/-- The vector of validation residuals of fold `k`. -/
def Learner.residual (A : Learner W K m Ω) (q : Data K m V × Ω) (k : Fin K) : V :=
  (∑ j, A.coef (moments W q.1, q.2) k j • q.1 k j) + A.offset (moments W q.1, q.2) k

lemma measurable_moments : Measurable (moments W : Data K m V → Moments K m V) := by
  have he : ∀ k i, Measurable fun Z : Data K m V => Z k i := fun k i =>
    (measurable_pi_apply i).comp (measurable_pi_apply k)
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun k => Measurable.of_eval fun i => Measurable.of_eval fun j =>
      (he k i).inner (he k j)
  · exact Measurable.of_eval fun k => Measurable.of_eval fun i =>
      W.starProjection.continuous.measurable.comp (he k i)

lemma measurable_state : Measurable fun q : Data K m V × Ω => (moments W q.1, q.2) :=
  (measurable_moments.comp measurable_fst).prodMk measurable_snd

lemma Learner.measurable_residual (A : Learner W K m Ω) : Measurable A.residual := by
  refine Measurable.of_eval fun k => Measurable.add ?_ ?_
  · refine Finset.measurable_sum _ fun j _ => Measurable.smul ?_ ?_
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply k).comp
        (A.meas_coef.comp measurable_state))
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_fst)
  · exact (measurable_pi_apply k).comp (A.meas_offset.comp measurable_state)

omit [MeasurableSpace V] [BorelSpace V] in
lemma moments_act (O : Fin K → fixer W) (Z : Data K m V) :
    moments W (fun k j => act (O k) (Z k j)) = moments W Z := by
  unfold moments
  refine Prod.ext ?_ ?_
  · funext k i j; exact act_inner _ _ _
  · funext k i; exact proj_act _ _

omit [BorelSpace V] in
lemma Learner.residual_act (A : Learner W K m Ω) (O : Fin K → fixer W) (q : Data K m V × Ω)
    (k : Fin K) :
    A.residual (fun k j => act (O k) (q.1 k j), q.2) k = act (O k) (A.residual q k) := by
  unfold Learner.residual
  rw [act_add, act_fix (O k) (A.offset_mem _ _)]
  simp only [moments_act]
  congr 1
  unfold act
  rw [map_sum]
  simp only [map_smul]

/-- **Residuals of a second-moment learner.**  If the data law is unchanged by separate rotations
of the folds that fix `W`, then, jointly with all second moments and the seed, the residual vector
of each fold keeps its `W`-component and its length and has a uniform direction, independent of
everything else (`redirect` with a fresh standard Gaussian vector per fold). -/
theorem Learner.residual_law (A : Learner W K m Ω)
    (ν : Measure (Data K m V)) [IsProbabilityMeasure ν]
    (hν : ∀ O : Fin K → V ≃ₗᵢ[ℝ] V, (∀ k, ∀ w ∈ W, O k w = w) →
      ν.map (fun Z k j => O k (Z k j)) = ν)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    (ν.prod P).map (fun q => (A.residual q, (moments W q.1, q.2)))
      = ((ν.prod P).prod (Measure.pi fun _ : Fin K => stdGaussian V)).map
          (fun r => (fun k => redirect W (A.residual r.1 k) (r.2 k),
            (moments W r.1.1, r.1.2))) := by
  set f : Data K m V × Ω → (Fin K → V) × (Moments K m V × Ω) :=
    fun q => (A.residual q, (moments W q.1, q.2)) with hfdef
  have hf : Measurable f := A.measurable_residual.prodMk measurable_state
  have hρ : ∀ O : Fin K → fixer W, ((ν.prod P).map f).map
      (fun q => (fun k => act (O k) (q.1 k), q.2)) = (ν.prod P).map f := by
    intro O
    have hact : Measurable fun q : (Fin K → V) × (Moments K m V × Ω) =>
        ((fun k => act (O k) (q.1 k), q.2) : (Fin K → V) × (Moments K m V × Ω)) :=
      (Measurable.of_eval fun k => (measurable_act_right (O k)).comp
        ((measurable_pi_apply k).comp measurable_fst)).prodMk measurable_snd
    have hrot : Measurable fun (Z : Data K m V) k j => act (O k) (Z k j) :=
      Measurable.of_eval fun k => Measurable.of_eval fun j => (measurable_act_right (O k)).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply k))
    have hcomm : (fun q : (Fin K → V) × (Moments K m V × Ω) =>
          ((fun k => act (O k) (q.1 k), q.2) : (Fin K → V) × (Moments K m V × Ω))) ∘ f
        = f ∘ Prod.map (fun (Z : Data K m V) k j => act (O k) (Z k j)) id := by
      funext q
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · funext k; exact (A.residual_act O q k).symm
      · exact (moments_act O q.1).symm
    have hν' : ν.map (fun (Z : Data K m V) k j => act (O k) (Z k j)) = ν :=
      hν (fun k => Unitary.linearIsometryEquiv ((O k : fixer W) : unitary (V →L[ℝ] V)))
        (fun k w hw => (O k).2 w hw)
    rw [Measure.map_map hact hf, hcomm, ← Measure.map_map hf (hrot.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hrot measurable_id, hν', Measure.map_id]
  have hmain := invariant_resample W ((ν.prod P).map f) hρ
  have hΦ : Measurable fun r : ((Fin K → V) × (Moments K m V × Ω)) × (Fin K → V) =>
      ((fun k => redirect W (r.1.1 k) (r.2 k), r.1.2) : (Fin K → V) × (Moments K m V × Ω)) := by
    refine Measurable.prodMk (Measurable.of_eval fun k => ?_) (measurable_snd.comp measurable_fst)
    exact measurable_redirect.comp
      (((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  have hsplit : ((ν.prod P).map f).prod (Measure.pi fun _ : Fin K => stdGaussian V)
      = ((ν.prod P).prod (Measure.pi fun _ : Fin K => stdGaussian V)).map (Prod.map f id) := by
    rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  rw [hsplit, Measure.map_map hΦ (hf.prodMap measurable_id)] at hmain
  exact hmain.symm

lemma measurable_redirect_pi :
    Measurable fun p : (Fin K → V) × (Fin K → V) => fun k => redirect W (p.1 k) (p.2 k) := by
  refine Measurable.of_eval fun k => ?_
  have hh : Measurable fun p : (Fin K → V) × (Fin K → V) => ((p.1 k, p.2 k) : V × V) :=
    ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd)
  exact measurable_redirect.comp hh

end general

/-- Bookkeeping: push a resampling identity for residuals to one for tables. -/
lemma push_table {X R S T' M G Θ : Type*} [MeasurableSpace X] [MeasurableSpace R]
    [MeasurableSpace S] [MeasurableSpace T'] [MeasurableSpace M] [MeasurableSpace G]
    [MeasurableSpace Θ] (μ : Measure X) [SFinite μ] (π : Measure G) [SFinite π]
    (res : X → R) (st : X → S) (red : R × G → R) (sq : R → T') (fm : T' → M) (reb : M × G → T')
    (θ : S → Θ) (hres : Measurable res) (hst : Measurable st) (hred : Measurable red)
    (hsq : Measurable sq) (hfm : Measurable fm) (hreb : Measurable reb) (hθ : Measurable θ)
    (h : μ.map (fun q => (res q, st q)) = (μ.prod π).map (fun r => (red (res r.1, r.2), st r.1)))
    (hs : ∀ e g, sq (red (e, g)) = reb (fm (sq e), g)) :
    μ.map (fun q => (sq (res q), θ (st q)))
      = ((μ.map (fun q => (fm (sq (res q)), θ (st q)))).prod π).map
          (fun r => (reb (r.1.1, r.2), r.1.2)) := by
  have hg : Measurable fun p : R × S => (sq p.1, θ p.2) :=
    (hsq.comp measurable_fst).prodMk (hθ.comp measurable_snd)
  have hR : Measurable fun r : X × G => (red (res r.1, r.2), st r.1) :=
    (hred.comp ((hres.comp measurable_fst).prodMk measurable_snd)).prodMk (hst.comp measurable_fst)
  have hF : Measurable fun q : X => (fm (sq (res q)), θ (st q)) :=
    (hfm.comp (hsq.comp hres)).prodMk (hθ.comp hst)
  have hB : Measurable fun r : (M × Θ) × G => (reb (r.1.1, r.2), r.1.2) :=
    (hreb.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have h' := congrArg (fun μ => μ.map (fun p : R × S => (sq p.1, θ p.2))) h
  beta_reduce at h'
  rw [Measure.map_map hg (hres.prodMk hst), Measure.map_map hg hR] at h'
  have hsplit : (μ.map (fun q => (fm (sq (res q)), θ (st q)))).prod π
      = (μ.prod π).map (Prod.map (fun q => (fm (sq (res q)), θ (st q))) id) := by
    rw [← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id]
  rw [hsplit, Measure.map_map hB (hF.prodMap measurable_id)]
  refine Eq.trans h' ?_
  congr 1
  funext r
  exact Prod.ext (hs _ _) rfl

section table
variable {K b m m' : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A fold's column: one real number per row. -/
abbrev Rows (b : ℕ) := EuclideanSpace ℝ (Fin b)

/-- Table of squared validation losses. -/
def sqTable (E : Fin K → Rows b) : Fin K → Fin b → ℝ := fun k i => (E k i) ^ 2

/-- The `K` fold means of a table. -/
def foldMean (T : Fin K → Fin b → ℝ) : Fin K → ℝ := fun k => (∑ i, T k i) / b

/-- A table rebuilt from `K` numbers and `K` fresh Gaussian vectors. -/
def rebuild (μ : Fin K → ℝ) (g : Fin K → Rows b) : Fin K → Fin b → ℝ :=
  fun k i => b * μ k * ((g k i) ^ 2 / ∑ i', (g k i') ^ 2)

lemma sqTable_redirect (e g : Fin K → Rows b) :
    sqTable (fun k => redirect (⊥ : Submodule ℝ (Rows b)) (e k) (g k))
      = rebuild (foldMean (sqTable e)) g := by
  funext k i
  have hb : (b : ℝ) ≠ 0 := by
    have : 0 < b := i.pos
    positivity
  have hp : ∀ x : Rows b, perp (⊥ : Submodule ℝ (Rows b)) x = x := by
    intro x; simp [perp]
  have hr : redirect (⊥ : Submodule ℝ (Rows b)) (e k) (g k) i = ‖e k‖ / ‖g k‖ * g k i := by
    simp [redirect, hp]
  unfold sqTable rebuild foldMean
  rw [hr, mul_pow, div_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    mul_div_cancel₀ _ hb]
  ring

lemma measurable_sqTable : Measurable (sqTable : (Fin K → Rows b) → Fin K → Fin b → ℝ) := by
  unfold sqTable; fun_prop

lemma measurable_foldMean : Measurable (foldMean : (Fin K → Fin b → ℝ) → Fin K → ℝ) := by
  unfold foldMean; fun_prop

lemma measurable_rebuild :
    Measurable fun p : (Fin K → ℝ) × (Fin K → Rows b) => rebuild p.1 p.2 := by
  unfold rebuild; fun_prop

/-- **The table is the `K` fold means plus population-free noise.**  Target `θ`: any function of the
second moments of all folds and the seed.  The joint law of (table, target) is the image of the
joint law of (`K` fold means, target) under the fixed recipe `rebuild`. -/
theorem Learner.table_from_foldMeans (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω)
    (ν : Measure (Data K m (Rows b))) [IsProbabilityMeasure ν]
    (hν : ∀ O : Fin K → Rows b ≃ₗᵢ[ℝ] Rows b, ν.map (fun Z k j => O k (Z k j)) = ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Type*} [MeasurableSpace Θ] (θ : Moments K m (Rows b) × Ω → Θ) (hθ : Measurable θ) :
    (ν.prod P).map (fun q => (sqTable (A.residual q), θ (moments ⊥ q.1, q.2)))
      = (((ν.prod P).map (fun q => (foldMean (sqTable (A.residual q)),
            θ (moments ⊥ q.1, q.2)))).prod
          (Measure.pi fun _ : Fin K => stdGaussian (Rows b))).map
        (fun r => (rebuild r.1.1 r.2, r.1.2)) := by
  exact push_table (ν.prod P) (Measure.pi fun _ : Fin K => stdGaussian (Rows b))
    A.residual (fun q => (moments (⊥ : Submodule ℝ (Rows b)) q.1, q.2))
    (fun p k => redirect (⊥ : Submodule ℝ (Rows b)) (p.1 k) (p.2 k)) sqTable foldMean
    (fun p => rebuild p.1 p.2) θ A.measurable_residual measurable_state
    measurable_redirect_pi measurable_sqTable
    measurable_foldMean measurable_rebuild hθ (A.residual_law ν (fun O _ => hν O) P)
    sqTable_redirect

/-- **Same `K` numbers, same table.**  Two settings may differ in the population, the learner, the
seed and the number of columns.  If (`K` fold means, target) has the same law in both, then
(whole table, target) has the same law in both. -/
theorem same_foldMeans_same_table
    (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (A' : Learner (⊥ : Submodule ℝ (Rows b)) K m' Ω')
    (ν : Measure (Data K m (Rows b))) [IsProbabilityMeasure ν]
    (ν' : Measure (Data K m' (Rows b))) [IsProbabilityMeasure ν']
    (hν : ∀ O : Fin K → Rows b ≃ₗᵢ[ℝ] Rows b, ν.map (fun Z k j => O k (Z k j)) = ν)
    (hν' : ∀ O : Fin K → Rows b ≃ₗᵢ[ℝ] Rows b, ν'.map (fun Z k j => O k (Z k j)) = ν')
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {Θ : Type*} [MeasurableSpace Θ]
    (θ : Moments K m (Rows b) × Ω → Θ) (hθ : Measurable θ)
    (θ' : Moments K m' (Rows b) × Ω' → Θ) (hθ' : Measurable θ')
    (h : (ν.prod P).map (fun q => (foldMean (sqTable (A.residual q)), θ (moments ⊥ q.1, q.2)))
      = (ν'.prod P').map (fun q => (foldMean (sqTable (A'.residual q)), θ' (moments ⊥ q.1, q.2)))) :
    (ν.prod P).map (fun q => (sqTable (A.residual q), θ (moments ⊥ q.1, q.2)))
      = (ν'.prod P').map (fun q => (sqTable (A'.residual q), θ' (moments ⊥ q.1, q.2))) := by
  rw [A.table_from_foldMeans ν hν P θ hθ, A'.table_from_foldMeans ν' hν' P' θ' hθ', h]

end table
end CVTable
