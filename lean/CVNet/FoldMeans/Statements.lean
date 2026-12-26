import CVNet.FoldMeans.GaussianMain
/-! # Statements in explicit fold-mean notation

Regression on i.i.d. Gaussian rows with `K`-fold cross-validation.  `Learner.meanRisk` is the target
`R̄`: the average over the `K` fitted models of the expected squared loss at a fresh row.

* `cv_residuals_from_foldMeans`, `cv_table_from_foldMeans`: (table, `R̄`) is (`K` fold means, `R̄`)
  plus noise whose law involves neither the population nor the learner.
* `cv_length_lower_bound`: finite-sample length bound for intervals for `R̄`.
* `gd`: full-batch gradient descent is a `Learner` (an explicit instance); `gd_reads_moments`
  checks that its recursion on second moments is the usual recursion on the data. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace CVTable

variable {K b m m' : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- `R̄`: average over the `K` models of the expected squared loss at a fresh row `z ~ N(0,Γ)`. -/
def Learner.meanRisk (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (s : Moments K m (Rows b) × Ω) : ℝ :=
  (∑ k, ∫ z, (∑ j, A.coef s k j * z j) ^ 2 ∂(multivariateGaussian 0 Γ)) / K

lemma Learner.measurable_meanRisk (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω)
    (Γ : Matrix (Fin m) (Fin m) ℝ) : Measurable (A.meanRisk Γ) := by
  unfold Learner.meanRisk
  refine Measurable.div_const (Finset.measurable_sum _ fun k _ => ?_) _
  have h : Measurable fun p : (Moments K m (Rows b) × Ω) × EuclideanSpace ℝ (Fin m) =>
      (∑ j, A.coef p.1 k j * p.2 j) ^ 2 := by
    refine Measurable.pow_const (Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_) 2
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply k).comp
        (A.meas_coef.comp measurable_fst))
    · have hj : Measurable fun z : EuclideanSpace ℝ (Fin m) => z j := by fun_prop
      exact hj.comp measurable_snd
  exact (h.stronglyMeasurable.integral_prod_right' (ν := multivariateGaussian 0 Γ)).measurable

/-- Residual vectors rebuilt from the `K` fold means and fresh Gaussian directions. -/
def rebuildVec (μ : Fin K → ℝ) (g : Fin K → Rows b) : Fin K → Rows b :=
  fun k => (√(b * μ k) / ‖g k‖) • g k

lemma redirect_bot (e g : Fin K → Rows b) :
    (fun k => redirect (⊥ : Submodule ℝ (Rows b)) (e k) (g k))
      = rebuildVec (foldMean (sqTable e)) g := by
  funext k
  have hp : ∀ x : Rows b, perp (⊥ : Submodule ℝ (Rows b)) x = x := by
    intro x; simp [perp]
  have hn : √(b * foldMean (sqTable e) k) = ‖e k‖ := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0
      have : e k = 0 := Subsingleton.elim _ _
      simp [this]
    · have hb : (b : ℝ) ≠ 0 := by positivity
      unfold foldMean sqTable
      rw [mul_div_cancel₀ _ hb, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  unfold redirect rebuildVec
  rw [hn, hp, hp]
  simp

lemma measurable_rebuildVec :
    Measurable fun p : (Fin K → ℝ) × (Fin K → Rows b) => rebuildVec p.1 p.2 := by
  unfold rebuildVec
  refine Measurable.of_eval fun k => ?_
  have h1 : Measurable fun p : (Fin K → ℝ) × (Fin K → Rows b) => p.1 k :=
    (measurable_pi_apply k).comp measurable_fst
  have h2 : Measurable fun p : (Fin K → ℝ) × (Fin K → Rows b) => p.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  exact ((h1.const_mul (b : ℝ)).sqrt.div h2.norm).smul h2

/-- **Signed residuals.** (all signed validation residuals, `R̄`) has the law of
(`√(b·m_k)` times a uniform direction, `R̄`), directions independent of (`m_1,…,m_K`, `R̄`). -/
theorem cv_residuals_from_foldMeans (Γ : Matrix (Fin m) (Fin m) ℝ)
    (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (P : Measure Ω) [IsProbabilityMeasure P] :
    ((gaussData K b 0 Γ).prod P).map
        (fun q => (A.residual q, A.meanRisk Γ (moments ⊥ q.1, q.2)))
      = ((((gaussData K b 0 Γ).prod P).map (fun q => (foldMean (sqTable (A.residual q)),
            A.meanRisk Γ (moments ⊥ q.1, q.2)))).prod
          (Measure.pi fun _ : Fin K => stdGaussian (Rows b))).map
        (fun r => (rebuildVec r.1.1 r.2, r.1.2)) :=
  push_table ((gaussData K b 0 Γ).prod P) (Measure.pi fun _ : Fin K => stdGaussian (Rows b))
    A.residual (fun q => (moments (⊥ : Submodule ℝ (Rows b)) q.1, q.2))
    (fun p k => redirect (⊥ : Submodule ℝ (Rows b)) (p.1 k) (p.2 k)) id
    (fun e => foldMean (sqTable e)) (fun p => rebuildVec p.1 p.2) (A.meanRisk Γ)
    A.measurable_residual measurable_state measurable_redirect_pi measurable_id
    (measurable_foldMean.comp measurable_sqTable) measurable_rebuildVec (A.measurable_meanRisk Γ)
    (A.residual_law _ (fun O _ => gaussData_rot Γ O) P) redirect_bot

/-- **Loss table.** (squared-loss table, `R̄`) is (`K` fold means, `R̄`) plus population-free
noise. -/
theorem cv_table_from_foldMeans (Γ : Matrix (Fin m) (Fin m) ℝ)
    (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (P : Measure Ω) [IsProbabilityMeasure P] :
    ((gaussData K b 0 Γ).prod P).map
        (fun q => (sqTable (A.residual q), A.meanRisk Γ (moments ⊥ q.1, q.2)))
      = ((((gaussData K b 0 Γ).prod P).map (fun q => (foldMean (sqTable (A.residual q)),
            A.meanRisk Γ (moments ⊥ q.1, q.2)))).prod
          (Measure.pi fun _ : Fin K => stdGaussian (Rows b))).map
        (fun r => (rebuild r.1.1 r.2, r.1.2)) :=
  gaussian_table_from_foldMeans Γ A P (A.meanRisk Γ) (A.measurable_meanRisk Γ)

/-- **Length lower bound for `R̄`, every sample size.**  `C(table, seed)` contains `R̄` with
probability at least `c` in world `A`.  Then its expected length in world `B` is at least
`κ c - τ(everything)` for every certificate `(κ,τ)` about the `K` fold means. -/
theorem cv_length_lower_bound (Γ : Matrix (Fin m) (Fin m) ℝ) (Γ' : Matrix (Fin m') (Fin m') ℝ)
    (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (B : Learner (⊥ : Submodule ℝ (Rows b)) K m' Ω')
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {Ξ : Type*} [MeasurableSpace Ξ] (S : Measure Ξ) [IsProbabilityMeasure S]
    (C : Set (((Fin K → Fin b → ℝ) × Ξ) × ℝ)) (hC : MeasurableSet C)
    (κ c : ℝ≥0∞) (τ : Measure ((Fin K → ℝ) × ℝ))
    (hτ : κ • ((gaussData K b 0 Γ).prod P).map
            (fun q => (foldMean (sqTable (A.residual q)), A.meanRisk Γ (moments ⊥ q.1, q.2)))
      ≤ τ + (((gaussData K b 0 Γ').prod P').map
            (fun q => foldMean (sqTable (B.residual q)))).prod volume)
    (hcov : c ≤ (((gaussData K b 0 Γ).prod P).prod S)
          {r | ((sqTable (A.residual r.1), r.2), A.meanRisk Γ (moments ⊥ r.1.1, r.1.2)) ∈ C}) :
    κ * c ≤ τ Set.univ + ∫⁻ r, volume {t | ((sqTable (B.residual r.1), r.2), t) ∈ C}
          ∂(((gaussData K b 0 Γ').prod P').prod S) :=
  gaussian_length_lower_bound Γ Γ' A B P P' (A.meanRisk Γ) (A.measurable_meanRisk Γ) S C hC κ c τ
    hτ hcov

/-! ## An explicit learner: `T` steps of full-batch gradient descent

Columns: `0` is the response, `j.succ` is feature `j`. -/

section gd
variable {d : ℕ}

/-- One gradient step written on the training second moments `G`. -/
def gdStep (η : ℝ) (G : Fin (d + 1) → Fin (d + 1) → ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i => w i + η * (G i.succ 0 - ∑ j, w j * G i.succ j.succ)

/-- `T` steps from `0`. -/
def gdIter (η : ℝ) (T : ℕ) (G : Fin (d + 1) → Fin (d + 1) → ℝ) : Fin d → ℝ :=
  (gdStep η G)^[T] 0

/-- Second moments of the training folds of model `k`. -/
def trainGram (M : Moments K (d + 1) (Rows b)) (k : Fin K) : Fin (d + 1) → Fin (d + 1) → ℝ :=
  fun i j => ∑ l ∈ Finset.univ.erase k, M.1 l i j

lemma measurable_trainGram (k : Fin K) :
    Measurable fun M : Moments K (d + 1) (Rows b) => trainGram M k := by
  unfold trainGram
  refine Measurable.of_eval fun i => Measurable.of_eval fun j =>
    Finset.measurable_sum _ fun l _ => ?_
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    ((measurable_pi_apply l).comp measurable_fst))

lemma measurable_gdIter (η : ℝ) (T : ℕ) :
    Measurable (gdIter η T : (Fin (d + 1) → Fin (d + 1) → ℝ) → Fin d → ℝ) := by
  induction T with
  | zero => exact measurable_const
  | succ T ih =>
    have h : (gdIter η (T + 1) : (Fin (d + 1) → Fin (d + 1) → ℝ) → Fin d → ℝ)
        = fun G => gdStep η G (gdIter η T G) := by
      funext G; exact Function.iterate_succ_apply' _ _ _
    rw [h]
    unfold gdStep
    have hG : ∀ i j, Measurable fun G : Fin (d + 1) → Fin (d + 1) → ℝ => G i j := fun i j =>
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    have hw : ∀ i, Measurable fun G : Fin (d + 1) → Fin (d + 1) → ℝ => gdIter η T G i := fun i =>
      (measurable_pi_apply i).comp ih
    exact Measurable.of_eval fun i => (hw i).add (((hG _ _).sub
      (Finset.measurable_sum _ fun j _ => (hw j).mul (hG _ _))).const_mul η)

/-- Gradient descent as a `Learner`: residual coefficients `(1, -w)`. -/
def gd (K b d : ℕ) (η : ℝ) (T : ℕ) : Learner (⊥ : Submodule ℝ (Rows b)) K (d + 1) Unit where
  coef s k := Fin.cons 1 fun j => - gdIter η T (trainGram s.1 k) j
  offset _ _ := 0
  meas_coef := by
    refine Measurable.of_eval fun k => Measurable.of_eval fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · have h : Measurable fun s : Moments K (d + 1) (Rows b) × Unit =>
          gdIter η T (trainGram s.1 k) j :=
        (measurable_pi_apply j).comp ((measurable_gdIter η T).comp
          ((measurable_trainGram k).comp measurable_fst))
      simpa using h
  meas_offset := measurable_const
  offset_mem _ _ := Submodule.zero_mem _

/-- The recursion on second moments is the usual one:
`w ← w + η Σ_{l ≠ k} X_lᵀ (y_l - X_l w)`. -/
theorem gd_reads_moments (η : ℝ) (Z : Data K (d + 1) (Rows b)) (k : Fin K) (w : Fin d → ℝ)
    (i : Fin d) :
    gdStep η (trainGram (moments (⊥ : Submodule ℝ (Rows b)) Z) k) w i
      = w i + η * ∑ l ∈ Finset.univ.erase k, ⟪Z l i.succ, Z l 0 - ∑ j, w j • Z l j.succ⟫ := by
  unfold gdStep trainGram moments
  congr 2
  simp only [inner_sub_right, inner_sum, real_inner_smul_right, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

/-- The validation residual of `gd` is `y - X w`. -/
theorem gd_residual (η : ℝ) (T : ℕ) (Z : Data K (d + 1) (Rows b)) (k : Fin K) :
    (gd K b d η T).residual (Z, ()) k
      = Z k 0 - ∑ j, gdIter η T (trainGram (moments (⊥ : Submodule ℝ (Rows b)) Z) k) j
          • Z k j.succ := by
  unfold Learner.residual gd
  rw [Fin.sum_univ_succ]
  simp [sub_eq_add_neg, Finset.sum_neg_distrib]

end gd
end CVTable

#print axioms CVTable.cv_residuals_from_foldMeans
#print axioms CVTable.cv_table_from_foldMeans
#print axioms CVTable.cv_length_lower_bound
#print axioms CVTable.gd_reads_moments
#print axioms CVTable.gd_residual
