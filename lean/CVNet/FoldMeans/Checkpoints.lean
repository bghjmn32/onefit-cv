import CVNet.FoldMeans.GramMatrices
/-! # All checkpoints of a run, Gaussian rows

`A t`, `t < T`: `T` second-moment learners sharing one seed, e.g. `T` checkpoints of one run.

* `gaussian_checkpoints`: no intercept.  Two settings (populations, learners, numbers of features)
  whose `K` Gram matrices `E_kᵀE_k / b` and target agree in law have the same law of
  (all signed residuals of all checkpoints, target).
* `gaussian_checkpoints_intercept`: rows with any mean, learners with an intercept; the fold
  averages are added to the Gram matrices. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace CVTable

section general
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K m m' T : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {W : Submodule ℝ V}

/-- All validation residuals: fold `k`, checkpoint `t`. -/
def residuals (A : Fin T → Learner W K m Ω) (q : Data K m V × Ω) : Data K T V :=
  fun k t => (A t).residual q k

lemma measurable_residuals (A : Fin T → Learner W K m Ω) : Measurable (residuals A) :=
  Measurable.of_eval fun k => Measurable.of_eval fun t =>
    (measurable_pi_apply k).comp (A t).measurable_residual

omit [BorelSpace V] in
lemma residuals_rotAll (A : Fin T → Learner W K m Ω) (O : Fin K → fixer W) (q : Data K m V × Ω) :
    residuals A (rotAll O q.1, q.2) = rotAll O (residuals A q) := by
  funext k t
  exact (A t).residual_act O q k

lemma residuals_invariant (A : Fin T → Learner W K m Ω)
    (ν : Measure (Data K m V)) [IsProbabilityMeasure ν]
    (hν : ∀ O : Fin K → V ≃ₗᵢ[ℝ] V, (∀ k, ∀ w ∈ W, O k w = w) →
      ν.map (fun Z k j => O k (Z k j)) = ν)
    (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Type*} [MeasurableSpace Θ]
    (θ : Moments K m V × Ω → Θ) (hθ : Measurable θ) (O : Fin K → fixer W) :
    ((ν.prod P).map (fun q => (residuals A q, θ (moments W q.1, q.2)))).map
        (fun q => (rotAll O q.1, q.2))
      = (ν.prod P).map (fun q => (residuals A q, θ (moments W q.1, q.2))) := by
  have hf : Measurable fun q : Data K m V × Ω => (residuals A q, θ (moments W q.1, q.2)) :=
    (measurable_residuals A).prodMk (hθ.comp measurable_state)
  have hrot : ∀ n : ℕ, Measurable (rotAll O : Data K n V → Data K n V) := fun n =>
    measurable_rotAll.comp (measurable_const.prodMk measurable_id)
  have hact : Measurable fun q : Data K T V × Θ => (rotAll O q.1, q.2) :=
    ((hrot T).comp measurable_fst).prodMk measurable_snd
  have hν' : ν.map (rotAll O) = ν :=
    hν (fun k => Unitary.linearIsometryEquiv ((O k : fixer W) : unitary (V →L[ℝ] V)))
      (fun k w hw => (O k).2 w hw)
  have hcomm : (fun q : Data K T V × Θ => (rotAll O q.1, q.2)) ∘
        (fun q : Data K m V × Ω => (residuals A q, θ (moments W q.1, q.2)))
      = (fun q : Data K m V × Ω => (residuals A q, θ (moments W q.1, q.2))) ∘
        Prod.map (rotAll O) id := by
    funext q
    refine Prod.ext ?_ ?_
    · exact (residuals_rotAll A O q).symm
    · change θ (moments W q.1, q.2) = θ (moments W (rotAll O q.1), q.2)
      rw [show moments W (rotAll O q.1) = moments W q.1 from moments_act O q.1]
  rw [Measure.map_map hact hf, hcomm, ← Measure.map_map hf ((hrot m).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (hrot m) measurable_id, hν', Measure.map_id]

/-- Same law of (Gram matrices and `W`-components, target) ⇒ same law of (all residuals, target). -/
theorem same_gram_same_tables (A : Fin T → Learner W K m Ω) (A' : Fin T → Learner W K m' Ω')
    (ν : Measure (Data K m V)) [IsProbabilityMeasure ν]
    (ν' : Measure (Data K m' V)) [IsProbabilityMeasure ν']
    (hν : ∀ O : Fin K → V ≃ₗᵢ[ℝ] V, (∀ k, ∀ w ∈ W, O k w = w) →
      ν.map (fun Z k j => O k (Z k j)) = ν)
    (hν' : ∀ O : Fin K → V ≃ₗᵢ[ℝ] V, (∀ k, ∀ w ∈ W, O k w = w) →
      ν'.map (fun Z k j => O k (Z k j)) = ν')
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {Θ : Type*} [MeasurableSpace Θ]
    (θ : Moments K m V × Ω → Θ) (hθ : Measurable θ)
    (θ' : Moments K m' V × Ω' → Θ) (hθ' : Measurable θ')
    (h : (ν.prod P).map (fun q => (moments W (residuals A q), θ (moments W q.1, q.2)))
      = (ν'.prod P').map (fun q => (moments W (residuals A' q), θ' (moments W q.1, q.2)))) :
    (ν.prod P).map (fun q => (residuals A q, θ (moments W q.1, q.2)))
      = (ν'.prod P').map (fun q => (residuals A' q, θ' (moments W q.1, q.2))) := by
  have hf : Measurable fun q : Data K m V × Ω => (residuals A q, θ (moments W q.1, q.2)) :=
    (measurable_residuals A).prodMk (hθ.comp measurable_state)
  have hf' : Measurable fun q : Data K m' V × Ω' => (residuals A' q, θ' (moments W q.1, q.2)) :=
    (measurable_residuals A').prodMk (hθ'.comp measurable_state)
  have hM : Measurable fun q : Data K T V × Θ => (moments W q.1, q.2) :=
    (measurable_moments.comp measurable_fst).prodMk measurable_snd
  have : IsProbabilityMeasure
      ((ν.prod P).map (fun q => (residuals A q, θ (moments W q.1, q.2)))) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure
      ((ν'.prod P').map (fun q => (residuals A' q, θ' (moments W q.1, q.2)))) :=
    (Measure.isProbabilityMeasure_map_iff hf'.aemeasurable).mpr inferInstance
  refine eq_of_moments_eq W _ _ (residuals_invariant A ν hν P θ hθ)
    (residuals_invariant A' ν' hν' P' θ' hθ') ?_
  rw [Measure.map_map hM hf, Measure.map_map hM hf']
  exact h

end general

section gaussian
variable {K b m m' T : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The `K` Gram matrices `E_kᵀE_k / b`; entry `(t,t)` is the fold mean of checkpoint `t`. -/
def gramK (E : Data K T (Rows b)) : Fin K → Fin T → Fin T → ℝ :=
  fun k s t => (∑ i, E k s i * E k t i) / b

lemma inner_eq_gramK (E : Data K T (Rows b)) (k : Fin K) (s t : Fin T) :
    ⟪E k s, E k t⟫ = b * gramK E k s t := by
  have h : ⟪E k s, E k t⟫ = ∑ i, E k s i * E k t i := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [h, gramK]
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · subst h0; simp
  · have hb : (b : ℝ) ≠ 0 := by positivity
    field_simp

/-- The diagonal of the Gram matrix of fold `k` holds the fold means of the squared losses. -/
lemma gramK_diag (E : Data K T (Rows b)) (k : Fin K) (t : Fin T) :
    gramK E k t t = foldMean (sqTable fun k => E k t) k := by
  unfold gramK foldMean sqTable
  congr 1
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

lemma proj_ones (y : Rows b) :
    (Submodule.span ℝ {ones b}).starProjection y = avg y • ones b := by
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · subst h0; exact Subsingleton.elim _ _
  · have hb : (b : ℝ) ≠ 0 := by positivity
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have h1 : ⟪y, ones b⟫ = ∑ i, y i := by simp [PiLp.inner_apply, ones]
    have h2 : ⟪ones b, ones b⟫ = (b : ℝ) := by rw [PiLp.inner_apply]; simp [ones]
    rw [inner_smul_right, inner_sub_left, real_inner_smul_left, h1, h2, avg,
      div_mul_cancel₀ _ hb, sub_self, mul_zero]

lemma measurable_gramK : Measurable (gramK : Data K T (Rows b) → _) := by
  refine Measurable.of_eval fun k => Measurable.of_eval fun s => Measurable.of_eval fun t => ?_
  unfold gramK; fun_prop

lemma measurable_avg : Measurable (avg : Rows b → ℝ) := by unfold avg; fun_prop

/-- **Keeping every checkpoint (no intercept).**  If the joint law of (the `K` Gram matrices of the
`T` checkpoints, target) is the same in two settings, so is the joint law of (all signed residuals
of all checkpoints, target). -/
theorem gaussian_checkpoints (Γ : Matrix (Fin m) (Fin m) ℝ) (Γ' : Matrix (Fin m') (Fin m') ℝ)
    (A : Fin T → Learner (⊥ : Submodule ℝ (Rows b)) K m Ω)
    (A' : Fin T → Learner (⊥ : Submodule ℝ (Rows b)) K m' Ω')
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {Θ : Type*} [MeasurableSpace Θ]
    (θ : Moments K m (Rows b) × Ω → Θ) (hθ : Measurable θ)
    (θ' : Moments K m' (Rows b) × Ω' → Θ) (hθ' : Measurable θ')
    (h : ((gaussData K b 0 Γ).prod P).map (fun q => (gramK (residuals A q), θ (moments ⊥ q.1, q.2)))
      = ((gaussData K b 0 Γ').prod P').map
          (fun q => (gramK (residuals A' q), θ' (moments ⊥ q.1, q.2)))) :
    ((gaussData K b 0 Γ).prod P).map (fun q => (residuals A q, θ (moments ⊥ q.1, q.2)))
      = ((gaussData K b 0 Γ').prod P').map (fun q => (residuals A' q, θ' (moments ⊥ q.1, q.2))) := by
  refine same_gram_same_tables A A' _ _ (fun O _ => gaussData_rot Γ O) (fun O _ => gaussData_rot Γ' O)
    P P' θ hθ θ' hθ' ?_
  set up : (Fin K → Fin T → Fin T → ℝ) × Θ → Moments K T (Rows b) × Θ :=
    fun p => ((fun k s t => b * p.1 k s t, fun _ _ => 0), p.2) with hup
  have hupm : Measurable up := by
    refine Measurable.prodMk (Measurable.prodMk ?_ measurable_const) measurable_snd
    refine Measurable.of_eval fun k => Measurable.of_eval fun s => Measurable.of_eval fun t => ?_
    have h0 : Measurable fun p : (Fin K → Fin T → Fin T → ℝ) × Θ => p.1 k s t :=
      (measurable_pi_apply t).comp ((measurable_pi_apply s).comp ((measurable_pi_apply k).comp
        measurable_fst))
    exact h0.const_mul (b : ℝ)
  have hE : ∀ E : Data K T (Rows b), moments (⊥ : Submodule ℝ (Rows b)) E
      = (fun k s t => b * gramK E k s t, fun _ _ => 0) := by
    intro E
    refine Prod.ext ?_ ?_
    · funext k s t; exact inner_eq_gramK E k s t
    · funext k s; simp [moments]
  have hg : Measurable fun q : Data K m (Rows b) × Ω =>
      (gramK (residuals A q), θ (moments ⊥ q.1, q.2)) :=
    (measurable_gramK.comp (measurable_residuals A)).prodMk (hθ.comp measurable_state)
  have hg' : Measurable fun q : Data K m' (Rows b) × Ω' =>
      (gramK (residuals A' q), θ' (moments ⊥ q.1, q.2)) :=
    (measurable_gramK.comp (measurable_residuals A')).prodMk (hθ'.comp measurable_state)
  have h' := congrArg (fun μ => μ.map up) h
  beta_reduce at h'
  rw [Measure.map_map hupm hg, Measure.map_map hupm hg'] at h'
  simp only [hE]
  exact h'

/-- **Keeping every checkpoint (rows with any mean, intercept).**  The Gram matrices are joined by
the fold averages of the residuals of each checkpoint. -/
theorem gaussian_checkpoints_intercept
    (μ : EuclideanSpace ℝ (Fin m)) (μ' : EuclideanSpace ℝ (Fin m'))
    (Γ : Matrix (Fin m) (Fin m) ℝ) (Γ' : Matrix (Fin m') (Fin m') ℝ)
    (A : Fin T → Learner (Submodule.span ℝ {ones b}) K m Ω)
    (A' : Fin T → Learner (Submodule.span ℝ {ones b}) K m' Ω')
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {Θ : Type*} [MeasurableSpace Θ]
    (θ : Moments K m (Rows b) × Ω → Θ) (hθ : Measurable θ)
    (θ' : Moments K m' (Rows b) × Ω' → Θ) (hθ' : Measurable θ')
    (h : ((gaussData K b μ Γ).prod P).map (fun q =>
          ((gramK (residuals A q), fun k t => avg (residuals A q k t)),
            θ (moments (Submodule.span ℝ {ones b}) q.1, q.2)))
      = ((gaussData K b μ' Γ').prod P').map (fun q =>
          ((gramK (residuals A' q), fun k t => avg (residuals A' q k t)),
            θ' (moments (Submodule.span ℝ {ones b}) q.1, q.2)))) :
    ((gaussData K b μ Γ).prod P).map
        (fun q => (residuals A q, θ (moments (Submodule.span ℝ {ones b}) q.1, q.2)))
      = ((gaussData K b μ' Γ').prod P').map
        (fun q => (residuals A' q, θ' (moments (Submodule.span ℝ {ones b}) q.1, q.2))) := by
  refine same_gram_same_tables A A' _ _
    (fun O hO => iid_rows_invariant μ Γ O
      (Or.inr fun k => hO k _ (Submodule.mem_span_singleton_self _)))
    (fun O hO => iid_rows_invariant μ' Γ' O
      (Or.inr fun k => hO k _ (Submodule.mem_span_singleton_self _)))
    P P' θ hθ θ' hθ' ?_
  set up : ((Fin K → Fin T → Fin T → ℝ) × (Fin K → Fin T → ℝ)) × Θ → Moments K T (Rows b) × Θ :=
    fun p => ((fun k s t => b * p.1.1 k s t, fun k t => p.1.2 k t • ones b), p.2) with hup
  have hupm : Measurable up := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) measurable_snd
    · refine Measurable.of_eval fun k => Measurable.of_eval fun s => Measurable.of_eval fun t => ?_
      have h0 : Measurable fun p : ((Fin K → Fin T → Fin T → ℝ) × (Fin K → Fin T → ℝ)) × Θ =>
          p.1.1 k s t :=
        (measurable_pi_apply t).comp ((measurable_pi_apply s).comp ((measurable_pi_apply k).comp
          (measurable_fst.comp measurable_fst)))
      exact h0.const_mul (b : ℝ)
    · refine Measurable.of_eval fun k => Measurable.of_eval fun t => ?_
      have h0 : Measurable fun p : ((Fin K → Fin T → Fin T → ℝ) × (Fin K → Fin T → ℝ)) × Θ =>
          p.1.2 k t :=
        (measurable_pi_apply t).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_fst))
      exact h0.smul_const (ones b)
  have hE : ∀ E : Data K T (Rows b), moments (Submodule.span ℝ {ones b}) E
      = (fun k s t => b * gramK E k s t, fun k t => avg (E k t) • ones b) := by
    intro E
    refine Prod.ext ?_ ?_
    · funext k s t; exact inner_eq_gramK E k s t
    · funext k s; exact proj_ones _
  have hav : Measurable fun E : Data K T (Rows b) => fun k t => avg (E k t) :=
    Measurable.of_eval fun k => Measurable.of_eval fun t =>
      measurable_avg.comp ((measurable_pi_apply t).comp (measurable_pi_apply k))
  have hg : Measurable fun q : Data K m (Rows b) × Ω =>
      ((gramK (residuals A q), fun k t => avg (residuals A q k t)),
        θ (moments (Submodule.span ℝ {ones b}) q.1, q.2)) :=
    ((measurable_gramK.comp (measurable_residuals A)).prodMk
      (hav.comp (measurable_residuals A))).prodMk (hθ.comp measurable_state)
  have hg' : Measurable fun q : Data K m' (Rows b) × Ω' =>
      ((gramK (residuals A' q), fun k t => avg (residuals A' q k t)),
        θ' (moments (Submodule.span ℝ {ones b}) q.1, q.2)) :=
    ((measurable_gramK.comp (measurable_residuals A')).prodMk
      (hav.comp (measurable_residuals A'))).prodMk (hθ'.comp measurable_state)
  have h' := congrArg (fun μ => μ.map up) h
  beta_reduce at h'
  rw [Measure.map_map hupm hg, Measure.map_map hupm hg'] at h'
  simp only [hE]
  exact h'

end gaussian

end CVTable

#print axioms CVTable.same_gram_same_tables
#print axioms CVTable.gaussian_checkpoints
#print axioms CVTable.gaussian_checkpoints_intercept
