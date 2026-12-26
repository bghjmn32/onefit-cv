import CVNet.FoldMeans.LengthBound
import CVNet.FoldMeans.ErrorCounts
/-! # Statements for i.i.d. rows

`gaussData K b μ Γ`: `K` folds of `b` independent rows from `N(μ,Γ)` on `ℝ^m`, stored by columns.
A regression with `d` features uses `m = d + 1` columns (features and response).

1. `gaussian_table_from_foldMeans`   squared losses, any `Γ`, any second-moment learner;
2. `gaussian_same_foldMeans_same_table`   two populations, two learners;
3. `gaussian_length_lower_bound`   finite-sample length bound for confidence sets reading the table;
4. `gaussian_residual_law_intercept`   learners with an intercept, rows with any mean;
5. `zeroOne_table_from_counts`   0–1 losses, any order-free learner, any i.i.d. rows. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace CVTable

variable {K b m m' : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- `K` folds of `b` i.i.d. rows `N(μ,Γ)`, stored by columns. -/
def gaussData (K b : ℕ) {m : ℕ} (μ : EuclideanSpace ℝ (Fin m)) (Γ : Matrix (Fin m) (Fin m) ℝ) :
    Measure (Data K m (Rows b)) :=
  (Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => multivariateGaussian μ Γ).map toCols

instance (μ : EuclideanSpace ℝ (Fin m)) (Γ : Matrix (Fin m) (Fin m) ℝ) :
    IsProbabilityMeasure (gaussData K b μ Γ) := by unfold gaussData; infer_instance

lemma gaussData_rot (Γ : Matrix (Fin m) (Fin m) ℝ) (O : Fin K → Rows b ≃ₗᵢ[ℝ] Rows b) :
    (gaussData K b 0 Γ).map (fun Z k j => O k (Z k j)) = gaussData K b 0 Γ :=
  iid_rows_invariant 0 Γ O (Or.inl rfl)

/-- **1.** The joint law of (squared-loss table, target) is a fixed function of the joint law of
(`K` fold means, target): the recipe `rebuild` knows neither `Γ` nor the learner. -/
theorem gaussian_table_from_foldMeans (Γ : Matrix (Fin m) (Fin m) ℝ)
    (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Type*} [MeasurableSpace Θ] (θ : Moments K m (Rows b) × Ω → Θ) (hθ : Measurable θ) :
    ((gaussData K b 0 Γ).prod P).map (fun q => (sqTable (A.residual q), θ (moments ⊥ q.1, q.2)))
      = ((((gaussData K b 0 Γ).prod P).map (fun q => (foldMean (sqTable (A.residual q)),
            θ (moments ⊥ q.1, q.2)))).prod
          (Measure.pi fun _ : Fin K => stdGaussian (Rows b))).map
        (fun r => (rebuild r.1.1 r.2, r.1.2)) :=
  A.table_from_foldMeans _ (gaussData_rot Γ) P θ hθ

/-- **2.** Two settings whose (`K` fold means, target) agree in law have (table, target) that agree
in law. -/
theorem gaussian_same_foldMeans_same_table (Γ : Matrix (Fin m) (Fin m) ℝ)
    (Γ' : Matrix (Fin m') (Fin m') ℝ)
    (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (A' : Learner (⊥ : Submodule ℝ (Rows b)) K m' Ω')
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    {Θ : Type*} [MeasurableSpace Θ]
    (θ : Moments K m (Rows b) × Ω → Θ) (hθ : Measurable θ)
    (θ' : Moments K m' (Rows b) × Ω' → Θ) (hθ' : Measurable θ')
    (h : ((gaussData K b 0 Γ).prod P).map
          (fun q => (foldMean (sqTable (A.residual q)), θ (moments ⊥ q.1, q.2)))
      = ((gaussData K b 0 Γ').prod P').map
          (fun q => (foldMean (sqTable (A'.residual q)), θ' (moments ⊥ q.1, q.2)))) :
    ((gaussData K b 0 Γ).prod P).map (fun q => (sqTable (A.residual q), θ (moments ⊥ q.1, q.2)))
      = ((gaussData K b 0 Γ').prod P').map
          (fun q => (sqTable (A'.residual q), θ' (moments ⊥ q.1, q.2))) :=
  same_foldMeans_same_table A A' _ _ (gaussData_rot Γ) (gaussData_rot Γ') P P' θ hθ θ' hθ' h

/-- **3.** A confidence set `C(table, seed)` that covers the target with probability at least `c` in
world `A` has expected length at least `κ c - τ(everything)` in world `B`, for every certificate
`(κ, τ)` about the `K` fold means. -/
theorem gaussian_length_lower_bound (Γ : Matrix (Fin m) (Fin m) ℝ) (Γ' : Matrix (Fin m') (Fin m') ℝ)
    (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (B : Learner (⊥ : Submodule ℝ (Rows b)) K m' Ω')
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (θ : Moments K m (Rows b) × Ω → ℝ) (hθ : Measurable θ)
    {Ξ : Type*} [MeasurableSpace Ξ] (S : Measure Ξ) [IsProbabilityMeasure S]
    (C : Set (((Fin K → Fin b → ℝ) × Ξ) × ℝ)) (hC : MeasurableSet C)
    (κ c : ℝ≥0∞) (τ : Measure ((Fin K → ℝ) × ℝ))
    (hτ : κ • ((gaussData K b 0 Γ).prod P).map
            (fun q => (foldMean (sqTable (A.residual q)), θ (moments ⊥ q.1, q.2)))
      ≤ τ + (((gaussData K b 0 Γ').prod P').map
            (fun q => foldMean (sqTable (B.residual q)))).prod volume)
    (hcov : c ≤ (((gaussData K b 0 Γ).prod P).prod S)
          {r | ((sqTable (A.residual r.1), r.2), θ (moments ⊥ r.1.1, r.1.2)) ∈ C}) :
    κ * c ≤ τ Set.univ + ∫⁻ r, volume {t | ((sqTable (B.residual r.1), r.2), t) ∈ C}
          ∂(((gaussData K b 0 Γ').prod P').prod S) :=
  (mul_le_mul_right hcov κ).trans
    (length_lower_bound A B _ _ (gaussData_rot Γ) (gaussData_rot Γ') P P' θ hθ S C hC κ τ hτ)

/-- Which rules are `Learner`s: the squared training error of any linear predictor (coefficients `a`
in the columns) is a function of the second moments of the training folds, so every penalised
least-squares criterion, every gradient of it, and hence ridge, lasso, elastic net, minimum-norm
least squares and any number of gradient steps read the data through `moments`. -/
theorem train_error_eq_moments (Z : Data K m (Rows b)) (k : Fin K) (a : Fin m → ℝ) :
    ∑ l ∈ Finset.univ.erase k, ∑ i, ((∑ j, a j • Z l j : Rows b) i) ^ 2
      = ∑ l ∈ Finset.univ.erase k, ∑ i, ∑ j,
          a i * a j * (moments (⊥ : Submodule ℝ (Rows b)) Z).1 l i j := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, moments]
  ring

/-- **4.** Rows with any mean, learners with an intercept: jointly with the second moments, the fold
averages of the columns and the seed, each fold's residual vector keeps its average and its
centred length; the centred direction is uniform and independent. -/
theorem gaussian_residual_law_intercept (μ : EuclideanSpace ℝ (Fin m))
    (Γ : Matrix (Fin m) (Fin m) ℝ) (A : Learner (Submodule.span ℝ {ones b}) K m Ω)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ((gaussData K b μ Γ).prod P).map
        (fun q => (A.residual q, (moments (Submodule.span ℝ {ones b}) q.1, q.2)))
      = (((gaussData K b μ Γ).prod P).prod (Measure.pi fun _ : Fin K => stdGaussian (Rows b))).map
          (fun r => (fun k => redirect (Submodule.span ℝ {ones b}) (A.residual r.1 k) (r.2 k),
            (moments (Submodule.span ℝ {ones b}) r.1.1, r.1.2))) :=
  A.residual_law _ (fun O hO => iid_rows_invariant μ Γ O
    (Or.inr fun k => hO k _ (Submodule.mem_span_singleton_self _))) P

/-- The average of a fold's vector. -/
def avg (x : Rows b) : ℝ := (∑ i, x i) / b

/-- `redirect` for the constant vectors: average kept, centred part rescaled from `g`. -/
theorem redirect_ones (x g : Rows b) (i : Fin b) :
    redirect (Submodule.span ℝ {ones b}) x g i
      = avg x + ‖x - avg x • ones b‖ / ‖g - avg g • ones b‖ * (g i - avg g) := by
  have hb : (b : ℝ) ≠ 0 := by
    have : 0 < b := i.pos
    positivity
  have hproj : ∀ y : Rows b, (Submodule.span ℝ {ones b}).starProjection y = avg y • ones b := by
    intro y
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have h1 : ⟪y, ones b⟫ = ∑ i, y i := by simp [PiLp.inner_apply, ones]
    have h2 : ⟪ones b, ones b⟫ = (b : ℝ) := by rw [PiLp.inner_apply]; simp [ones]
    rw [inner_smul_right, inner_sub_left, real_inner_smul_left, h1, h2, avg,
      div_mul_cancel₀ _ hb, sub_self, mul_zero]
  simp only [redirect, perp, hproj]
  simp [ones]

/-- Data rows drawn independently from one law are exchangeable within folds. -/
lemma iid_shuffle {𝒵 : Type*} [MeasurableSpace 𝒵] (Q : Measure 𝒵) [IsProbabilityMeasure Q]
    (σ : Fin K → Equiv.Perm (Fin b)) :
    (Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q).map (fun z k i => z k (σ k i))
      = Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q := by
  have hone : ∀ τ : Equiv.Perm (Fin b), (Measure.pi fun _ : Fin b => Q).map (fun z i => z (τ i))
      = Measure.pi fun _ : Fin b => Q := by
    intro τ
    have hm : Measurable fun (z : Fin b → 𝒵) i => z (τ i) :=
      Measurable.of_eval fun i => measurable_pi_apply (τ i)
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hm (.univ_pi hs)]
    have hpre : (fun (z : Fin b → 𝒵) i => z (τ i)) ⁻¹' (Set.univ.pi s)
        = Set.univ.pi fun i => s (τ.symm i) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h i => by simpa using h (τ.symm i), fun h i => by simpa using h (τ i)⟩
    rw [hpre, Measure.pi_pi]
    exact Equiv.prod_comp τ.symm fun i => Q (s i)
  have h := Measure.pi_map_pi (μ := fun _ : Fin K => Measure.pi fun _ : Fin b => Q)
    (f := fun k z i => z (σ k i))
    (fun k => (Measurable.of_eval fun i => measurable_pi_apply (σ k i)).aemeasurable)
  rw [h]
  congr 1
  funext k
  exact hone (σ k)

/-- **5.** 0–1 losses.  Rows i.i.d. from any law `Q`; `st` collects everything the training produces
(the `K` models, their true error rates, the seed) and does not depend on the order of the rows
inside a fold; `err k` says whether model `k` errs on a row.  Jointly with `st`, the 0–1 table has
the law of its `K` error counts written out and reshuffled uniformly inside each fold. -/
theorem zeroOne_table_from_counts {𝒵 𝒮 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒮]
    (Q : Measure 𝒵) [IsProbabilityMeasure Q] (P : Measure Ω) [IsProbabilityMeasure P]
    (st : (Fin K → Fin b → 𝒵) × Ω → 𝒮) (hst : Measurable st)
    (hsym : ∀ (σ : Fin K → Equiv.Perm (Fin b)) z ω, st (fun k i => z k (σ k i), ω) = st (z, ω))
    (err : Fin K → 𝒮 × 𝒵 → Bool) (herr : ∀ k, Measurable (err k)) :
    ((Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q).prod P).map
        (fun q => ((fun k i => err k (st q, q.1 k i)), st q))
      = ((((Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q).prod P).map
          (fun q => ((fun k i => err k (st q, q.1 k i)), st q))).prod
            (Measure.pi fun _ : Fin K => unif b)).map
          (fun r => (fun k i => canon b (count (r.1.1 k)) (r.2 k i), r.1.2)) := by
  set ν := Measure.pi fun _ : Fin K => Measure.pi fun _ : Fin b => Q with hν
  set f : (Fin K → Fin b → 𝒵) × Ω → (Fin K → Fin b → Bool) × 𝒮 :=
    fun q => ((fun k i => err k (st q, q.1 k i)), st q) with hfdef
  have hz : ∀ k i, Measurable fun q : (Fin K → Fin b → 𝒵) × Ω => q.1 k i := fun k i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_fst)
  have hf : Measurable f :=
    (Measurable.of_eval fun k => Measurable.of_eval fun i =>
      (herr k).comp (hst.prodMk (hz k i))).prodMk hst
  refine (invariant_shuffle ((ν.prod P).map f) fun σ => ?_).symm
  have hperm : Measurable fun q : (Fin K → Fin b → Bool) × 𝒮 =>
      ((fun k i => q.1 k (σ k i), q.2) : (Fin K → Fin b → Bool) × 𝒮) :=
    (Measurable.of_eval fun k => Measurable.of_eval fun i => (measurable_pi_apply (σ k i)).comp
      ((measurable_pi_apply k).comp measurable_fst)).prodMk measurable_snd
  have hrot : Measurable fun (z : Fin K → Fin b → 𝒵) k i => z k (σ k i) :=
    Measurable.of_eval fun k => Measurable.of_eval fun i =>
      (measurable_pi_apply (σ k i)).comp (measurable_pi_apply k)
  have hcomm : (fun q : (Fin K → Fin b → Bool) × 𝒮 =>
        ((fun k i => q.1 k (σ k i), q.2) : (Fin K → Fin b → Bool) × 𝒮)) ∘ f
      = f ∘ Prod.map (fun (z : Fin K → Fin b → 𝒵) k i => z k (σ k i)) id := by
    funext q
    have hs : st (fun k i => q.1 k (σ k i), q.2) = st q := hsym σ q.1 q.2
    refine Prod.ext ?_ ?_
    · funext k i
      simp only [hfdef, Function.comp_apply, Prod.map, id]
      rw [hs]
    · simp only [hfdef, Function.comp_apply, Prod.map, id]
      rw [hs]
  rw [Measure.map_map hperm hf, hcomm, ← Measure.map_map hf (hrot.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hrot measurable_id, hν, iid_shuffle Q σ, Measure.map_id]

end CVTable

#print axioms CVTable.gaussian_table_from_foldMeans
#print axioms CVTable.gaussian_same_foldMeans_same_table
#print axioms CVTable.gaussian_length_lower_bound
#print axioms CVTable.train_error_eq_moments
#print axioms CVTable.gaussian_residual_law_intercept
#print axioms CVTable.redirect_ones
#print axioms CVTable.zeroOne_table_from_counts
