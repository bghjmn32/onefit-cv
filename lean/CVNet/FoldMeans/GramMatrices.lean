import CVNet.FoldMeans.GaussianMain
/-! # Keeping every checkpoint: the tables carry only `K` Gram matrices

`A t`, `t < T`, are `T` second-moment learners sharing one seed, e.g. `T` checkpoints of one
training run.  All their validation residuals together are the array `E k t ∈ ℝ^b` (fold `k`,
checkpoint `t`).  `moments W E` collects, for each fold, the `T × T` matrix `⟪E k s, E k t⟫` and the
`W`-components (`W = ⊥`: nothing; `W` = constant vectors: the fold averages).

`same_gram_same_tables`: if two settings agree in the joint law of (these matrices, target), they
agree in the joint law of (all residuals of all checkpoints, target). -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace CVTable

section general
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {K m : ℕ}

/-- Two families of vectors with equal inner products, among themselves and with `W`, are exchanged
by one isometry fixing `W`. -/
lemma exists_act_family {m : ℕ} : ∀ (W : Submodule ℝ V) (x y : Fin m → V),
    (∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) → (∀ i, ∀ w ∈ W, ⟪x i, w⟫ = ⟪y i, w⟫) →
    ∃ O : fixer W, ∀ j, act O (x j) = y j := by
  induction m with
  | zero => intro W x y _ _; exact ⟨1, fun j => j.elim0⟩
  | succ m ih =>
    intro W x y hG hW
    have hn : ‖x 0‖ = ‖y 0‖ := by
      have h := hG 0 0
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    set R : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (x 0 - y 0))ᗮ.reflection with hR
    have hfix : ∀ w ∈ W, R w = w := by
      intro w hw
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, hW 0 w hw, sub_self]
    have hR0 : R (x 0) = y 0 := Submodule.reflection_sub hn
    have h1 : ∀ i j : Fin m, ⟪R (x i.succ), R (x j.succ)⟫ = ⟪y i.succ, y j.succ⟫ := by
      intro i j; rw [R.inner_map_map]; exact hG _ _
    have h2 : ∀ i : Fin m, ∀ w ∈ W ⊔ ℝ ∙ y 0, ⟪R (x i.succ), w⟫ = ⟪y i.succ, w⟫ := by
      intro i w hw
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      have e1 : ⟪R (x i.succ), u⟫ = ⟪y i.succ, u⟫ := by
        rw [← hW _ u hu]
        conv_lhs => rw [← hfix u hu]
        exact R.inner_map_map _ _
      have e2 : ⟪R (x i.succ), y 0⟫ = ⟪y i.succ, y 0⟫ := by
        conv_lhs => rw [← hR0]
        rw [R.inner_map_map]; exact hG _ _
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, e1, e2]
    obtain ⟨O, hO⟩ := ih (W ⊔ ℝ ∙ y 0) (fun j => R (x j.succ)) (fun j => y j.succ) h1 h2
    let R' : fixer W := ⟨Unitary.linearIsometryEquiv.symm R, fun w hw => hfix w hw⟩
    let O' : fixer W := ⟨(O : unitary (V →L[ℝ] V)), fun w hw => O.2 w (Submodule.mem_sup_left hw)⟩
    refine ⟨O' * R', fun j => ?_⟩
    rw [act_mul]
    refine Fin.cases ?_ (fun i => ?_) j
    · change act O (R (x 0)) = y 0
      rw [hR0]
      exact act_fix O (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    · exact hO i

/-- Equal `moments` means: same orbit of the group of foldwise isometries fixing `W`. -/
lemma exists_act_of_moments_eq {W : Submodule ℝ V} {E E' : Data K m V}
    (h : moments W E = moments W E') :
    ∃ O : Fin K → fixer W, (fun k j => act (O k) (E k j)) = E' := by
  have h1 : ∀ k i j, ⟪E k i, E k j⟫ = ⟪E' k i, E' k j⟫ := fun k i j =>
    congrFun (congrFun (congrFun (congrArg Prod.fst h) k) i) j
  have h2 : ∀ k i, W.starProjection (E k i) = W.starProjection (E' k i) := fun k i =>
    congrFun (congrFun (congrArg Prod.snd h) k) i
  have h3 : ∀ k i, ∀ w ∈ W, ⟪E k i, w⟫ = ⟪E' k i, w⟫ := by
    intro k i w hw
    have e : ∀ x : V, ⟪x, w⟫ = ⟪W.starProjection x, w⟫ := by
      intro x
      have := Submodule.starProjection_inner_eq_zero x w hw
      rw [inner_sub_left] at this
      linarith
    rw [e, h2, ← e]
  choose O hO using fun k => exists_act_family W (E k) (E' k) (h1 k) (h3 k)
  exact ⟨O, funext fun k => funext fun j => hO k j⟩

variable [MeasurableSpace V] [BorelSpace V]

/-- Rotate every fold of an array by its own isometry. -/
def rotAll {W : Submodule ℝ V} (O : Fin K → fixer W) (E : Data K m V) : Data K m V :=
  fun k j => act (O k) (E k j)

lemma measurable_rotAll {W : Submodule ℝ V} :
    Measurable fun p : (Fin K → fixer W) × Data K m V => rotAll p.1 p.2 := by
  refine Measurable.of_eval fun k => Measurable.of_eval fun j => ?_
  have hh : Measurable fun p : (Fin K → fixer W) × Data K m V => ((p.1 k, p.2 k j) : fixer W × V) :=
    ((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd))
  exact measurable_act.comp hh

/-- Probability that the array, after independent uniform rotations of its folds, lies in `A`. -/
def orbAvg (W : Submodule ℝ V) (A : Set (Data K m V)) (E : Data K m V) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin K => haarR W) {O | rotAll O E ∈ A}

lemma measurable_orbAvg (W : Submodule ℝ V) {A : Set (Data K m V)} (hA : MeasurableSet A) :
    Measurable (orbAvg W A) :=
  measurable_measure_prodMk_right (measurable_rotAll (W := W) hA)

omit [MeasurableSpace V] [BorelSpace V] in
lemma rotAll_mul {W : Submodule ℝ V} (O R : Fin K → fixer W) (E : Data K m V) :
    rotAll O (rotAll R E) = rotAll (O * R) E := rfl

lemma orbAvg_rotAll (W : Submodule ℝ V) (A : Set (Data K m V)) (R : Fin K → fixer W)
    (E : Data K m V) : orbAvg W A (rotAll R E) = orbAvg W A E := by
  unfold orbAvg
  have h : {O : Fin K → fixer W | rotAll O (rotAll R E) ∈ A}
      = (fun O => O * R) ⁻¹' {O | rotAll O E ∈ A} := by
    ext O; simp [rotAll_mul]
  have hinv : (Measure.pi fun _ : Fin K => haarR W).IsMulRightInvariant :=
    Measure.pi.isMulRightInvariant (fun _ : Fin K => haarR W)
  rw [h, measure_preimage_mul_right]

omit [MeasurableSpace V] [BorelSpace V] in
lemma continuous_moments (W : Submodule ℝ V) :
    Continuous (moments W : Data K m V → Moments K m V) := by
  have he : ∀ k i, Continuous fun Z : Data K m V => Z k i := fun k i =>
    (continuous_apply i).comp (continuous_apply k)
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun k => continuous_pi fun i => continuous_pi fun j =>
      (he k i).inner (he k j)
  · exact continuous_pi fun k => continuous_pi fun i => W.starProjection.continuous.comp (he k i)

lemma measurableSet_range_moments (W : Submodule ℝ V) :
    MeasurableSet (Set.range (moments W : Data K m V → Moments K m V)) := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have h : Set.range (moments W : Data K m V → Moments K m V)
      = ⋃ n : ℕ, moments W '' Metric.closedBall 0 n := by
    rw [← Set.image_iUnion, Metric.iUnion_closedBall_nat, Set.image_univ]
  rw [h]
  exact MeasurableSet.iUnion fun n =>
    ((isCompact_closedBall _ _).image (continuous_moments W)).measurableSet

/-- The orbit average is a measurable function of the Gram matrices (and `W`-components). -/
lemma exists_factor (W : Submodule ℝ V) {A : Set (Data K m V)} (hA : MeasurableSet A) :
    ∃ g : Moments K m V → ℝ≥0∞, Measurable g ∧ ∀ E, g (moments W E) = orbAvg W A E := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  set f : Data K m V → Moments K m V := moments W with hf
  have hfac : (orbAvg W A).FactorsThrough f := by
    intro E E' h
    obtain ⟨O, hO⟩ := exists_act_of_moments_eq h
    rw [← hO]
    exact (orbAvg_rotAll W A O E).symm
  refine ⟨Function.extend f (orbAvg W A) 0, ?_, fun E => hfac.extend_apply 0 E⟩
  have hfm : Measurable f := measurable_moments
  have hr : MeasurableSet (Set.range f) := measurableSet_range_moments W
  have hV : MeasurableSpace.CountablySeparated V := inferInstance
  have hM : MeasurableSpace.CountablyGenerated (Moments K m V) := by
    have h1 : MeasurableSpace.CountablyGenerated (Fin K → Fin m → Fin m → ℝ) := inferInstance
    have h2 : MeasurableSpace.CountablyGenerated (Fin K → Fin m → V) := inferInstance
    exact MeasurableSpace.instCountablyGeneratedProd
  have hS : MeasurableSingletonClass (Moments K m V) := inferInstance
  have hC : MeasurableSpace.CountablySeparated (Moments K m V) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  have hR : MeasurableSpace.CountablySeparated (Set.range f) :=
    MeasurableSpace.Subtype.countablySeparated
  intro s hs
  have h1 : MeasurableSet ((Function.extend f (orbAvg W A) 0 ⁻¹' s) ∩ Set.range f) := by
    rw [← hfm.measurableSet_preimage_iff_inter_range hr]
    have h2 : f ⁻¹' (Function.extend f (orbAvg W A) 0 ⁻¹' s) = orbAvg W A ⁻¹' s := by
      ext E
      simp only [Set.mem_preimage, hfac.extend_apply 0 E]
    rw [h2]
    exact measurable_orbAvg W hA hs
  have h3 : MeasurableSet ((Function.extend f (orbAvg W A) 0 ⁻¹' s) ∩ (Set.range f)ᶜ) := by
    by_cases h0 : (0 : ℝ≥0∞) ∈ s
    · have h4 : (Function.extend f (orbAvg W A) 0 ⁻¹' s) ∩ (Set.range f)ᶜ = (Set.range f)ᶜ := by
        refine Set.inter_eq_right.mpr fun p hp => ?_
        rw [Set.mem_preimage, Function.extend_apply' _ _ _ (by simpa using hp)]
        exact h0
      rw [h4]; exact hr.compl
    · have h4 : (Function.extend f (orbAvg W A) 0 ⁻¹' s) ∩ (Set.range f)ᶜ = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp => h0 ?_
        have h5 := hp.1
        rw [Set.mem_preimage, Function.extend_apply' _ _ _ (by simpa using hp.2)] at h5
        exact h5
      rw [h4]; exact MeasurableSet.empty
  rw [← Set.inter_union_compl (Function.extend f (orbAvg W A) 0 ⁻¹' s) (Set.range f)]
  exact h1.union h3

/-- For a law that is invariant under foldwise rotations, the probability of a rectangle is the
integral of the orbit average. -/
lemma measure_rect {T : Type*} [MeasurableSpace T] (W : Submodule ℝ V)
    (ρ : Measure (Data K m V × T)) [IsProbabilityMeasure ρ]
    (hρ : ∀ O : Fin K → fixer W, ρ.map (fun q => (rotAll O q.1, q.2)) = ρ)
    {A : Set (Data K m V)} (hA : MeasurableSet A) {B : Set T} (hB : MeasurableSet B) :
    ρ (A ×ˢ B) = ∫⁻ q, B.indicator 1 q.2 * orbAvg W A q.1 ∂ρ := by
  have hΨ : Measurable fun r : (Data K m V × T) × (Fin K → fixer W) =>
      ((rotAll r.2 r.1.1, r.1.2) : Data K m V × T) :=
    (measurable_rotAll.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst)
  have hS := hΨ (hA.prod hB)
  have h1 : (ρ.prod (Measure.pi fun _ : Fin K => haarR W))
      ((fun r : (Data K m V × T) × (Fin K → fixer W) =>
        ((rotAll r.2 r.1.1, r.1.2) : Data K m V × T)) ⁻¹' (A ×ˢ B)) = ρ (A ×ˢ B) := by
    rw [Measure.prod_apply_symm hS]
    have h : ∀ O : Fin K → fixer W, ρ ((fun q => (q, O)) ⁻¹'
        ((fun r : (Data K m V × T) × (Fin K → fixer W) =>
          ((rotAll r.2 r.1.1, r.1.2) : Data K m V × T)) ⁻¹' (A ×ˢ B))) = ρ (A ×ˢ B) := by
      intro O
      have hm : Measurable fun q : Data K m V × T => ((rotAll O q.1, q.2) : Data K m V × T) :=
        hΨ.comp (measurable_id.prodMk measurable_const)
      conv_rhs => rw [← hρ O, Measure.map_apply hm (hA.prod hB)]
      rfl
    simp [h]
  rw [← h1, Measure.prod_apply hS]
  refine lintegral_congr fun q => ?_
  by_cases hq : q.2 ∈ B
  · rw [Set.indicator_of_mem hq, Pi.one_apply, one_mul]
    unfold orbAvg
    congr 1
    ext O; simp [hq]
  · rw [Set.indicator_of_notMem hq, zero_mul]
    have h : (Prod.mk q ⁻¹' ((fun r : (Data K m V × T) × (Fin K → fixer W) =>
        ((rotAll r.2 r.1.1, r.1.2) : Data K m V × T)) ⁻¹' (A ×ˢ B))) = ∅ := by
      ext O; simp [hq]
    rw [h, measure_empty]

/-- **Only the Gram matrices matter.**  Two rotation-invariant laws of (array, statistic) with the
same law of (foldwise Gram matrices and `W`-components, statistic) are equal. -/
theorem eq_of_moments_eq {T : Type*} [MeasurableSpace T] (W : Submodule ℝ V)
    (ρ ρ' : Measure (Data K m V × T)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (hρ : ∀ O : Fin K → fixer W, ρ.map (fun q => (rotAll O q.1, q.2)) = ρ)
    (hρ' : ∀ O : Fin K → fixer W, ρ'.map (fun q => (rotAll O q.1, q.2)) = ρ')
    (h : ρ.map (fun q => (moments W q.1, q.2)) = ρ'.map (fun q => (moments W q.1, q.2))) :
    ρ = ρ' := by
  refine Measure.ext_prod fun {A B} hA hB => ?_
  obtain ⟨g, hg, hgE⟩ := exists_factor (K := K) (m := m) W hA
  have hM : Measurable fun q : Data K m V × T => (moments W q.1, q.2) :=
    (measurable_moments.comp measurable_fst).prodMk measurable_snd
  have hG : Measurable fun p : Moments K m V × T => B.indicator (1 : T → ℝ≥0∞) p.2 * g p.1 :=
    ((measurable_one.indicator hB).comp measurable_snd).mul (hg.comp measurable_fst)
  have key : ∀ (σ : Measure (Data K m V × T)) [IsProbabilityMeasure σ],
      (∀ O : Fin K → fixer W, σ.map (fun q => (rotAll O q.1, q.2)) = σ) →
      σ (A ×ˢ B) = ∫⁻ p, B.indicator (1 : T → ℝ≥0∞) p.2 * g p.1
        ∂(σ.map (fun q => (moments W q.1, q.2))) := by
    intro σ _ hσ
    rw [measure_rect W σ hσ hA hB, lintegral_map hG hM]
    refine lintegral_congr fun q => ?_
    rw [hgE]
  rw [key ρ hρ, key ρ' hρ', h]

end general

end CVTable
