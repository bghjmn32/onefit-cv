import CVNet.FoldMeans.Checkpoints
/-! # Length lower bound when every checkpoint is kept

`gram_length_lower_bound` (any `W`) and `checkpoints_length_lower_bound` (Gaussian rows, no
intercept): a confidence set computed from all signed residuals of all `T` checkpoints and a seed.
For every multiplier `κ` and every measure `τ` on (`K` Gram matrices, target) with
`κ · law_A(Gram, target) ≤ τ + law_B(Gram) ⊗ length`,

  `κ · P_A(target ∈ C) ≤ τ(everything) + E_B |C|`. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace CVTable

section general
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K T : ℕ}

/-- Average of `a` over independent uniform rotations of the folds. -/
def rotAvg (W : Submodule ℝ V) {S : Type*} (a : Data K T V × S → ℝ≥0∞) (q : Data K T V × S) : ℝ≥0∞ :=
  ∫⁻ O, a (rotAll O q.1, q.2) ∂(Measure.pi fun _ : Fin K => haarR W)

lemma measurable_rot_pair (W : Submodule ℝ V) {S : Type*} [MeasurableSpace S] :
    Measurable fun p : (Data K T V × S) × (Fin K → fixer W) =>
      ((rotAll p.2 p.1.1, p.1.2) : Data K T V × S) :=
  (measurable_rotAll.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).prodMk
    (measurable_snd.comp measurable_fst)

lemma measurable_rotAvg (W : Submodule ℝ V) {S : Type*} [MeasurableSpace S]
    {a : Data K T V × S → ℝ≥0∞} (ha : Measurable a) : Measurable (rotAvg W a) :=
  (ha.comp (measurable_rot_pair W)).lintegral_prod_right'

omit [BorelSpace V] in
lemma rotAvg_le_one (W : Submodule ℝ V) [BorelSpace V] {S : Type*} {a : Data K T V × S → ℝ≥0∞}
    (ha : ∀ q, a q ≤ 1) (q : Data K T V × S) : rotAvg W a q ≤ 1 := by
  unfold rotAvg
  calc _ ≤ ∫⁻ _, 1 ∂(Measure.pi fun _ : Fin K => haarR W) := lintegral_mono fun O => ha _
    _ = 1 := by simp

omit [BorelSpace V] in
lemma rotAvg_rotAll (W : Submodule ℝ V) {S : Type*} (a : Data K T V × S → ℝ≥0∞)
    [BorelSpace V] (R : Fin K → fixer W) (E : Data K T V) (s : S) :
    rotAvg W a (rotAll R E, s) = rotAvg W a (E, s) := by
  have hinv : (Measure.pi fun _ : Fin K => haarR W).IsMulRightInvariant :=
    Measure.pi.isMulRightInvariant (fun _ : Fin K => haarR W)
  unfold rotAvg
  exact lintegral_mul_right_eq_self (μ := Measure.pi fun _ : Fin K => haarR W)
    (fun O : Fin K → fixer W => a (rotAll O E, s)) R

/-- For a rotation-invariant law, averaging the integrand over rotations changes nothing. -/
lemma lintegral_rotAvg (W : Submodule ℝ V) {S : Type*} [MeasurableSpace S]
    (ρ : Measure (Data K T V × S)) [SFinite ρ]
    (hρ : ∀ O : Fin K → fixer W, ρ.map (fun q => (rotAll O q.1, q.2)) = ρ)
    {a : Data K T V × S → ℝ≥0∞} (ha : Measurable a) :
    ∫⁻ q, rotAvg W a q ∂ρ = ∫⁻ q, a q ∂ρ := by
  unfold rotAvg
  have hswap := lintegral_lintegral_swap (μ := ρ) (ν := Measure.pi fun _ : Fin K => haarR W)
    (f := fun q O => a (rotAll O q.1, q.2)) (ha.comp (measurable_rot_pair W)).aemeasurable
  rw [hswap]
  have h : ∀ O : Fin K → fixer W, ∫⁻ q, a (rotAll O q.1, q.2) ∂ρ = ∫⁻ q, a q ∂ρ := by
    intro O
    have hm : Measurable fun q : Data K T V × S => ((rotAll O q.1, q.2) : Data K T V × S) :=
      (measurable_rot_pair W).comp (measurable_id.prodMk measurable_const)
    conv_rhs => rw [← hρ O]
    exact (lintegral_map ha hm).symm
  simp [h]

/-- A rotation-invariant measurable function of (array, real) is a measurable function of
(Gram matrices and `W`-components, real). -/
lemma exists_factor_real (W : Submodule ℝ V) {F : Data K T V × ℝ → ℝ≥0∞} (hF : Measurable F)
    (hinv : ∀ (O : Fin K → fixer W) E x, F (rotAll O E, x) = F (E, x)) :
    ∃ g : Moments K T V × ℝ → ℝ≥0∞, Measurable g ∧ ∀ E x, g (moments W E, x) = F (E, x) := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  set f : Data K T V × ℝ → Moments K T V × ℝ := fun q => (moments W q.1, q.2) with hf
  have hfac : F.FactorsThrough f := by
    rintro ⟨E, x⟩ ⟨E', x'⟩ h
    have hx : x = x' := congrArg Prod.snd h
    obtain ⟨O, hO⟩ := exists_act_of_moments_eq (W := W) (congrArg Prod.fst h)
    subst hx
    have hO' : rotAll O E = E' := hO
    rw [← hO']
    exact (hinv O E x).symm
  refine ⟨Function.extend f F 0, ?_, fun E x => hfac.extend_apply 0 (E, x)⟩
  have hfm : Measurable f := (measurable_moments.comp measurable_fst).prodMk measurable_snd
  have hr : MeasurableSet (Set.range f) := by
    have h : Set.range f = Set.range (moments W : Data K T V → Moments K T V) ×ˢ Set.univ := by
      ext ⟨p, x⟩
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨⟨q.1, congrArg Prod.fst hq⟩, Set.mem_univ _⟩
      · rintro ⟨⟨E, hE⟩, _⟩
        exact ⟨(E, x), Prod.ext hE rfl⟩
    rw [h]; exact (measurableSet_range_moments W).prod MeasurableSet.univ
  have hM : MeasurableSpace.CountablyGenerated (Moments K T V × ℝ) := by
    have h1 : MeasurableSpace.CountablyGenerated (Fin K → Fin T → Fin T → ℝ) := inferInstance
    have h2 : MeasurableSpace.CountablyGenerated (Fin K → Fin T → V) := inferInstance
    have h3 : MeasurableSpace.CountablyGenerated (Moments K T V) :=
      MeasurableSpace.instCountablyGeneratedProd
    exact MeasurableSpace.instCountablyGeneratedProd
  have hS0 : MeasurableSingletonClass (Moments K T V) := inferInstance
  have hS : MeasurableSingletonClass (Moments K T V × ℝ) := Prod.instMeasurableSingletonClass
  have hC : MeasurableSpace.CountablySeparated (Moments K T V × ℝ) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  have hR : MeasurableSpace.CountablySeparated (Set.range f) :=
    MeasurableSpace.Subtype.countablySeparated
  intro s hs
  have h1 : MeasurableSet ((Function.extend f F 0 ⁻¹' s) ∩ Set.range f) := by
    rw [← hfm.measurableSet_preimage_iff_inter_range hr]
    have h2 : f ⁻¹' (Function.extend f F 0 ⁻¹' s) = F ⁻¹' s := by
      ext E
      simp only [Set.mem_preimage, hfac.extend_apply 0 E]
    rw [h2]
    exact hF hs
  have h3 : MeasurableSet ((Function.extend f F 0 ⁻¹' s) ∩ (Set.range f)ᶜ) := by
    by_cases h0 : (0 : ℝ≥0∞) ∈ s
    · have h4 : (Function.extend f F 0 ⁻¹' s) ∩ (Set.range f)ᶜ = (Set.range f)ᶜ := by
        refine Set.inter_eq_right.mpr fun p hp => ?_
        rw [Set.mem_preimage, Function.extend_apply' _ _ _ (by simpa using hp)]
        exact h0
      rw [h4]; exact hr.compl
    · have h4 : (Function.extend f F 0 ⁻¹' s) ∩ (Set.range f)ᶜ = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp => h0 ?_
        have h5 := hp.1
        rw [Set.mem_preimage, Function.extend_apply' _ _ _ (by simpa using hp.2)] at h5
        exact h5
      rw [h4]; exact MeasurableSet.empty
  rw [← Set.inter_union_compl (Function.extend f F 0 ⁻¹' s) (Set.range f)]
  exact h1.union h3

/-- **Length lower bound from a certificate about Gram matrices.** -/
theorem gram_length_lower_bound (W : Submodule ℝ V)
    (ρA : Measure (Data K T V × ℝ)) [IsProbabilityMeasure ρA]
    (hρA : ∀ O : Fin K → fixer W, ρA.map (fun q => (rotAll O q.1, q.2)) = ρA)
    (ρB : Measure (Data K T V)) [IsProbabilityMeasure ρB]
    (hρB : ∀ O : Fin K → fixer W, ρB.map (rotAll O) = ρB)
    {Ξ : Type*} [MeasurableSpace Ξ] (S : Measure Ξ) [IsProbabilityMeasure S]
    (C : Set ((Data K T V × Ξ) × ℝ)) (hC : MeasurableSet C)
    (κ : ℝ≥0∞) (τ : Measure (Moments K T V × ℝ))
    (hτ : κ • ρA.map (fun q => (moments W q.1, q.2)) ≤ τ + (ρB.map (moments W)).prod volume) :
    κ * (ρA.prod S) {r | ((r.1.1, r.2), r.1.2) ∈ C}
      ≤ τ Set.univ + ∫⁻ r, volume {x | (r, x) ∈ C} ∂(ρB.prod S) := by
  -- acceptance probability over the seed
  set a : Data K T V × ℝ → ℝ≥0∞ := fun q => S {ξ | ((q.1, ξ), q.2) ∈ C} with ha
  have hCq : MeasurableSet {r : (Data K T V × ℝ) × Ξ | ((r.1.1, r.2), r.1.2) ∈ C} :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)) hC
  have ham : Measurable a := measurable_measure_prodMk_left hCq
  have ha1 : ∀ q, a q ≤ 1 := fun q => prob_le_one
  obtain ⟨g, hg, hgF⟩ := exists_factor_real W (measurable_rotAvg W ham)
    (fun O E x => rotAvg_rotAll W a O E x)
  have hMm : Measurable fun q : Data K T V × ℝ => (moments W q.1, q.2) :=
    (measurable_moments.comp measurable_fst).prodMk measurable_snd
  set g1 : Moments K T V × ℝ → ℝ≥0∞ := fun p => min (g p) 1 with hg1
  have hg1m : Measurable g1 := hg.min measurable_const
  have hg1F : ∀ q : Data K T V × ℝ, g1 (moments W q.1, q.2) = rotAvg W a q := by
    intro q
    change min (g (moments W q.1, q.2)) 1 = _
    rw [hgF]
    exact min_eq_left (rotAvg_le_one W ha1 _)
  -- world A
  have eA : (ρA.prod S) {r | ((r.1.1, r.2), r.1.2) ∈ C}
      = ∫⁻ p, g1 p ∂(ρA.map (fun q => (moments W q.1, q.2))) := by
    rw [Measure.prod_apply hCq, lintegral_map hg1m hMm]
    simp only [hg1F]
    rw [lintegral_rotAvg W ρA hρA ham]
    rfl
  -- world B
  have hBv : ∀ O : Fin K → fixer W,
      (ρB.prod (volume : Measure ℝ)).map (fun q => (rotAll O q.1, q.2)) = ρB.prod volume := by
    intro O
    have hr : Measurable (rotAll O : Data K T V → Data K T V) :=
      measurable_rotAll.comp (measurable_const.prodMk measurable_id)
    have h := Measure.map_prod_map ρB (volume : Measure ℝ) hr measurable_id
    rw [hρB O, Measure.map_id] at h
    exact h.symm
  have eB : ∫⁻ r, volume {x | (r, x) ∈ C} ∂(ρB.prod S)
      = ∫⁻ p, g1 p ∂((ρB.map (moments W)).prod volume) := by
    have hsplit : (ρB.map (moments W)).prod (volume : Measure ℝ)
        = (ρB.prod volume).map (fun q => (moments W q.1, q.2)) := by
      have h := Measure.map_prod_map ρB (volume : Measure ℝ)
        (measurable_moments (W := W) (K := K) (m := T)) measurable_id
      rw [Measure.map_id] at h
      exact h
    rw [hsplit, lintegral_map hg1m hMm]
    simp only [hg1F]
    rw [lintegral_rotAvg W _ hBv ham]
    have hlen : Measurable fun r : Data K T V × Ξ => volume {x : ℝ | (r, x) ∈ C} :=
      measurable_measure_prodMk_left hC
    rw [lintegral_prod _ hlen.aemeasurable, lintegral_prod _ ham.aemeasurable]
    refine lintegral_congr fun E => ?_
    have hE : MeasurableSet {p : Ξ × ℝ | ((E, p.1), p.2) ∈ C} :=
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hC
    have e1 := Measure.prod_apply (μ := S) (ν := (volume : Measure ℝ)) hE
    have e2 := Measure.prod_apply_symm (μ := S) (ν := (volume : Measure ℝ)) hE
    exact e1.symm.trans e2
  have hk : κ * ∫⁻ p, g1 p ∂(ρA.map (fun q => (moments W q.1, q.2)))
      = ∫⁻ p, g1 p ∂(κ • ρA.map (fun q => (moments W q.1, q.2))) := by
    rw [lintegral_smul_measure, smul_eq_mul]
  rw [eA, eB, hk]
  calc ∫⁻ p, g1 p ∂(κ • ρA.map (fun q => (moments W q.1, q.2)))
      ≤ ∫⁻ p, g1 p ∂(τ + (ρB.map (moments W)).prod volume) := lintegral_mono' hτ le_rfl
    _ = ∫⁻ p, g1 p ∂τ + ∫⁻ p, g1 p ∂((ρB.map (moments W)).prod volume) :=
        lintegral_add_measure _ _ _
    _ ≤ τ Set.univ + ∫⁻ p, g1 p ∂((ρB.map (moments W)).prod volume) := by
        refine add_le_add ?_ le_rfl
        calc ∫⁻ p, g1 p ∂τ ≤ ∫⁻ _, 1 ∂τ := lintegral_mono fun p => min_le_right _ _
          _ = τ Set.univ := by simp

end general

section gaussian
variable {K b m m' T : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Second moments of an array of residuals (`W = ⊥`) from its `K` Gram matrices. -/
def liftGram (G : Fin K → Fin T → Fin T → ℝ) : Moments K T (Rows b) :=
  (fun k s t => b * G k s t, fun _ _ => 0)

lemma measurable_liftGram :
    Measurable (liftGram : (Fin K → Fin T → Fin T → ℝ) → Moments K T (Rows b)) := by
  refine Measurable.prodMk ?_ measurable_const
  refine Measurable.of_eval fun k => Measurable.of_eval fun s => Measurable.of_eval fun t => ?_
  have h0 : Measurable fun p : Fin K → Fin T → Fin T → ℝ => p k s t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply s).comp (measurable_pi_apply k))
  exact h0.const_mul (b : ℝ)

lemma moments_bot_eq (E : Data K T (Rows b)) :
    moments (⊥ : Submodule ℝ (Rows b)) E = liftGram (gramK E) := by
  refine Prod.ext ?_ ?_
  · funext k s t; exact inner_eq_gramK E k s t
  · funext k s; simp [moments, liftGram]

/-- **Every checkpoint kept, every sample size.**  `C` is computed from all signed residuals of all
`T` checkpoints and a seed; `θ` is the target (any function of second moments and training seed, for
instance `R̄` of the last checkpoint).  A certificate `(κ,τ)` about the `K` Gram matrices bounds the
expected length of `C` in world `B` from below. -/
theorem checkpoints_length_lower_bound
    (Γ : Matrix (Fin m) (Fin m) ℝ) (Γ' : Matrix (Fin m') (Fin m') ℝ)
    (A : Fin T → Learner (⊥ : Submodule ℝ (Rows b)) K m Ω)
    (B : Fin T → Learner (⊥ : Submodule ℝ (Rows b)) K m' Ω')
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (θ : Moments K m (Rows b) × Ω → ℝ) (hθ : Measurable θ)
    {Ξ : Type*} [MeasurableSpace Ξ] (S : Measure Ξ) [IsProbabilityMeasure S]
    (C : Set ((Data K T (Rows b) × Ξ) × ℝ)) (hC : MeasurableSet C)
    (κ : ℝ≥0∞) (τ : Measure ((Fin K → Fin T → Fin T → ℝ) × ℝ))
    (hτ : κ • ((gaussData K b 0 Γ).prod P).map
            (fun q => (gramK (residuals A q), θ (moments ⊥ q.1, q.2)))
      ≤ τ + (((gaussData K b 0 Γ').prod P').map (fun q => gramK (residuals B q))).prod volume) :
    κ * (((gaussData K b 0 Γ).prod P).prod S)
          {r | ((residuals A r.1, r.2), θ (moments ⊥ r.1.1, r.1.2)) ∈ C}
      ≤ τ Set.univ + ∫⁻ r, volume {x | ((residuals B r.1, r.2), x) ∈ C}
          ∂(((gaussData K b 0 Γ').prod P').prod S) := by
  have hfA : Measurable fun q : Data K m (Rows b) × Ω => (residuals A q, θ (moments (⊥ : Submodule ℝ (Rows b)) q.1, q.2)) :=
    (measurable_residuals A).prodMk (hθ.comp measurable_state)
  have hfB : Measurable (residuals B) := measurable_residuals B
  set ρA := ((gaussData K b 0 Γ).prod P).map
    (fun q => (residuals A q, θ (moments (⊥ : Submodule ℝ (Rows b)) q.1, q.2))) with hρAdef
  set ρB := ((gaussData K b 0 Γ').prod P').map (residuals B) with hρBdef
  have iA : IsProbabilityMeasure ρA :=
    (Measure.isProbabilityMeasure_map_iff hfA.aemeasurable).mpr inferInstance
  have iB : IsProbabilityMeasure ρB :=
    (Measure.isProbabilityMeasure_map_iff hfB.aemeasurable).mpr inferInstance
  have invA : ∀ O : Fin K → fixer (⊥ : Submodule ℝ (Rows b)), ρA.map (fun q => (rotAll O q.1, q.2)) = ρA :=
    residuals_invariant A _ (fun O _ => gaussData_rot Γ O) P θ hθ
  have invB : ∀ O : Fin K → fixer (⊥ : Submodule ℝ (Rows b)), ρB.map (rotAll O) = ρB := by
    intro O
    have h := residuals_invariant B _ (fun O _ => gaussData_rot Γ' O) P'
      (fun _ => (0 : ℝ)) measurable_const O
    have hr : Measurable (rotAll O : Data K T (Rows b) → Data K T (Rows b)) :=
      measurable_rotAll.comp (measurable_const.prodMk measurable_id)
    have h' := congrArg (fun μ => μ.map Prod.fst) h
    beta_reduce at h'
    have hpair : Measurable fun q : Data K m' (Rows b) × Ω' => (residuals B q, (0 : ℝ)) :=
      hfB.prodMk measurable_const
    have hrp : Measurable fun q : Data K T (Rows b) × ℝ => (rotAll O q.1, q.2) :=
      (hr.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map measurable_fst hrp, Measure.map_map (measurable_fst.comp hrp) hpair,
      Measure.map_map measurable_fst hpair] at h'
    rw [hρBdef, Measure.map_map hr hfB]
    exact h'
  -- the certificate, lifted from Gram matrices to second moments
  set up : (Fin K → Fin T → Fin T → ℝ) × ℝ → Moments K T (Rows b) × ℝ :=
    Prod.map liftGram id with hup
  have hupm : Measurable up := measurable_liftGram.prodMap measurable_id
  have hgA : Measurable fun q : Data K m (Rows b) × Ω =>
      (gramK (residuals A q), θ (moments (⊥ : Submodule ℝ (Rows b)) q.1, q.2)) :=
    (measurable_gramK.comp (measurable_residuals A)).prodMk (hθ.comp measurable_state)
  have hgB : Measurable fun q : Data K m' (Rows b) × Ω' => gramK (residuals B q) :=
    measurable_gramK.comp hfB
  have hMm : Measurable fun q : Data K T (Rows b) × ℝ => (moments (⊥ : Submodule ℝ (Rows b)) q.1, q.2) :=
    (measurable_moments.comp measurable_fst).prodMk measurable_snd
  have cert : κ • ρA.map (fun q => (moments (⊥ : Submodule ℝ (Rows b)) q.1, q.2))
      ≤ τ.map up + (ρB.map (moments (⊥ : Submodule ℝ (Rows b)))).prod volume := by
    have e1 : ρA.map (fun q => (moments (⊥ : Submodule ℝ (Rows b)) q.1, q.2))
        = (((gaussData K b 0 Γ).prod P).map
            (fun q => (gramK (residuals A q), θ (moments (⊥ : Submodule ℝ (Rows b)) q.1, q.2)))).map up := by
      rw [hρAdef, Measure.map_map hMm hfA, Measure.map_map hupm hgA]
      congr 1
      funext q
      exact Prod.ext (moments_bot_eq _) rfl
    have e2 : (ρB.map (moments (⊥ : Submodule ℝ (Rows b)))).prod (volume : Measure ℝ)
        = ((((gaussData K b 0 Γ').prod P').map (fun q => gramK (residuals B q))).prod volume).map
            up := by
      have h := Measure.map_prod_map (((gaussData K b 0 Γ').prod P').map
        (fun q => gramK (residuals B q))) (volume : Measure ℝ)
        (measurable_liftGram (K := K) (T := T) (b := b)) measurable_id
      rw [Measure.map_id, Measure.map_map measurable_liftGram hgB] at h
      rw [hup, ← h, hρBdef, Measure.map_map measurable_moments hfB]
      congr 2
      funext q
      exact moments_bot_eq _
    have e3 := Measure.map_mono hτ hupm
    rw [Measure.map_add _ _ hupm] at e3
    rw [e1, e2]
    refine le_trans (le_of_eq ?_) e3
    ext s hs
    simp [Measure.map_apply hupm hs]
  have main := gram_length_lower_bound (⊥ : Submodule ℝ (Rows b)) ρA invA ρB invB S C hC κ (τ.map up) cert
  have eA : (ρA.prod S) {r | ((r.1.1, r.2), r.1.2) ∈ C}
      = (((gaussData K b 0 Γ).prod P).prod S)
          {r | ((residuals A r.1, r.2), θ (moments (⊥ : Submodule ℝ (Rows b)) r.1.1, r.1.2)) ∈ C} := by
    have h := Measure.map_prod_map ((gaussData K b 0 Γ).prod P) S hfA measurable_id
    rw [Measure.map_id] at h
    have hCq : MeasurableSet {r : (Data K T (Rows b) × ℝ) × Ξ | ((r.1.1, r.2), r.1.2) ∈ C} :=
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)) hC
    rw [hρAdef, h, Measure.map_apply (hfA.prodMap measurable_id) hCq]
    rfl
  have eB : ∫⁻ r, volume {x | (r, x) ∈ C} ∂(ρB.prod S)
      = ∫⁻ r, volume {x | ((residuals B r.1, r.2), x) ∈ C}
          ∂(((gaussData K b 0 Γ').prod P').prod S) := by
    have h := Measure.map_prod_map ((gaussData K b 0 Γ').prod P') S hfB measurable_id
    rw [Measure.map_id] at h
    have hlen : Measurable fun r : Data K T (Rows b) × Ξ => volume {x : ℝ | (r, x) ∈ C} :=
      measurable_measure_prodMk_left hC
    rw [hρBdef, h, lintegral_map hlen (hfB.prodMap measurable_id)]
    rfl
  have hu : (τ.map up) Set.univ = τ Set.univ := by
    rw [Measure.map_apply hupm MeasurableSet.univ, Set.preimage_univ]
  rw [eA, eB, hu] at main
  exact main

end gaussian

end CVTable

#print axioms CVTable.gram_length_lower_bound
#print axioms CVTable.checkpoints_length_lower_bound
