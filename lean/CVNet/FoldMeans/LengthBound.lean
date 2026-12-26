import CVNet.FoldMeans.LossTable
import CVNet.FoldMeans.GaussianRows
/-! # From the loss table to a length lower bound, for every sample size

A confidence set `C` is computed from the squared-loss table and an independent seed.  World `A`
(population, learner, target `θ`) is where it has to cover; world `B` is where its length is
measured.  `length_lower_bound`: for every multiplier `κ` and every measure `τ` on
(`K` fold means, target) with `κ · law_A(means, target) ≤ τ + law_B(means) ⊗ length`,

  `κ · P_A(target ∈ C) ≤ τ(everything) + E_B |C|`.

Only the laws of `K` numbers enter the certificate `(κ, τ)`; the rest of the table has been
eliminated by `Learner.table_from_foldMeans`. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace CVTable

/-- Weak duality when the observation is rebuilt from `M` by population-free noise `G`. -/
lemma weak_duality {M G T' : Type*} [MeasurableSpace M] [MeasurableSpace G] [MeasurableSpace T']
    (ρA : Measure (M × ℝ)) [SFinite ρA] (ρB : Measure M) [SFinite ρB]
    (π : Measure G) [IsProbabilityMeasure π] (reb : M × G → T') (hreb : Measurable reb)
    (C : Set (T' × ℝ)) (hC : MeasurableSet C) (κ : ℝ≥0∞) (τ : Measure (M × ℝ))
    (hτ : κ • ρA ≤ τ + ρB.prod volume) :
    κ * (ρA.prod π) {r | (reb (r.1.1, r.2), r.1.2) ∈ C}
      ≤ τ Set.univ + ∫⁻ r, volume {t | (reb r, t) ∈ C} ∂(ρB.prod π) := by
  have hF : Measurable fun r : (M × ℝ) × G => ((reb (r.1.1, r.2), r.1.2) : T' × ℝ) :=
    (hreb.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have hS : MeasurableSet {r : (M × ℝ) × G | (reb (r.1.1, r.2), r.1.2) ∈ C} := hF hC
  have hSg : ∀ g : G, MeasurableSet {p : M × ℝ | (reb (p.1, g), p.2) ∈ C} := fun g =>
    (hF.comp (measurable_id.prodMk measurable_const)) hC
  have hlen : Measurable fun r : M × G => volume {t : ℝ | (reb r, t) ∈ C} := by
    have h : MeasurableSet {p : (M × G) × ℝ | (reb p.1, p.2) ∈ C} :=
      ((hreb.comp measurable_fst).prodMk measurable_snd) hC
    exact measurable_measure_prodMk_left h
  rw [Measure.prod_apply_symm hS, ← lintegral_const_mul _ (measurable_measure_prodMk_right hS),
    lintegral_prod_symm _ hlen.aemeasurable]
  calc ∫⁻ g, κ * ρA ((fun p => (p, g)) ⁻¹' {r : (M × ℝ) × G | (reb (r.1.1, r.2), r.1.2) ∈ C}) ∂π
      ≤ ∫⁻ g, (τ Set.univ + ∫⁻ m, volume {t : ℝ | (reb (m, g), t) ∈ C} ∂ρB) ∂π := by
        refine lintegral_mono fun g => ?_
        have h1 : κ * ρA {p : M × ℝ | (reb (p.1, g), p.2) ∈ C}
            ≤ (τ + ρB.prod volume : Measure (M × ℝ))
                {p : M × ℝ | (reb (p.1, g), p.2) ∈ C} := by
          have h2 := Measure.le_iff'.mp hτ {p : M × ℝ | (reb (p.1, g), p.2) ∈ C}
          simpa [smul_eq_mul] using h2
        refine h1.trans ?_
        rw [FunLike.coe_add, Pi.add_apply, Measure.prod_apply (hSg g)]
        exact add_le_add (measure_mono (Set.subset_univ _)) le_rfl
    _ = τ Set.univ + ∫⁻ g, ∫⁻ m, volume {t : ℝ | (reb (m, g), t) ∈ C} ∂ρB ∂π := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ (μ := π), mul_one]

variable {K b m m' : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- No-seed version of `length_lower_bound`. -/
theorem length_lower_bound_noseed
    (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (B : Learner (⊥ : Submodule ℝ (Rows b)) K m' Ω')
    (ν : Measure (Data K m (Rows b))) [IsProbabilityMeasure ν]
    (ν' : Measure (Data K m' (Rows b))) [IsProbabilityMeasure ν']
    (hν : ∀ O : Fin K → Rows b ≃ₗᵢ[ℝ] Rows b, ν.map (fun Z k j => O k (Z k j)) = ν)
    (hν' : ∀ O : Fin K → Rows b ≃ₗᵢ[ℝ] Rows b, ν'.map (fun Z k j => O k (Z k j)) = ν')
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (θ : Moments K m (Rows b) × Ω → ℝ) (hθ : Measurable θ)
    (C : Set ((Fin K → Fin b → ℝ) × ℝ)) (hC : MeasurableSet C)
    (κ : ℝ≥0∞) (τ : Measure ((Fin K → ℝ) × ℝ))
    (hτ : κ • (ν.prod P).map (fun q => (foldMean (sqTable (A.residual q)), θ (moments ⊥ q.1, q.2)))
      ≤ τ + ((ν'.prod P').map (fun q => foldMean (sqTable (B.residual q)))).prod volume) :
    κ * (ν.prod P) {q | (sqTable (A.residual q), θ (moments ⊥ q.1, q.2)) ∈ C}
      ≤ τ Set.univ + ∫⁻ q, volume {t | (sqTable (B.residual q), t) ∈ C} ∂(ν'.prod P') := by
  have hAm : Measurable fun q : Data K m (Rows b) × Ω =>
      (sqTable (A.residual q), θ (moments ⊥ q.1, q.2)) :=
    (measurable_sqTable.comp A.measurable_residual).prodMk (hθ.comp measurable_state)
  have hBm : Measurable fun q : Data K m' (Rows b) × Ω' => sqTable (B.residual q) :=
    measurable_sqTable.comp B.measurable_residual
  have hBf : Measurable fun q : Data K m' (Rows b) × Ω' => foldMean (sqTable (B.residual q)) :=
    measurable_foldMean.comp hBm
  have hreb1 : Measurable fun r : ((Fin K → ℝ) × ℝ) × (Fin K → Rows b) =>
      ((rebuild r.1.1 r.2, r.1.2) : (Fin K → Fin b → ℝ) × ℝ) :=
    (measurable_rebuild.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have hlen : Measurable fun T : Fin K → Fin b → ℝ => volume {t : ℝ | (T, t) ∈ C} :=
    measurable_measure_prodMk_left hC
  -- world A
  have eA := A.table_from_foldMeans ν hν P θ hθ
  have eA' : (ν.prod P) {q | (sqTable (A.residual q), θ (moments ⊥ q.1, q.2)) ∈ C}
      = (((ν.prod P).map (fun q => (foldMean (sqTable (A.residual q)),
          θ (moments ⊥ q.1, q.2)))).prod (Measure.pi fun _ : Fin K => stdGaussian (Rows b)))
          {r | (rebuild r.1.1 r.2, r.1.2) ∈ C} := by
    have h := congrArg (fun μ => μ C) eA
    beta_reduce at h
    rw [Measure.map_apply hAm hC, Measure.map_apply hreb1 hC] at h
    exact h
  -- world B, target = a constant
  have eB := B.table_from_foldMeans ν' hν' P' (fun _ => (0 : ℝ)) measurable_const
  have eB' : ∫⁻ q, volume {t | (sqTable (B.residual q), t) ∈ C} ∂(ν'.prod P')
      = ∫⁻ r, volume {t | (rebuild r.1 r.2, t) ∈ C}
          ∂(((ν'.prod P').map (fun q => foldMean (sqTable (B.residual q)))).prod
            (Measure.pi fun _ : Fin K => stdGaussian (Rows b))) := by
    have hpair : Measurable fun q : Data K m' (Rows b) × Ω' =>
        (sqTable (B.residual q), (0 : ℝ)) := hBm.prodMk measurable_const
    have hfpair : Measurable fun q : Data K m' (Rows b) × Ω' =>
        (foldMean (sqTable (B.residual q)), (0 : ℝ)) := hBf.prodMk measurable_const
    have h := congrArg (fun μ => ∫⁻ p, volume {t | (p.1, t) ∈ C} ∂μ) eB
    beta_reduce at h
    have hl1 : Measurable fun p : (Fin K → Fin b → ℝ) × ℝ => volume {t : ℝ | (p.1, t) ∈ C} :=
      hlen.comp measurable_fst
    rw [lintegral_map hl1 hpair, lintegral_map hl1 hreb1] at h
    refine h.trans ?_
    have hsplit : ((ν'.prod P').map (fun q => (foldMean (sqTable (B.residual q)), (0 : ℝ)))).prod
          (Measure.pi fun _ : Fin K => stdGaussian (Rows b))
        = (((ν'.prod P').map (fun q => foldMean (sqTable (B.residual q)))).prod
          (Measure.pi fun _ : Fin K => stdGaussian (Rows b))).map
            (Prod.map (fun x : Fin K → ℝ => (x, (0 : ℝ))) id) := by
      have hx : Measurable fun x : Fin K → ℝ => (x, (0 : ℝ)) := measurable_id.prodMk measurable_const
      rw [← Measure.map_prod_map _ _ hx measurable_id, Measure.map_id, Measure.map_map hx hBf]
      rfl
    have hx2 : Measurable (Prod.map (fun x : Fin K → ℝ => (x, (0 : ℝ))) (id : (Fin K → Rows b) → _)) :=
      (measurable_id.prodMk measurable_const).prodMap measurable_id
    rw [hsplit]
    exact lintegral_map (hl1.comp hreb1) hx2
  rw [eA', eB']
  exact weak_duality _ _ _ (fun p : (Fin K → ℝ) × (Fin K → Rows b) => rebuild p.1 p.2)
    measurable_rebuild C hC κ τ hτ

/-- **Length lower bound for confidence sets that read the loss table, at every sample size.** -/
theorem length_lower_bound
    (A : Learner (⊥ : Submodule ℝ (Rows b)) K m Ω) (B : Learner (⊥ : Submodule ℝ (Rows b)) K m' Ω')
    (ν : Measure (Data K m (Rows b))) [IsProbabilityMeasure ν]
    (ν' : Measure (Data K m' (Rows b))) [IsProbabilityMeasure ν']
    (hν : ∀ O : Fin K → Rows b ≃ₗᵢ[ℝ] Rows b, ν.map (fun Z k j => O k (Z k j)) = ν)
    (hν' : ∀ O : Fin K → Rows b ≃ₗᵢ[ℝ] Rows b, ν'.map (fun Z k j => O k (Z k j)) = ν')
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (θ : Moments K m (Rows b) × Ω → ℝ) (hθ : Measurable θ)
    {Ξ : Type*} [MeasurableSpace Ξ] (S : Measure Ξ) [IsProbabilityMeasure S]
    (C : Set (((Fin K → Fin b → ℝ) × Ξ) × ℝ)) (hC : MeasurableSet C)
    (κ : ℝ≥0∞) (τ : Measure ((Fin K → ℝ) × ℝ))
    (hτ : κ • (ν.prod P).map (fun q => (foldMean (sqTable (A.residual q)), θ (moments ⊥ q.1, q.2)))
      ≤ τ + ((ν'.prod P').map (fun q => foldMean (sqTable (B.residual q)))).prod volume) :
    κ * ((ν.prod P).prod S)
          {r | ((sqTable (A.residual r.1), r.2), θ (moments ⊥ r.1.1, r.1.2)) ∈ C}
      ≤ τ Set.univ + ∫⁻ r, volume {t | ((sqTable (B.residual r.1), r.2), t) ∈ C}
          ∂((ν'.prod P').prod S) := by
  have hAm : Measurable fun r : (Data K m (Rows b) × Ω) × Ξ =>
      (((sqTable (A.residual r.1), r.2), θ (moments ⊥ r.1.1, r.1.2)) :
        ((Fin K → Fin b → ℝ) × Ξ) × ℝ) :=
    (((measurable_sqTable.comp A.measurable_residual).comp measurable_fst).prodMk
      measurable_snd).prodMk ((hθ.comp measurable_state).comp measurable_fst)
  have hBm : Measurable fun r : (Data K m' (Rows b) × Ω') × Ξ =>
      ((sqTable (B.residual r.1), r.2) : (Fin K → Fin b → ℝ) × Ξ) :=
    ((measurable_sqTable.comp B.measurable_residual).comp measurable_fst).prodMk measurable_snd
  have hlen : Measurable fun r : (Data K m' (Rows b) × Ω') × Ξ =>
      volume {t : ℝ | ((sqTable (B.residual r.1), r.2), t) ∈ C} :=
    (measurable_measure_prodMk_left hC).comp hBm
  have hCx : ∀ ξ : Ξ, MeasurableSet {p : (Fin K → Fin b → ℝ) × ℝ | ((p.1, ξ), p.2) ∈ C} := fun ξ =>
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) hC
  have hA := hAm hC
  rw [Set.preimage] at hA
  rw [Measure.prod_apply_symm hA, ← lintegral_const_mul _ (measurable_measure_prodMk_right hA),
    lintegral_prod_symm _ hlen.aemeasurable]
  calc _ ≤ ∫⁻ ξ, (τ Set.univ + ∫⁻ q, volume {t : ℝ | ((sqTable (B.residual q), ξ), t) ∈ C}
          ∂(ν'.prod P')) ∂S :=
        lintegral_mono fun ξ => length_lower_bound_noseed A B ν ν' hν hν' P P' θ hθ _ (hCx ξ) κ τ hτ
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ (μ := S), mul_one]

end CVTable
