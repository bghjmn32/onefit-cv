import PriceLean.Near
/-! # The extremal rule: the error is independent of the deviations of the table -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b N : ℕ}

/-- Deviations of the loss table: every entry minus the overall average. -/
noncomputable def dev (T : Pt K b → ℝ) : Pt K b → ℝ := fun p => T p - Rhat T

lemma measurable_dev : Measurable (dev (K := K) (b := b)) := by
  have := measurable_Rhat (K := K) (b := b)
  refine Measurable.of_eval fun p => ?_
  exact (measurable_pi_apply p).sub this

/-- Joint law of (deviations of the table, error `R̂ - R̄`). -/
noncomputable def devErrLaw {Z : Type*} [MeasurableSpace Z] (K b : ℕ) (ℓ : Rule Z) (P : Measure Z) :
    Measure ((Pt K b → ℝ) × ℝ) :=
  (sampleLaw K b P).map fun x => (dev (lossTable ℓ x), Rhat (lossTable ℓ x) - Rbar ℓ P x)

/-- Coefficient vector of a deviation. -/
noncomputable def devV (π : Par) (δ : Pt K b → Disc N) (p : Pt K b) : Pt K b → Coord N → ℝ :=
  tabV π δ p + (-((K : ℝ) * b)⁻¹) • ∑ q, tabV π δ q

lemma dev_lin (hK : 1 ≤ K) (hb : 1 ≤ b) (π : Par) (δ : Pt K b → Disc N) (γ : Pt K b → Coord N → ℝ) :
    dev (fun p => π.θ + lin (tabV π δ p) γ) = fun p => lin (devV π δ p) γ := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  funext p
  unfold dev Rhat devV
  simp only [lin_add, lin_smul, lin_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp; ring

section Good
variable {δ : Pt K b → Disc N} {π : Par} {D c B A : ℝ}

lemma ip_devV_errV (hδ : Good δ) (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (p : Pt K b) :
    ip (devV π δ p) ((-1 : ℝ) • errV π δ) = 0 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  unfold devV
  rw [ip_smul_right, ip_add_left, ip_smul_left, ip_sum_left]
  simp only [ip_tabV_errV hδ hK hb hπ, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp; ring

variable [NeZero N]

lemma cond_dev (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) (hδ : Good δ) :
    (gaussCoord (Pt K b) (Coord N)).map (fun γ =>
        (dev (lossTable (hashRule K N) (sample π δ γ)),
          Rhat (lossTable (hashRule K N) (sample π δ γ))
            - Rbar (hashRule K N) (pop N π) (sample π δ γ)))
      = ((condTable π δ).map dev).prod
          (gaussianReal 0 (Real.toNNReal ((1 + c) * D / ((K : ℝ) * b)))) := by
  have h := map_lin_prod_eq (devV π δ) ((-1 : ℝ) • errV π δ) (ip_devV_errV hδ hK hb hπ)
  have hv : ip ((-1 : ℝ) • errV π δ) ((-1 : ℝ) • errV π δ) = (1 + c) * D / ((K : ℝ) * b) := by
    rw [ip_smul_left, ip_smul_right, ip_errV_errV hδ hK hb hπ]; ring
  rw [hv] at h
  have e1 : (condTable π δ).map dev
      = (gaussCoord (Pt K b) (Coord N)).map (fun γ p => lin (devV π δ p) γ) := by
    have m : Measurable fun (γ : Pt K b → Coord N → ℝ) (p : Pt K b) => π.θ + lin (tabV π δ p) γ :=
      (measurable_addConst π.θ).comp (measurable_linFam (tabV π δ))
    unfold condTable
    rw [Measure.map_map measurable_dev m]
    congr 1
    funext γ
    exact dev_lin (by omega) hb π δ γ
  rw [e1, ← h]
  congr 1
  funext γ
  have e2 : lossTable (hashRule K N) (sample π δ γ) = fun p => π.θ + lin (tabV π δ p) γ :=
    funext fun p => lossTable_sample π δ γ p
  have e3 := Rbar_sample (N := N) (by omega : 1 ≤ K) hb π δ γ
  refine Prod.ext ?_ ?_
  · show dev (lossTable (hashRule K N) (sample π δ γ)) = _
    rw [e2, dev_lin (by omega) hb]
  · show Rhat (lossTable (hashRule K N) (sample π δ γ))
        - Rbar (hashRule K N) (pop N π) (sample π δ γ) = _
    rw [e3, lin_smul]; ring

end Good

variable [NeZero N] {π : Par} {D c B A : ℝ}

theorem dev_near (hK : 2 ≤ K) (hb : 1 ≤ b) (hπ : Calib K b π D c B A) {δ₀ : Pt K b → Disc N}
    (h₀ : Good δ₀) :
    TVLe (devErrLaw K b (hashRule K N) (pop N π))
      (((condTable π δ₀).map dev).prod
        (gaussianReal 0 (Real.toNNReal ((1 + c) * D / ((K : ℝ) * b)))))
      (((K * b : ℕ) : ℝ) ^ 2 / N) := by
  have mT := measurable_lossTable (K := K) (b := b) (N := N)
  have mJ : Measurable fun x : Pt K b → Pnt N => (dev (lossTable (hashRule K N) x),
      Rhat (lossTable (hashRule K N) x) - Rbar (hashRule K N) (pop N π) x) :=
    (measurable_dev.comp mT).prodMk ((measurable_Rhat.comp mT).sub (measurable_Rbar hb π))
  have e : devErrLaw K b (hashRule K N) (pop N π)
      = ((discAll K b N).prod (gaussCoord (Pt K b) (Coord N))).map
        (fun q => (dev (lossTable (hashRule K N) (sample π q.1 q.2)),
          Rhat (lossTable (hashRule K N) (sample π q.1 q.2))
            - Rbar (hashRule K N) (pop N π) (sample π q.1 q.2))) := by
    unfold devErrLaw
    rw [sampleLaw_pop, Measure.map_map mJ (measurable_sample π)]; rfl
  rw [e]
  have : IsProbabilityMeasure ((condTable π δ₀).map dev) :=
    (Measure.isProbabilityMeasure_map_iff measurable_dev.aemeasurable).2 inferInstance
  refine tvLe_mixture _ _ (mJ.comp (measurable_sample π)) _
    (G := {δ | Good δ}) (.of_discrete) collision_real fun δ hδ => ?_
  rw [← condTable_same hK hb hδ h₀ hπ hπ rfl rfl]
  exact cond_dev hK hb hπ hδ

end PriceOfTable
