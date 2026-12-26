import PriceLean.Second
/-! # The extremal rule: exact values of `D`, `C` and the mean risk -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b N : ℕ}

lemma integral_sample [NeZero N] (π : Par) {f : (Pt K b → Pnt N) → ℝ} (hf : Measurable f)
    (h : ∀ δ, Integrable (fun γ => f (sample π δ γ)) (gaussCoord (Pt K b) (Coord N))) :
    Integrable f (sampleLaw K b (pop N π)) ∧
    ∫ x, f x ∂sampleLaw K b (pop N π)
      = ∫ δ, ∫ γ, f (sample π δ γ) ∂gaussCoord (Pt K b) (Coord N) ∂discAll K b N := by
  have hi : Integrable (fun q : (Pt K b → Disc N) × (Pt K b → Coord N → ℝ) => f (sample π q.1 q.2))
      ((discAll K b N).prod (gaussCoord (Pt K b) (Coord N))) :=
    integrable_finite_prod _ _ (hf.comp (measurable_sample π)) h
  rw [sampleLaw_pop]
  constructor
  · exact (integrable_map_measure hf.aestronglyMeasurable (measurable_sample π).aemeasurable).2 hi
  · rw [integral_map (measurable_sample π).aemeasurable hf.aestronglyMeasurable]
    exact integral_prod _ hi

theorem moment_resid [NeZero N] (hK : 2 ≤ K) (hb : 1 ≤ b) {π : Par} {D c B A : ℝ}
    (hπ : Calib K b π D c B A) (p q : Pt K b) :
    Integrable (fun x => resid (hashRule K N) (pop N π) x p * resid (hashRule K N) (pop N π) x q)
      (sampleLaw K b (pop N π)) ∧
    ∫ x, resid (hashRule K N) (pop N π) x p * resid (hashRule K N) (pop N π) x q
        ∂sampleLaw K b (pop N π)
      = if p = q then D else if p.1 = q.1 then 0 else c * D / (((K - 1) * b : ℕ) : ℝ) := by
  have h := integral_sample (N := N) π
    (f := fun x : Pt K b → Pnt N =>
      resid (hashRule K N) (pop N π) x p * resid (hashRule K N) (pop N π) x q)
    ((measurable_resid hb π p).mul (measurable_resid hb π q))
    (fun δ => by simp only [resid_sample hb]; exact integrable_lin_mul _ _)
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [resid_sample hb, integral_lin_mul]
  exact E_jV cancel_avgAll hK hb hπ p q

lemma memLp_resid [NeZero N] (hK : 2 ≤ K) (hb : 1 ≤ b) {π : Par} {D c B A : ℝ}
    (hπ : Calib K b π D c B A) (p : Pt K b) :
    MemLp (fun x => resid (hashRule K N) (pop N π) x p) 2 (sampleLaw K b (pop N π)) := by
  rw [memLp_two_iff_integrable_sq (measurable_resid hb π p).aestronglyMeasurable]
  simpa only [sq] using (moment_resid hK hb hπ p p).1

lemma memLp_lossTable [NeZero N] (π : Par) (p : Pt K b) :
    MemLp (fun x => lossTable (hashRule K N) x p) 2 (sampleLaw K b (pop N π)) := by
  have m : Measurable fun x : Pt K b → Pnt N => lossTable (hashRule K N) x p :=
    (measurable_pi_apply p).comp measurable_lossTable
  rw [memLp_two_iff_integrable_sq m.aestronglyMeasurable]
  refine (integral_sample (N := N) π (m.pow_const 2) fun δ => ?_).1
  simp only [lossTable_sample]
  have e : (fun γ : Pt K b → Coord N → ℝ => (π.θ + lin (tabV π δ p) γ) ^ 2)
      = fun γ => (π.θ ^ 2 + 2 * π.θ * lin (tabV π δ p) γ) + lin (tabV π δ p) γ * lin (tabV π δ p) γ := by
    funext γ; ring
  rw [e]
  exact ((integrable_const _).add ((integrable_lin _).const_mul _)).add (integrable_lin_mul _ _)

/-- `D_n = D`, exactly. -/
theorem Dn_eq [NeZero N] (hK : 2 ≤ K) (hb : 1 ≤ b) {π : Par} {D c B A : ℝ}
    (hπ : Calib K b π D c B A) : Dn K b (hashRule K N) (pop N π) = D := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  unfold Dn
  simp only [sq, (moment_resid (N := N) hK hb hπ _ _).2, ite_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

/-- `C_n = cD`, exactly. -/
theorem Cn_eq [NeZero N] (hK : 2 ≤ K) (hb : 1 ≤ b) {π : Par} {D c B A : ℝ}
    (hπ : Calib K b π D c B A) : Cn K b (hashRule K N) (pop N π) = c * D := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hL := (L_pos hK hb).ne'
  unfold Cn
  simp only [(moment_resid (N := N) hK hb hπ _ _).2]
  have e : ∀ p q : Pt K b, (if p.1 = q.1 then (0 : ℝ) else
      if p = q then D else if p.1 = q.1 then 0 else c * D / (((K - 1) * b : ℕ) : ℝ))
      = if q ∈ outFold K b p.1 then c * D / (((K - 1) * b : ℕ) : ℝ) else 0 := fun p q => by
    by_cases hf : p.1 = q.1
    · have : q ∉ outFold K b p.1 := fun t => mem_outFold.1 t hf.symm
      rw [ite_eq_left hf, ite_eq_right this]
    · have h : p ≠ q := fun t => hf (t ▸ rfl)
      have : q ∈ outFold K b p.1 := mem_outFold.2 (Ne.symm hf)
      rw [ite_eq_right hf, ite_eq_right h, ite_eq_right hf, ite_eq_left this]
  simp only [e, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_outFold, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  push_cast at hL ⊢
  have hK1 : ((K - 1 : ℕ) : ℝ) ≠ 0 := left_ne_zero_of_mul hL
  field_simp

theorem integrable_newLoss [NeZero N] (hb : 1 ≤ b) (π : Par) (x : Pt K b → Pnt N) (k : Fin K) :
    Integrable (fun z => hashRule K N (trainSet x k) z) (pop N π) := by
  set p : Pt K b := (k, ⟨0, hb⟩) with hp
  have hk : p.1 = k := rfl
  have e : (fun z => hashRule K N (trainSet x k) z)
      = fun z => (yOf z + kerF (disc (Function.update x p z)) (Function.update x p z) p)
        + (∑ a ∈ outFold K b k, etaOf (x a)) / (((K - 1) * b : ℕ) : ℝ) := by
    funext z
    have h1 : hashRule K N (trainSet x k) z = lossTable (hashRule K N) (Function.update x p z) p := by
      unfold lossTable
      rw [trainSet_update x p z, Function.update_self]
    rw [h1, lossTable_eq, Function.update_self]
    congr 2
    refine Finset.sum_congr rfl fun a ha => ?_
    have : a ≠ p := fun t => notMem_outFold p (by rw [hk, ← t]; exact ha)
    simp [this]
  rw [e]
  exact ((integral_yOf π).1.add (integral_kerF π x p).1).add (integrable_const _)

theorem mean_foldRisk [NeZero N] (hb : 1 ≤ b) (π : Par) (k : Fin K) :
    Integrable (fun x : Pt K b → Pnt N => foldRisk (hashRule K N) (pop N π) x k)
      (sampleLaw K b (pop N π)) ∧
    ∫ x, foldRisk (hashRule K N) (pop N π) x k ∂sampleLaw K b (pop N π) = π.θ := by
  have e : ∀ (δ : Pt K b → Disc N) (γ : Pt K b → Coord N → ℝ),
      foldRisk (hashRule K N) (pop N π) (sample π δ γ) k
        = π.θ + lin ((((K - 1) * b : ℕ) : ℝ)⁻¹ • ∑ a ∈ outFold K b k, eV π a) γ := fun δ γ => by
    rw [foldRisk_eq hb, lin_smul, lin_sum, div_eq_inv_mul]
    simp only [lin_eV π δ γ]
  have h := integral_sample (N := N) π
    (f := fun x : Pt K b → Pnt N => foldRisk (hashRule K N) (pop N π) x k)
    (measurable_foldRisk hb π k)
    (fun δ => by simp only [e]; exact (integrable_const _).add (integrable_lin _))
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [e]
  have : ∀ u : Pt K b → Coord N → ℝ, ∫ γ, (π.θ + lin u γ) ∂gaussCoord (Pt K b) (Coord N) = π.θ :=
    fun u => by rw [integral_add (integrable_const _) (integrable_lin u), integral_lin]; simp
  simp only [this]; simp

end PriceOfTable
