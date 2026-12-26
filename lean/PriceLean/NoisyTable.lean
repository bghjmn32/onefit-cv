import PriceLean.ExactTable
import PriceLean.LaplaceNoise
/-! # Independent noise makes the laws of two loss tables comparable event by event

With independent double exponential noise in every loss, the part of a table that comes from a collision of identifiers is dominated by the part
without collisions. So the probability of every event of the loss table is almost the same for two members of the family (`noisy_close`). -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PriceOfTable
variable {K b N : ℕ}

section Smooth

/-- The law of a table after adding `σ` times independent double exponential numbers. -/
noncomputable def noisy (σ : ℝ) (τ : Measure (Pt K b → ℝ)) : Measure (Pt K b → ℝ) :=
  (τ.prod (Measure.pi fun _ => lap)).map fun q p => q.1 p + σ * q.2 p

lemma measurable_addNoise (σ : ℝ) : Measurable fun (q : (Pt K b → ℝ) × (Pt K b → ℝ)) (p : Pt K b) => q.1 p + σ * q.2 p := by fun_prop

/-- Probability of an event for a fixed table before the noise. -/
noncomputable def cell (σ : ℝ) (S : Set (Pt K b → ℝ)) (h : Pt K b → ℝ) : ℝ≥0∞ :=
  Measure.pi (fun _ : Pt K b => lap) {u | (fun p => h p + σ * u p) ∈ S}

lemma noisy_apply (σ : ℝ) (τ : Measure (Pt K b → ℝ)) [SFinite τ] {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) :
    noisy σ τ S = ∫⁻ h, cell σ S h ∂τ := by
  unfold noisy
  rw [Measure.map_apply (measurable_addNoise σ) hS, Measure.prod_apply (measurable_addNoise σ hS)]
  rfl

lemma measurable_cell (σ : ℝ) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) : Measurable (cell σ S) :=
  measurable_measure_prodMk_left (measurable_addNoise σ hS)

/-- The factor that a table `h` costs. -/
noncomputable def expo (σ : ℝ) (h : Pt K b → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (∑ p, |h p / σ|))

lemma measurable_expo (σ : ℝ) : Measurable (expo (K := K) (b := b) σ) := by unfold expo; fun_prop

lemma cell_le {σ : ℝ} (hσ : σ ≠ 0) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) (h : Pt K b → ℝ) :
    cell σ S h ≤ expo σ h * cell σ S 0 := by
  have m : MeasurableSet {u : Pt K b → ℝ | (fun p => (0 : Pt K b → ℝ) p + σ * u p) ∈ S} :=
    (show Measurable fun (u : Pt K b → ℝ) p => (0 : Pt K b → ℝ) p + σ * u p by fun_prop) hS
  refine le_trans (le_of_eq ?_) (lap_shift (fun p => h p / σ) m)
  unfold cell
  congr 1
  ext u
  have e : (fun p => (0 : Pt K b → ℝ) p + σ * (u + fun p => h p / σ) p) = fun p => h p + σ * u p := by
    funext p; simp only [Pi.zero_apply, Pi.add_apply]; field_simp; ring
  show (fun p => h p + σ * u p) ∈ S ↔ (fun p => (0 : Pt K b → ℝ) p + σ * (u + fun p => h p / σ) p) ∈ S
  rw [e]

lemma cell_ge {σ : ℝ} (hσ : σ ≠ 0) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) (h : Pt K b → ℝ) :
    cell σ S 0 ≤ expo σ h * cell σ S h := by
  have m : MeasurableSet {u : Pt K b → ℝ | (fun p => h p + σ * u p) ∈ S} :=
    (show Measurable fun (u : Pt K b → ℝ) p => h p + σ * u p by fun_prop) hS
  have k := lap_shift (fun p => -(h p / σ)) m
  simp only [abs_neg] at k
  refine le_trans (le_of_eq ?_) k
  unfold cell
  congr 1
  ext u
  have e : (fun p => h p + σ * (u + fun p => -(h p / σ)) p) = fun p => (0 : Pt K b → ℝ) p + σ * u p := by
    funext p; simp only [Pi.zero_apply, Pi.add_apply]; field_simp; ring
  show (fun p => (0 : Pt K b → ℝ) p + σ * u p) ∈ S ↔ (fun p => h p + σ * (u + fun p => -(h p / σ)) p) ∈ S
  rw [e]

end Smooth

section Moments

/-- Gaussian tables have finite exponential moments. -/
lemma expo_condTable {σ : ℝ} (hσ : 0 < σ) {π : Par} (hθ : π.θ = 0) (δ : Pt K b → Disc N) : ∫⁻ h, expo σ h ∂condTable π δ ≠ ∞ := by
  have e : condTable π δ = (gaussCoord (Pt K b) (Coord N)).map fun γ p => lin (tabV π δ p) γ := by
    unfold condTable; simp only [hθ, zero_add]
  have g : IsGaussian (condTable π δ) := by rw [e]; exact (hasGaussianLaw_lin fun p => tabV π δ p).isGaussian_map
  obtain ⟨C, hC, hi⟩ := IsGaussian.exists_integrable_exp_sq (condTable π δ)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = Fintype.card (Pt K b) / σ := ⟨_, rfl⟩
  have h1 : ∀ h : Pt K b → ℝ, expo σ h ≤ ENNReal.ofReal (Real.exp (k ^ 2 / (4 * C)) * Real.exp (C * ‖h‖ ^ 2)) := fun h => by
    unfold expo
    rw [← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 : ∑ p, |h p / σ| ≤ k * ‖h‖ := by
      refine (Finset.sum_le_card_nsmul Finset.univ _ (‖h‖ / σ) fun p _ => ?_).trans (le_of_eq ?_)
      · rw [abs_div, abs_of_pos hσ]
        gcongr
        exact norm_le_pi_norm h p
      · rw [nsmul_eq_mul, Finset.card_univ, hk]; ring
    have h3 : k ^ 2 / (4 * C) + C * ‖h‖ ^ 2 - k * ‖h‖ = (k - 2 * C * ‖h‖) ^ 2 / (4 * C) := by field_simp; ring
    have h4 : 0 ≤ (k - 2 * C * ‖h‖) ^ 2 / (4 * C) := by positivity
    linarith
  exact ((lintegral_mono h1).trans_lt (hi.const_mul _).lintegral_lt_top).ne

lemma lintegral_idTable (π : Par) (i : Pt K b → Fin N) {f : (Pt K b → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, f h ∂idTable π i = ∫⁻ s, ∫⁻ h, f h ∂condTable π (fun a => (i a, s a)) ∂sgnLaw K b N := by
  have m : Measurable fun q => f (idFun π i q) := hf.comp (measurable_idFun π i)
  unfold idTable
  rw [lintegral_map hf (measurable_idFun π i), lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun s => ?_
  unfold condTable
  rw [lintegral_map hf (by exact (measurable_addConst _).comp (measurable_linFam _))]
  refine lintegral_congr fun γ => congrArg f (funext fun p => ?_)
  exact lossTable_sample π _ γ p

/-- One finite bound for all identifiers and all numbers of identifiers. -/
lemma expo_bound {σ : ℝ} (hσ : 0 < σ) {π : Par} (hθ : π.θ = 0) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (N : ℕ) (i : Pt K b → Fin N), ∫⁻ h, expo σ h ∂idTable π i ≤ A := by
  classical
  obtain ⟨t, ht⟩ := exists_patTable (K := K) (b := b) π
  have fin : ∀ (N : ℕ) (i : Pt K b → Fin N), ∫⁻ h, expo σ h ∂idTable π i ≠ ∞ := fun N i => by
    rw [lintegral_idTable π i (measurable_expo σ), lintegral_fintype]
    exact ENNReal.sum_ne_top.2 fun s _ => ENNReal.mul_ne_top (expo_condTable hσ hθ _) (measure_ne_top _ _)
  refine ⟨∑ R, if ∫⁻ h, expo σ h ∂t R = ∞ then 0 else ∫⁻ h, expo σ h ∂t R, ?_, fun N i => ?_⟩
  · refine ENNReal.sum_ne_top.2 fun R _ => ?_
    split_ifs with h
    · exact ENNReal.zero_ne_top
    · exact h
  · have h1 := fin N i
    rw [ht N i] at h1 ⊢
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun R => if ∫⁻ h, expo σ h ∂t R = ∞ then 0 else ∫⁻ h, expo σ h ∂t R)
      (fun _ _ => bot_le) (Finset.mem_univ fun a c => i a = i c))
    show _ = ite _ _ _
    rw [ite_eq_right h1]

lemma expo_inv_pos (σ : ℝ) (τ : Measure (Pt K b → ℝ)) [IsProbabilityMeasure τ] : ∫⁻ h, (expo σ h)⁻¹ ∂τ ≠ 0 := by
  intro h
  have m : Measurable fun h => (expo (K := K) (b := b) σ h)⁻¹ := (measurable_expo σ).inv
  rw [lintegral_eq_zero_iff m] at h
  obtain ⟨x, hx⟩ := h.exists
  exact ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top hx

end Moments

section Close

lemma tableLaw_sum [NeZero N] (π : Par) : tableLaw K b (hashRule K N) (pop N π) = ∑ i, idsLaw K b N {i} • idTable π i := by
  refine Measure.ext fun S hS => ?_
  rw [tableLaw_ids π hS, lintegral_fintype, sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_apply, smul_eq_mul, mul_comm]

instance [NeZero N] (π : Par) : IsProbabilityMeasure (tableLaw K b (hashRule K N) (pop N π)) :=
  (Measure.isProbabilityMeasure_map_iff measurable_lossTable.aemeasurable).2 inferInstance

instance (σ : ℝ) (τ : Measure (Pt K b → ℝ)) [IsProbabilityMeasure τ] : IsProbabilityMeasure (noisy σ τ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_addNoise σ).aemeasurable).2 inferInstance

/-- The table after the noise, as an average over the identifiers. -/
lemma noisy_tableLaw [NeZero N] (σ : ℝ) (π : Par) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) :
    (noisy σ (tableLaw K b (hashRule K N) (pop N π))).real S = ∑ i, (idsLaw K b N).real {i} * (noisy σ (idTable π i)).real S := by
  have e : noisy σ (tableLaw K b (hashRule K N) (pop N π)) S = ∑ i, idsLaw K b N {i} * noisy σ (idTable π i) S := by
    rw [noisy_apply σ _ hS]
    conv_lhs => rw [tableLaw_sum]
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun i _ => by rw [lintegral_smul_measure, smul_eq_mul, noisy_apply σ _ hS]
  rw [measureReal_def, e, ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul

/-- **After the noise every event has almost the same probability for two members of the family.** The part with a collision of identifiers has
at most a constant times the probability of the part without collisions, and collisions become rare. -/
theorem noisy_close (hK : 2 ≤ K) (hb : 1 ≤ b) {π π' : Par} {D c c' B B' A : ℝ} (hπ : Calib K b π D c B A) (hπ' : Calib K b π' D c' B' A)
    (hθ : π.θ = 0) (hθ' : π'.θ = 0) (ht : c + 2 * B = c' + 2 * B') {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (Pt K b → ℝ), MeasurableSet S →
      (noisy σ (tableLaw K b (hashRule K (n + 1)) (pop (n + 1) π))).real S
        ≤ (1 + ε) * (noisy σ (tableLaw K b (hashRule K (n + 1)) (pop (n + 1) π'))).real S := by
  classical
  obtain ⟨A₁, hA, HA⟩ := expo_bound (K := K) (b := b) hσ hθ
  let i₀ : Pt K b → Fin (K * b) := finProdFinEquiv
  have hi0 : Function.Injective i₀ := finProdFinEquiv.injective
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0∞, a = min 1 (∫⁻ h, (expo σ h)⁻¹ ∂idTable π' i₀) := ⟨_, rfl⟩
  have a0 : a ≠ 0 := ha ▸ (lt_min one_pos (pos_iff_ne_zero.2 (expo_inv_pos σ _))).ne'
  have a1 : a ≠ ∞ := ha ▸ ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hα : 0 < a.toReal := ENNReal.toReal_pos a0 a1
  have hA0 : 0 ≤ A₁.toReal := ENNReal.toReal_nonneg
  have hδ : 0 < min (1 / 2) (ε * a.toReal / (2 * (A₁.toReal + 1))) := lt_min (by norm_num) (by positivity)
  filter_upwards [(ids_collision_tendsto (K := K) (b := b)).eventually (gt_mem_nhds hδ)] with n hn S hS
  have cS : cell σ S 0 ≠ ∞ := measure_ne_top _ _
  -- every table costs at most `A₁`, the table without collisions keeps at least `a`
  have F1 : ∀ i : Pt K b → Fin (n + 1), (noisy σ (idTable π i)).real S ≤ A₁.toReal * (cell σ S 0).toReal := fun i => by
    rw [← ENNReal.toReal_mul, measureReal_def]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hA cS) ?_
    rw [noisy_apply σ _ hS]
    refine (lintegral_mono fun h => cell_le hσ.ne' hS h).trans ?_
    rw [lintegral_mul_const _ (measurable_expo σ)]
    gcongr
    exact HA _ i
  have F2 : a.toReal * (cell σ S 0).toReal ≤ (noisy σ (idTable π' i₀)).real S := by
    rw [← ENNReal.toReal_mul, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [noisy_apply σ _ hS]
    calc a * cell σ S 0 ≤ (∫⁻ h, (expo σ h)⁻¹ ∂idTable π' i₀) * cell σ S 0 := by rw [ha]; gcongr; exact min_le_right _ _
      _ = ∫⁻ h, (expo σ h)⁻¹ * cell σ S 0 ∂idTable π' i₀ := (lintegral_mul_const _ (measurable_expo σ).inv).symm
      _ ≤ _ := lintegral_mono fun h => (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).2
          (cell_ge hσ.ne' hS h)
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (noisy σ (idTable π' i₀)).real S := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = (cell σ S 0).toReal := ⟨_, rfl⟩
  rw [← hg, ← hl] at F2
  rw [← hl] at F1
  have g0 : 0 ≤ g := hg ▸ measureReal_nonneg
  have l0 : 0 ≤ l := hl ▸ ENNReal.toReal_nonneg
  have G2 : ∀ i : Pt K b → Fin (n + 1), Function.Injective i → idTable π' i = idTable π' i₀ := fun i hi =>
    idTable_congr π' i i₀ fun p q => by rw [hi.eq_iff, hi0.eq_iff]
  have G1 : ∀ i : Pt K b → Fin (n + 1), Function.Injective i → idTable π i = idTable π' i₀ := fun i hi =>
    (idTable_good hK hb hi hπ hπ' (hθ.trans hθ'.symm) ht).trans (G2 i hi)
  -- the two sums
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (idsLaw K b (n + 1)).real {i | ¬Function.Injective i} := ⟨_, rfl⟩
  have k0 : 0 ≤ κ := hκ ▸ measureReal_nonneg
  have sκ : ∑ i, (idsLaw K b (n + 1)).real {i} * (if Function.Injective i then 0 else 1) = κ := by
    rw [hκ, show ({i | ¬Function.Injective i} : Set (Pt K b → Fin (n + 1)))
      = ↑(Finset.univ.filter fun i : Pt K b → Fin (n + 1) => ¬Function.Injective i) by ext i; simp, ← sum_measureReal_singleton,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
  have s1 : ∑ i, (idsLaw K b (n + 1)).real {i} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  have U : ∑ i, (idsLaw K b (n + 1)).real {i} * (noisy σ (idTable π i)).real S ≤ (1 - κ) * g + κ * (A₁.toReal * l) := by
    have e : (1 - κ) * g + κ * (A₁.toReal * l) = ∑ i, (idsLaw K b (n + 1)).real {i}
        * (g + (if Function.Injective i then 0 else 1) * (A₁.toReal * l - g)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, sκ, s1]; ring
    rw [e]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    by_cases hi : Function.Injective i
    · rw [ite_eq_left hi, G1 i hi, hg]; linarith
    · rw [ite_eq_right hi]; linarith [F1 i]
  have Lo : (1 - κ) * g ≤ ∑ i, (idsLaw K b (n + 1)).real {i} * (noisy σ (idTable π' i)).real S := by
    have e : (1 - κ) * g = ∑ i, (idsLaw K b (n + 1)).real {i} * (g + (if Function.Injective i then 0 else 1) * (-g)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, sκ, s1]; ring
    rw [e]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    by_cases hi : Function.Injective i
    · rw [ite_eq_left hi, G2 i hi, hg]; linarith
    · rw [ite_eq_right hi]; linarith [measureReal_nonneg (μ := noisy σ (idTable π' i)) (s := S)]
  rw [← hκ] at hn
  have h1 : κ ≤ 1 / 2 := (hn.trans_le (min_le_left _ _)).le
  have h2 : κ * (2 * (A₁.toReal + 1)) ≤ ε * a.toReal := (le_div_iff₀ (by positivity)).1 (hn.trans_le (min_le_right _ _)).le
  have h3 : κ * (A₁.toReal * l) ≤ ε / 2 * g := by
    have h4 : κ * (A₁.toReal * l) * a.toReal ≤ ε / 2 * g * a.toReal := by
      calc κ * (A₁.toReal * l) * a.toReal = κ * A₁.toReal * (a.toReal * l) := by ring
        _ ≤ κ * A₁.toReal * g := by gcongr
        _ ≤ ε * a.toReal / 2 * g := by gcongr; nlinarith
        _ = _ := by ring
    exact le_of_mul_le_mul_right h4 hα
  rw [noisy_tableLaw σ π hS, noisy_tableLaw σ π' hS]
  calc _ ≤ (1 - κ) * g + κ * (A₁.toReal * l) := U
    _ ≤ (1 + ε) * ((1 - κ) * g) := by nlinarith [mul_nonneg hε.le g0]
    _ ≤ _ := by gcongr

end Close

end PriceOfTable
