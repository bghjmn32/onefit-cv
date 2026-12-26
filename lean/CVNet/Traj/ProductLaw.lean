import CVNet.Base
/-! # Product laws: changing one coordinate, Fubini at one point, comparison of moments -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace CVNet

section Update
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} (P : Measure Z) [IsProbabilityMeasure P]

theorem map_update_sampleLaw (s : Pt K b) :
    ((sampleLaw K b P).prod P).map (fun q : (Pt K b → Z) × Z => Function.update q.1 s q.2)
      = sampleLaw K b P := by
  unfold sampleLaw
  symm
  apply Measure.pi_eq
  intro B hB
  rw [Measure.map_apply (measurable_update' (a := s)) (MeasurableSet.univ_pi hB)]
  have hpre : (fun q : (Pt K b → Z) × Z => Function.update q.1 s q.2) ⁻¹' (Set.univ.pi B) =
      (Set.univ.pi (fun j => if j = s then Set.univ else B j)) ×ˢ (B s) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h s⟩
      by_cases hj : j = s
      · simp [hj]
      · have := h j
        rw [Function.update_of_ne hj] at this
        simpa [hj] using this
    · rintro ⟨hx, hy⟩ j
      by_cases hj : j = s
      · subst hj; simpa using hy
      · rw [Function.update_of_ne hj]
        have := hx j
        simpa [hj] using this
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have h1 : ∀ j : Pt K b, P (if j = s then Set.univ else B j) = if j = s then 1 else P (B j) := by
    intro j
    by_cases hj : j = s <;> simp [hj]
  simp_rw [h1]
  rw [← Finset.mul_prod_erase univ (fun j => P (B j)) (Finset.mem_univ s),
    ← Finset.mul_prod_erase univ (fun j => if j = s then (1 : ℝ≥0∞) else P (B j)) (Finset.mem_univ s)]
  rw [ite_eq_left rfl, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

theorem lintegral_indep_coord (s : Pt K b) (G : (Pt K b → Z) → Z → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G))
    (hs : ∀ x z ζ, G (Function.update x s z) ζ = G x ζ) :
    ∫⁻ x, G x (x s) ∂sampleLaw K b P = ∫⁻ x, ∫⁻ ζ, G x ζ ∂P ∂sampleLaw K b P := by
  have hm : Measurable fun x : Pt K b → Z => G x (x s) :=
    hG.comp (measurable_id.prodMk (measurable_pi_apply s))
  conv_lhs => rw [← map_update_sampleLaw P s]
  rw [lintegral_map hm (measurable_update' (a := s))]
  have : ∀ q : (Pt K b → Z) × Z,
      G (Function.update q.1 s q.2) (Function.update q.1 s q.2 s) = Function.uncurry G q := by
    rintro ⟨x, z⟩
    simp only [Function.update_self, Function.uncurry]
    exact hs x z z
  simp_rw [this]
  rw [lintegral_prod _ hG.aemeasurable]
  rfl

end Update

theorem lintegral_pow_le_rpow {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Y : α → ℝ≥0∞} (hY : AEMeasurable Y μ) {p q : ℕ} (hpq : p ≤ q) (hq : 1 ≤ q) :
    ∫⁻ x, Y x ^ p ∂μ ≤ (∫⁻ x, Y x ^ q ∂μ) ^ ((p : ℝ) / q) := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp; simp
  rcases Nat.eq_or_lt_of_le hpq with h | h
  · subst h
    have : ((p : ℝ) / p) = 1 := div_self (by positivity)
    rw [this, ENNReal.rpow_one]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (1 : ℝ) < (q : ℝ) / p := by
    rw [lt_div_iff₀ hp', one_mul]; exact_mod_cast h
  have hc : ((q : ℝ) / p).HolderConjugate (Real.conjExponent ((q : ℝ) / p)) :=
    Real.HolderConjugate.conjExponent h1
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (f := fun x => Y x ^ p) (g := fun _ => 1)
    (hY.pow_const p) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at this
  refine this.trans (le_of_eq ?_)
  congr 1
  · refine lintegral_congr fun x => ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    field_simp
  · field_simp

theorem exists_measurable_majorant {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) : ∃ g : α → ℝ≥0∞, Measurable g ∧ (∀ x, f x ≤ g x) ∧ g =ᵐ[μ] f := by
  classical
  set N : Set α := toMeasurable μ {x | f x ≠ hf.mk f x} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]; exact hf.ae_eq_mk
  refine ⟨fun x => if x ∈ N then ∞ else hf.mk f x,
    Measurable.ite hNm measurable_const hf.measurable_mk, fun x => ?_, ?_⟩
  · by_cases hx : x ∈ N
    · simp [hx]
    · simp only [hx, ite_false]
      by_contra hlt
      exact hx (subset_toMeasurable _ _ (fun h => hlt h.le))
  · have : ∀ᵐ x ∂μ, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this, hf.ae_eq_mk] with x hx hx'
    simp [hx, hx']

end CVNet
