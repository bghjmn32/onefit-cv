import BB.Avg
/-! # The main inequality and the lower bound for widths, averaged over the prior -/
open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal

namespace PriceOfTable.BB

section Mean
variable {N K b : ℕ} [NeZero N] {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableSub₂ G] (m : Measure G) [IsProbabilityMeasure m] [m.IsAddLeftInvariant]
  {𝒰 : Type*} [MeasurableSpace 𝒰]

omit [NeZero N] [MeasurableSub₂ G] in
lemma measurable_wd {enc : ℝ → G} (henc : Measurable enc) (θ : ℝ) (π : HPar) (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] {C : Set ((ObsSpace K b (Fin N) (Lab N G) (Out N G) × 𝒰) × ℝ)}
    (hC : MeasurableSet C) (i : Pt K b → Fin N) :
    Measurable fun ω : Hid N G =>
      ∫⁻ u, volume {r : ℝ | ((obs (memR K enc θ π ω) (dat i ω.2), u), r) ∈ C} ∂ν := by
  have mV : Measurable fun p : ObsSpace K b (Fin N) (Lab N G) (Out N G) × 𝒰 =>
      volume {r : ℝ | (p, r) ∈ C} := measurable_measure_prodMk_left hC
  have h : Measurable fun o : ObsSpace K b (Fin N) (Lab N G) (Out N G) =>
      ∫⁻ u, volume {r : ℝ | ((o, u), r) ∈ C} ∂ν := mV.lintegral_prod_right'
  exact h.comp (measurable_obs_hid henc θ π i)

omit [MeasurableSub₂ G] in
lemma measurable_cv {enc : ℝ → G} (henc : Measurable enc) (hK : 1 ≤ K) (θ : ℝ) (π : HPar)
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set ((ObsSpace K b (Fin N) (Lab N G) (Out N G) × 𝒰) × ℝ)}
    (hC : MeasurableSet C) (i : Pt K b → Fin N) :
    Measurable fun ω : Hid N G =>
      ν {u | ((obs (memR K enc θ π ω) (dat i ω.2), u), tgt θ (lam K θ π ω.1) i) ∈ C} := by
  have mS : MeasurableSet {q : (ObsSpace K b (Fin N) (Lab N G) (Out N G) × ℝ) × 𝒰 |
      ((q.1.1, q.2), q.1.2) ∈ C} := by
    have : Measurable (fun q : (ObsSpace K b (Fin N) (Lab N G) (Out N G) × ℝ) × 𝒰 =>
      ((q.1.1, q.2), q.1.2)) := by fun_prop
    exact this hC
  have h : Measurable fun p : ObsSpace K b (Fin N) (Lab N G) (Out N G) × ℝ =>
      ν {u | ((p.1, u), p.2) ∈ C} := measurable_measure_prodMk_left mS
  exact h.comp ((measurable_obs_hid henc θ π i).prodMk ((measurable_tgt_hid hK θ π i).comp measurable_fst))

lemma measurable_bbCover {enc : ℝ → G} (henc : Measurable enc) {dec : G → ℝ} (hdec : Measurable dec)
    (hed : ∀ r, dec (enc r) = r) (hK : 1 ≤ K) (θ : ℝ) (π : HPar) (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] {C : Set ((ObsSpace K b (Fin N) (Lab N G) (Out N G) × 𝒰) × ℝ)}
    (hC : MeasurableSet C) :
    Measurable fun ω : Hid N G => bbCover (memR K enc θ π ω) (evLoss dec) (memP ω) ν C := by
  unfold memR memP
  simp only [bbCover_pad hdec hed _ _ _ ν hC, lintegral_fintype]
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_cv henc hK θ π ν hC i).mul_const _

omit [MeasurableSub₂ G] in
lemma measurable_bbWidth {enc : ℝ → G} (henc : Measurable enc) (θ : ℝ) (π : HPar) (ν : Measure 𝒰)
    [IsProbabilityMeasure ν] {C : Set ((ObsSpace K b (Fin N) (Lab N G) (Out N G) × 𝒰) × ℝ)}
    (hC : MeasurableSet C) :
    Measurable fun ω : Hid N G => bbWidth (memR K enc θ π ω) (memP ω) ν C := by
  unfold memR memP
  simp only [bbWidth_pad enc _ _ _ ν hC, lintegral_fintype]
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_wd henc θ π ν hC i).mul_const _

theorem avg_ineq {enc : ℝ → G} (henc : Measurable enc) {dec : G → ℝ} (hdec : Measurable dec)
    (hed : ∀ r, dec (enc r) = r) (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : ℝ) {π₀ π₁ : HPar}
    (hG : ∀ i : Pt K b → Fin N, Function.Injective i → ∀ p q,
      tV π₀ i p ⬝ᵥ tV π₀ i q = tV π₁ i p ⬝ᵥ tV π₁ i q)
    (h0 : π₁.a0 ^ 2 + π₁.a1 ^ 2 + π₁.a1 ^ 2 * mu K b + π₁.β * π₁.a0 = 0)
    {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0)
    (hv : √(v₀ : ℝ) ≤ √((π₁.a0 ^ 2 + π₁.a1 ^ 2 + π₁.a1 ^ 2 * mu K b) / ((K : ℝ) * b))
        - √((π₁.a0 ^ 2 + π₁.a1 ^ 2 + (π₁.β ^ 2 + π₁.g ^ 2)) / N))
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set ((ObsSpace K b (Fin N) (Lab N G) (Out N G) × 𝒰) × ℝ)} (hC : MeasurableSet C)
    {E : Set (Hid N G)} (hE : MeasurableSet E) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∫⁻ ω, bbCover (memR K enc θ π₁ ω) (evLoss dec) (memP ω) ν C ∂prior N m
        + gaussianPDF 0 v₀ (ℓ / 2) * ENNReal.ofReal ℓ
      ≤ (idxLaw K b N) {i | ¬ Function.Injective i} + (prior N m) Eᶜ
        + gaussianReal 0 v₀ (Icc (-(ℓ / 2)) (ℓ / 2))
        + gaussianPDF 0 v₀ (ℓ / 2) * ∫⁻ ω in E, bbWidth (memR K enc θ π₀ ω) (memP ω) ν C ∂prior N m := by
  have hK1 : 1 ≤ K := by omega
  set c := gaussianPDF 0 v₀ (ℓ / 2) with hc
  set I : Set ℝ := Icc (-(ℓ / 2)) (ℓ / 2) with hI
  set cv : (Pt K b → Fin N) → Hid N G → ℝ≥0∞ := fun i ω =>
    ν {u | ((obs (memR K enc θ π₁ ω) (dat i ω.2), u), tgt θ (lam K θ π₁ ω.1) i) ∈ C} with hcv
  set wd : (Pt K b → Fin N) → Hid N G → ℝ≥0∞ := fun i ω =>
    ∫⁻ u, volume {r : ℝ | ((obs (memR K enc θ π₀ ω) (dat i ω.2), u), r) ∈ C} ∂ν with hwd
  have mcv : ∀ i, Measurable (cv i) := fun i => measurable_cv henc hK1 θ π₁ ν hC i
  have mwd : ∀ i, Measurable (wd i) := fun i => measurable_wd henc θ π₀ ν hC i
  have e1 : ∫⁻ ω, bbCover (memR K enc θ π₁ ω) (evLoss dec) (memP ω) ν C ∂prior N m
      = ∫⁻ i, ∫⁻ ω, cv i ω ∂prior N m ∂idxLaw K b N := by
    have m2 : Measurable (Function.uncurry fun (ω : Hid N G) (i : Pt K b → Fin N) => cv i ω) :=
      measurable_from_prod_countable_left fun i => mcv i
    rw [← lintegral_lintegral_swap m2.aemeasurable]
    exact lintegral_congr fun ω => bbCover_pad hdec hed θ (lam K θ π₁ ω.1) ω.2 ν hC
  have e2 : ∫⁻ ω in E, bbWidth (memR K enc θ π₀ ω) (memP ω) ν C ∂prior N m
      = ∫⁻ i, ∫⁻ ω in E, wd i ω ∂prior N m ∂idxLaw K b N := by
    have m2 : Measurable (Function.uncurry fun (ω : Hid N G) (i : Pt K b → Fin N) => wd i ω) :=
      measurable_from_prod_countable_left fun i => mwd i
    rw [← lintegral_lintegral_swap m2.aemeasurable]
    exact lintegral_congr fun ω => bbWidth_pad enc θ (lam K θ π₀ ω.1) ω.2 ν hC
  have base : c * ENNReal.ofReal ℓ ≤ gaussianReal 0 v₀ I := by
    have := bathtub hv₀ hℓ (MeasurableSet.empty)
    simpa using this
  let B : Set (Pt K b → Fin N) := {i | ¬ Function.Injective i}
  let one : (Pt K b → Fin N) → ℝ≥0∞ := fun _ => 1
  have key : ∀ i : Pt K b → Fin N, ∫⁻ ω, cv i ω ∂prior N m + c * ENNReal.ofReal ℓ
      ≤ B.indicator one i + (prior N m) Eᶜ + gaussianReal 0 v₀ I
        + c * ∫⁻ ω in E, wd i ω ∂prior N m := by
    intro i
    by_cases hi : Function.Injective i
    · have h1 : B.indicator one i = 0 := Set.indicator_of_notMem (show i ∉ B from fun h => h hi) _
      rw [h1, zero_add]
      obtain ⟨g, v, mg, hvv, hJ⟩ := joint_law (K := K) (b := b) m henc hdec hed θ hi hK hb h0
      have hle : v₀ ≤ v := by
        have : √(v₀ : ℝ) ≤ √(v : ℝ) := hv.trans hvv
        exact_mod_cast (Real.sqrt_le_sqrt_iff (NNReal.coe_nonneg v)).1 this
      exact per_index (prior N m) (prior N m) ν (measurable_obs_hid henc θ π₀ i)
        (measurable_obs_hid henc θ π₁ i) ((measurable_tgt_hid hK1 θ π₁ i).comp measurable_fst)
        (obs_law_eq m henc θ hi (hG i hi)) mg hv₀ hle hJ hC hℓ hE
    · have h1 : B.indicator one i = 1 := Set.indicator_of_mem (show i ∈ B from hi) _
      rw [h1]
      have h2 : ∫⁻ ω, cv i ω ∂prior N m ≤ 1 := by
        calc ∫⁻ ω, cv i ω ∂prior N m ≤ ∫⁻ _, 1 ∂prior N m := lintegral_mono fun _ => prob_le_one
          _ = 1 := by simp
      calc ∫⁻ ω, cv i ω ∂prior N m + c * ENNReal.ofReal ℓ ≤ 1 + gaussianReal 0 v₀ I := add_le_add h2 base
        _ ≤ 1 + (prior N m) Eᶜ + gaussianReal 0 v₀ I + c * ∫⁻ ω in E, wd i ω ∂prior N m := by
            rw [add_assoc 1, add_comm ((prior N m) Eᶜ), ← add_assoc 1]
            exact le_add_right le_self_add
  have mA : Measurable fun i : Pt K b → Fin N => ∫⁻ ω, cv i ω ∂prior N m := .of_discrete
  have mB : Measurable fun i : Pt K b → Fin N => ∫⁻ ω in E, wd i ω ∂prior N m := .of_discrete
  have mI : Measurable (B.indicator one) := .of_discrete
  rw [e1, e2]
  calc _ = ∫⁻ i, (∫⁻ ω, cv i ω ∂prior N m + c * ENNReal.ofReal ℓ) ∂idxLaw K b N := by
        rw [lintegral_add_left mA]; simp
    _ ≤ ∫⁻ i, (B.indicator one i + (prior N m) Eᶜ + gaussianReal 0 v₀ I
        + c * ∫⁻ ω in E, wd i ω ∂prior N m) ∂idxLaw K b N := lintegral_mono key
    _ = _ := by
        have m3 : Measurable fun i : Pt K b → Fin N =>
            B.indicator one i + (prior N m) Eᶜ + gaussianReal 0 v₀ I := .of_discrete
        have m4 : Measurable fun i : Pt K b → Fin N => B.indicator one i + (prior N m) Eᶜ := .of_discrete
        have hB : ∫⁻ i, B.indicator one i ∂idxLaw K b N = idxLaw K b N B :=
          lintegral_indicator_one .of_discrete
        rw [lintegral_add_left m3, lintegral_add_left m4, lintegral_add_left mI, hB,
          lintegral_const_mul _ mB]
        simp [B]

theorem avg_width {enc : ℝ → G} (henc : Measurable enc) {dec : G → ℝ} (hdec : Measurable dec)
    (hed : ∀ r, dec (enc r) = r) (hK : 2 ≤ K) (hb : 1 ≤ b) (θ : ℝ) {π₀ π₁ : HPar}
    (hG : ∀ i : Pt K b → Fin N, Function.Injective i → ∀ p q,
      tV π₀ i p ⬝ᵥ tV π₀ i q = tV π₁ i p ⬝ᵥ tV π₁ i q)
    (h0 : π₁.a0 ^ 2 + π₁.a1 ^ 2 + π₁.a1 ^ 2 * mu K b + π₁.β * π₁.a0 = 0)
    {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0)
    (hv : √(v₀ : ℝ) ≤ √((π₁.a0 ^ 2 + π₁.a1 ^ 2 + π₁.a1 ^ 2 * mu K b) / ((K : ℝ) * b))
        - √((π₁.a0 ^ 2 + π₁.a1 ^ 2 + (π₁.β ^ 2 + π₁.g ^ 2)) / N))
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {C : Set ((ObsSpace K b (Fin N) (Lab N G) (Out N G) × 𝒰) × ℝ)} (hC : MeasurableSet C)
    {E : Set (Hid N G)} (hE : MeasurableSet E) {α δ ε : ℝ} (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε)
    (hδ : (idxLaw K b N) {i | ¬ Function.Injective i} ≤ ENNReal.ofReal δ)
    (hε : (prior N m) Eᶜ ≤ ENNReal.ofReal ε)
    (hcov : ENNReal.ofReal (1 - α)
      ≤ ∫⁻ ω, bbCover (memR K enc θ π₁ ω) (evLoss dec) (memP ω) ν C ∂prior N m) :
    ENNReal.ofReal (2 * √v₀ * zq ((α + δ + ε) / 2))
      ≤ ∫⁻ ω in E, bbWidth (memR K enc θ π₀ ω) (memP ω) ν C ∂prior N m := by
  refine solve_width hv₀ hδ0 hε0 hcov fun ℓ hℓ => ?_
  refine (avg_ineq m henc hdec hed hK hb θ hG h0 hv₀ hv ν hC hE hℓ).trans ?_
  gcongr

end Mean
end PriceOfTable.BB
