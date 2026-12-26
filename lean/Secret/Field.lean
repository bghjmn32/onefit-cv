import Secret.Basic
import Secret.Price
/-! # The price: a set that covers on the hard family is long on the easy family -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw)
open PriceOfTable (TVLe zq)
open scoped ENNReal NNReal

namespace Secret

theorem mu_pos {K : ℕ} (hK : 2 ≤ K) : 0 < mu K := by
  unfold mu
  have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  rcases hK.eq_or_lt with h | h
  · subst h; norm_num
  · have h3 : (3 : ℝ) ≤ K := by exact_mod_cast h
    have h4 : 0 < ((K : ℝ) - 2) / ((K : ℝ) - 1) := div_pos (by linarith) (by linarith)
    have h5 : 0 < ((K : ℝ) - 1) := by linarith
    positivity

/-- Scaling the last coordinate of a set by `√n`. -/
theorem volume_affine (S : Set ℝ) (c : ℝ) {r : ℝ} (hr : 0 < r) : volume {f : ℝ | c - f / r ∈ S} = ENNReal.ofReal r * volume S := by
  have h1 : {f : ℝ | c - f / r ∈ S} = (fun f => (-r⁻¹) * f) ⁻¹' ((fun f => c + f) ⁻¹' S) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [show c + -r⁻¹ * f = c - f / r by field_simp; ring]
  rw [h1, Real.volume_preimage_mul_left (by simpa using hr.ne'), measure_preimage_add]
  congr 2
  rw [inv_neg, inv_inv, abs_neg, abs_of_pos hr]

section Transfer
variable {R 𝒯 X Y Ω : Type*} [MeasurableSpace R] [MeasurableSpace 𝒯] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

/-- A set of (record, seed, target) triples rewritten in terms of the table and the scaled error. -/
def pull (rho : 𝒯 → R) (hat : 𝒯 → ℝ) (r : ℝ) (C : Set ((R × Ω) × ℝ)) : Set ((𝒯 × Ω) × ℝ) :=
  {p | ((rho p.1.1, p.1.2), hat p.1.1 - p.2 / r) ∈ C}

theorem measurableSet_pull {rho : 𝒯 → R} (hρ : Measurable rho) {hat : 𝒯 → ℝ} (hh : Measurable hat) (r : ℝ) {C : Set ((R × Ω) × ℝ)}
    (hC : MeasurableSet C) : MeasurableSet (pull rho hat r C) := by
  have : Measurable fun p : (𝒯 × Ω) × ℝ => ((rho p.1.1, p.1.2), hat p.1.1 - p.2 / r) := by fun_prop
  exact this hC

/-- Coverage in terms of the table and the scaled error. -/
theorem cover_pull (N : Measure X) [IsProbabilityMeasure N] (ν : Measure Ω) [IsProbabilityMeasure ν] {sh : X → Y} (hs : Measurable sh)
    {tab : Y → 𝒯} (ht : Measurable tab) {rec' : Y → R} {bar err : Y → ℝ} {rho : 𝒯 → R} (hρ : Measurable rho) {hat : 𝒯 → ℝ}
    (hb : Measurable bar) {r : ℝ} (h1 : ∀ y, rec' y = rho (tab y)) (h2 : ∀ y, hat (tab y) - err y / r = bar y)
    {C : Set ((R × Ω) × ℝ)} (hC : MeasurableSet C) :
    ((N.map sh).prod ν).real {q | ((rec' q.1, q.2), bar q.1) ∈ C}
      = (N.prod ν).real {q | ((tab (sh q.1), q.2), err (sh q.1)) ∈ pull rho hat r C} := by
  simp only [h1]
  have mS : MeasurableSet {q : Y × Ω | ((rho (tab q.1), q.2), bar q.1) ∈ C} := by
    have : Measurable fun q : Y × Ω => ((rho (tab q.1), q.2), bar q.1) := by fun_prop
    exact this hC
  rw [measureReal_def, measureReal_def, prod_map_left _ _ hs mS]
  congr 2
  ext q
  simp only [pull, Set.mem_ofPred_eq, h2]

/-- Expected length in terms of the table and the scaled error. -/
theorem width_pull (N : Measure X) [IsProbabilityMeasure N] (ν : Measure Ω) [IsProbabilityMeasure ν] {sh : X → Y} (hs : Measurable sh)
    {tab : Y → 𝒯} (ht : Measurable tab) {rec' : Y → R} {rho : 𝒯 → R} (hρ : Measurable rho) {hat : 𝒯 → ℝ} {r : ℝ} (hr : 0 < r)
    (h1 : ∀ y, rec' y = rho (tab y)) {C : Set ((R × Ω) × ℝ)} (hC : MeasurableSet C) :
    ∫⁻ q, volume {f : ℝ | ((tab (sh q.1), q.2), f) ∈ pull rho hat r C} ∂N.prod ν
      = ENNReal.ofReal r * ∫⁻ q, volume {f : ℝ | ((rec' q.1, q.2), f) ∈ C} ∂(N.map sh).prod ν := by
  simp only [h1]
  have mf : Measurable fun p : R × Ω => volume {f : ℝ | (p, f) ∈ C} := measurable_measure_prodMk_left hC
  have mg : Measurable fun q : Y × Ω => volume {f : ℝ | ((rho (tab q.1), q.2), f) ∈ C} :=
    mf.comp (((hρ.comp ht).comp measurable_fst).prodMk measurable_snd)
  have mg' : Measurable fun q : X × Ω => volume {f : ℝ | ((rho (tab (Prod.map sh id q).1), (Prod.map sh id q).2), f) ∈ C} :=
    mg.comp (hs.prodMap measurable_id)
  have e2 : (N.map sh).prod ν = (N.prod ν).map (Prod.map sh id) := by
    rw [← Measure.map_prod_map _ _ hs measurable_id, Measure.map_id]
  rw [e2, lintegral_map mg (hs.prodMap measurable_id), ← lintegral_const_mul _ mg']
  refine lintegral_congr fun q => ?_
  have h5 : {f : ℝ | ((tab (sh q.1), q.2), f) ∈ pull rho hat r C}
      = {f : ℝ | hat (tab (sh q.1)) - f / r ∈ {f : ℝ | ((rho (tab (sh q.1)), q.2), f) ∈ C}} := rfl
  rw [h5, volume_affine _ _ hr]
  rfl

end Transfer

/-- Numerical step: the abstract bound is at least `√(1 + μ_K) - ε` textbook widths. -/
theorem width_compare {m ε s e0 a z' D n : ℝ} (hm : 0 < m) (hz : 0 < a) (hz' : 0 < z') (hD : D ≤ 1 + s) (hn : 0 < n)
    (hlim : (√(1 + m) - ε) * (a * √(1 + s)) ≤ √(1 + (1 - e0) * m) * z') (he : e0 ≤ 1) :
    (√(1 + m) - ε) * (2 * a * √(D / n)) ≤ 2 * √((Real.toNNReal (1 + (1 - e0) * m) : ℝ≥0) : ℝ) * z' / √n := by
  have hr : 0 < √n := Real.sqrt_pos.2 hn
  have hv : ((Real.toNNReal (1 + (1 - e0) * m) : ℝ≥0) : ℝ) = 1 + (1 - e0) * m := Real.coe_toNNReal _ (by nlinarith)
  rw [hv, Real.sqrt_div' _ hn.le, le_div_iff₀ hr]
  have e1 : (√(1 + m) - ε) * (2 * a * (√D / √n)) * √n = 2 * ((√(1 + m) - ε) * (a * √D)) := by field_simp
  rw [e1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases le_or_gt (√(1 + m) - ε) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (by positivity)
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ h.le) hlim
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) hz.le

section Field
variable {K b κ T tstar d : ℕ} {e0 : ℝ} {φ : ℝ → ℝ}

theorem measurable_data : Measurable fun q : Secrets K d × (Pt K b → Raw d) => shift q.1.2 q.2 :=
  Measurable.shift (measurable_snd.comp measurable_fst) measurable_snd

theorem measurable_weights (hard : Bool) (e0 : ℝ) (κ : ℕ) :
    Measurable fun q : Secrets K d × (Pt K b → Raw d) => wvec hard e0 κ q.1 (shift q.1.2 q.2) :=
  Measurable.wvec hard e0 κ measurable_fst measurable_data

theorem measurable_table (hard : Bool) (e0 : ℝ) (κ : ℕ) :
    Measurable fun q : Secrets K d × (Pt K b → Raw d) => (shift q.1.2 q.2, wvec hard e0 κ q.1 (shift q.1.2 q.2)) :=
  measurable_data.prodMk (measurable_weights hard e0 κ)

theorem measurable_err (hφ : Measurable φ) (hard : Bool) (e0 : ℝ) (κ : ℕ) :
    Measurable fun q : Secrets K d × (Pt K b → Raw d) =>
      errW φ (meanOf q.1.2) (shift q.1.2 q.2) (wvec hard e0 κ q.1 (shift q.1.2 q.2)) :=
  Measurable.errW hφ (measurable_meanOf.comp (measurable_snd.comp measurable_fst)) measurable_data (measurable_weights hard e0 κ)

theorem fst_jointLaw (hφ : Measurable φ) (hard : Bool) : (jointLaw φ hard e0 κ K b d).fst
    = ((prior K d).prod (sampleLaw K b (pop 0))).map fun q => (shift q.1.2 q.2, wvec hard e0 κ q.1 (shift q.1.2 q.2)) := by
  have h1 := measurable_table (K := K) (b := b) (d := d) hard e0 κ
  have h2 := measurable_err (K := K) (b := b) (d := d) hφ hard e0 κ
  unfold jointLaw Measure.fst
  rw [Measure.map_map measurable_fst (h1.prodMk h2)]
  rfl

/-- What "the record is a public function `rho` of the raw data and the output weights" means. -/
def ReadBy (φ : ℝ → ℝ) (T tstar : ℕ) (e0 : ℝ) (κ : ℕ) (rho : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) → Rec K b T d) : Prop :=
  ∀ (hard : Bool) (h : Secrets K d) (x : Pt K b → Raw d),
    record φ T {tstar} (member hard tstar e0 κ h) x = rho (x, wvec hard e0 κ h x) ∧
      foldW T (member hard tstar e0 κ h) x = wvec hard e0 κ h x

variable {rho : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) → Rec K b T d} {Ω : Type} [MeasurableSpace Ω]

/-- Coverage on a member, in terms of its table and scaled error. -/
theorem cover_member (hφ : Measurable φ) (hn : 0 < (K : ℝ) * b) (mrho : Measurable rho) (hrho : ReadBy φ T tstar e0 κ rho)
    (ν : Measure Ω) [IsProbabilityMeasure ν] {C : Set ((Rec K b T d × Ω) × ℝ)} (hC : MeasurableSet C) (hard : Bool) (h : Secrets K d) :
    cover φ {tstar} (member hard tstar e0 κ h) ν C = ((sampleLaw K b (pop (0 : Fin d → ℝ))).prod ν).real {q |
      (((shift h.2 q.1, wvec hard e0 κ h (shift h.2 q.1)), q.2), errW φ (meanOf h.2) (shift h.2 q.1) (wvec hard e0 κ h (shift h.2 q.1)))
        ∈ pull rho (fun q => RhatW φ q.1 q.2) (√((K : ℝ) * b)) C} := by
  have hr : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn
  have ms : Measurable fun x : Pt K b → Raw d => shift h.2 x := Measurable.shift measurable_const measurable_id
  have mw1 : Measurable fun x : Pt K b → Raw d => wvec hard e0 κ h x := Measurable.wvec hard e0 κ measurable_const measurable_id
  have mw : Measurable fun x : Pt K b → Raw d => (x, wvec hard e0 κ h x) := measurable_id.prodMk mw1
  have h2 : ∀ x : Pt K b → Raw d, RhatW φ x (wvec hard e0 κ h x) - errW φ (meanOf h.2) x (wvec hard e0 κ h x) / √((K : ℝ) * b)
      = RbarW φ (meanOf h.2) (foldW T (member hard tstar e0 κ h) x) := fun x => by
    rw [(hrho hard h x).2]
    unfold errW; field_simp; ring
  have mb : Measurable fun x : Pt K b → Raw d => RbarW φ (meanOf h.2) (foldW T (member hard tstar e0 κ h) x) := by
    simp only [← h2]
    exact (Measurable.RhatW hφ measurable_id mw1).sub ((Measurable.errW hφ measurable_const measurable_id mw1).div_const _)
  have h3 := cover_pull (sampleLaw K b (pop (0 : Fin d → ℝ))) ν ms mw mrho (hat := fun q => RhatW φ q.1 q.2) mb
    (fun x => (hrho hard h x).1) h2 hC
  rw [← sampleLaw_eq_map] at h3
  exact h3

/-- Expected length on a member, in terms of its table. -/
theorem width_member (hn : 0 < (K : ℝ) * b) (mrho : Measurable rho) (hrho : ReadBy φ T tstar e0 κ rho)
    (ν : Measure Ω) [IsProbabilityMeasure ν] {C : Set ((Rec K b T d × Ω) × ℝ)} (hC : MeasurableSet C) (hard : Bool) (h : Secrets K d) :
    ∫⁻ q, volume {r : ℝ | (((shift h.2 q.1, wvec hard e0 κ h (shift h.2 q.1)), q.2), r)
        ∈ pull rho (fun q => RhatW φ q.1 q.2) (√((K : ℝ) * b)) C} ∂(sampleLaw K b (pop (0 : Fin d → ℝ))).prod ν
      = ENNReal.ofReal (√((K : ℝ) * b)) * width φ {tstar} (member hard tstar e0 κ h) ν C := by
  have hr : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn
  have ms : Measurable fun x : Pt K b → Raw d => shift h.2 x := Measurable.shift measurable_const measurable_id
  have mw1 : Measurable fun x : Pt K b → Raw d => wvec hard e0 κ h x := Measurable.wvec hard e0 κ measurable_const measurable_id
  have mw : Measurable fun x : Pt K b → Raw d => (x, wvec hard e0 κ h x) := measurable_id.prodMk mw1
  have h6 := width_pull (sampleLaw K b (pop (0 : Fin d → ℝ))) ν ms mw mrho (hat := fun q => RhatW φ q.1 q.2) hr
    (fun x => (hrho hard h x).1) hC
  rw [← sampleLaw_eq_map] at h6
  exact h6

/-- **Price for one fold size.** -/
theorem price_field {s α ε : ℝ} (hK : 2 ≤ K) (hn : 0 < (K : ℝ) * b) (hφ : Measurable φ) (mrho : Measurable rho)
    (hrho : ReadBy φ T tstar e0 κ rho) {τf : (Pt K b → Raw d) × (Fin K → Fin d → ℝ) → ℝ} (hτf : Measurable τf)
    (hlaw : TVLe (jointLaw φ true e0 κ K b d) (spread τf (vRef K e0) (jointLaw φ false e0 κ K b d).fst) s) {G₁ G₀ : Set (Secrets K d)}
    (mG₁ : MeasurableSet G₁) (mG₀ : MeasurableSet G₀) (h₁ : (prior K d).real G₁ᶜ ≤ 2 * s) (h₀ : (prior K d).real G₀ᶜ ≤ 2 * s)
    (hD : ∀ h ∈ G₀, DnW (K := K) (b := b) φ (meanOf h.2) (wvec false e0 κ h) ≤ 1 + s) (hs0 : 0 < s) (hs8 : s ≤ 1 / 8) (hα0 : 0 < α)
    (hsα : α + 6 * s < 1) (he1 : e0 ≤ 1)
    (hlim : (√(1 + mu K) - ε) * (zq (α / 2) * √(1 + s)) ≤ √(1 + (1 - e0) * mu K) * zq ((α + s + 5 * s) / 2))
    (ν : Measure Ω) [IsProbabilityMeasure ν] {C : Set ((Rec K b T d × Ω) × ℝ)} (hC : MeasurableSet C)
    (hcov : ∀ h ∈ G₁, 1 - α - s ≤ cover φ {tstar} (member true tstar e0 κ h) ν C) :
    ∃ h ∈ G₀, ENNReal.ofReal ((√(1 + mu K) - ε) * wD φ K b T (zq (α / 2)) (member false tstar e0 κ h))
      ≤ width φ {tstar} (member false tstar e0 κ h) ν C := by
  have hμ := mu_pos hK
  have hr : 0 < √((K : ℝ) * b) := Real.sqrt_pos.2 hn
  have hv : vRef K e0 ≠ 0 := by
    unfold vRef
    have : 0 < 1 + (1 - e0) * mu K := by nlinarith
    simpa using this
  rw [fst_jointLaw hφ] at hlaw
  obtain ⟨h, hh, hle⟩ := price_core (prior K d) (sampleLaw K b (pop (0 : Fin d → ℝ))) ν (measurable_table true e0 κ)
    (measurable_table false e0 κ) (measurable_err hφ true e0 κ) hτf hv hlaw mG₁ mG₀ h₁ h₀ (by linarith)
    (measurableSet_pull mrho (measurable_RhatW hφ) (√((K : ℝ) * b)) hC) (β := α + s) (by linarith) (by linarith) fun h hh => by
      have h1 := hcov h hh
      rw [cover_member hφ hn mrho hrho ν hC] at h1
      have h2 : 1 - (α + s) = 1 - α - s := by ring
      rw [h2]
      exact h1
  refine ⟨h, hh, ?_⟩
  have h7 := hle.trans (width_member hn mrho hrho ν hC false h).le
  have hfw : foldW (K := K) (b := b) T (member false tstar e0 κ h) = wvec false e0 κ h := funext fun x => (hrho false h x).2
  have hz : 0 < zq (α / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hz' : 0 < zq ((α + s + 5 * s) / 2) := PriceOfTable.zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have h8 : (√(1 + mu K) - ε) * wD φ K b T (zq (α / 2)) (member false tstar e0 κ h)
      ≤ 2 * √(vRef K e0) * zq ((α + s + 5 * s) / 2) / √((K : ℝ) * b) := by
    unfold wD vRef
    rw [hfw]
    exact width_compare hμ hz hz' (hD h hh) hn hlim he1
  refine (ENNReal.ofReal_le_ofReal h8).trans ?_
  rw [ENNReal.ofReal_div_of_pos hr]
  exact ENNReal.div_le_of_le_mul' h7

end Field

end Secret
