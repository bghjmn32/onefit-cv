import BW.LiftLow
/-! # Typical members: finitely many events at once -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

section event
variable {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}
  (P : Measure 𝒵) [IsProbabilityMeasure P]

/-- The base samples whose (loss table, target) falls into `E`. -/
def Ebase (β : Multiset 𝒵 → 𝒵 → Bool) (P : Measure 𝒵) (E : Set ((Pt K b → ℝ) × ℝ)) : Set (Pt K b → 𝒵) :=
  {s | (lossTable (ellB β) s, Rbar (ellB β) P s) ∈ E}

lemma event_member (hK : 0 < K) (ω : Om M H 𝒵) {t : ℝ} (t0 : 0 < t) {E E' : Set ((Pt K b → ℝ) × ℝ)}
    (hE : ∀ T r r', |r - r'| ≤ t → (T, r) ∈ E → (T, r') ∈ E') :
    mavg ((Ebase β P E).indicator 1) ω.1 - (1 + 1 / t) * Dev K b β P ω.1
      ≤ (sampleLaw K b (popB ω)).real
          {d | (lossTable (err01 (bbR β ω)) d, Rbar (err01 (bbR β ω)) (popB ω) d) ∈ E'} := by
  classical
  let S : Set (Pt K b → Xin M H × Bool) := {d | (lossTable (err01 (bbR β ω)) d, Rbar (err01 (bbR β ω)) (popB ω) d) ∈ E'}
  have mS : MeasurableSet S := MeasurableSet.of_discrete
  show _ ≤ (sampleLaw K b (popB ω)).real S
  rw [← integral_indicator_one mS, member_int]
  unfold mavg Dev
  rw [← integral_const_mul, ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun j => ?_
  have e1 : ∀ d : Pt K b → Xin M H × Bool, (0 : ℝ) ≤ (S.indicator (1 : (Pt K b → Xin M H × Bool) → ℝ)) d :=
    fun d => indicator_nonneg (fun _ _ => zero_le_one) d
  have e2 : (Ebase β P E).indicator (1 : (Pt K b → 𝒵) → ℝ) (fun t => ω.1 (j t)) ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _
  have t1 : 0 < 1 / t := by positivity
  show (Ebase β P E).indicator (1 : (Pt K b → 𝒵) → ℝ) (fun t => ω.1 (j t)) - (1 + 1 / t) * devJ β P ω.1 j ≤ _
  have dn := devJ_nonneg (β := β) P ω.1 j
  by_cases big : 1 ≤ (1 + 1 / t) * devJ β P ω.1 j
  · exact le_trans (by linarith) (e1 _)
  have hj : Function.Injective j := by
    by_contra h
    refine big ?_
    unfold devJ; rw [ite_eq_right h]; linarith
  have small : devJ β P ω.1 j ≤ t := by
    by_contra h
    refine big ?_
    have : 1 ≤ 1 / t * devJ β P ω.1 j := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ t0]; linarith
    linarith
  by_cases hs : (fun t => ω.1 (j t)) ∈ Ebase β P E
  · have key : (fun t => pt ω (j t)) ∈ S := by
      show (lossTable (err01 (bbR β ω)) (fun t => pt ω (j t)), Rbar (err01 (bbR β ω)) (popB ω) (fun t => pt ω (j t))) ∈ E'
      have r1 : Rbar (err01 (bbR β ω)) (popB ω) (fun t => pt ω (j t)) = RmJ β ω.1 j := by unfold Rbar RmJ; rw [risk_pt]
      rw [table_pt, tabB_inj β ω.1 hj, r1]
      have h1 : (lossTable (ellB β) (fun t => ω.1 (j t)), Rbar (ellB β) P fun t => ω.1 (j t)) ∈ E := hs
      have h2 := RmJ_dev (β := β) P hK j ω.1
      have h3 : devJ β P ω.1 j = ∑ k, |rskB j (bZ β ω.1 j) k - foldRisk (ellB β) P (fun t => ω.1 (j t)) k| := by
        unfold devJ; rw [ite_eq_left hj]
      rw [← h3, abs_sub_comm] at h2
      exact hE _ _ _ (h2.trans small) h1
    rw [indicator_of_mem key]
    show _ ≤ (1 : ℝ)
    have : 0 ≤ (1 + 1 / t) * devJ β P ω.1 j := by positivity
    linarith
  · rw [indicator_of_notMem hs]
    have : 0 ≤ (1 + 1 / t) * devJ β P ω.1 j := by positivity
    exact le_trans (by linarith) (e1 _)

variable {ι : Type} [Fintype ι]

/-- The atypical hidden features, uniform version: the deviation, `D`, `C` or one of finitely
many events is too far from the base problem. -/
def BadU (K b : ℕ) (β : Multiset 𝒵 → 𝒵 → Bool) (P : Measure 𝒵) (E : ι → Set ((Pt K b → ℝ) × ℝ)) (κ : ℝ) :
    Set (Fin M → 𝒵) :=
  {Z | κ < Dev K b β P Z}
  ∪ ({Z | κ < |mavg (fun s => quad aD (resid (K := K) (b := b) (ellB β) P s)) Z
        - ∫ s, quad aD (resid (K := K) (b := b) (ellB β) P s) ∂sampleLaw K b P|}
  ∪ ({Z | κ < |mavg (fun s => quad aC (resid (K := K) (b := b) (ellB β) P s)) Z
        - ∫ s, quad aC (resid (K := K) (b := b) (ellB β) P s) ∂sampleLaw K b P|}
  ∪ ⋃ i, {Z | κ < |mavg ((Ebase β P (E i)).indicator 1) Z - ∫ s, (Ebase β P (E i)).indicator 1 s ∂sampleLaw K b P|}))

/-- Upper bound for the probability of being atypical; `c` is the number of events. -/
noncomputable def badU (K b M : ℕ) (κ : ℝ) (c : ℕ) : ℝ :=
  (K * √(4 * (K * b) / M) + (K * b : ℝ) ^ 2 / M) / κ + (2 + c) * ((2 * (K * b)) ^ 2 * ((2 * (K * b) : ℝ) ^ 2 / M) / κ ^ 2)

lemma badU_nonneg (K b M : ℕ) {κ : ℝ} (k0 : 0 < κ) (c : ℕ) : 0 ≤ badU K b M κ c := by unfold badU; positivity

lemma measurableSet_Ebase (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ))
    {E : Set ((Pt K b → ℝ) × ℝ)} (mE : MeasurableSet E) : MeasurableSet (Ebase β P E) :=
  ((measurable_tableB hβ).prodMk (measurable_Rbar P mr)) mE

lemma measurableSet_BadU (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ))
    {E : ι → Set ((Pt K b → ℝ) × ℝ)} (mE : ∀ i, MeasurableSet (E i)) (κ : ℝ) :
    MeasurableSet (BadU K b β P E κ : Set (Fin M → 𝒵)) := by
  have g : ∀ {F : (Pt K b → 𝒵) → ℝ} {c : ℝ}, Measurable F → MeasurableSet {Z : Fin M → 𝒵 | κ < |mavg F Z - c|} := fun mF =>
    measurableSet_lt measurable_const (measurable_norm.comp ((measurable_mavg mF).sub measurable_const))
  exact (measurableSet_lt measurable_const (measurable_Dev P hβ mr)).union ((g (measurable_quadB P hβ mr aD)).union
    ((g (measurable_quadB P hβ mr aC)).union
      (MeasurableSet.iUnion fun i => g (measurable_one.indicator (measurableSet_Ebase P hβ mr (mE i))))))

theorem prob_BadU (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) {E : ι → Set ((Pt K b → ℝ) × ℝ)}
    (mE : ∀ i, MeasurableSet (E i)) {κ : ℝ} (k0 : 0 < κ) :
    (Measure.pi fun _ : Fin M => P).real (BadU K b β P E κ) ≤ badU K b M κ (Fintype.card ι) := by
  have hn : (1 : ℝ) ≤ K * b := by exact_mod_cast Nat.mul_pos hK hb
  have p1 := prob_Dev (M := M) P hb hK hβ mr k0
  have q : ∀ a : Pt K b → Pt K b → Bool, _ := fun a =>
    prob_mavg (M := M) P (measurable_quadB P hβ mr a) (B := K * b) (fun s => quad_bd hn a (bit_resid P s)) k0
  have p4 := fun i => prob_mavg (M := M) P (measurable_one.indicator (measurableSet_Ebase (β := β) P hβ mr (mE i))) (B := K * b)
    (fun s => by
      refine le_trans ?_ hn
      have h01 := ind01 (Ebase β P (E i)) s
      rw [abs_of_nonneg h01.1]
      exact h01.2) k0
  have p5 := (measureReal_iUnion_fintype_le (μ := Measure.pi fun _ : Fin M => P)
    (fun i => {Z : Fin M → 𝒵 | κ < |mavg ((Ebase β P (E i)).indicator 1) Z
      - ∫ s, (Ebase β P (E i)).indicator 1 s ∂sampleLaw K b P|})).trans (Finset.sum_le_sum fun i _ => p4 i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at p5
  unfold BadU badU
  refine (measureReal_union_le _ _).trans (add_le_add p1 ?_)
  refine (measureReal_union_le _ _).trans ?_
  have h3 := (measureReal_union_le (μ := Measure.pi fun _ : Fin M => P) _ _).trans (add_le_add (q aC) p5)
  refine (add_le_add (q aD) h3).trans (le_of_eq ?_)
  ring

lemma badU_tendsto (K b : ℕ) (κ : ℝ) (c : ℕ) : Tendsto (fun M : ℕ => badU K b M κ c) atTop (𝓝 0) := by
  have i : ∀ c : ℝ, Tendsto (fun M : ℕ => c / (M : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have s : Tendsto (fun M : ℕ => √(4 * (K * b) / M : ℝ)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (i (4 * (K * b)))
    rw [Real.sqrt_zero] at this
    exact this
  have h1 : Tendsto (fun M : ℕ => (K * √(4 * (K * b) / M) + (K * b : ℝ) ^ 2 / M) / κ) atTop (𝓝 ((K * 0 + 0) / κ)) :=
    ((s.const_mul _).add (i _)).div_const _
  have h2 : Tendsto (fun M : ℕ => (2 + c : ℝ) * ((2 * (K * b)) ^ 2 * ((2 * (K * b) : ℝ) ^ 2 / M) / κ ^ 2)) atTop
      (𝓝 ((2 + c : ℝ) * ((2 * (K * b)) ^ 2 * 0 / κ ^ 2))) := (((i _).const_mul _).div_const _).const_mul _
  have := h1.add h2
  simpa [badU] using this

theorem good_memberU (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) {E : ι → Set ((Pt K b → ℝ) × ℝ)}
    (mE : ∀ i, MeasurableSet (E i)) {κ : ℝ} {ω : Om M H 𝒵} (h : ω.1 ∉ BadU K b β P E κ) :
    |Dn K b (err01 (bbR β ω)) (popB ω) - Dn K b (ellB β) P| ≤ (2 * (K * b) + 1) * κ ∧
    |Cn K b (err01 (bbR β ω)) (popB ω) - Cn K b (ellB β) P| ≤ (2 * (K * b) + 1) * κ ∧
    ∀ (i : ι) (t : ℝ), 0 < t → ∀ E' : Set ((Pt K b → ℝ) × ℝ), (∀ T r r', |r - r'| ≤ t → (T, r) ∈ E i → (T, r') ∈ E') →
      (sampleLaw K b P).real (Ebase β P (E i)) - (2 + 1 / t) * κ ≤ (sampleLaw K b (popB ω)).real
        {d | (lossTable (err01 (bbR β ω)) d, Rbar (err01 (bbR β ω)) (popB ω) d) ∈ E'} := by
  have hn : (1 : ℝ) ≤ K * b := by exact_mod_cast Nat.mul_pos hK hb
  simp only [BadU, mem_union, mem_ofPred_eq, not_or, not_lt, mem_iUnion, not_exists] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have mT := measurable_tableB hβ
  have q : ∀ a : Pt K b → Pt K b → Bool,
      |mavg (fun s => quad a (resid (K := K) (b := b) (ellB β) P s)) ω.1
        - ∫ s, quad a (resid (K := K) (b := b) (ellB β) P s) ∂sampleLaw K b P| ≤ κ →
      |∫ d, quad a (resid (err01 (bbR β ω)) (popB ω) d) ∂sampleLaw K b (popB ω)
        - ∫ s, quad a (resid (K := K) (b := b) (ellB β) P s) ∂sampleLaw K b P| ≤ (2 * (K * b) + 1) * κ := fun a ha => by
    have a1 := quad_member P hn hb a ω (β := β)
    have a2 : 2 * (K * b) * Dev K b β P ω.1 ≤ 2 * (K * b) * κ := mul_le_mul_of_nonneg_left h1 (by linarith)
    have a3 := abs_sub_le (∫ d, quad a (resid (err01 (bbR β ω)) (popB ω) d) ∂sampleLaw K b (popB ω))
      (mavg (fun s => quad a (resid (K := K) (b := b) (ellB β) P s)) ω.1)
      (∫ s, quad a (resid (K := K) (b := b) (ellB β) P s) ∂sampleLaw K b P)
    linarith
  refine ⟨?_, ?_, fun i t t0 E' hE => ?_⟩
  · rw [Dn_quad Measurable.of_discrete Measurable.of_discrete (member_resid_bd ω), Dn_quad mT mr (bit_resid P)]
    exact q aD h2
  · rw [Cn_quad Measurable.of_discrete Measurable.of_discrete (member_resid_bd ω), Cn_quad mT mr (bit_resid P)]
    exact q aC h3
  · have c := event_member (β := β) P hK ω t0 hE
    have e : ∫ s, (Ebase β P (E i)).indicator 1 s ∂sampleLaw K b P = (sampleLaw K b P).real (Ebase β P (E i)) :=
      integral_indicator_one (measurableSet_Ebase P hβ mr (mE i))
    have h4 := h4 i
    rw [e] at h4
    have h5 := (abs_le.1 h4).1
    have t1 : 0 < 1 / t := by positivity
    have h6 : (1 + 1 / t) * Dev K b β P ω.1 ≤ (1 + 1 / t) * κ := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith

end event
end PriceOfTable.BW
