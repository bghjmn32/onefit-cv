import BW.Typical
/-! # Probability of atypical members -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

section
variable {K b M : ℕ} [NeZero M] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}
  (P : Measure 𝒵) [IsProbabilityMeasure P]

lemma ind01 {α : Type*} (S : Set α) (x : α) : 0 ≤ S.indicator (1 : α → ℝ) x ∧ S.indicator (1 : α → ℝ) x ≤ 1 :=
  ⟨indicator_nonneg (fun _ _ => zero_le_one) x, indicator_le_self' (fun _ _ => zero_le_one) x⟩

lemma measurable_mavg {F : (Pt K b → 𝒵) → ℝ} (mF : Measurable F) : Measurable (mavg F : (Fin M → 𝒵) → ℝ) := by
  have : Measurable fun q : (Fin M → 𝒵) × (Pt K b → Fin M) => F fun t => q.1 (q.2 t) :=
    measurable_from_prod_countable_left fun j => mF.comp (measurable_pull j)
  exact (this.stronglyMeasurable.integral_prod_right).measurable

lemma measurable_devJ (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ))
    (j : Pt K b → Fin M) : Measurable fun Z : Fin M → 𝒵 => devJ β P Z j := by
  unfold devJ
  split_ifs
  · exact Finset.measurable_fun_sum _ fun k _ => measurable_norm.comp (measurable_dev P hβ mr j k)
  · exact measurable_const

lemma measurable_devJ2 (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) :
    Measurable fun q : (Fin M → 𝒵) × (Pt K b → Fin M) => devJ β P q.1 q.2 :=
  measurable_from_prod_countable_left fun j => measurable_devJ P hβ mr j

lemma measurable_Dev (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) :
    Measurable (Dev K b β P : (Fin M → 𝒵) → ℝ) :=
  ((measurable_devJ2 P hβ mr).stronglyMeasurable.integral_prod_right).measurable

lemma devJ_le (Z : Fin M → 𝒵) (j : Pt K b → Fin M) : devJ β P Z j ≤ K + 1 := by
  unfold devJ
  split_ifs
  · refine (Finset.sum_le_sum fun k _ => dev_le P j Z k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
  · have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith

lemma mean_Dev (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) :
    ∫ Z, Dev K b β P Z ∂(Measure.pi fun _ : Fin M => P) ≤ K * √(4 * (K * b) / M) + (K * b : ℝ) ^ 2 / M := by
  classical
  have M0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  unfold Dev
  have mm := measurable_devJ2 (M := M) P hβ mr
  have iU : Integrable (Function.uncurry fun (Z : Fin M → 𝒵) (j : Pt K b → Fin M) => devJ β P Z j)
      ((Measure.pi fun _ : Fin M => P).prod (sampleLaw K b (unf M))) :=
    intB mm (B := K + 1) fun q => by
      show |devJ β P q.1 q.2| ≤ _
      rw [abs_of_nonneg (devJ_nonneg P _ _)]; exact devJ_le P _ _
  rw [integral_integral_swap iU]
  let bad : Set (Pt K b → Fin M) := {j | ¬ Function.Injective j}
  have pt : ∀ j : Pt K b → Fin M, ∫ Z, devJ β P Z j ∂(Measure.pi fun _ : Fin M => P)
      ≤ K * √(4 * (K * b) / M) + bad.indicator 1 j := fun j => by
    by_cases hj : Function.Injective j
    · have e : ∀ Z : Fin M → 𝒵, devJ β P Z j = ∑ k, |rskB j (bZ β Z j) k - foldRisk (ellB β) P (fun t => Z (j t)) k| := fun Z => by
        unfold devJ; rw [ite_eq_left hj]
      simp_rw [e]
      have ik : ∀ k, Integrable (fun Z : Fin M → 𝒵 => |rskB j (bZ β Z j) k - foldRisk (ellB β) P (fun t => Z (j t)) k|)
          (Measure.pi fun _ : Fin M => P) := fun k =>
        intB (measurable_norm.comp (measurable_dev P hβ mr j k)) (B := 1) fun Z => by
          show |(|_|)| ≤ (1 : ℝ)
          rw [abs_abs]; exact dev_le P j Z k
      rw [integral_finsetSum _ fun k _ => ik k]
      have one : ∀ k, ∫ Z, |rskB j (bZ β Z j) k - foldRisk (ellB β) P (fun t => Z (j t)) k| ∂(Measure.pi fun _ : Fin M => P)
          ≤ √(4 * (K * b) / M) := fun k =>
        mean_abs_le (measurable_dev P hβ mr j k) (fun Z => dev_le P j Z k) (by positivity) (dev_sq P hb hβ hj k)
      calc _ ≤ ∑ _k : Fin K, √(4 * (K * b) / M : ℝ) := Finset.sum_le_sum fun k _ => one k
        _ = K * √(4 * (K * b) / M) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := le_add_of_nonneg_right (indicator_nonneg (fun _ _ => zero_le_one) _)
    · have e : ∀ Z : Fin M → 𝒵, devJ β P Z j = 1 := fun Z => by unfold devJ; rw [ite_eq_right hj]
      simp_rw [e]
      rw [indicator_of_mem (show j ∈ bad from hj)]
      have h0 : 0 ≤ K * √(4 * (K * b) / M : ℝ) := by positivity
      have h1 : ∫ _Z : Fin M → 𝒵, (1 : ℝ) ∂(Measure.pi fun _ : Fin M => P) = 1 := by simp
      rw [h1]
      show (1 : ℝ) ≤ K * √(4 * (K * b) / M : ℝ) + 1
      linarith
  calc _ ≤ ∫ j, (K * √(4 * (K * b) / M) + bad.indicator 1 j) ∂sampleLaw K b (unf M) :=
        integral_mono Integrable.of_finite Integrable.of_finite pt
    _ = K * √(4 * (K * b) / M) + (sampleLaw K b (unf M)).real bad := by
        rw [integral_add (integrable_const _) Integrable.of_finite, integral_indicator_one MeasurableSet.of_discrete]; simp
    _ ≤ _ := by
        have h := coll (ι := Pt K b) (M := M)
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
        push_cast at h
        exact add_le_add le_rfl h

lemma prob_Dev (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) {κ : ℝ} (k0 : 0 < κ) :
    (Measure.pi fun _ : Fin M => P).real {Z | κ < Dev K b β P Z} ≤ (K * √(4 * (K * b) / M) + (K * b : ℝ) ^ 2 / M) / κ := by
  have nn : ∀ Z : Fin M → 𝒵, 0 ≤ Dev K b β P Z := fun Z => integral_nonneg fun j => devJ_nonneg P Z j
  have ub : ∀ Z : Fin M → 𝒵, |Dev K b β P Z| ≤ K + 1 := fun Z => by
    rw [abs_of_nonneg (nn Z)]
    calc Dev K b β P Z ≤ ∫ _j : Pt K b → Fin M, ((K : ℝ) + 1) ∂sampleLaw K b (unf M) :=
          integral_mono Integrable.of_finite (integrable_const _) fun j => devJ_le P Z j
      _ = _ := by simp
  have mk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall nn)
    (intB (μ := Measure.pi fun _ : Fin M => P) (measurable_Dev P hβ mr) ub) κ
  rw [le_div_iff₀ k0, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) k0.le) (mk.trans (mean_Dev P hb hK hβ mr))
  intro Z hZ
  have h1 : κ < Dev K b β P Z := hZ
  exact h1.le

lemma prob_mavg {F : (Pt K b → 𝒵) → ℝ} (mF : Measurable F) {B : ℝ} (hB : ∀ s, |F s| ≤ B) {κ : ℝ} (k0 : 0 < κ) :
    (Measure.pi fun _ : Fin M => P).real {Z | κ < |mavg F Z - ∫ s, F s ∂sampleLaw K b P|}
      ≤ (2 * B) ^ 2 * ((2 * (K * b) : ℝ) ^ 2 / M) / κ ^ 2 := by
  have h := avg_conc (κ := Pt K b) (M := M) P mF hB
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  push_cast at h
  have mm : Measurable fun Z : Fin M → 𝒵 => (mavg F Z - ∫ s, F s ∂sampleLaw K b P) ^ 2 :=
    ((measurable_mavg mF).sub measurable_const).pow_const 2
  have B0 : 0 ≤ B := by
    obtain ⟨s⟩ : Nonempty (Pt K b → 𝒵) := ⟨fun _ => (nonempty_of_isProbabilityMeasure P).some⟩
    exact (abs_nonneg _).trans (hB s)
  have bd1 : ∀ Z : Fin M → 𝒵, |mavg F Z| ≤ B := fun Z => by
    have := norm_integral_le_of_norm_le_const (μ := sampleLaw K b (unf M)) (f := fun j => F fun t => Z (j t)) (C := B)
      (Eventually.of_forall fun j => by rw [Real.norm_eq_abs]; exact hB _)
    simpa [mavg] using this
  have bd2 : |∫ s, F s ∂sampleLaw K b P| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := sampleLaw K b P) (f := F) (C := B)
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hB _)
    simpa using this
  have ii : Integrable (fun Z : Fin M → 𝒵 => (mavg F Z - ∫ s, F s ∂sampleLaw K b P) ^ 2) (Measure.pi fun _ : Fin M => P) :=
    intB mm (B := (2 * B) ^ 2) fun Z => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [bd1 Z])) 2
  have mk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun Z : Fin M → 𝒵 => sq_nonneg _) ii (κ ^ 2)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) (mk.trans h)
  intro Z hZ
  have h1 : κ < |mavg F Z - ∫ s, F s ∂sampleLaw K b P| := hZ
  show κ ^ 2 ≤ (mavg F Z - ∫ s, F s ∂sampleLaw K b P) ^ 2
  rw [← sq_abs (mavg F Z - _)]
  exact pow_le_pow_left₀ k0.le h1.le 2

/-- The atypical hidden features. -/
def Bad (K b : ℕ) (β : Multiset 𝒵 → 𝒵 → Bool) (P : Measure 𝒵) (w κ : ℝ) : Set (Fin M → 𝒵) :=
  {Z | κ < Dev K b β P Z}
  ∪ ({Z | κ < |mavg (fun s => quad aD (resid (K := K) (b := b) (ellB β) P s)) Z
        - ∫ s, quad aD (resid (K := K) (b := b) (ellB β) P s) ∂sampleLaw K b P|}
  ∪ ({Z | κ < |mavg (fun s => quad aC (resid (K := K) (b := b) (ellB β) P s)) Z
        - ∫ s, quad aC (resid (K := K) (b := b) (ellB β) P s) ∂sampleLaw K b P|}
  ∪ {Z | κ < |mavg ((Ecov (K := K) (b := b) β P w).indicator 1) Z
        - ∫ s, (Ecov (K := K) (b := b) β P w).indicator 1 s ∂sampleLaw K b P|}))

/-- Upper bound for the probability of being atypical. -/
noncomputable def badB (K b M : ℕ) (κ : ℝ) : ℝ :=
  (K * √(4 * (K * b) / M) + (K * b : ℝ) ^ 2 / M) / κ + 3 * ((2 * (K * b)) ^ 2 * ((2 * (K * b) : ℝ) ^ 2 / M) / κ ^ 2)

lemma measurableSet_Ecov (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) (w : ℝ) :
    MeasurableSet (Ecov (K := K) (b := b) β P w) :=
  measurableSet_le (measurable_norm.comp ((measurable_Rhat.comp (measurable_tableB hβ)).sub (measurable_Rbar P mr))) measurable_const

lemma measurable_quadB (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ))
    (a : Pt K b → Pt K b → Bool) : Measurable fun s => quad a (resid (K := K) (b := b) (ellB β) P s) :=
  (measurable_quad a).comp (measurable_resid (measurable_tableB hβ) mr)

lemma measurableSet_Bad (hβ : MeasB K b β) (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) (w κ : ℝ) :
    MeasurableSet (Bad K b β P w κ : Set (Fin M → 𝒵)) := by
  have g : ∀ {F : (Pt K b → 𝒵) → ℝ} {c : ℝ}, Measurable F → MeasurableSet {Z : Fin M → 𝒵 | κ < |mavg F Z - c|} := fun mF =>
    measurableSet_lt measurable_const (measurable_norm.comp ((measurable_mavg mF).sub measurable_const))
  exact (measurableSet_lt measurable_const (measurable_Dev P hβ mr)).union ((g (measurable_quadB P hβ mr aD)).union
    ((g (measurable_quadB P hβ mr aC)).union (g (measurable_one.indicator (measurableSet_Ecov P hβ mr w)))))

theorem prob_Bad (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) (w : ℝ) {κ : ℝ} (k0 : 0 < κ) :
    (Measure.pi fun _ : Fin M => P).real (Bad K b β P w κ) ≤ badB K b M κ := by
  have hn : (1 : ℝ) ≤ K * b := by exact_mod_cast Nat.mul_pos hK hb
  have M0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have p1 := prob_Dev (M := M) P hb hK hβ mr k0
  have q : ∀ a : Pt K b → Pt K b → Bool, _ := fun a =>
    prob_mavg (M := M) P (measurable_quadB P hβ mr a) (B := K * b) (fun s => quad_bd hn a (bit_resid P s)) k0
  have p4 := prob_mavg (M := M) P (measurable_one.indicator (measurableSet_Ecov (β := β) P hβ mr w)) (B := K * b) (fun s => by
    refine le_trans ?_ hn
    have h01 := ind01 (Ecov (K := K) (b := b) β P w) s
    rw [abs_of_nonneg h01.1]
    exact h01.2) k0
  unfold Bad badB
  refine (measureReal_union_le _ _).trans (add_le_add p1 ?_)
  refine (measureReal_union_le _ _).trans ?_
  have h3 := (measureReal_union_le (μ := Measure.pi fun _ : Fin M => P) _ _).trans (add_le_add (q aC) p4)
  refine (add_le_add (q aD) h3).trans (le_of_eq ?_)
  ring

lemma badB_tendsto (K b : ℕ) (κ : ℝ) : Tendsto (fun M : ℕ => badB K b M κ) atTop (𝓝 0) := by
  have i : ∀ c : ℝ, Tendsto (fun M : ℕ => c / (M : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have s : Tendsto (fun M : ℕ => √(4 * (K * b) / M : ℝ)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (i (4 * (K * b)))
    rw [Real.sqrt_zero] at this
    exact this
  have h1 : Tendsto (fun M : ℕ => (K * √(4 * (K * b) / M) + (K * b : ℝ) ^ 2 / M) / κ) atTop (𝓝 ((K * 0 + 0) / κ)) :=
    ((s.const_mul _).add (i _)).div_const _
  have h2 : Tendsto (fun M : ℕ => 3 * ((2 * (K * b)) ^ 2 * ((2 * (K * b) : ℝ) ^ 2 / M) / κ ^ 2)) atTop
      (𝓝 (3 * ((2 * (K * b)) ^ 2 * 0 / κ ^ 2))) := (((i _).const_mul _).div_const _).const_mul _
  have := h1.add h2
  simpa [badB] using this

end

section good
variable {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}
  (P : Measure 𝒵) [IsProbabilityMeasure P]

theorem good_member (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) {w κ t : ℝ} (t0 : 0 < t)
    {ω : Om M H 𝒵} (h : ω.1 ∉ Bad K b β P w κ) :
    |Dn K b (err01 (bbR β ω)) (popB ω) - Dn K b (ellB β) P| ≤ (2 * (K * b) + 1) * κ ∧
    |Cn K b (err01 (bbR β ω)) (popB ω) - Cn K b (ellB β) P| ≤ (2 * (K * b) + 1) * κ ∧
    (sampleLaw K b P).real (Ecov β P w) - (2 + 1 / t) * κ
      ≤ (sampleLaw K b (popB ω)).real {d | |Rhat (lossTable (err01 (bbR β ω)) d) - Rbar (err01 (bbR β ω)) (popB ω) d| ≤ w + t} := by
  have hn : (1 : ℝ) ≤ K * b := by exact_mod_cast Nat.mul_pos hK hb
  simp only [Bad, mem_union, mem_ofPred_eq, not_or, not_lt] at h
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
  refine ⟨?_, ?_, ?_⟩
  · rw [Dn_quad Measurable.of_discrete Measurable.of_discrete (member_resid_bd ω), Dn_quad mT mr (bit_resid P)]
    exact q aD h2
  · rw [Cn_quad Measurable.of_discrete Measurable.of_discrete (member_resid_bd ω), Cn_quad mT mr (bit_resid P)]
    exact q aC h3
  · have c := cover_member (b := b) (β := β) P hK ω (w := w) t0
    have e : ∫ s, (Ecov (K := K) (b := b) β P w).indicator 1 s ∂sampleLaw K b P = (sampleLaw K b P).real (Ecov β P w) :=
      integral_indicator_one (measurableSet_Ecov P hβ mr w)
    rw [e] at h4
    have h5 := (abs_le.1 h4).1
    have t1 : 0 < 1 / t := by positivity
    have h6 : (1 + 1 / t) * Dev K b β P ω.1 ≤ (1 + 1 / t) * κ := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith

end good
end PriceOfTable.BW
