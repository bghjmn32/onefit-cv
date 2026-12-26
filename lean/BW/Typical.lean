import BW.Avg
/-! # Typical members -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

section quad
variable {K b : ℕ}

/-- The quadratic form `n⁻¹ ∑_{a p q} x_p x_q`; `D` and `C` are its expectations at the centred
losses. -/
noncomputable def quad (a : Pt K b → Pt K b → Bool) (x : Pt K b → ℝ) : ℝ :=
  (∑ p, ∑ q, if a p q = true then x p * x q else 0) / ((K : ℝ) * b)

def aD : Pt K b → Pt K b → Bool := fun p q => decide (p = q)
def aC : Pt K b → Pt K b → Bool := fun p q => !decide (p.1 = q.1)

lemma card_Pt : ((Finset.univ : Finset (Pt K b)).card : ℝ) = K * b := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring

lemma quad_bd (hn : (1 : ℝ) ≤ K * b) (a : Pt K b → Pt K b → Bool) {x : Pt K b → ℝ} (hx : ∀ t, |x t| ≤ 1) :
    |quad a x| ≤ K * b := by
  have n0 : (0 : ℝ) < K * b := by linarith
  unfold quad
  rw [abs_div, abs_of_pos n0, div_le_iff₀ n0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p, |∑ q, if a p q = true then x p * x q else 0| ≤ ∑ _p : Pt K b, ∑ _q : Pt K b, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        split_ifs
        · rw [abs_mul]; exact (mul_le_mul (hx p) (hx q) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
        · simp
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_Pt]

lemma quad_lip (hn : (1 : ℝ) ≤ K * b) (a : Pt K b → Pt K b → Bool) {x y : Pt K b → ℝ} (hx : ∀ t, |x t| ≤ 1)
    (hy : ∀ t, |y t| ≤ 1) : |quad a x - quad a y| ≤ 2 * ∑ t, |x t - y t| := by
  have n0 : (0 : ℝ) < K * b := by linarith
  unfold quad
  rw [← sub_div, abs_div, abs_of_pos n0, div_le_iff₀ n0, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p, |(∑ q, if a p q = true then x p * x q else 0) - ∑ q, if a p q = true then y p * y q else 0|
      ≤ ∑ p : Pt K b, ∑ q : Pt K b, (|x p - y p| + |x q - y q|) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        split_ifs
        · have e : x p * x q - y p * y q = (x p - y p) * x q + y p * (x q - y q) := by ring
          rw [e]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hx q)
          · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hy p)
        · simp only [sub_self, abs_zero]; positivity
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_Pt, ← Finset.mul_sum]
        ring

lemma measurable_quad (a : Pt K b → Pt K b → Bool) : Measurable (quad a) := by
  unfold quad
  refine (Finset.measurable_fun_sum _ fun p _ => Finset.measurable_fun_sum _ fun q _ => ?_).div_const _
  split_ifs
  · fun_prop
  · exact measurable_const

variable {Z : Type*} [MeasurableSpace Z] {ℓ : Rule Z} {P : Measure Z} [IsProbabilityMeasure P]

lemma measurable_resid (mT : Measurable (lossTable (K := K) (b := b) ℓ)) (mr : Measurable (foldRisk (K := K) (b := b) ℓ P)) :
    Measurable (resid (K := K) (b := b) ℓ P) :=
  Measurable.of_eval fun t => ((measurable_pi_apply t).comp mT).sub ((measurable_pi_apply t.1).comp mr)

lemma quad_int (a : Pt K b → Pt K b → Bool) (mT : Measurable (lossTable (K := K) (b := b) ℓ))
    (mr : Measurable (foldRisk (K := K) (b := b) ℓ P)) (hB : ∀ (s : Pt K b → Z) t, |resid ℓ P s t| ≤ 1) :
    ∫ s, quad a (resid ℓ P s) ∂sampleLaw K b P
      = (∑ p, ∑ q, if a p q = true then ∫ s, resid ℓ P s p * resid ℓ P s q ∂sampleLaw K b P else 0) / ((K : ℝ) * b) := by
  have m : ∀ t, Measurable fun s : Pt K b → Z => resid ℓ P s t := fun t => (measurable_pi_apply t).comp (measurable_resid mT mr)
  have i : ∀ p q, Integrable (fun s : Pt K b → Z => if a p q = true then resid ℓ P s p * resid ℓ P s q else 0) (sampleLaw K b P) := by
    intro p q
    split_ifs
    · refine intB ((m p).mul (m q)) (B := 1) fun s => ?_
      rw [abs_mul]; exact (mul_le_mul (hB s p) (hB s q) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    · exact integrable_const _
  unfold quad
  rw [integral_div, integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => i p q]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => i p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

lemma Dn_quad (mT : Measurable (lossTable (K := K) (b := b) ℓ)) (mr : Measurable (foldRisk (K := K) (b := b) ℓ P))
    (hB : ∀ (s : Pt K b → Z) t, |resid ℓ P s t| ≤ 1) :
    Dn K b ℓ P = ∫ s, quad aD (resid ℓ P s) ∂sampleLaw K b P := by
  rw [quad_int aD mT mr hB]
  unfold Dn aD
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [decide_eq_true_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [sq]

lemma Cn_quad (mT : Measurable (lossTable (K := K) (b := b) ℓ)) (mr : Measurable (foldRisk (K := K) (b := b) ℓ P))
    (hB : ∀ (s : Pt K b → Z) t, |resid ℓ P s t| ≤ 1) :
    Cn K b ℓ P = ∫ s, quad aC (resid ℓ P s) ∂sampleLaw K b P := by
  rw [quad_int aC mT mr hB]
  unfold Cn aC
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.1 = q.1 <;> simp [h]

end quad

section member
variable {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}
  (P : Measure 𝒵) [IsProbabilityMeasure P]

lemma bit_resid (s : Pt K b → 𝒵) (t : Pt K b) : |resid (ellB β) P s t| ≤ 1 := by
  have a1 : 0 ≤ lossTable (ellB β) s t ∧ lossTable (ellB β) s t ≤ 1 := ⟨bit_nonneg _, bit_le _⟩
  have a2 := risk_mem (β := β) P s t.1
  unfold resid
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The centred losses of a member. -/
noncomputable def resM (β : Multiset 𝒵 → 𝒵 → Bool) (Z : Fin M → 𝒵) (j : Pt K b → Fin M) : Pt K b → ℝ :=
  fun t => tabB j (bZ β Z j) t - rskB j (bZ β Z j) t.1

lemma resM_bd (Z : Fin M → 𝒵) (j : Pt K b → Fin M) (t : Pt K b) : |resM β Z j t| ≤ 1 := by
  have a1 := rb_nonneg j (bZ β Z j) (some t.1) (j t)
  have a2 := rb_le j (bZ β Z j) (some t.1) (j t)
  have a3 := rskB_mem j (bZ β Z j) t.1
  unfold resM tabB
  rw [abs_le]; constructor <;> linarith [a3.1, a3.2]

lemma resid_pt (ω : Om M H 𝒵) (j : Pt K b → Fin M) :
    resid (err01 (bbR β ω)) (popB ω) (fun t => pt ω (j t)) = resM β ω.1 j := by
  funext t
  unfold resid resM
  rw [table_pt, risk_pt]

lemma member_int (ω : Om M H 𝒵) (f : (Pt K b → Xin M H × Bool) → ℝ) :
    ∫ d, f d ∂sampleLaw K b (popB ω) = ∫ j, f (fun t => pt ω (j t)) ∂sampleLaw K b (unf M) := by
  rw [← (sample_popB ω).map_eq]
  exact integral_map (sample_popB ω).measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable

lemma member_quad (ω : Om M H 𝒵) (a : Pt K b → Pt K b → Bool) :
    ∫ d, quad a (resid (err01 (bbR β ω)) (popB ω) d) ∂sampleLaw K b (popB ω) = ∫ j, quad a (resM β ω.1 j) ∂sampleLaw K b (unf M) := by
  rw [member_int ω fun d => quad a (resid (err01 (bbR β ω)) (popB ω) d)]
  simp_rw [resid_pt]

lemma member_resid_bd (ω : Om M H 𝒵) (d : Pt K b → Xin M H × Bool) (t : Pt K b) :
    |resid (err01 (bbR β ω)) (popB ω) d t| ≤ 1 := by
  have h01 : ∀ S z, 0 ≤ err01 (bbR β ω) S z ∧ err01 (bbR β ω) S z ≤ 1 := fun S z => by
    rcases err01_two (bbR β ω) S z with h | h <;> rw [h] <;> norm_num
  have a2 : 0 ≤ foldRisk (err01 (bbR β ω)) (popB ω) d t.1 ∧ foldRisk (err01 (bbR β ω)) (popB ω) d t.1 ≤ 1 := by
    constructor
    · exact integral_nonneg fun z => (h01 _ _).1
    · calc foldRisk (err01 (bbR β ω)) (popB ω) d t.1 ≤ ∫ _z, (1 : ℝ) ∂popB ω :=
            integral_mono Integrable.of_finite (integrable_const _) fun z => (h01 _ _).2
        _ = 1 := by simp
  have a1 := h01 (trainSet d t.1) (d t)
  unfold resid lossTable
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- Equal to 1 if two sample points share a block, and otherwise the sum over the folds of the
differences between actual and base risk. -/
noncomputable def devJ (β : Multiset 𝒵 → 𝒵 → Bool) (P : Measure 𝒵) (Z : Fin M → 𝒵) (j : Pt K b → Fin M) : ℝ :=
  open Classical in if Function.Injective j then ∑ k, |rskB j (bZ β Z j) k - foldRisk (ellB β) P (fun t => Z (j t)) k| else 1

lemma devJ_nonneg (Z : Fin M → 𝒵) (j : Pt K b → Fin M) : 0 ≤ devJ β P Z j := by
  unfold devJ; split_ifs <;> positivity

lemma quad_dev (hn : (1 : ℝ) ≤ K * b) (hb : 0 < b) (a : Pt K b → Pt K b → Bool) (Z : Fin M → 𝒵) (j : Pt K b → Fin M) :
    |quad a (resM β Z j) - quad a (resid (ellB β) P fun t => Z (j t))| ≤ 2 * (K * b) * devJ β P Z j := by
  unfold devJ
  split_ifs with hj
  · refine (quad_lip hn a (resM_bd Z j) (bit_resid P _)).trans ?_
    have e : ∀ t : Pt K b, |resM β Z j t - resid (ellB β) P (fun t => Z (j t)) t|
        = |rskB j (bZ β Z j) t.1 - foldRisk (ellB β) P (fun t => Z (j t)) t.1| := fun t => by
      unfold resM resid
      rw [tabB_inj β Z hj, sub_sub_sub_cancel_left, abs_sub_comm]
    simp_rw [e]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hK : (1 : ℝ) ≤ K := by
      have : 0 < K := by
        rcases Nat.eq_zero_or_pos K with h | h
        · subst h; norm_num at hn
        · exact h
      exact_mod_cast this
    have : (0 : ℝ) ≤ b := by positivity
    nlinarith
  · have h1 := quad_bd hn a (resM_bd (β := β) Z j)
    have h2 := quad_bd hn a (bit_resid (β := β) P fun t => Z (j t))
    calc _ ≤ |quad a (resM β Z j)| + |quad a (resid (ellB β) P fun t => Z (j t))| := abs_sub _ _
      _ ≤ _ := by linarith

/-- The total deviation of a member. -/
noncomputable def Dev (K b : ℕ) (β : Multiset 𝒵 → 𝒵 → Bool) (P : Measure 𝒵) (Z : Fin M → 𝒵) : ℝ :=
  ∫ j : Pt K b → Fin M, devJ β P Z j ∂sampleLaw K b (unf M)

/-- The average of a base function over a member. -/
noncomputable def mavg (F : (Pt K b → 𝒵) → ℝ) (Z : Fin M → 𝒵) : ℝ := ∫ j, F (fun t => Z (j t)) ∂sampleLaw K b (unf M)

lemma quad_member (hn : (1 : ℝ) ≤ K * b) (hb : 0 < b) (a : Pt K b → Pt K b → Bool) (ω : Om M H 𝒵) :
    |∫ d, quad a (resid (err01 (bbR β ω)) (popB ω) d) ∂sampleLaw K b (popB ω) - mavg (fun s => quad a (resid (ellB β) P s)) ω.1|
      ≤ 2 * (K * b) * Dev K b β P ω.1 := by
  rw [member_quad]
  unfold mavg Dev
  rw [← integral_sub Integrable.of_finite Integrable.of_finite, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono Integrable.of_finite Integrable.of_finite fun j => ?_)
  exact quad_dev P hn hb a ω.1 j

/-- The coverage event of an interval of constant width (base problem). -/
def Ecov (β : Multiset 𝒵 → 𝒵 → Bool) (P : Measure 𝒵) (w : ℝ) : Set (Pt K b → 𝒵) :=
  {s | |Rhat (lossTable (ellB β) s) - Rbar (ellB β) P s| ≤ w}

lemma cover_member (hK : 0 < K) (ω : Om M H 𝒵) {w t : ℝ} (t0 : 0 < t) :
    mavg ((Ecov (K := K) (b := b) β P w).indicator 1) ω.1 - (1 + 1 / t) * Dev K b β P ω.1
      ≤ (sampleLaw K b (popB ω)).real {d | |Rhat (lossTable (err01 (bbR β ω)) d) - Rbar (err01 (bbR β ω)) (popB ω) d| ≤ w + t} := by
  classical
  have mS : MeasurableSet {d : Pt K b → Xin M H × Bool |
      |Rhat (lossTable (err01 (bbR β ω)) d) - Rbar (err01 (bbR β ω)) (popB ω) d| ≤ w + t} := MeasurableSet.of_discrete
  rw [← integral_indicator_one mS, member_int]
  unfold mavg Dev
  rw [← integral_const_mul, ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_mono Integrable.of_finite Integrable.of_finite fun j => ?_
  have e1 : ∀ d : Pt K b → Xin M H × Bool, (0 : ℝ) ≤ ({d : Pt K b → Xin M H × Bool |
      |Rhat (lossTable (err01 (bbR β ω)) d) - Rbar (err01 (bbR β ω)) (popB ω) d| ≤ w + t}.indicator (1 : (Pt K b → Xin M H × Bool) → ℝ)) d :=
    fun d => indicator_nonneg (fun _ _ => zero_le_one) d
  have e2 : (Ecov β P w).indicator (1 : (Pt K b → 𝒵) → ℝ) (fun t => ω.1 (j t)) ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _
  have t1 : 0 < 1 / t := by positivity
  show (Ecov β P w).indicator (1 : (Pt K b → 𝒵) → ℝ) (fun t => ω.1 (j t)) - (1 + 1 / t) * devJ β P ω.1 j ≤ _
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
  by_cases hs : (fun t => ω.1 (j t)) ∈ Ecov β P w
  · have key : (fun t => pt ω (j t)) ∈ {d : Pt K b → Xin M H × Bool |
        |Rhat (lossTable (err01 (bbR β ω)) d) - Rbar (err01 (bbR β ω)) (popB ω) d| ≤ w + t} := by
      show |Rhat (lossTable (err01 (bbR β ω)) fun t => pt ω (j t)) - Rbar (err01 (bbR β ω)) (popB ω) (fun t => pt ω (j t))| ≤ w + t
      have r1 : Rbar (err01 (bbR β ω)) (popB ω) (fun t => pt ω (j t)) = RmJ β ω.1 j := by unfold Rbar RmJ; rw [risk_pt]
      rw [table_pt, tabB_inj β ω.1 hj, r1]
      have h1 : |Rhat (lossTable (ellB β) fun t => ω.1 (j t)) - Rbar (ellB β) P fun t => ω.1 (j t)| ≤ w := hs
      have h2 := RmJ_dev (β := β) P hK j ω.1
      have h3 : devJ β P ω.1 j = ∑ k, |rskB j (bZ β ω.1 j) k - foldRisk (ellB β) P (fun t => ω.1 (j t)) k| := by
        unfold devJ; rw [ite_eq_left hj]
      rw [← h3, abs_sub_comm] at h2
      have := abs_sub_le (Rhat (lossTable (ellB β) fun t => ω.1 (j t))) (Rbar (ellB β) P fun t => ω.1 (j t)) (RmJ β ω.1 j)
      linarith
    rw [indicator_of_mem key]
    show _ ≤ (1 : ℝ)
    have : 0 ≤ (1 + 1 / t) * devJ β P ω.1 j := by positivity
    linarith
  · rw [indicator_of_notMem hs]
    have : 0 ≤ (1 + 1 / t) * devJ β P ω.1 j := by positivity
    exact le_trans (by linarith) (e1 _)

end member
end PriceOfTable.BW
