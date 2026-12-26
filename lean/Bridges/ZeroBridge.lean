module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Cross-validation loss zero: a joint tail bound for the average risk -/

open MeasureTheory Filter Finset
open scoped MeasureTheory
@[expose] public section
noncomputable section
namespace Bridges
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {b K : ℕ} {B : ℝ}

def flag (s : Set Ω) : Ω → ℝ := s.indicator (fun _ => 1)
def zeros (X : Fin b → Ω → ℝ) : Set Ω := {ω | ∀ i, X i ω = 0}

/-- The only within-fold independence input concerns the zero event. -/
structure Fold (μ : Measure Ω) (b : ℕ) (B : ℝ) where
  G : MeasurableSpace Ω
  le : G ≤ mΩ
  X : Fin b → Ω → ℝ
  first : Fin b
  meas : ∀ i, Measurable[mΩ] (X i)
  range : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) B
  sameMean : ∀ i, μ[X i | G] =ᵐ[μ] μ[X first | G]
  factor : μ[flag (zeros X) | G] =ᵐ[μ]
    fun ω => (μ[flag {w | X first w = 0} | G] ω)^b

namespace Fold
variable (F : Fold μ b B)
def risk := μ[F.X F.first | F.G]
def score (ω : Ω) := (b : ℝ) * (F.risk ω / B)
def moment := (fun ω => Real.exp (F.score ω)) * flag (zeros F.X)

omit [IsProbabilityMeasure μ] in
theorem measurable_zeros : MeasurableSet (zeros F.X) := by
  simp only [zeros, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (F.meas i) measurable_const

theorem flag_int : Integrable (flag (zeros F.X)) μ :=
  (integrable_const _).indicator F.measurable_zeros

theorem q_bound (hB : 0 < B) :
    ∀ᵐ ω ∂μ, let q := μ[flag {w | F.X F.first w = 0} | F.G] ω
             0 ≤ q ∧ q ≤ 1 - F.risk ω / B := by
  let X := F.X F.first
  let Z := flag {w | X w = 0}
  have hX : Integrable X μ := (integrable_const B).mono (F.meas _).aestronglyMeasurable
    (Eventually.of_forall fun w => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (F.range F.first w).1, abs_of_pos hB, X]
      exact (F.range _ _).2)
  have hZ : Integrable Z μ :=
    (integrable_const _).indicator (measurableSet_eq_fun (F.meas _) measurable_const)
  have hz : (0 : Ω → ℝ) ≤ᵐ[μ] Z := by
    exact Eventually.of_forall fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hle : B • Z ≤ᵐ[μ] (fun _ => B) - X := by
    refine Eventually.of_forall fun w => ?_
    change B * Z w ≤ B - X w
    by_cases hw : X w = 0
    · simp [Z, flag, hw]
    · simp only [Z, flag, Set.indicator_of_notMem (show w ∉ {w | X w = 0} from hw), mul_zero]
      exact sub_nonneg.mpr (F.range _ _).2
  have hm := condExp_mono (m := F.G) (hZ.smul B) ((integrable_const B).sub hX) hle
  filter_upwards [hm, condExp_nonneg (m := F.G) hz, condExp_smul (μ := μ) B Z F.G,
    condExp_sub (integrable_const B) hX F.G] with w hw hp hs hd
  rw [hs, hd, condExp_const F.le] at hw
  change B * (μ[Z | F.G] w) ≤ B - F.risk w at hw
  refine ⟨hp, ?_⟩
  change μ[Z | F.G] w ≤ 1 - F.risk w / B
  field_simp
  linarith

theorem conditional_moment (hB : 0 < B) :
    ∀ᵐ ω ∂μ, Real.exp (F.score ω) * (μ[flag (zeros F.X) | F.G] ω) ≤ 1 := by
  filter_upwards [F.q_bound hB, F.factor] with w hq he
  rw [he, score, Real.exp_natCast_mul, ← mul_pow]
  apply pow_le_one₀ (mul_nonneg (Real.exp_pos _).le hq.1)
  apply (mul_le_mul_of_nonneg_left hq.2 (Real.exp_pos _).le).trans
  have he' : 1 - F.risk w / B ≤ Real.exp (-(F.risk w / B)) := by
    linarith [Real.add_one_le_exp (-(F.risk w / B))]
  exact (mul_le_mul_of_nonneg_left he' (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

omit [IsProbabilityMeasure μ] in
theorem exp_meas : StronglyMeasurable[F.G] (fun ω => Real.exp (F.score ω)) := by
  have h : StronglyMeasurable[F.G] F.risk := stronglyMeasurable_condExp
  exact Real.continuous_exp.comp_stronglyMeasurable
    (stronglyMeasurable_const.mul (h.div stronglyMeasurable_const))

theorem moment_int (hB : 0 < B) : Integrable F.moment μ := by
  apply F.flag_int.bdd_mul (c := Real.exp b) (F.exp_meas.mono F.le).aestronglyMeasurable
  filter_upwards [F.q_bound hB] with w hw
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [hw.1, hw.2])

theorem fold_moment (hB : 0 < B) : (∫ ω, F.moment ω ∂μ) ≤ 1 := by
  rw [← integral_condExp F.le]
  have h := condExp_mul_of_stronglyMeasurable_left F.exp_meas (F.moment_int hB) F.flag_int
  have hle : μ[F.moment | F.G] ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
    filter_upwards [h, F.conditional_moment hB] with w he hw
    exact he.le.trans hw
  simpa using integral_mono_ae integrable_condExp (integrable_const _) hle
end Fold

theorem exp_average (x : Fin K → ℝ) (hK : 0 < K) :
    Real.exp ((∑ t, x t) / K) ≤ (∑ t, Real.exp (x t)) / K := by
  let a := (∑ t, x t) / K
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hs : ∑ t, x t = a * K := (div_mul_cancel₀ _ hk.ne').symm
  have h : (∑ t, (x t - a + 1) * Real.exp a) ≤ ∑ t, Real.exp (x t) := by
    apply sum_le_sum
    intro t _
    exact (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, sub_add_cancel])
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, hs] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply (le_div_iff₀ hk).mpr
  change Real.exp a * K ≤ _
  linarith

variable (F : Fin K → Fold μ b B)
def allZero : Set Ω := ⋂ t, zeros (F t).X
def avgScore (w : Ω) : ℝ := (∑ t, (F t).score w) / K
def jointMoment (w : Ω) := Real.exp (avgScore F w) * flag (allZero F) w

omit [IsProbabilityMeasure μ] in
theorem joint_nonneg (w : Ω) : 0 ≤ jointMoment F w :=
  mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

omit [IsProbabilityMeasure μ] in
theorem joint_pointwise (hK : 0 < K) (w : Ω) :
    jointMoment F w ≤ (∑ t, (F t).moment w) / K := by
  by_cases hw : w ∈ allZero F
  · have ht : ∀ t, w ∈ zeros (F t).X := Set.mem_iInter.mp hw
    simpa only [jointMoment, flag, Set.indicator_of_mem hw, Fold.moment, Pi.mul_apply,
      Set.indicator_of_mem (ht _), mul_one, avgScore] using
      (exp_average (fun t => (F t).score w) hK)
  · rw [jointMoment, flag, Set.indicator_of_notMem hw, mul_zero]
    exact div_nonneg (sum_nonneg fun t _ => mul_nonneg (Real.exp_pos _).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (Nat.cast_nonneg _)

theorem all_zero_moment (hK : 0 < K) (hB : 0 < B) :
    (∫ w, jointMoment F w ∂μ) ≤ 1 := by
  have hi : ∀ t ∈ univ, Integrable (F t).moment μ := fun t _ => (F t).moment_int hB
  refine (integral_mono_of_nonneg (Eventually.of_forall (joint_nonneg F))
    ((integrable_finsetSum _ hi).div_const (K : ℝ)) (Eventually.of_forall
      (joint_pointwise F hK))).trans ?_
  rw [integral_div, integral_finsetSum _ hi]
  apply (div_le_iff₀ (by exact_mod_cast hK : (0 : ℝ) < K)).mpr
  simpa using sum_le_sum (s := univ) (fun t _ => (F t).fold_moment hB)

def bad (c : ℝ) := allZero F ∩ {w | c ≤ avgScore F w}

theorem all_zero_tail (hK : 0 < K) (hB : 0 < B) (c : ℝ) :
    μ.real (bad F c) ≤ Real.exp (-c) := by
  have hm : MeasurableSet (bad F c) := by
    refine (MeasurableSet.iInter fun t => (F t).measurable_zeros).inter
      (measurableSet_le measurable_const ?_)
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro t _
    exact measurable_const.mul
      ((stronglyMeasurable_condExp.mono (F t).le).measurable.div_const _)
  have hc : ∀ w, (bad F c).indicator (fun _ => Real.exp c) w ≤ jointMoment F w := by
    intro w
    by_cases hw : w ∈ bad F c
    · rw [Set.indicator_of_mem hw, jointMoment, flag, Set.indicator_of_mem hw.1, mul_one]
      exact Real.exp_le_exp.mpr hw.2
    · rw [Set.indicator_of_notMem hw]
      exact joint_nonneg F w
  have hi : Integrable (jointMoment F) μ := by
    have hu := (integrable_finsetSum univ (fun t _ => (F t).moment_int hB)).div_const (K : ℝ)
    have hme : Measurable (avgScore F) := by
      apply Measurable.div_const
      apply Finset.measurable_fun_sum
      intro t _
      exact measurable_const.mul
        ((stronglyMeasurable_condExp.mono (F t).le).measurable.div_const _)
    apply hu.mono' (hme.exp.mul (measurable_const.indicator
      (MeasurableSet.iInter fun t => (F t).measurable_zeros))).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      change ‖jointMoment F w‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (joint_nonneg F w)]
      exact joint_pointwise F hK w
  have h := (integral_mono ((integrable_const _).indicator hm) hi hc).trans
    (all_zero_moment F hK hB)
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul] at h
  rw [Real.exp_neg, ← one_div]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h

theorem all_zero_risk (hK : 0 < K) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    μ.real (allZero F ∩ {w | B * Real.log (1 / δ) / b ≤
      (∑ t, (F t).risk w) / K}) ≤ δ := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_le _).trans_lt (F ⟨0,hK⟩).first.isLt
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have he : (allZero F ∩ {w | B * Real.log (1 / δ) / b ≤
      (∑ t, (F t).risk w) / K}) = bad F (Real.log (1 / δ)) := by
    ext w
    simp only [bad, Set.mem_inter_iff, Set.mem_ofPred, avgScore, Fold.score,
      ← Finset.mul_sum, ← Finset.sum_div]
    apply and_congr_right
    intro _
    field_simp
  rw [he]
  simpa [Real.exp_neg, Real.exp_log hδ] using
    all_zero_tail F hK hB (Real.log (1 / δ))

def cvLoss (w : Ω) : ℝ := (∑ t, ∑ i, (F t).X i w) / ((K : ℝ) * b)

omit [IsProbabilityMeasure μ] in
theorem cv_zero_iff (hK : 0 < K) : {w | cvLoss F w = 0} = allZero F := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_le _).trans_lt (F ⟨0,hK⟩).first.isLt
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  ext w
  have hx (t : Fin K) (i : Fin b) : 0 ≤ (F t).X i w := ((F t).range i w).1
  simp only [Set.mem_ofPred, cvLoss, div_eq_zero_iff, (mul_pos hk hb).ne', or_false,
    allZero, Set.mem_iInter, zeros]
  rw [sum_eq_zero_iff_of_nonneg (fun t _ => sum_nonneg (fun i _ => hx t i))]
  simp only [mem_univ, forall_const]
  exact forall_congr' fun t => by
    rw [sum_eq_zero_iff_of_nonneg (fun i _ => hx t i)]
    simp

theorem cv_zero_risk (hK : 0 < K) (hB : 0 < B) (δ : ℝ) (hδ : 0 < δ) :
    μ.real ({w | cvLoss F w = 0} ∩ {w | B * Real.log (1 / δ) / b ≤
      (∑ t, (F t).risk w) / K}) ≤ δ := by
  rw [cv_zero_iff F hK]
  exact all_zero_risk F hK hB δ hδ
end Bridges
