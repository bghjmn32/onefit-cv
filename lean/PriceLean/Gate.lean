import PriceLean.Dhat
import PriceLean.Trunc
/-! # The conditions of the class cannot be dropped -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
namespace Gate

/-- The 0–1 law that takes the value `true` with probability `p`. -/
noncomputable def bern (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

lemma isProb_bern {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (bern p) := ⟨by
  unfold bern
  simp [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]⟩

lemma integral_bern {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ x, f x ∂bern p = p * f true + (1 - p) * f false := by
  have i1 : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have i2 : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold bern
  rw [integral_add_measure (.of_finite) (.of_finite), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp

lemma bern_false (p : ℝ) : bern p {false} = ENNReal.ofReal (1 - p) := by
  unfold bern; simp

/-- A 0–1 value as a real number. -/
def ind (t : Bool) : ℝ := if t then 1 else 0

/-- A data point `(g, (t, h))`. -/
abbrev Pg := Bool × (Bool × Bool)

/-- Whether the gate is open: whether the training sample contains a point with `g = 1`. -/
def Open (S : Multiset Pg) : Prop := ∃ a ∈ S, a.1 = true

open Classical in
/-- The loss is `h` when the gate is open and `t` when it is closed. -/
noncomputable def sc (o : Prop) (y : Bool × Bool) : ℝ := if o then ind y.2 else ind y.1

/-- The gated rule. -/
noncomputable def gateRule : Rule Pg := fun S z => sc (Open S) z.2

/-- Law of `(t, h)` at a test point. -/
noncomputable def yLaw (τ : ℝ) : Measure (Bool × Bool) := (bern τ).prod (bern (1 / 2))

/-- The population. -/
noncomputable def gPop (q τ : ℝ) : Measure Pg := (bern q).prod (yLaw τ)

open Classical in
/-- Fold risk: `1/2` when the gate is open, `τ` when it is closed. -/
noncomputable def rk (τ : ℝ) (o : Prop) : ℝ := if o then 1 / 2 else τ

section Pop
variable {q τ : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (t0 : 0 ≤ τ) (t1 : τ ≤ 1)

include t0 t1 in
lemma isProb_yLaw : IsProbabilityMeasure (yLaw τ) := by
  have := isProb_bern t0 t1
  have := isProb_bern (p := 1 / 2) (by norm_num) (by norm_num)
  unfold yLaw; infer_instance

include q0 q1 t0 t1 in
lemma isProb_gPop : IsProbabilityMeasure (gPop q τ) := by
  have := isProb_bern q0 q1
  have := isProb_yLaw t0 t1
  unfold gPop; infer_instance

include t0 t1 in
lemma integral_sc (o : Prop) : ∫ y, sc o y ∂yLaw τ = rk τ o := by
  have := isProb_bern t0 t1
  have := isProb_bern (p := 1 / 2) (by norm_num) (by norm_num)
  unfold sc rk yLaw
  by_cases h : o
  · simp only [h, ite_true]
    rw [integral_fun_snd (fun y => ind y), integral_bern (by norm_num) (by norm_num), probReal_univ]
    simp [ind]
  · simp only [h, ite_false]
    rw [integral_fun_fst (fun y => ind y), integral_bern t0 t1, probReal_univ]
    simp [ind]

include t0 t1 in
lemma integral_sc_sub (o : Prop) : ∫ y, (sc o y - rk τ o) ∂yLaw τ = 0 := by
  have := isProb_yLaw t0 t1
  rw [integral_sub (.of_finite) (.of_finite), integral_sc t0 t1, integral_const, probReal_univ, one_smul, sub_self]

variable {K b : ℕ}

include q0 q1 t0 t1 in
lemma foldRisk_gate (x : Pt K b → Pg) (k : Fin K) :
    foldRisk gateRule (gPop q τ) x k = rk τ (Open (trainSet x k)) := by
  have := isProb_bern q0 q1
  have := isProb_yLaw t0 t1
  unfold foldRisk gateRule gPop
  rw [integral_fun_snd (fun y => sc (Open (trainSet x k)) y), integral_sc t0 t1, probReal_univ, one_smul]

lemma open_congr {x x' : Pt K b → Pg} (h : ∀ a, (x a).1 = (x' a).1) (k : Fin K) :
    Open (trainSet x k) = Open (trainSet x' k) := by
  unfold Open trainSet
  simp only [Multiset.mem_map, exists_exists_and_eq_and, h]

lemma open_iff (x : Pt K b → Pg) (k : Fin K) :
    Open (trainSet x k) ↔ ∃ a ∈ outFold K b k, (x a).1 = true := by
  unfold Open trainSet
  simp only [Multiset.mem_map, exists_exists_and_eq_and, Finset.mem_val]

include q0 q1 t0 t1 in
lemma cross_zero {p r : Pt K b} (hpr : p.1 ≠ r.1) :
    ∫ x, resid gateRule (gPop q τ) x p * resid gateRule (gPop q τ) x r ∂sampleLaw K b (gPop q τ) = 0 := by
  have iq := isProb_bern q0 q1
  have iy := isProb_yLaw t0 t1
  have ip := isProb_gPop q0 q1 t0 t1
  have hne : r ≠ p := fun h => hpr (by rw [h])
  have mp := update_mp (K := K) (b := b) (gPop q τ) p
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (Measurable.of_discrete).aestronglyMeasurable,
    integral_prod _ (.of_finite)]
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (integral_zero _ _)
  set o := Open (trainSet x p.1)
  let G : Bool → Prop := fun g => Open (trainSet (Function.update x p (g, (false, false))) r.1)
  have e : ∀ z : Pg, resid gateRule (gPop q τ) (Function.update x p z) p
      * resid gateRule (gPop q τ) (Function.update x p z) r
      = (sc (G z.1) (x r).2 - rk τ (G z.1)) * (sc o z.2 - rk τ o) := fun z => by
    have a1 : resid gateRule (gPop q τ) (Function.update x p z) p = sc o z.2 - rk τ o := by
      unfold resid
      rw [foldRisk_gate q0 q1 t0 t1, trainSet_update_self]
      unfold lossTable gateRule
      rw [trainSet_update_self, Function.update_self]
    have a2 : resid gateRule (gPop q τ) (Function.update x p z) r
        = sc (G z.1) (x r).2 - rk τ (G z.1) := by
      have ho : Open (trainSet (Function.update x p z) r.1) = G z.1 := open_congr (fun a => by
        by_cases ha : a = p
        · subst ha; simp
        · simp [Function.update_of_ne ha]) r.1
      unfold resid
      rw [foldRisk_gate q0 q1 t0 t1]
      unfold lossTable gateRule
      rw [ho, Function.update_of_ne hne]
    rw [a1, a2, mul_comm]
  simp only [e]
  unfold gPop
  rw [integral_prod_mul (fun g => sc (G g) (x r).2 - rk τ (G g)) (fun y => sc o y - rk τ o),
    integral_sc_sub t0 t1, mul_zero]

include q0 q1 t0 t1 in
lemma Cn_gate : Cn K b gateRule (gPop q τ) = 0 := by
  unfold Cn
  rw [Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_, zero_div]
  split_ifs with h
  · rfl
  · exact cross_zero q0 q1 t0 t1 h

include q1 t0 t1 in
lemma prob_closed (q0 : 0 ≤ q) (k : Fin K) :
    (sampleLaw K b (gPop q τ)).real {x | ¬ Open (trainSet x k)} = (1 - q) ^ ((K - 1) * b) := by
  classical
  have iq := isProb_bern q0 q1
  have iy := isProb_yLaw t0 t1
  have ip := isProb_gPop q0 q1 t0 t1
  have e : {x : Pt K b → Pg | ¬ Open (trainSet x k)}
      = univ.pi fun a => if a ∈ outFold K b k then ({false} ×ˢ univ : Set Pg) else univ := by
    ext x
    simp only [mem_ofPred_eq, open_iff, not_exists, not_and, Set.mem_pi, mem_univ, forall_true_left]
    refine forall_congr' fun a => ?_
    by_cases ha : a ∈ outFold K b k <;> simp [ha]
  unfold sampleLaw Measure.real
  rw [e, Measure.pi_pi]
  have : ∀ a : Pt K b, gPop q τ (if a ∈ outFold K b k then ({false} ×ˢ univ : Set Pg) else univ)
      = if a ∈ outFold K b k then ENNReal.ofReal (1 - q) else 1 := fun a => by
    split_ifs
    · unfold gPop; rw [Measure.prod_prod, bern_false]; simp
    · simp
  simp only [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, card_outFold, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith)]

include q0 q1 t0 t1 in
lemma le_Dn_gate (hK : 1 ≤ K) (hb : 1 ≤ b) :
    (1 - (1 - q) ^ ((K - 1) * b)) / 4 ≤ Dn K b gateRule (gPop q τ) := by
  classical
  have ip := isProb_gPop q0 q1 t0 t1
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h : ∀ p : Pt K b, (1 - (1 - q) ^ ((K - 1) * b)) / 4
      ≤ ∫ x, resid gateRule (gPop q τ) x p ^ 2 ∂sampleLaw K b (gPop q τ) := fun p => by
    have h1 : ∀ x : Pt K b → Pg, (1 / 4) * ({x | ¬ Open (trainSet x p.1)}ᶜ.indicator 1 x : ℝ)
        ≤ resid gateRule (gPop q τ) x p ^ 2 := fun x => by
      by_cases ho : Open (trainSet x p.1)
      · have : x ∈ {x : Pt K b → Pg | ¬ Open (trainSet x p.1)}ᶜ := by simpa using ho
        rw [indicator_of_mem this]
        unfold resid
        rw [foldRisk_gate q0 q1 t0 t1]
        unfold lossTable gateRule sc rk
        simp only [ho, ite_true]
        unfold ind
        split_ifs <;> norm_num
      · have : x ∉ {x : Pt K b → Pg | ¬ Open (trainSet x p.1)}ᶜ := by simpa using ho
        rw [indicator_of_notMem this, mul_zero]; positivity
    refine le_trans (le_of_eq ?_) (integral_mono (.of_finite) (.of_finite) h1)
    rw [integral_const_mul, integral_indicator_one (.of_discrete), probReal_compl_eq_one_sub (.of_discrete),
      prob_closed q1 t0 t1 q0]
    ring
  unfold Dn
  rw [le_div_iff₀ (by positivity)]
  calc _ = ∑ _p : Pt K b, (1 - (1 - q) ^ ((K - 1) * b)) / 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := Finset.sum_le_sum fun p _ => h p

include q1 t0 t1 in
lemma prob_quiet (q0 : 0 ≤ q) : (sampleLaw K b (gPop q τ)).real
    {x | ∀ a, (x a).1 = false ∧ (x a).2.1 = false} = ((1 - q) * (1 - τ)) ^ (K * b) := by
  have iq := isProb_bern q0 q1
  have it := isProb_bern t0 t1
  have ih := isProb_bern (p := 1 / 2) (by norm_num) (by norm_num)
  have ip := isProb_gPop q0 q1 t0 t1
  have e : {x : Pt K b → Pg | ∀ a, (x a).1 = false ∧ (x a).2.1 = false}
      = univ.pi fun _ => ({false} ×ˢ ({false} ×ˢ univ) : Set Pg) := by
    ext x; simp [Set.mem_pi]
  unfold sampleLaw Measure.real
  rw [e, Measure.pi_pi]
  have : gPop q τ ({false} ×ˢ ({false} ×ˢ univ)) = ENNReal.ofReal ((1 - q) * (1 - τ)) := by
    unfold gPop yLaw
    rw [Measure.prod_prod, Measure.prod_prod, bern_false, bern_false, measure_univ, mul_one,
      ENNReal.ofReal_mul (by linarith)]
  rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]

include q0 q1 t0 t1 in
lemma quiet (hK : 1 ≤ K) {x : Pt K b → Pg} (hx : ∀ a, (x a).1 = false ∧ (x a).2.1 = false) :
    lossTable gateRule x = 0 ∧ Rbar gateRule (gPop q τ) x = τ := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have ho : ∀ k, ¬ Open (trainSet x k) := fun k => by
    rw [open_iff]; rintro ⟨a, -, ha⟩; rw [(hx a).1] at ha; exact absurd ha (by simp)
  constructor
  · funext p
    unfold lossTable gateRule sc ind
    simp [ho, (hx p).2]
  · unfold Rbar
    simp only [foldRisk_gate q0 q1 t0 t1, rk, ho, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp

end Pop

theorem no_multiplier {K : ℕ} (hK : 2 ≤ K) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℕ, 1 ≤ b → ∃ (Z : Type) (_ : MeasurableSpace Z) (ℓ : Rule Z) (P : Measure Z),
      IsProbabilityMeasure P ∧ (∀ S z, ℓ S z ∈ Icc (0 : ℝ) 1) ∧ Measurable (lossTable (K := K) (b := b) ℓ) ∧
      Cn K b ℓ P = 0 ∧ δ ≤ Dn K b ℓ P ∧
      ∀ lam : ℝ, (sampleLaw K b P).real {x | |Rhat (lossTable ℓ x) - Rbar ℓ P x|
        ≤ lam * √(Dhat (lossTable ℓ x) / ((K : ℝ) * b))} ≤ η := by
  refine ⟨(1 - Real.exp (-(η / 4))) / 4, ?_, fun b hb => ?_⟩
  · have : Real.exp (-(η / 4)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn : (2 : ℝ) ≤ (K : ℝ) * b := by nlinarith
  set q := η / (2 * ((K : ℝ) * b)) with hq
  have q0 : 0 < q := by positivity
  have q1 : q ≤ 1 := by rw [hq, div_le_one (by positivity)]; linarith
  have hnq : (K : ℝ) * b * q = η / 2 := by rw [hq]; field_simp
  have ip := isProb_gPop q0.le q1 q0.le q1
  refine ⟨Pg, inferInstance, gateRule, gPop q q, ip, fun S z => ?_, .of_discrete, Cn_gate q0.le q1 q0.le q1,
    ?_, fun lam => ?_⟩
  · unfold gateRule sc ind; split_ifs <;> simp
  · refine le_trans ?_ (le_Dn_gate q0.le q1 q0.le q1 (by omega) hb)
    have h1 : (1 - q) ^ ((K - 1) * b) ≤ Real.exp (-(η / 4)) := by
      have h2 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
      refine (pow_le_pow_left₀ (by linarith) h2 _).trans ?_
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast [Nat.cast_sub (by omega : 1 ≤ K)]
      have : (K : ℝ) * b * q / 2 ≤ ((K : ℝ) - 1) * b * q := by
        have : (0 : ℝ) ≤ b * q := by positivity
        nlinarith
      rw [hnq] at this; linarith
    linarith
  · have hE := prob_quiet (K := K) (b := b) q1 q0.le q1 q0.le
    set E : Set (Pt K b → Pg) := {x | ∀ a, (x a).1 = false ∧ (x a).2.1 = false}
    have sub : {x : Pt K b → Pg | |Rhat (lossTable gateRule x) - Rbar gateRule (gPop q q) x|
        ≤ lam * √(Dhat (lossTable gateRule x) / ((K : ℝ) * b))} ⊆ Eᶜ := fun x hx hxE => by
      obtain ⟨h1, h2⟩ := quiet q0.le q1 q0.le q1 (by omega) hxE
      have hx' : |Rhat (lossTable gateRule x) - Rbar gateRule (gPop q q) x|
        ≤ lam * √(Dhat (lossTable gateRule x) / ((K : ℝ) * b)) := hx
      rw [h1, h2] at hx'
      simp [Rhat, Dhat, abs_of_pos q0] at hx'
      linarith
    refine (measureReal_mono sub).trans ?_
    rw [probReal_compl_eq_one_sub (.of_discrete), hE]
    have b1 := one_add_mul_le_pow (a := -(2 * q)) (by linarith) (K * b)
    have b2 : (1 + -(2 * q)) ^ (K * b) ≤ ((1 - q) * (1 - q)) ^ (K * b) := by
      refine pow_le_pow_left₀ ?_ (by nlinarith) _
      have : q ≤ 1 / 4 := by rw [hq, div_le_iff₀ (by positivity)]; linarith
      linarith
    push_cast at b1
    have b3 : (K : ℝ) * b * -(2 * q) = -η := by linarith
    rw [b3] at b1
    linarith

end Gate
end PriceOfTable
