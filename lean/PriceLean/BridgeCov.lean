import PriceLean.Moment
import PriceLean.Gram
/-! # Covariance of the contribution of one feature -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable
variable {K b : ℕ}

/-- Standardised sum of the coordinates outside the fold. -/
noncomputable def outAvg (K b : ℕ) (k : Fin K) (h : Pt K b → ℝ) : ℝ :=
  (∑ a ∈ outFold K b k, h a) / √(((K - 1) * b : ℕ) : ℝ)

/-- The overlap ratio of two training sets, `(K-2)/(K-1)`. -/
noncomputable def rK (K : ℕ) : ℝ := ((K : ℝ) - 2) / ((K : ℝ) - 1)

/-- The cross-fold constant of this rule. -/
noncomputable def brC (K s : ℕ) : ℝ := (s : ℝ) ^ 2 * jm (rK K) (s - 1) (s - 1) / gM (2 * s)

lemma bL_pos (hK : 2 ≤ K) (hb : 1 ≤ b) : (0 : ℝ) < (((K - 1) * b : ℕ) : ℝ) := by
  have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
  exact_mod_cast this

lemma allLp_outAvg (k : Fin K) : AllLp (fun h => outAvg K b k h) (stdG (Pt K b)) := by
  have h := (AllLp.sum (outFold K b k) fun a _ => allLp_coord (ι := Pt K b) a).const_mul (√(((K - 1) * b : ℕ) : ℝ))⁻¹
  unfold outAvg
  simpa only [div_eq_inv_mul] using h

lemma hasDerivAt_outAvg (k : Fin K) (p : Pt K b) (h : Pt K b → ℝ) (t : ℝ) :
    HasDerivAt (fun t => outAvg K b k (Function.update h p t))
      (if p.1 = k then 0 else (√(((K - 1) * b : ℕ) : ℝ))⁻¹) t := by
  unfold outAvg
  by_cases hp : p.1 = k
  · have : p ∉ outFold K b k := by simp [outFold, hp]
    simp only [Finset.sum_update_of_notMem this, hp, ite_true]
    exact hasDerivAt_const _ _
  · have : p ∈ outFold K b k := by simp [outFold, hp]
    simp only [Finset.sum_update_of_mem this, hp, ite_false]
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).add_const (∑ x ∈ outFold K b k \ {p}, h x)).mul_const
      (√(((K - 1) * b : ℕ) : ℝ))⁻¹

lemma pow_mean (s : ℕ) (p : Pt K b) : ∫ h, h p * outAvg K b p.1 h ^ s ∂stdG (Pt K b) = 0 := by
  have hs := stein_coord p (F := fun h => outAvg K b p.1 h ^ s) (F' := fun _ => 0) ((allLp_outAvg _).pow s) (AllLp.const 0)
    fun h t => by
      have := (hasDerivAt_outAvg p.1 p h t).pow s
      simp only [ite_true, mul_zero] at this
      exact this
  rw [hs]; simp

lemma outAvg_moment_self (hK : 2 ≤ K) (hb : 1 ≤ b) (k : Fin K) (j : ℕ) :
    ∫ h, outAvg K b k h ^ j ∂stdG (Pt K b) = gM j := by
  have L0 := bL_pos hK hb
  have q : √(((K - 1) * b : ℕ) : ℝ) * √(((K - 1) * b : ℕ) : ℝ) = (((K - 1) * b : ℕ) : ℝ) := Real.mul_self_sqrt L0.le
  let c : Pt K b → ℝ := fun a => if a ∈ outFold K b k then (√(((K - 1) * b : ℕ) : ℝ))⁻¹ else 0
  have e : ∀ h, outAvg K b k h = ∑ a, c a * h a := by
    intro h
    simp only [c, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]; unfold outAvg; ring
  have hc : ∑ a, c a * c a = 1 := by
    have : ∀ a, c a * c a = if a ∈ outFold K b k then (((K - 1) * b : ℕ) : ℝ)⁻¹ else 0 := fun a => by
      simp only [c]; split_ifs
      · rw [← mul_inv, q]
      · ring
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_outFold, nsmul_eq_mul, mul_inv_cancel₀ L0.ne']
  have h := pair_moment hc hc hc 0 j
  simp only [pow_zero, one_mul] at h
  simp only [e]
  rw [h, jm_eq]
  rw [Finset.sum_eq_single j]
  · simp [gM_zero]
  · intro i hi hne
    have : j - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self j)) h

lemma outAvg_moment (hK : 2 ≤ K) (hb : 1 ≤ b) {k l : Fin K} (hkl : k ≠ l) (i j : ℕ) :
    ∫ h, outAvg K b k h ^ i * outAvg K b l h ^ j ∂stdG (Pt K b) = jm (rK K) i j := by
  have L0 := bL_pos hK hb
  have q : √(((K - 1) * b : ℕ) : ℝ) * √(((K - 1) * b : ℕ) : ℝ) = (((K - 1) * b : ℕ) : ℝ) := Real.mul_self_sqrt L0.le
  let c : Fin K → Pt K b → ℝ := fun k a => if a ∈ outFold K b k then (√(((K - 1) * b : ℕ) : ℝ))⁻¹ else 0
  have e : ∀ k h, outAvg K b k h = ∑ a, c k a * h a := by
    intro k h
    simp only [c, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]; unfold outAvg; ring
  have hc : ∀ k, ∑ a, c k a * c k a = 1 := by
    intro k
    have : ∀ a, c k a * c k a = if a ∈ outFold K b k then (((K - 1) * b : ℕ) : ℝ)⁻¹ else 0 := fun a => by
      simp only [c]; split_ifs
      · rw [← mul_inv, q]
      · ring
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_outFold, nsmul_eq_mul, mul_inv_cancel₀ L0.ne']
  have hd : ∑ a, c k a * c l a = rK K := by
    have : ∀ a, c k a * c l a = if a ∈ outFold K b k ∩ outFold K b l then (((K - 1) * b : ℕ) : ℝ)⁻¹ else 0 := fun a => by
      simp only [c, Finset.mem_inter]
      by_cases h1 : a ∈ outFold K b k <;> by_cases h2 : a ∈ outFold K b l <;> simp only [h1, h2, ite_true, ite_false,
        and_self, and_true, and_false, mul_zero, zero_mul]
      rw [← mul_inv, q]
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_out_inter hkl, nsmul_eq_mul]
    unfold rK
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hK' : (K : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hK, Nat.cast_sub (by omega : 1 ≤ K)]
    push_cast
    field_simp
  simp only [e]
  exact pair_moment (hc k) (hc l) hd i j

/-- Contribution of one feature coordinate to entry `p`, standardised to variance `1/L`. -/
noncomputable def brV (K b s : ℕ) (h : Pt K b → ℝ) (p : Pt K b) : ℝ :=
  -(√(gM (2 * s) * (((K - 1) * b : ℕ) : ℝ)))⁻¹ * (h p * outAvg K b p.1 h ^ s)

/-- Its covariance. -/
noncomputable def brS (K b : ℕ) (c : ℝ) (p q : Pt K b) : ℝ :=
  if p = q then 1 / (((K - 1) * b : ℕ) : ℝ) else if p.1 = q.1 then 0 else c / (((K - 1) * b : ℕ) : ℝ) ^ 2

lemma allLp_brV (s : ℕ) (p : Pt K b) : AllLp (fun h => brV K b s h p) (stdG (Pt K b)) :=
  ((allLp_coord p).mul ((allLp_outAvg _).pow s)).const_mul _

lemma measurable_brV (s : ℕ) : Measurable fun (h : Pt K b → ℝ) p => brV K b s h p := by
  unfold brV outAvg; fun_prop

lemma brV_mean (s : ℕ) (p : Pt K b) : ∫ h, brV K b s h p ∂stdG (Pt K b) = 0 := by
  unfold brV; rw [integral_const_mul, pow_mean, mul_zero]

theorem brV_mul (hK : 2 ≤ K) (hb : 1 ≤ b) (s : ℕ) (p q : Pt K b) :
    ∫ h, brV K b s h p * brV K b s h q ∂stdG (Pt K b) = brS K b (brC K s) p q := by
  have L0 := bL_pos hK hb
  have g0 := gM_even_pos s
  have q2 : (√(gM (2 * s) * (((K - 1) * b : ℕ) : ℝ)))⁻¹ * (√(gM (2 * s) * (((K - 1) * b : ℕ) : ℝ)))⁻¹
      = (gM (2 * s))⁻¹ * (((K - 1) * b : ℕ) : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), mul_inv]
  have qL : (√(((K - 1) * b : ℕ) : ℝ))⁻¹ * (√(((K - 1) * b : ℕ) : ℝ))⁻¹ = (((K - 1) * b : ℕ) : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt L0.le]
  have e : ∀ h, brV K b s h p * brV K b s h q = ((gM (2 * s))⁻¹ * (((K - 1) * b : ℕ) : ℝ)⁻¹)
      * (h p * (h q * (outAvg K b p.1 h ^ s * outAvg K b q.1 h ^ s))) := by
    intro h; rw [← q2]; unfold brV; ring
  simp only [e]
  rw [integral_const_mul]
  unfold brS
  have A : ∀ k, AllLp (fun h => outAvg K b k h) (stdG (Pt K b)) := fun k => allLp_outAvg k
  by_cases hpq : p = q
  · subst hpq
    have st := stein_coord p (F := fun h => h p * (outAvg K b p.1 h ^ s * outAvg K b p.1 h ^ s))
      (F' := fun h => outAvg K b p.1 h ^ s * outAvg K b p.1 h ^ s)
      ((allLp_coord p).mul (((A _).pow s).mul ((A _).pow s))) (((A _).pow s).mul ((A _).pow s)) fun h t => by
        have d := (hasDerivAt_outAvg p.1 p h t).pow s
        simp only [ite_true, mul_zero] at d
        have := (hasDerivAt_id t).mul (d.mul d)
        simp only [Function.update_self]
        refine HasDerivAt.congr_deriv this ?_
        simp only [Pi.mul_apply, Pi.pow_apply]
        ring
    rw [st]
    have : ∀ h : Pt K b → ℝ, outAvg K b p.1 h ^ s * outAvg K b p.1 h ^ s = outAvg K b p.1 h ^ (2 * s) := fun h => by
      rw [← pow_add]; congr 1; ring
    simp only [this, ite_true]
    rw [outAvg_moment_self hK hb]
    field_simp
  · by_cases h' : p.1 = q.1
    · have st := stein_coord p (F := fun h => h q * (outAvg K b p.1 h ^ s * outAvg K b q.1 h ^ s))
        (F' := fun _ => 0) ((allLp_coord q).mul (((A _).pow s).mul ((A _).pow s))) (AllLp.const 0) fun h t => by
          have d := (hasDerivAt_outAvg p.1 p h t).pow s
          simp only [ite_true, mul_zero] at d
          rw [← h']
          have := (hasDerivAt_const t (h q)).mul (d.mul d)
          simp only [Function.update_of_ne (Ne.symm hpq)]
          refine HasDerivAt.congr_deriv this ?_
          ring
      rw [st]; simp [hpq, h']
    · have h'' : ¬ q.1 = p.1 := fun hh => h' hh.symm
      set ε := (√(((K - 1) * b : ℕ) : ℝ))⁻¹ with hε
      have st := stein_coord p (F := fun h => h q * (outAvg K b p.1 h ^ s * outAvg K b q.1 h ^ s))
        (F' := fun h => h q * (outAvg K b p.1 h ^ s * (s * outAvg K b q.1 h ^ (s - 1) * ε)))
        ((allLp_coord q).mul (((A _).pow s).mul ((A _).pow s)))
        ((allLp_coord q).mul (((A _).pow s).mul (((AllLp.const (s : ℝ)).mul ((A _).pow (s - 1))).mul (AllLp.const ε))))
        fun h t => by
          have d1 := (hasDerivAt_outAvg p.1 p h t).pow s
          have d2 := (hasDerivAt_outAvg q.1 p h t).pow s
          simp only [ite_true, mul_zero] at d1
          simp only [h', ite_false] at d2
          have := (hasDerivAt_const t (h q)).mul (d1.mul d2)
          simp only [Function.update_of_ne (Ne.symm hpq)]
          refine HasDerivAt.congr_deriv this ?_
          simp only [Pi.mul_apply, Pi.pow_apply]
          ring
      have st2 := stein_coord q (F := fun h => outAvg K b p.1 h ^ s * (s * outAvg K b q.1 h ^ (s - 1) * ε))
        (F' := fun h => (s * outAvg K b p.1 h ^ (s - 1) * ε) * (s * outAvg K b q.1 h ^ (s - 1) * ε))
        (((A _).pow s).mul (((AllLp.const (s : ℝ)).mul ((A _).pow (s - 1))).mul (AllLp.const ε)))
        ((((AllLp.const (s : ℝ)).mul ((A _).pow (s - 1))).mul (AllLp.const ε)).mul
          (((AllLp.const (s : ℝ)).mul ((A _).pow (s - 1))).mul (AllLp.const ε)))
        fun h t => by
          have d1 := (hasDerivAt_outAvg p.1 q h t).pow s
          have d2 := (hasDerivAt_outAvg q.1 q h t).pow (s - 1)
          simp only [h'', ite_false] at d1
          simp only [ite_true, mul_zero] at d2
          have := d1.mul ((d2.const_mul (s : ℝ)).mul_const ε)
          refine HasDerivAt.congr_deriv this ?_
          simp only [Pi.pow_apply]
          ring
      rw [st, st2]
      have : ∀ h : Pt K b → ℝ, (s * outAvg K b p.1 h ^ (s - 1) * ε) * (s * outAvg K b q.1 h ^ (s - 1) * ε)
          = ((s : ℝ) ^ 2 * (((K - 1) * b : ℕ) : ℝ)⁻¹) * (outAvg K b p.1 h ^ (s - 1) * outAvg K b q.1 h ^ (s - 1)) := by
        intro h; rw [← qL]; ring
      simp only [this]
      rw [integral_const_mul, outAvg_moment hK hb h']
      simp only [hpq, h', ite_false]
      unfold brC
      field_simp

end PriceOfTable
