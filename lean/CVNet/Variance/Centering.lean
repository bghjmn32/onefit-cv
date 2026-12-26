import CVNet.Variance.SampleVariance
/-! # The quadratic form of the centred table against that of the deletion table -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P]
  {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

omit hM in
theorem integral_Delta_sq (hK : 2 ≤ K) (hb : 2 ≤ b) {Λ : ℝ} (hS : A.Stab P M Λ) {p q : Pt K b} (h : p.1 ≠ q.1) :
    ∫ x, A.Delta P x p q ^ 2 ∂sampleLaw K b P ≤ Λ / ((K : ℝ) * b) := by
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    positivity
  simp only [A.Delta_diff P _ h]
  exact integral_sq_le_of_four (A.bm_dJ P hS.bdd p q ∅) hn hS.one_le (hS.one p q ∅ h (by simp))

omit hM in
theorem integral_rowAvg_sq (hK : 2 ≤ K) (hb : 2 ≤ b) {Λ : ℝ} (hS : A.Stab P M Λ) {p q : Pt K b} (h : p.1 ≠ q.1) :
    ∫ x, A.rowAvg P x p q ^ 2 ∂sampleLaw K b P ≤ 2 * K * Λ / ((K : ℝ) * b) ^ 2 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hΛ : 0 ≤ Λ := zero_le_one.trans hS.one_le
  unfold rowAvg
  simp only [div_pow]
  rw [integral_div, integral_sq_sum_orth _ fun u _ => A.bm_Delta P hS.bdd (p.1, u) q]
  · have h1 : ∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), ∫ x, A.Delta P x (p.1, u) q ^ 2 ∂sampleLaw K b P
        ≤ ((b : ℝ) - 1) * (Λ / ((K : ℝ) * b)) := by
      refine (Finset.sum_le_sum fun u _ => A.integral_Delta_sq P hK hb hS (p := (p.1, u)) (q := q) h).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, card_ne]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ ((b : ℝ) - 1) * (Λ / ((K : ℝ) * b)) * ((K : ℝ) * b) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Λ * K * ((b : ℝ) - 1)) * b := by field_simp
      _ ≤ (Λ * K * ((b : ℝ) - 1)) * (2 * ((b : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · intro u _ v _ huv
    have h' : ((p.1, u) : Pt K b).1 ≠ q.1 := h
    have h'' : ((p.1, v) : Pt K b).1 ≠ q.1 := h
    simp only [A.Delta_diff P _ h', A.Delta_diff P _ h'']
    exact A.integral_dJ_mul_same P hS.bdd (p := (p.1, u)) (p' := (p.1, v))
      (fun e => huv (congrArg Prod.snd e)) rfl q q

omit hM in
theorem integral_Qcenter_sub (hK : 2 ≤ K) (hb : 2 ≤ b) {Λ : ℝ} (hS : A.Stab P M Λ) :
    ∫ x, |Qform (center (A.delTable x)) - Qform (A.Delta P x)| ∂sampleLaw K b P
      ≤ (4 * K + 1) * Λ / √((K : ℝ) * b) := by
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  set n : ℝ := (K : ℝ) * b with hn
  have hn0 : 0 < n := by positivity
  set s : ℝ := √n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hn0
  have hs1 : 1 ≤ s := by nlinarith
  have hΛ : 0 ≤ Λ := zero_le_one.trans hS.one_le
  have hcard : ((univ : Finset (Pt K b)).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have ba : ∀ p q, BM fun x => A.rowAvg P x p q := A.bm_rowAvg P hS.bdd
  have bΔ : ∀ p q, BM fun x => A.Delta P x p q := A.bm_Delta P hS.bdd
  set t : Pt K b → Pt K b → (Pt K b → Z) → ℝ := fun p q x => if p.1 = q.1 then 0 else
    A.rowAvg P x p q * A.rowAvg P x q p - A.rowAvg P x p q * A.Delta P x q p
      - A.rowAvg P x q p * A.Delta P x p q with ht
  have bt : ∀ p q, BM (t p q) := fun p q => BM.ite _ (fun _ => (((ba p q).mul (ba q p)).sub
    ((ba p q).mul (bΔ q p))).sub ((ba q p).mul (bΔ p q))) fun _ => BM.const 0
  have hx : ∀ x, Qform (center (A.delTable x)) - Qform (A.Delta P x) = (∑ p, ∑ q, t p q x) / n := by
    intro x
    unfold Qform
    rw [← hn, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [ht]
    by_cases h : p.1 = q.1
    · simp [h]
    · simp only [h, ite_false]
      rw [A.center_delTable P hb x p q, A.center_delTable P hb x q p]
      ring
  have hone : ∀ p q, ∫ x, |t p q x| ∂sampleLaw K b P ≤ (4 * K + 1) * Λ / (n * s) := by
    intro p q
    by_cases h : p.1 = q.1
    · simp only [ht, h, ite_true, abs_zero, integral_zero]
      positivity
    · have a1 := A.integral_rowAvg_sq P hK hb hS h
      have a2 := A.integral_rowAvg_sq P hK hb hS (Ne.symm h)
      have d1 := A.integral_Delta_sq P hK hb hS h
      have d2 := A.integral_Delta_sq P hK hb hS (Ne.symm h)
      rw [← hn] at a1 a2 d1 d2
      have m1 := integral_abs_mul_le (μ := sampleLaw K b P) (ba p q) (ba q p) one_pos
      have m2 := integral_abs_mul_le (μ := sampleLaw K b P) (ba p q) (bΔ q p) hs0
      have m3 := integral_abs_mul_le (μ := sampleLaw K b P) (ba q p) (bΔ p q) hs0
      have e1 : 2 * K * Λ / n ^ 2 ≤ 2 * K * Λ / (n * s) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        rw [sq n]
        refine mul_le_mul_of_nonneg_left ?_ hn0.le
        nlinarith
      have e2 : s * (2 * K * Λ / n ^ 2) = 2 * K * Λ / (n * s) := by
        rw [← hs2]; field_simp
      have e3 : Λ / n / s = Λ / (n * s) := by rw [div_div]
      have c1 : ∫ x, |A.rowAvg P x p q * A.rowAvg P x q p| ∂sampleLaw K b P ≤ 2 * K * Λ / (n * s) := by
        rw [one_mul, div_one] at m1
        linarith
      have c2 : ∫ x, |A.rowAvg P x p q * A.Delta P x q p| ∂sampleLaw K b P
          ≤ (2 * K * Λ / (n * s) + Λ / (n * s)) / 2 := by
        have := mul_le_mul_of_nonneg_left a1 hs0.le
        have := div_le_div_of_nonneg_right d2 hs0.le
        linarith
      have c3 : ∫ x, |A.rowAvg P x q p * A.Delta P x p q| ∂sampleLaw K b P
          ≤ (2 * K * Λ / (n * s) + Λ / (n * s)) / 2 := by
        have := mul_le_mul_of_nonneg_left a2 hs0.le
        have := div_le_div_of_nonneg_right d1 hs0.le
        linarith
      have b1 := ((ba p q).mul (ba q p)).abs
      have b2 := ((ba p q).mul (bΔ q p)).abs
      have b3 := ((ba q p).mul (bΔ p q)).abs
      have hpt : ∀ x, |t p q x| ≤ |A.rowAvg P x p q * A.rowAvg P x q p| + |A.rowAvg P x p q * A.Delta P x q p|
          + |A.rowAvg P x q p * A.Delta P x p q| := by
        intro x
        simp only [ht, h, ite_false]
        exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have h1 := integral_mono (μ := sampleLaw K b P) (bt p q).abs.integrable ((b1.add b2).add b3).integrable hpt
      rw [integral_add (b1.add b2).integrable b3.integrable, integral_add b1.integrable b2.integrable] at h1
      have e4 : (4 * K + 1) * Λ / (n * s) = 2 * K * Λ / (n * s) + 2 * K * Λ / (n * s) + Λ / (n * s) := by ring
      rw [e4]
      linarith
  have h2 : ∫ x, |∑ p, ∑ q, t p q x| ∂sampleLaw K b P ≤ n * (n * ((4 * K + 1) * Λ / (n * s))) := by
    refine (integral_abs_sum_le _ fun p _ => BM.sum _ fun q _ => bt p q).trans ?_
    refine (Finset.sum_le_sum fun p _ => (integral_abs_sum_le _ fun q _ => bt p q).trans
      (Finset.sum_le_sum fun q _ => hone p q)).trans (le_of_eq ?_)
    simp only [Finset.sum_const, nsmul_eq_mul, hcard]
  simp only [hx, abs_div, abs_of_pos hn0]
  rw [integral_div, div_le_iff₀ hn0]
  refine h2.trans (le_of_eq ?_)
  field_simp

end CVArray
end CVNet
