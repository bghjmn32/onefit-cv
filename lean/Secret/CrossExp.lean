import Secret.CrossProbe
import Secret.CrossCov
/-! # Covariances of the block errors given the raw data: expansion and limits

`Cz hard p s k` is the coefficient vector of the error `Y_k` of sample `s` on the hidden normals.
`cov_expand` writes the covariance as five products of normalised inner products. `sm_cross`: for
two different samples it vanishes in mean square. `sm_same`: for two different folds of one
sample it tends to `cLim hard K / (K (K-1))`. -/

open MeasureTheory ProbabilityTheory Finset Filter
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot dot_comm dot_self_nonneg measurable_dot₂)
open scoped ENNReal NNReal Topology

namespace Secret
variable {K : ℕ}

/-- Coefficients of the error of fold `k` in sample `s`. -/
noncomputable def Cz (hard : Bool) (p : Prm K) (s : Bool) (k : Fin K) (z : GmX K p.b p.d) : Hid K p.d → ℝ :=
  cV hard p.e0 p.κ (xz s z) k (xib (sz s z) k) (dot (xib (sz s z) k) (meanOf (vz z)))

/-- Number of other slots that share the tensor. -/
noncomputable def hm (hard : Bool) (K : ℕ) : ℝ := if hard then (K : ℝ) - 1 else 0

/-- Scale of the masked term, `κ^{-1/2}`. -/
noncomputable def mask (p : Prm K) : ℝ := ((p.κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * p.κ
/-- Scale of the term of the unknown mean, `κ^{3/2}/d`. -/
noncomputable def mean (p : Prm K) : ℝ := ((p.κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / p.d

theorem cov_expand (hard : Bool) (s s' : Bool) (k m : Fin K) (p : Prm K) (z : GmX K p.b p.d) :
    dot (Cz hard p s k z) (Cz hard p s' m z)
      = (1 - p.e0) * (fC s s' k m p z ^ (K - 1) * fX s s' k m p z)
        + (1 - p.e0) * (hm hard K * (fC s s' k m p z ^ (K - 2) * (fQ s s' k m p z * fQ s' s m k p z)))
        + p.e0 * (fC s s' k m p z * fX s s' k m p z) + mask p * (fC s s' k m p z * fN s s' k m p z)
        + mean p * (fC s s' k m p z * (fU s k p z * fU s' m p z)) := by
  have hd := p.big.d1
  have hκ := p.big.κ1
  have h1 : (p.d : ℝ)⁻¹ = (√(p.d : ℝ))⁻¹ * (√(p.d : ℝ))⁻¹ := (inv_sqrt_sq (Nat.cast_nonneg _)).symm
  have h2 : (p.κ : ℝ) * (p.κ : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h3 : dot (avec (xz s z) k) (xib (sz s' z) m) = dot (xib (sz s' z) m) (avec (xz s z) k) := dot_comm _ _
  unfold Cz
  rw [dot_cV2 hard p.he.le p.he1, h3]
  unfold fC fX fQ fN fU mask mean hm
  generalize ((p.κ : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 = c1
  generalize ((p.κ : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = c2
  generalize dot (avec (xz s z) k) (avec (xz s' z) m) = A
  generalize dot (mk (xz s z) k (xib (sz s z) k)) (mk (xz s' z) m (xib (sz s' z) m)) = N
  cases hard
  · simp only [Bool.false_eq_true, ite_false]
    linear_combination (-(c1 * A * N * (p.d : ℝ)⁻¹)) * h2
  · simp only [ite_true]
    linear_combination (-(c1 * A * N * (p.d : ℝ)⁻¹)) * h2 + (1 - p.e0) * ((K : ℝ) - 1) * (A ^ (K - 2) * (dot (xib (sz s z) k) (avec (xz s' z) m)
      * dot (xib (sz s' z) m) (avec (xz s z) k))) * h1

section Bounds
variable (hard : Bool) (s s' : Bool) (k m : Fin K)

theorem ub_one : UB (μG K) fun p _ => 1 - p.e0 := UB.scal (c := 1) fun p => by rw [abs_le]; constructor <;> linarith [p.he, p.he1]
theorem ub_e0 : UB (μG K) fun p _ => p.e0 := UB.scal (c := 1) fun p => by rw [abs_of_pos p.he]; exact p.he1

theorem ub_mask : UB (μG K) fun p _ => mask p := UB.scal (c := 1) fun p => by
  unfold mask
  rw [mask_eq, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.2 ⟨zero_le_one, by simpa only [one_pow] using invκ_le p⟩

theorem ub_mean : UB (μG K) fun p _ => mean p := UB.scal (c := 1) fun p => by
  have h1 := p.big.b1; have h2 := p.big.bκ
  unfold mean
  rw [abs_of_nonneg (by positivity)]
  exact (mean_le p).trans ((div_le_one (by linarith)).2 h2)

/-- First term. -/
theorem ub_t1 : UB (μG K) fun p z => (1 - p.e0) * (fC s s' k m p z ^ (K - 1) * fX s s' k m p z) :=
  ub_one.mul (((ub_fC s s' k m).pow _).mul (ub_fX s s' k m))
/-- Second term without its first factor. -/
theorem ub_r2 : UB (μG K) fun p z => hm hard K * (fC s s' k m p z ^ (K - 2) * (fQ s s' k m p z * fQ s' s m k p z)) :=
  (UB.const _).mul (((ub_fC s s' k m).pow _).mul ((ub_fQ s s' k m).mul (ub_fQ s' s m k)))
/-- Third, fourth and fifth term without their scales. -/
theorem ub_r3 : UB (μG K) fun p z => fC s s' k m p z * fX s s' k m p z := (ub_fC s s' k m).mul (ub_fX s s' k m)
theorem ub_r4 : UB (μG K) fun p z => fC s s' k m p z * fN s s' k m p z := (ub_fC s s' k m).mul (ub_fN s s' k m)
theorem ub_r5 : UB (μG K) fun p z => fC s s' k m p z * (fU s k p z * fU s' m p z) := (ub_fC s s' k m).mul ((ub_fU s k).mul (ub_fU s' m))

theorem ub_cov : UB (μG K) fun p z => dot (Cz hard p s k z) (Cz hard p s' m z) :=
  ((((ub_t1 s s' k m).add (ub_one.mul (ub_r2 hard s s' k m))).add (ub_e0.mul (ub_r3 s s' k m))).add (ub_mask.mul (ub_r4 s s' k m))).add
    (ub_mean.mul (ub_r5 s s' k m)) |>.congr fun p z => cov_expand hard s s' k m p z

/-- The three terms with vanishing scales. -/
theorem sm_small : SM (μG K) (evF K) fun p z => p.e0 * (fC s s' k m p z * fX s s' k m p z) + mask p * (fC s s' k m p z * fN s s' k m p z)
    + mean p * (fC s s' k m p z * (fU s k p z * fU s' m p z)) :=
  ((SM.of_scal tendsto_e0 (ub_r3 s s' k m)).add (SM.of_scal tendsto_mask (ub_r4 s s' k m)) (ub_e0.mul (ub_r3 s s' k m)).1 (ub_mask.mul (ub_r4 s s' k m)).1).add
    (SM.of_scal tendsto_mean (ub_r5 s s' k m)) ((ub_e0.mul (ub_r3 s s' k m)).add (ub_mask.mul (ub_r4 s s' k m))).1 (ub_mean.mul (ub_r5 s s' k m)).1

theorem ub_small : UB (μG K) fun p z => p.e0 * (fC s s' k m p z * fX s s' k m p z) + mask p * (fC s s' k m p z * fN s s' k m p z)
    + mean p * (fC s s' k m p z * (fU s k p z * fU s' m p z)) :=
  ((ub_e0.mul (ub_r3 s s' k m)).add (ub_mask.mul (ub_r4 s s' k m))).add (ub_mean.mul (ub_r5 s s' k m))

theorem sm_t1 (h : ¬ (s = s' ∧ k = m)) : SM (μG K) (evF K) fun p z => (1 - p.e0) * (fC s s' k m p z ^ (K - 1) * fX s s' k m p z) :=
  ((sm_fX s s' k m h).ub_mul (ub_fX s s' k m) (ub_one.mul ((ub_fC s s' k m).pow (K - 1)))).congr fun p z => by ring

/-- **Two different samples: the covariance vanishes.** -/
theorem sm_cross (h : s ≠ s') : SM (μG K) (evF K) fun p z => dot (Cz hard p s k z) (Cz hard p s' m z) := by
  have hq : SM (μG K) (evF K) (fQ s s' k m) := (sm_fQ s s' k m).congr fun p z => by rw [ite_eq_right fun hh => h hh.1, sub_zero]
  have u2 : UB (μG K) fun p z => (1 - p.e0) * (hm hard K * (fC s s' k m p z ^ (K - 2) * fQ s' s m k p z)) :=
    ub_one.mul ((UB.const _).mul (((ub_fC s s' k m).pow _).mul (ub_fQ s' s m k)))
  have t2 := hq.ub_mul (ub_fQ s s' k m) u2
  have t12 := (sm_t1 s s' k m fun hh => h hh.1).add t2 (ub_t1 s s' k m).1 (u2.mul (ub_fQ s s' k m)).1
  refine (t12.add (sm_small s s' k m) ((ub_t1 s s' k m).add (u2.mul (ub_fQ s s' k m))).1 (ub_small s s' k m).1).congr fun p z => ?_
  rw [cov_expand]; ring

theorem cLim_eq (hK : 2 ≤ K) : cLim hard K / (K * (K - 1)) = hm hard K * ((((K : ℝ) - 2) / (K - 1)) ^ (K - 2) * (p0 K * p0 K)) := by
  unfold cLim hm mu
  cases hard
  · simp
  · simp only [ite_true]; rw [p0_sq hK]; ring

/-- **Two different folds of one sample: the covariance tends to its limit.** -/
theorem sm_same (hK : 2 ≤ K) (h : k ≠ m) : SM (μG K) (evF K) fun p z => dot (Cz hard p s k z) (Cz hard p s m z) - cLim hard K / (K * (K - 1)) := by
  set q : ℝ := ((K : ℝ) - 2) / (K - 1) with hq
  have q1 : SM (μG K) (evF K) fun p z => fQ s s k m p z - p0 K := (sm_fQ s s k m).congr fun p z => by rw [ite_eq_left ⟨rfl, h⟩]
  have q2 : SM (μG K) (evF K) fun p z => fQ s s m k p z - p0 K := (sm_fQ s s m k).congr fun p z => by rw [ite_eq_left ⟨rfl, h.symm⟩]
  have uq1 : UB (μG K) fun p z => fQ s s k m p z - p0 K := by simpa only [sub_eq_add_neg] using (ub_fQ s s k m).add (UB.const (-p0 K))
  have uq2 : UB (μG K) fun p z => fQ s s m k p z - p0 K := by simpa only [sub_eq_add_neg] using (ub_fQ s s m k).add (UB.const (-p0 K))
  have c1 := (sm_fC s k m h).pow_sub (ub_fC s s k m) (K - 2)
  have uc1 : UB (μG K) fun p z => fC s s k m p z ^ (K - 2) - q ^ (K - 2) := by
    simpa only [sub_eq_add_neg] using ((ub_fC s s k m).pow (K - 2)).add (UB.const (-q ^ (K - 2)))
  have uQ := (ub_fQ s s k m).mul (ub_fQ s s m k)
  -- the four pieces of the second term
  have a1 := (c1.mul_ub uc1 uQ).ub_mul (uc1.mul uQ) (UB.const (hm hard K))
  have ua1 := (UB.const (μ := μG K) (hm hard K)).mul (uc1.mul uQ)
  have a2 := (q1.mul_ub uq1 (ub_fQ s s m k)).ub_mul (uq1.mul (ub_fQ s s m k)) (UB.const (hm hard K * q ^ (K - 2)))
  have ua2 := (UB.const (μ := μG K) (hm hard K * q ^ (K - 2))).mul (uq1.mul (ub_fQ s s m k))
  have a3 := q2.ub_mul uq2 (UB.const (hm hard K * q ^ (K - 2) * p0 K))
  have ua3 := (UB.const (μ := μG K) (hm hard K * q ^ (K - 2) * p0 K)).mul uq2
  have a4 := SM.of_scal (𝓕 := evF K) (s := fun p : Prm K => -p.e0) (by simpa using (tendsto_e0 (K := K)).neg) (ub_r2 hard s s k m)
  have ua4 := (ub_e0.neg).mul (ub_r2 hard s s k m)
  have b1 := (sm_t1 s s k m fun hh => h hh.2).add (sm_small s s k m) (ub_t1 s s k m).1 (ub_small s s k m).1
  have ub1 := (ub_t1 s s k m).add (ub_small s s k m)
  have b2 := a1.add a2 ua1.1 ua2.1
  have ub2 := ua1.add ua2
  have b3 := a3.add a4 ua3.1 ua4.1
  have ub3 := ua3.add ua4
  refine ((b1.add b2 ub1.1 ub2.1).add b3 (ub1.add ub2).1 ub3.1).congr fun p z => ?_
  rw [cov_expand, cLim_eq hard hK, ← hq]; ring

end Bounds

end Secret
