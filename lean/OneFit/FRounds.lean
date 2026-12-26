import OneFit.FControl
import OneFit.AFinal
import OneFit.ERounds
/-! # Several looks at the same pair of folds

After the complete `K`-fold run the same pair of folds is read `m` times, each time with one more fit and its own random numbers. For
fixed data the readings are independent, so the noise of the average falls like `m^{-1/2}`. What remains is of the order
`ℓ √n / h + ℓ³ h / n`. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb pairForm pairTarget DeletionTablesUpTo EqualPairs MeanClose Reads cQ)
open OneFit.BlkA (Sizes centredMean controlSq crudeC crudeC_nonneg tilt)

namespace OneFit

universe u

/-- The error of the average of `m` readings: `n h^{-3/2} m^{-1/2} + ℓ √n / h + ℓ³ h / n` with `n = K b`. -/
noncomputable def rateRounds (K b h m : ℕ) (ℓ : ℝ) : ℝ :=
  (K : ℝ) * b / (h * √(h : ℝ) * √(m : ℝ)) + ℓ * √((K : ℝ) * b) / h + ℓ ^ 3 * h / ((K : ℝ) * b)

namespace BlkF

/-! ### The average of independent copies -/

section Copies
variable {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} [IsProbabilityMeasure Q] {m : ℕ} {f : Y → ℝ}

/-- Mean square of a sum of independent centred copies. -/
theorem integral_copies_sq (hf : CVNet.BM f) : ∫ t, (∑ r : Fin m, (f (t r) - ∫ y, f y ∂Q)) ^ 2 ∂(Measure.pi fun _ : Fin m => Q)
    = m * ∫ y, (f y - ∫ y, f y ∂Q) ^ 2 ∂Q := by
  set a := ∫ y, f y ∂Q with ha
  have bg : CVNet.BM fun y => f y - a := hf.sub (CVNet.BM.const a)
  have be : ∀ r : Fin m, CVNet.BM fun t : Fin m → Y => f (t r) - a := fun r => bg.comp (measurable_pi_apply r)
  have ig : ∫ y, (f y - a) ∂Q = 0 := by rw [integral_sub hf.integrable (CVNet.BM.const a).integrable]; simp [ha]
  obtain ⟨m1, B, hB⟩ := bg
  have hL : MemLp (fun y => f y - a) 2 Q := MemLp.of_bound m1.aestronglyMeasurable B (Filter.Eventually.of_forall fun y => hB y)
  have h := variance_sum_pi (μ := fun _ : Fin m => Q) (X := fun _ => fun y => f y - a) (fun _ => hL)
  have e0 : (∑ r : Fin m, fun t : Fin m → Y => f (t r) - a) = fun t => ∑ r, (f (t r) - a) := by ext t; simp
  have im : ∫ t, ∑ r : Fin m, (f (t r) - a) ∂(Measure.pi fun _ : Fin m => Q) = 0 := by
    rw [integral_finsetSum _ fun r _ => (be r).integrable]
    refine Finset.sum_eq_zero fun r _ => ?_
    have h1 := integral_comp_eval (μ := fun _ : Fin m => Q) (i := r) (f := fun y => f y - a) m1.aestronglyMeasurable
    rw [h1, ig]
  rw [e0, variance_eq_integral (CVNet.BM.sum _ fun r _ => be r).1.aemeasurable, im, variance_eq_integral m1.aemeasurable, ig] at h
  simpa using h

/-- Mean error of the average of independent copies. -/
theorem integral_copies_le (hm : 0 < m) (hf : CVNet.BM f) (c : ℝ) {u : ℝ} (hu : 0 < u) :
    ∫ t, |(∑ r : Fin m, f (t r)) / m - c| ∂(Measure.pi fun _ : Fin m => Q)
      ≤ (u + (∫ y, (f y - ∫ y, f y ∂Q) ^ 2 ∂Q) / m / u) / 2 + |∫ y, f y ∂Q - c| := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 := integral_copies_sq (m := m) (Q := Q) hf
  set a := ∫ y, f y ∂Q with ha
  have be : ∀ r : Fin m, CVNet.BM fun t : Fin m → Y => f (t r) := fun r => hf.comp (measurable_pi_apply r)
  have bS : CVNet.BM fun t : Fin m → Y => ∑ r : Fin m, (f (t r) - a) := CVNet.BM.sum _ fun r _ => (be r).sub (CVNet.BM.const a)
  have b0 : CVNet.BM fun t : Fin m → Y => |(∑ r : Fin m, f (t r)) / m - c| :=
    (((CVNet.BM.sum _ fun r _ => be r).div_const _).sub (CVNet.BM.const c)).abs
  have b1 : CVNet.BM fun t : Fin m → Y => (u + (∑ r : Fin m, (f (t r) - a)) ^ 2 * (1 / (m ^ 2 * u))) / 2 + |a - c| :=
    (((CVNet.BM.const u).add ((bS.pow 2).mul (CVNet.BM.const _))).div_const 2).add (CVNet.BM.const _)
  have h1 : ∀ t : Fin m → Y, |(∑ r : Fin m, f (t r)) / m - c| ≤ (u + (∑ r : Fin m, (f (t r) - a)) ^ 2 * (1 / (m ^ 2 * u))) / 2 + |a - c| := by
    intro t
    have e1 : (∑ r : Fin m, f (t r)) / m - c = (∑ r : Fin m, (f (t r) - a)) / m + (a - c) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    generalize ∑ r : Fin m, (f (t r) - a) = S
    have h3 : 0 ≤ (|S / m| - u) ^ 2 / u := by positivity
    have h4 : (|S / m| - u) ^ 2 / u = u + S ^ 2 * (1 / (m ^ 2 * u)) - 2 * |S / m| := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  refine (integral_mono b0.integrable b1.integrable h1).trans (le_of_eq ?_)
  rw [integral_add (((CVNet.BM.const u).add ((bS.pow 2).mul (CVNet.BM.const _))).div_const 2).integrable (CVNet.BM.const _).integrable,
    integral_div, integral_add (CVNet.BM.const u).integrable ((bS.pow 2).mul (CVNet.BM.const _)).integrable, integral_mul_const, h2]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp

end Copies

/-! ### The rate -/

section Rate
variable {K b h m : ℕ} {ℓ : ℝ}

theorem parts_nonneg (hℓ : 0 ≤ ℓ) : 0 ≤ (K : ℝ) * b / (h * √(h : ℝ) * √(m : ℝ)) ∧ 0 ≤ ℓ * √((K : ℝ) * b) / h ∧ 0 ≤ ℓ ^ 3 * h / ((K : ℝ) * b) :=
  ⟨by positivity, by positivity, by positivity⟩

variable (S : Sizes K b h ℓ)
include S

theorem rounds_noise : (K : ℝ) * b / (h * √(h : ℝ) * √(m : ℝ)) ≤ rateRounds K b h m ℓ := by
  obtain ⟨h1, h2, h3⟩ := parts_nonneg (K := K) (b := b) (h := h) (m := m) S.ℓ_pos.le
  unfold rateRounds; linarith

theorem rounds_mid : ℓ * √((K : ℝ) * b) / h ≤ rateRounds K b h m ℓ := by
  obtain ⟨h1, h2, h3⟩ := parts_nonneg (K := K) (b := b) (h := h) (m := m) S.ℓ_pos.le
  unfold rateRounds; linarith

theorem rounds_bias : ℓ ^ 3 * h / ((K : ℝ) * b) ≤ rateRounds K b h m ℓ := by
  obtain ⟨h1, h2, h3⟩ := parts_nonneg (K := K) (b := b) (h := h) (m := m) S.ℓ_pos.le
  unfold rateRounds; linarith

theorem rounds_pos : 0 < rateRounds K b h m ℓ := S.part2.trans_le (rounds_bias S)

theorem k3 : ℓ ^ 3 * h / b ≤ K * rateRounds K b h m ℓ := by
  have hK : (0 : ℝ) < K := by linarith [S.Kr]
  have hb := S.b_pos
  have e : ℓ ^ 3 * h / b = K * (ℓ ^ 3 * h / ((K : ℝ) * b)) := by field_simp
  rw [e]; exact mul_le_mul_of_nonneg_left (rounds_bias S) hK.le

theorem k3' : ℓ ^ 2 * h / b ≤ K * rateRounds K b h m ℓ :=
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right S.sq_le_cube S.h_pos.le) S.b_pos.le).trans (k3 S)

theorem k3'' : ℓ ^ 2 / b ≤ K * rateRounds K b h m ℓ :=
  (div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg ℓ) S.h_ge) S.b_pos.le).trans (k3' S)

theorem k5 : ℓ ^ 2 / √((K : ℝ) * b) ≤ rateRounds K b h m ℓ := by
  have hn := S.n_pos
  have hs : 0 < √((K : ℝ) * b) := Real.sqrt_pos.mpr hn
  refine le_trans ?_ (rounds_bias S)
  rw [div_le_div_iff₀ hs hn]
  have h1 : (K : ℝ) * b = √((K : ℝ) * b) * √((K : ℝ) * b) := (Real.mul_self_sqrt hn.le).symm
  calc ℓ ^ 2 * ((K : ℝ) * b) = ℓ ^ 2 * √((K : ℝ) * b) * √((K : ℝ) * b) := by rw [mul_assoc, ← h1]
    _ ≤ ℓ ^ 3 * h * √((K : ℝ) * b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul S.sq_le_cube S.lo hs.le (pow_nonneg S.ℓ_pos.le 3)) hs.le

theorem k2 : ℓ ^ 2 / √(b : ℝ) ≤ K * rateRounds K b h m ℓ := by
  have hK : (1 : ℝ) ≤ K := by linarith [S.Kr]
  have hb := S.b_pos
  have hs : 0 < √(b : ℝ) := Real.sqrt_pos.mpr hb
  have hsn : 0 < √((K : ℝ) * b) := Real.sqrt_pos.mpr S.n_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (k5 (m := m) S) (by linarith))
  rw [mul_div_assoc', div_le_div_iff₀ hs hsn, Real.sqrt_mul (by linarith)]
  have h1 : √(K : ℝ) ≤ K := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  calc ℓ ^ 2 * (√(K : ℝ) * √(b : ℝ)) ≤ ℓ ^ 2 * (K * √(b : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hs.le) (sq_nonneg _)
    _ = _ := by ring

theorem k1 : ℓ * √(b : ℝ) / h ≤ rateRounds K b h m ℓ :=
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt S.b_le_n) S.ℓ_pos.le) S.h_pos.le).trans (rounds_mid S)

theorem k1' : √(b : ℝ) / h ≤ rateRounds K b h m ℓ :=
  (div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _) S.one) S.h_pos.le).trans (k1 S)

theorem k4 : ℓ / √(h : ℝ) ≤ rateRounds K b h m ℓ := by
  refine le_trans ?_ (k1 S)
  have hs := S.sqrt_h_pos
  rw [div_le_div_iff₀ hs S.h_pos]
  have h1 : (h : ℝ) = √(h : ℝ) * √(h : ℝ) := (Real.mul_self_sqrt S.h_pos.le).symm
  calc ℓ * (h : ℝ) = ℓ * √(h : ℝ) * √(h : ℝ) := by rw [mul_assoc, ← h1]
    _ ≤ ℓ * √(b : ℝ) * √(h : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt S.h_le) S.ℓ_pos.le) hs.le

theorem k7 : 1 / ((K : ℝ) * b) ≤ rateRounds K b h m ℓ := by
  refine le_trans (div_le_div_of_nonneg_right ?_ S.n_pos.le) (rounds_bias S)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ S.one) S.h_ge

theorem const_le_rounds {B₀ : ℝ} (hB0 : 0 < B₀) (hB : (b : ℝ) ≤ B₀ * h) : 1 ≤ K * B₀ * rateRounds K b h m ℓ := by
  have hK : (0 : ℝ) < K := by linarith [S.Kr]
  have hb := S.b_pos
  have h1 := mul_le_mul_of_nonneg_left (rounds_bias (m := m) S) (by positivity : 0 ≤ (K : ℝ) * B₀)
  refine le_trans ?_ h1
  have h2 : (1 : ℝ) ≤ ℓ ^ 3 := one_le_pow₀ S.one
  rw [mul_div_assoc', one_le_div S.n_pos]
  calc (K : ℝ) * b ≤ K * (B₀ * h) := mul_le_mul_of_nonneg_left hB hK.le
    _ = K * B₀ * (1 * h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 S.h_pos.le) (by positivity)

end Rate

end BlkF
end OneFit
