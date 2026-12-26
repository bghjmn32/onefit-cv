import CVNet.AnyLearner.Studentized.Moments
/-! # The Stein functional of the studentized sum, conditionally on the sample -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.AnyLearner

/-- Constants of the pointwise bound. -/
noncomputable def jumpScale (c : ℝ) : ℝ := 4 * rootBd c ^ 3 + rootBd c
noncomputable def shiftConst (c : ℝ) : ℝ := 24 * rootBd c ^ 6 + 8 * rootBd c ^ 7 * (2 + 6 * rootBd c)
  + 3 * (2 + 6 * rootBd c) * (rootBd c ^ 5 + rootBd c ^ 3 / c)
noncomputable def smoothConst (A c : ℝ) : ℝ := 3 * ((1 + 2 * A ^ 2 / c) * (4 / c ^ 2) + 2 / c ^ 2)
  + 1 / c * ((2 + 3 * rootBd c) * rootBd c ^ 3) + |A| * shiftConst c
noncomputable def jumpConst (A c : ℝ) : ℝ := 1 / c + 2 * |A| * rootBd c ^ 4

theorem jumpScale_nonneg (c : ℝ) : 0 ≤ jumpScale c := by have := rootBd_nonneg c; unfold jumpScale; positivity

section
variable {c : ℝ} (hc : 0 < c)
include hc
theorem shiftConst_nonneg : 0 ≤ shiftConst c := by have := rootBd_nonneg c; unfold shiftConst; positivity
theorem smoothConst_nonneg (A : ℝ) : 0 ≤ smoothConst A c := by
  have := rootBd_nonneg c; have := shiftConst_nonneg hc; unfold smoothConst; positivity
theorem jumpConst_nonneg (A : ℝ) : 0 ≤ jumpConst A c := by have := rootBd_nonneg c; unfold jumpConst; positivity
end

section
variable {t e : ℝ} {g g' : ℝ → ℝ} (H : SteinSol t e g g') (he : 0 < e)
variable {ι : Type*} [Fintype ι] {J F' v' : ι → ℝ} {x v A S c r ℓ sn : ℝ}

/-- Slope of the linear term in the variance estimator; a function of the sample only. -/
noncomputable def linSlope (g g' : ℝ → ℝ) (c S x' : ℝ) : ℝ :=
  -(invRoot c S ^ 3 / 2) * (g (x' * invRoot c S) + x' * invRoot c S * g' (x' * invRoot c S))

include H he

theorem abs_linSlope_le (hc : 0 < c) {x' D : ℝ} (hx : |x'| ≤ D) :
    |linSlope g g' c S x'| ≤ rootBd c ^ 3 / 2 * (2 + 3 * rootBd c * D) := by
  have hG := rootBd_pos hc
  have hσ := invRoot_pos hc S
  have hσ' := invRoot_le hc S
  unfold linSlope
  rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
  refine mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hσ.le hσ' 3) (by norm_num)) ?_ (abs_nonneg _) (by positivity)
  refine (slope_bound H he _).trans ?_
  rw [abs_mul, abs_of_pos hσ]
  have h1 : |x'| * invRoot c S ≤ D * rootBd c := mul_le_mul hx hσ' hσ.le ((abs_nonneg _).trans hx)
  linarith

/-- All terms together, for one sample in the good event and one value of the added randomness. -/
theorem total_bound (hJ : ∀ i, |J i| ≤ A) (hA : 0 ≤ A) (hclose : ∀ i, |x - F' i| ≤ r) (hsn : 0 < sn)
    (hcard : (Fintype.card ι : ℝ) = sn * sn) (hc : 0 < c) (hS : c ≤ S) (hSA : S ≤ A ^ 2) (hℓ : 1 ≤ ℓ) (hx : |x| ≤ ℓ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |(g' (x * invRoot c v) - (∑ i, J i * (invRoot c v * g (x * invRoot c v) - invRoot c (v' i) * g (F' i * invRoot c (v' i)))) / sn)
        - ((v - S) / S * g' (x * invRoot c S) - (∑ i, J i * (linSlope g g' c S (F' i) * (v - v' i))) / sn)|
      ≤ 3 * rootBd c ^ 2 * |(∑ i, J i * (x - F' i)) / sn - S|
        + sn * A * (rootBd c ^ 3 * r ^ 2 * (2 + 3 * rootBd c * |x| + 1 / e * ind (gap t e (x * invRoot c v)) (rootBd c * r)))
        + smoothConst A c * (ℓ ^ 3 * dev r S v v' ^ 2)
        + jumpConst A c * (ℓ * (dev r S v v' * ind (gap t e (x * invRoot c S)) (jumpScale c * ℓ * dev r S v v'))) := by
  have hG := rootBd_pos hc
  have hS0 : 0 < S := hc.trans_le hS
  have hR0 := dev_nonneg r S v v'
  have h1 := main_part H he hJ hclose (invRoot_pos hc v) (invRoot_le hc v) hsn hcard S
  have h2 := scale_bound H he hc hS hSA hℓ hx (abs_sub_le_dev r S v v')
  have h3 : ∀ i, |invRoot c v * g (F' i * invRoot c v) - invRoot c (v' i) * g (F' i * invRoot c (v' i))
      - linSlope g g' c S (F' i) * (v - v' i)| ≤ |v - v' i| * (shiftConst c * (ℓ ^ 3 * dev r S v v')
        + 2 * rootBd c ^ 4 * (ℓ * ind (gap t e (x * invRoot c S)) (jumpScale c * ℓ * dev r S v v'))) := fun i => by
    have h4 : |F' i| ≤ 2 * ℓ := by
      have e1 : F' i = -(x - F' i) + x := by ring
      rw [e1]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith [hclose i]
    exact variance_shift_bound H he hc hS hℓ h4 (hclose i) (le_dev S v v' hr0) (abs_sub_le_dev r S v v') (abs_sub_le_dev' r S v v' i)
  set R := dev r S v v' with hR
  set γ := invRoot c v with hγ
  set σ := invRoot c S with hσ
  set B := rootBd c with hB
  set I := ind (gap t e (x * σ)) (jumpScale c * ℓ * R) with hI
  have hI0 : 0 ≤ I := ind_nonneg _ _
  have hK3 := shiftConst_nonneg hc
  set K := shiftConst c * (ℓ ^ 3 * R) + 2 * B ^ 4 * (ℓ * I) with hK
  have hK0 : 0 ≤ K := by positivity
  -- the sum of the variance shifts
  have h5 : |(∑ i, J i * (γ * g (F' i * γ) - invRoot c (v' i) * g (F' i * invRoot c (v' i)) - linSlope g g' c S (F' i) * (v - v' i))) / sn|
      ≤ A * (R * K) := by
    rw [abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
    calc _ ≤ ∑ i, |J i * (γ * g (F' i * γ) - invRoot c (v' i) * g (F' i * invRoot c (v' i)) - linSlope g g' c S (F' i) * (v - v' i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, A * K * |v - v' i| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          calc _ ≤ A * (|v - v' i| * K) := mul_le_mul (hJ i) (h3 i) (abs_nonneg _) hA
            _ = _ := by ring
      _ = A * K * ∑ i, |v - v' i| := by rw [Finset.mul_sum]
      _ ≤ A * K * (sn * R) := mul_le_mul_of_nonneg_left
          (sum_abs_le_sqrt_mul hR0 hsn hcard (sum_sq_le_dev_sq r S v v')) (by positivity)
      _ = _ := by ring
  have e1 : (g' (x * γ) - (∑ i, J i * (γ * g (x * γ) - invRoot c (v' i) * g (F' i * invRoot c (v' i)))) / sn)
        - ((v - S) / S * g' (x * σ) - (∑ i, J i * (linSlope g g' c S (F' i) * (v - v' i))) / sn)
      = (g' (x * γ) - (∑ i, J i * (γ * g (x * γ) - γ * g (F' i * γ))) / sn - (1 - S * γ ^ 2) * g' (x * γ))
        + ((1 - S * γ ^ 2) * g' (x * γ) - (v - S) / S * g' (x * σ))
        + -((∑ i, J i * (γ * g (F' i * γ) - invRoot c (v' i) * g (F' i * invRoot c (v' i)) - linSlope g g' c S (F' i) * (v - v' i))) / sn) := by
    have e2 : ∑ i, J i * (γ * g (x * γ) - invRoot c (v' i) * g (F' i * invRoot c (v' i)))
        = ∑ i, J i * (γ * g (x * γ) - γ * g (F' i * γ))
          + (∑ i, J i * (γ * g (F' i * γ) - invRoot c (v' i) * g (F' i * invRoot c (v' i)) - linSlope g g' c S (F' i) * (v - v' i))
            + ∑ i, J i * (linSlope g g' c S (F' i) * (v - v' i))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e2]; ring
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_neg]
  refine (add_le_add (add_le_add h1 h2) h5).trans ?_
  -- collect the powers of `ℓ`
  have hℓ0 : 0 < ℓ := by linarith
  have a1 : R ^ 2 ≤ ℓ ^ 3 * R ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hℓ)
  have a2 : (2 + 3 * (ℓ * B)) * (ℓ * B ^ 3 * R) ≤ (2 + 3 * B) * B ^ 3 * (ℓ ^ 3 * R) := by
    have b1 : 2 + 3 * (ℓ * B) ≤ (2 + 3 * B) * ℓ := by nlinarith
    have b2 : ℓ ^ 2 * R ≤ ℓ ^ 3 * R := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hℓ (by norm_num)) hR0
    calc _ ≤ (2 + 3 * B) * ℓ * (ℓ * B ^ 3 * R) := mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = (2 + 3 * B) * B ^ 3 * (ℓ ^ 2 * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
  have a3 : ind (gap t e (x * σ)) (ℓ * B ^ 3 * R) ≤ ℓ * I := by
    refine le_trans (ind_mono fun h => h.trans ?_) (le_mul_of_one_le_left hI0 hℓ)
    have b1 : 0 ≤ ℓ * R := by positivity
    have b2 : B ^ 3 ≤ jumpScale c := by unfold jumpScale; nlinarith [pow_pos hG 3]
    nlinarith
  have a4 : 1 / c * R * ((2 + 3 * (ℓ * B)) * (ℓ * B ^ 3 * R) + ind (gap t e (x * σ)) (ℓ * B ^ 3 * R))
      ≤ 1 / c * R * ((2 + 3 * B) * B ^ 3 * (ℓ ^ 3 * R) + ℓ * I) :=
    mul_le_mul_of_nonneg_left (add_le_add a2 a3) (by positivity)
  have a5 : 3 * ((1 + 2 * A ^ 2 / c) * (4 / c ^ 2) + 2 / c ^ 2) * R ^ 2
      ≤ 3 * ((1 + 2 * A ^ 2 / c) * (4 / c ^ 2) + 2 / c ^ 2) * (ℓ ^ 3 * R ^ 2) := mul_le_mul_of_nonneg_left a1 (by positivity)
  have e3 : smoothConst A c * (ℓ ^ 3 * R ^ 2) + jumpConst A c * (ℓ * (R * I))
      = 3 * ((1 + 2 * A ^ 2 / c) * (4 / c ^ 2) + 2 / c ^ 2) * (ℓ ^ 3 * R ^ 2)
        + 1 / c * R * ((2 + 3 * B) * B ^ 3 * (ℓ ^ 3 * R) + ℓ * I) + A * (R * K) := by
    unfold smoothConst jumpConst; rw [abs_of_nonneg hA, hK]; ring
  linarith

end

end CVNet.AnyLearner
