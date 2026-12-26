import CVNet.AnyLearner.Studentized.Conditional
/-! # Averaging over the added randomness, for a fixed sample in the good event -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.AnyLearner

section
variable {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
variable {t e : ℝ} {g g' : ℝ → ℝ} (H : SteinSol t e g g') (he : 0 < e)
variable {ι : Type*} [Fintype ι] {J F' m' : ι → ℝ} {v : Ω → ℝ} {v' : ι → Ω → ℝ} {x m A S c r ς ℓ sn : ℝ}

/-- The Stein functional of the studentized sum, before averaging. -/
noncomputable def steinFun (g g' : ℝ → ℝ) (c sn : ℝ) (J F' : ι → ℝ) (x v : ℝ) (v' : ι → ℝ) : ℝ :=
  g' (x * invRoot c v) - (∑ i, J i * (invRoot c v * g (x * invRoot c v) - invRoot c (v' i) * g (F' i * invRoot c (v' i)))) / sn

theorem measurable_invRoot (c : ℝ) : Measurable (invRoot c) := by unfold invRoot; fun_prop

include H

theorem bm_factor (hc : 0 < c) {X : Type*} [MeasurableSpace X] {f u : X → ℝ} (hf : Measurable f) (hu : Measurable u) :
    BM fun ω => invRoot c (u ω) * g (f ω * invRoot c (u ω)) :=
  ⟨((measurable_invRoot c).comp hu).mul (H.continuous.measurable.comp (hf.mul ((measurable_invRoot c).comp hu))),
    rootBd c * 2, fun ω => by
      rw [abs_mul, abs_of_pos (invRoot_pos hc _)]
      exact mul_le_mul (invRoot_le hc _) (H.le _) (abs_nonneg _) (rootBd_pos hc).le⟩

theorem bm_deriv_factor {X : Type*} [MeasurableSpace X] {f u : X → ℝ} (hf : Measurable f) (hu : Measurable u) :
    BM fun ω => g' (f ω * invRoot c (u ω)) :=
  ⟨H.cont.measurable.comp (hf.mul ((measurable_invRoot c).comp hu)), 3, fun _ω => H.le' _⟩

theorem bm_steinFun (hc : 0 < c) {X : Type*} [MeasurableSpace X] {J₀ F₀ w' : ι → X → ℝ} {f u : X → ℝ}
    (hJ₀ : ∀ i, BM (J₀ i)) (hF₀ : ∀ i, Measurable (F₀ i)) (hw' : ∀ i, Measurable (w' i)) (hf : Measurable f) (hu : Measurable u) (sn : ℝ) :
    BM fun ω => steinFun g g' c sn (fun i => J₀ i ω) (fun i => F₀ i ω) (f ω) (u ω) fun i => w' i ω :=
  (bm_deriv_factor H hf hu).sub ((BM.sum _ fun i _ => (hJ₀ i).mul ((bm_factor H hc hf hu).sub (bm_factor H hc (hF₀ i) (hw' i)))).div_const _)

include he

/-- Mean of the linear part: only the averages `m`, `m' i` remain. -/
theorem mean_linear_le (hv : BM v) (hv' : ∀ i, BM (v' i)) (hm : ∫ ω, v ω ∂Q = m) (hm' : ∀ i, ∫ ω, v' i ω ∂Q = m' i)
    (hJ : ∀ i, |J i| ≤ A) (hA : 0 ≤ A) (hclose : ∀ i, |x - F' i| ≤ r) (hsn : 0 < sn)
    (hcard : (Fintype.card ι : ℝ) = sn * sn) (hc : 0 < c) (hS : c ≤ S) (hr0 : 0 ≤ r) (hstable : ∑ i, (m - m' i) ^ 2 ≤ r ^ 2) :
    |∫ ω, ((v ω - S) / S * g' (x * invRoot c S) - (∑ i, J i * (linSlope g g' c S (F' i) * (v ω - v' i ω))) / sn) ∂Q|
      ≤ 3 / c * |m - S| + A * (rootBd c ^ 3 / 2 * (2 + 3 * rootBd c * (|x| + r))) * r := by
  have hG := rootBd_pos hc
  have hS0 : 0 < S := hc.trans_le hS
  have b1 : BM fun ω => (v ω - S) / S * g' (x * invRoot c S) := ((hv.sub (BM.const _)).div_const _).mul (BM.const _)
  have b2 : ∀ i, BM fun ω => J i * (linSlope g g' c S (F' i) * (v ω - v' i ω)) := fun i => ((hv.sub (hv' i)).const_mul _).const_mul _
  have e1 : ∫ ω, ((v ω - S) / S * g' (x * invRoot c S) - (∑ i, J i * (linSlope g g' c S (F' i) * (v ω - v' i ω))) / sn) ∂Q
      = (m - S) / S * g' (x * invRoot c S) - (∑ i, J i * (linSlope g g' c S (F' i) * (m - m' i))) / sn := by
    rw [integral_sub b1.integrable ((BM.sum _ fun i _ => b2 i).div_const _).integrable, integral_mul_const, integral_div,
      integral_sub hv.integrable (BM.const _).integrable, hm, integral_const, probReal_univ, one_smul, integral_div,
      integral_finsetSum _ fun i _ => (b2 i).integrable]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, integral_sub hv.integrable (hv' i).integrable, hm, hm' i]
  rw [e1]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_div, abs_of_pos hS0]
    calc |m - S| / S * |g' (x * invRoot c S)| ≤ |m - S| / c * 3 :=
          mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hc hS) (H.le' _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
    set D := rootBd c ^ 3 / 2 * (2 + 3 * rootBd c * (|x| + r)) with hD
    have hD0 : 0 ≤ D := by positivity
    have h1 : ∀ i, |linSlope g g' c S (F' i)| ≤ D := fun i => by
      refine abs_linSlope_le H he hc ?_
      have e2 : F' i = -(x - F' i) + x := by ring
      rw [e2]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith [hclose i]
    calc |∑ i, J i * (linSlope g g' c S (F' i) * (m - m' i))| ≤ ∑ i, |J i * (linSlope g g' c S (F' i) * (m - m' i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, A * D * |m - m' i| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul (hJ i) (mul_le_mul_of_nonneg_right (h1 i) (abs_nonneg _)) (by positivity) hA
      _ = A * D * ∑ i, |m - m' i| := by rw [Finset.mul_sum]
      _ ≤ A * D * (sn * r) := mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul hr0 hsn hcard hstable) (by positivity)
      _ = _ := by ring

/-- Conditional bound of the Stein functional on the good event. -/
theorem conditional_bound (hv : BM v) (hv' : ∀ i, BM (v' i)) (hm : ∫ ω, v ω ∂Q = m) (hm' : ∀ i, ∫ ω, v' i ω ∂Q = m' i)
    (hJ : ∀ i, |J i| ≤ A) (hA : 0 ≤ A) (hclose : ∀ i, |x - F' i| ≤ r) (hsn : 0 < sn)
    (hcard : (Fintype.card ι : ℝ) = sn * sn) (hc : 0 < c) (hS : c ≤ S) (hSA : S ≤ A ^ 2) (hℓ : 1 ≤ ℓ) (hx : |x| ≤ ℓ)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hrς : r ≤ ς) (hstable : ∑ i, (m - m' i) ^ 2 ≤ r ^ 2)
    (h1 : ∫ ω, (v ω - m) ^ 2 ∂Q ≤ ς ^ 2) (h2 : ∑ i, ∫ ω, (v ω - v' i ω - (m - m' i)) ^ 2 ∂Q ≤ ς ^ 2) (k : ℕ) :
    |∫ ω, steinFun g g' c sn J F' x (v ω) (fun i => v' i ω) ∂Q|
      ≤ 3 * rootBd c ^ 2 * |(∑ i, J i * (x - F' i)) / sn - S|
        + sn * A * (rootBd c ^ 3 * r ^ 2 * (2 + 3 * rootBd c * |x|
            + 1 / e * ∫ ω, ind (gap t e (x * invRoot c (v ω))) (rootBd c * r) ∂Q))
        + smoothConst A c * (ℓ ^ 3 * (4 * ς ^ 2 + (m - S) ^ 2))
        + jumpConst A c * (ℓ * (∑ j ∈ Finset.range k, 2 * (1 / 2) ^ j * (3 * ς)
            * (if gap t e (x * invRoot c S) ≤ 2 ^ j * (jumpScale c * ℓ * (3 * ς)) then 1 else 0)
            + 2 * (1 / 2) ^ k * (3 * ς) + 3 * |m - S|))
        + (3 / c * |m - S| + A * (rootBd c ^ 3 / 2 * (2 + 3 * rootBd c * (|x| + r))) * r) := by
  have hς : 0 < ς := hr0.trans_le hrς
  have hκ := jumpScale_nonneg c
  have hK1 := smoothConst_nonneg hc A
  have hK2 := jumpConst_nonneg hc A
  have hG := rootBd_pos hc
  have bR := bm_dev hv hv' r S
  have bT : BM fun ω => steinFun g g' c sn J F' x (v ω) (fun i => v' i ω) :=
    bm_steinFun H hc (fun i => BM.const (J i)) (fun i => measurable_const) (fun i => (hv' i).1) measurable_const hv.1 sn
  have bL : BM fun ω => (v ω - S) / S * g' (x * invRoot c S) - (∑ i, J i * (linSlope g g' c S (F' i) * (v ω - v' i ω))) / sn :=
    (((hv.sub (BM.const _)).div_const _).mul (BM.const _)).sub
      ((BM.sum _ fun i _ => ((hv.sub (hv' i)).const_mul _).const_mul _).div_const _)
  have bI : BM fun ω => ind (gap t e (x * invRoot c (v ω))) (rootBd c * r) :=
    bm_ind ((measurable_gap t e).comp (((measurable_invRoot c).comp hv.1).const_mul x)) measurable_const
  have bJ : BM fun ω => dev r S (v ω) (fun i => v' i ω) * ind (gap t e (x * invRoot c S)) (jumpScale c * ℓ * dev r S (v ω) fun i => v' i ω) :=
    bR.mul (bm_ind measurable_const (bR.1.const_mul _))
  have key : |∫ ω, (steinFun g g' c sn J F' x (v ω) (fun i => v' i ω)
      - ((v ω - S) / S * g' (x * invRoot c S) - (∑ i, J i * (linSlope g g' c S (F' i) * (v ω - v' i ω))) / sn)) ∂Q|
      ≤ ∫ ω, ((3 * rootBd c ^ 2 * |(∑ i, J i * (x - F' i)) / sn - S| + sn * A * (rootBd c ^ 3 * r ^ 2) * (2 + 3 * rootBd c * |x|))
        + sn * A * (rootBd c ^ 3 * r ^ 2) * (1 / e) * ind (gap t e (x * invRoot c (v ω))) (rootBd c * r)
        + smoothConst A c * ℓ ^ 3 * dev r S (v ω) (fun i => v' i ω) ^ 2
        + jumpConst A c * ℓ * (dev r S (v ω) (fun i => v' i ω) * ind (gap t e (x * invRoot c S)) (jumpScale c * ℓ * dev r S (v ω) fun i => v' i ω))) ∂Q := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((((BM.const _).add (bI.const_mul _)).add ((bR.pow 2).const_mul _)).add (bJ.const_mul _)).integrable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (total_bound H he hJ hA hclose hsn hcard hc hS hSA hℓ hx hr0.le hr1).trans (le_of_eq ?_)
    ring
  rw [integral_add (((BM.const _).add (bI.const_mul _)).add ((bR.pow 2).const_mul _)).integrable (bJ.const_mul _).integrable,
    integral_add ((BM.const _).add (bI.const_mul _)).integrable ((bR.pow 2).const_mul _).integrable,
    integral_add (BM.const _).integrable (bI.const_mul _).integrable, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul] at key
  have hsq := integral_dev_sq_le Q (S := S) hv hv' hm hm' hr0.le hrς h1 h2 hstable
  have hjump := integral_jump_le Q bR (fun ω => dev_nonneg r S _ _) (q := gap t e (x * invRoot c S)) (b := m - S)
    (a := jumpScale c * ℓ) hς hsq (by positivity) k
  have hlin := mean_linear_le Q H he hv hv' hm hm' hJ hA hclose hsn hcard hc hS hr0.le hstable
  have e1 : ∫ ω, steinFun g g' c sn J F' x (v ω) (fun i => v' i ω) ∂Q
      = ∫ ω, (steinFun g g' c sn J F' x (v ω) (fun i => v' i ω)
        - ((v ω - S) / S * g' (x * invRoot c S) - (∑ i, J i * (linSlope g g' c S (F' i) * (v ω - v' i ω))) / sn)) ∂Q
      + ∫ ω, ((v ω - S) / S * g' (x * invRoot c S) - (∑ i, J i * (linSlope g g' c S (F' i) * (v ω - v' i ω))) / sn) ∂Q := by
    rw [integral_sub bT.integrable bL.integrable, sub_add_cancel]
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add (key.trans ?_) hlin)
  have c1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ smoothConst A c * ℓ ^ 3)
  have c2 := mul_le_mul_of_nonneg_left hjump (by positivity : 0 ≤ jumpConst A c * ℓ)
  have e2 : ∀ p : ℝ, sn * A * (rootBd c ^ 3 * r ^ 2 * (2 + 3 * rootBd c * |x| + 1 / e * p))
      = sn * A * (rootBd c ^ 3 * r ^ 2) * (2 + 3 * rootBd c * |x|) + sn * A * (rootBd c ^ 3 * r ^ 2) * (1 / e) * p := fun p => by ring
  rw [e2, ← mul_assoc (smoothConst A c), ← mul_assoc (jumpConst A c)]
  linarith

end

end CVNet.AnyLearner
