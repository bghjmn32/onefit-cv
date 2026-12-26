import PriceLean.Gauss
import CVNet.DataMoments.EpsilonNet
import CVNet.Nondeg.GaussianFeatures
/-! # A block of independent standard normal numbers: the largest entry and the operator norm

A finite net of the ball of radius two with at most `5 ^ d` points reduces the operator norm to finitely many vectors.
For one vector the sum of squares has an exponential moment. -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable
open scoped ENNReal

namespace BlindFit.BlkD

/-- A finite set of vectors such that every vector of length at most two is within distance one of the set. -/
theorem exists_net (κ : Type*) [Fintype κ] : ∃ S : Finset (κ → ℝ), S.card ≤ 5 ^ Fintype.card κ ∧
    (∀ z ∈ S, ∑ r, z r ^ 2 ≤ 4) ∧ ∀ v : κ → ℝ, ∑ r, v r ^ 2 ≤ 4 → ∃ z ∈ S, ∑ r, (v r - z r) ^ 2 ≤ 1 := by
  classical
  obtain ⟨S, h1, h2, h3⟩ := CVNet.feat_exists_net (Fintype.card κ)
  let e := Fintype.equivFin κ
  have hsum : ∀ w : EuclideanSpace ℝ (Fin (Fintype.card κ)), ‖w‖ ^ 2 = ∑ r, w (e r) ^ 2 := by
    intro w
    rw [EuclideanSpace.norm_sq_eq, ← e.sum_comp]
    simp
  refine ⟨S.image fun w r => w (e r), card_image_le.trans h1, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    have := h2 w hw
    rw [← hsum]
    nlinarith [norm_nonneg w]
  · intro v hv
    let w : EuclideanSpace ℝ (Fin (Fintype.card κ)) := WithLp.toLp 2 fun j => v (e.symm j)
    have hw : ∀ r, w (e r) = v r := fun r => by simp [w]
    have hwn : ‖w‖ ≤ 2 := by
      have := hsum w
      simp only [hw] at this
      nlinarith [norm_nonneg w]
    obtain ⟨c, hc, hlt⟩ := h3 w hwn
    refine ⟨_, mem_image_of_mem _ hc, ?_⟩
    have := hsum (w - c)
    simp only [PiLp.sub_apply, hw] at this
    rw [← this]
    nlinarith [norm_nonneg (w - c)]

section Net
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A bound on the net gives a bound for all vectors. -/
theorem op_of_net {S : Finset (κ → ℝ)}
    (hS : ∀ v : κ → ℝ, ∑ r, v r ^ 2 ≤ 4 → ∃ z ∈ S, ∑ r, (v r - z r) ^ 2 ≤ 1)
    (γ : ι → κ → ℝ) {s : ℝ} (hs : 0 ≤ s) (h : ∀ z ∈ S, ∑ i, (∑ r, z r * γ i r) ^ 2 ≤ s) (c : κ → ℝ) :
    ∑ i, (∑ r, c r * γ i r) ^ 2 ≤ s * ∑ r, c r ^ 2 := by
  let T0 : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun v => WithLp.toLp 2 fun i => ∑ r, v r * γ i r
      map_add' := fun v w => by ext i; simp [add_mul, sum_add_distrib]
      map_smul' := fun a v => by ext i; simp [mul_sum, mul_assoc] }
  let T : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι := LinearMap.toContinuousLinearMap T0
  have hT : ∀ v : EuclideanSpace ℝ κ, ‖T v‖ ^ 2 = ∑ i, (∑ r, v r * γ i r) ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
  have hE : ∀ v : EuclideanSpace ℝ κ, ‖v‖ ^ 2 = ∑ r, v r ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have h1 : ‖T‖ ≤ (√s + ‖T‖) / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
    obtain ⟨z, hz, hzv⟩ := hS (fun r => 2 * v r) (by
      have := hE v
      rw [hv] at this
      simp only [mul_pow, ← mul_sum, ← this]; norm_num)
    let z' : EuclideanSpace ℝ κ := WithLp.toLp 2 z
    have h2 : ‖T z'‖ ≤ √s := Real.le_sqrt_of_sq_le (by rw [hT]; exact h z hz)
    have h3 : ‖(2 : ℝ) • v - z'‖ ≤ 1 := by
      have h4 : ‖(2 : ℝ) • v - z'‖ ^ 2 ≤ 1 := by rw [hE]; exact hzv
      nlinarith [norm_nonneg ((2 : ℝ) • v - z')]
    have h4 : ‖T ((2 : ℝ) • v - z')‖ ≤ ‖T‖ := (T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) h3)
    have h5 : (2 : ℝ) • T v = T z' + T ((2 : ℝ) • v - z') := by rw [← map_add, add_sub_cancel, map_smul]
    have h6 : 2 * ‖T v‖ = ‖(2 : ℝ) • T v‖ := by rw [norm_smul]; simp
    have h7 := norm_add_le (T z') (T ((2 : ℝ) • v - z'))
    rw [← h5, ← h6] at h7
    linarith
  have h2 : ‖T‖ ≤ √s := by linarith
  let c' : EuclideanSpace ℝ κ := WithLp.toLp 2 c
  have h3 : ‖T c'‖ ^ 2 ≤ s * ‖c'‖ ^ 2 := by
    calc ‖T c'‖ ^ 2 ≤ (√s * ‖c'‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((T.le_opNorm c').trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) 2
      _ = s * ‖c'‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hs]
  rw [hT, hE] at h3
  exact h3

/-! ### Exponential moments and tails -/

/-- A linear form in one row is a normal number. -/
theorem row_map (w : κ → ℝ) :
    (Measure.pi fun _ : κ => gaussianReal 0 1).map (fun y => ∑ r, w r * y r)
      = gaussianReal 0 (∑ r, w r ^ 2).toNNReal := by
  have mp := measurePreserving_eval (fun _ : Unit => Measure.pi fun _ : κ => gaussianReal 0 1) ()
  have hm : Measurable fun y : κ → ℝ => ∑ r, w r * y r := by fun_prop
  have g1 : HasGaussianLaw (fun γ => lin (fun _ : Unit => w) γ) (gaussCoord Unit κ) :=
    (hasGaussianLaw_lin (fun _ : Unit => fun _ : Unit => w)).eval ()
  have h := g1.map_eq_gaussianReal
  rw [integral_lin] at h
  have hv : Var[fun γ => lin (fun _ : Unit => w) γ; gaussCoord Unit κ] = ∑ r, w r ^ 2 := by
    have := variance_lin (fun _ : Unit => w)
    simp only [ip, univ_unique, sum_singleton, ← sq] at this
    exact this
  rw [hv] at h
  rw [← h, ← mp.map_eq, Measure.map_map hm mp.measurable]
  congr 1
  funext γ
  simp [lin]

/-- Exponential moment of the square of a linear form in one row. -/
theorem row_exp (z : κ → ℝ) (hz : ∑ r, z r ^ 2 ≤ 4) :
    ∫⁻ y, ENNReal.ofReal (Real.exp ((∑ r, z r * y r) ^ 2 / 16)) ∂(Measure.pi fun _ : κ => gaussianReal 0 1) ≤ 2 := by
  have hm : Measurable fun y : κ → ℝ => ∑ r, z r / 2 * y r := by fun_prop
  have hF : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (t ^ 2 / 4)) := by fun_prop
  have e : ∀ y : κ → ℝ, ENNReal.ofReal (Real.exp ((∑ r, z r * y r) ^ 2 / 16))
      = ENNReal.ofReal (Real.exp ((∑ r, z r / 2 * y r) ^ 2 / 4)) := by
    intro y
    have : ∑ r, z r / 2 * y r = (∑ r, z r * y r) / 2 := by
      rw [sum_div]; exact sum_congr rfl fun r _ => by ring
    rw [this]
    congr 2
    ring
  simp only [e]
  rw [← lintegral_map (f := fun t : ℝ => ENNReal.ofReal (Real.exp (t ^ 2 / 4))) hF hm, row_map]
  refine CVNet.nd_lintegral_exp_sq_gaussian _ ?_
  have h2 : ∑ r, (z r / 2) ^ 2 = (∑ r, z r ^ 2) / 4 := by
    rw [sum_div]; exact sum_congr rfl fun r _ => by ring
  rw [Real.coe_toNNReal _ (sum_nonneg fun _ _ => sq_nonneg _), h2]
  linarith

/-- Exponential moment of the sum of squares over the rows. -/
theorem block_exp (z : κ → ℝ) (hz : ∑ r, z r ^ 2 ≤ 4) :
    ∫⁻ γ, ENNReal.ofReal (Real.exp ((∑ i, (∑ r, z r * γ i r) ^ 2) / 16)) ∂gaussCoord ι κ ≤ 2 ^ Fintype.card ι := by
  have e : ∀ γ : ι → κ → ℝ, ENNReal.ofReal (Real.exp ((∑ i, (∑ r, z r * γ i r) ^ 2) / 16))
      = ∏ i, ENNReal.ofReal (Real.exp ((∑ r, z r * γ i r) ^ 2 / 16)) := by
    intro γ
    rw [sum_div, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  simp only [e]
  have hm : Measurable fun y : κ → ℝ => ENNReal.ofReal (Real.exp ((∑ r, z r * y r) ^ 2 / 16)) := by fun_prop
  have hind : iIndepFun (fun (i : ι) (γ : ι → κ → ℝ) =>
      ENNReal.ofReal (Real.exp ((∑ r, z r * γ i r) ^ 2 / 16))) (gaussCoord ι κ) := by
    unfold gaussCoord
    exact iIndepFun_pi (X := fun _ (y : κ → ℝ) => ENNReal.ofReal (Real.exp ((∑ r, z r * y r) ^ 2 / 16)))
      fun _ => hm.aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ _ hind fun i => hm.comp (measurable_pi_apply i)]
  calc _ ≤ ∏ _i : ι, (2 : ℝ≥0∞) := Finset.prod_le_prod fun i _ => by
        have h := (measurePreserving_eval (fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 1) i).lintegral_comp hm
        unfold gaussCoord
        rw [h]
        exact row_exp z hz
    _ = _ := by simp

/-- Tail of the sum of squares over the rows. -/
theorem block_tail (z : κ → ℝ) (hz : ∑ r, z r ^ 2 ≤ 4) (T : ℝ) :
    gaussCoord ι κ {γ | T < ∑ i, (∑ r, z r * γ i r) ^ 2}
      ≤ ENNReal.ofReal (2 ^ Fintype.card ι * Real.exp (-(T / 16))) := by
  have hm : Measurable fun γ : ι → κ → ℝ => ENNReal.ofReal (Real.exp ((∑ i, (∑ r, z r * γ i r) ^ 2) / 16)) := by fun_prop
  have h := (mul_meas_ge_le_lintegral (μ := gaussCoord ι κ) hm (ENNReal.ofReal (Real.exp (T / 16)))).trans (block_exp z hz)
  have h0 : ENNReal.ofReal (Real.exp (T / 16)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  have hsub : {γ : ι → κ → ℝ | T < ∑ i, (∑ r, z r * γ i r) ^ 2}
      ⊆ {γ | ENNReal.ofReal (Real.exp (T / 16)) ≤ ENNReal.ofReal (Real.exp ((∑ i, (∑ r, z r * γ i r) ^ 2) / 16))} := by
    intro γ hγ
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact div_le_div_of_nonneg_right (le_of_lt hγ) (by norm_num)
  refine (measure_mono hsub).trans ?_
  rw [mul_comm] at h
  refine ((ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)).2 h).trans (le_of_eq ?_)
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
    ENNReal.ofReal_mul (by positivity), mul_comm, ENNReal.ofReal_pow (by norm_num)]
  simp

/-- Tail of one entry. -/
theorem entry_tail (i : ι) (r : κ) (τ : ℝ) :
    gaussCoord ι κ {γ | τ < γ i r ^ 2} ≤ ENNReal.ofReal (2 * Real.exp (-(τ / 4))) := by
  have h1 := measurePreserving_eval (fun _ : ι => Measure.pi fun _ : κ => gaussianReal 0 1) i
  have h2 := measurePreserving_eval (fun _ : κ => gaussianReal 0 1) r
  have mp : MeasurePreserving (fun γ : ι → κ → ℝ => γ i r) (gaussCoord ι κ) (gaussianReal 0 1) := h2.comp h1
  have hF : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (t ^ 2 / 4)) := by fun_prop
  have hS : MeasurableSet {t : ℝ | τ < t ^ 2} := measurableSet_lt measurable_const (by fun_prop)
  have e : gaussCoord ι κ {γ | τ < γ i r ^ 2} = gaussianReal 0 1 {t : ℝ | τ < t ^ 2} := by
    rw [← mp.measure_preimage hS.nullMeasurableSet]; rfl
  rw [e]
  have h := (mul_meas_ge_le_lintegral (μ := gaussianReal 0 1) hF (ENNReal.ofReal (Real.exp (τ / 4)))).trans
    (CVNet.nd_lintegral_exp_sq_gaussian 1 (by simp))
  have h0 : ENNReal.ofReal (Real.exp (τ / 4)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  have hsub : {t : ℝ | τ < t ^ 2} ⊆ {t | ENNReal.ofReal (Real.exp (τ / 4)) ≤ ENNReal.ofReal (Real.exp (t ^ 2 / 4))} := by
    intro t ht
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact div_le_div_of_nonneg_right (le_of_lt ht) (by norm_num)
  refine (measure_mono hsub).trans ?_
  rw [mul_comm] at h
  refine ((ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)).2 h).trans (le_of_eq ?_)
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
    ENNReal.ofReal_mul (by positivity), mul_comm]
  simp

variable (ι κ) in
/-- **A block of independent standard normal numbers.** Outside a small measurable event all squares are at most `τ` and
the square of the operator norm is at most `T`. -/
theorem exists_bad (τ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ E : Set (ι → κ → ℝ), MeasurableSet E ∧
      gaussCoord ι κ E ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * Fintype.card κ * (2 * Real.exp (-(τ / 4)))
        + 5 ^ Fintype.card κ * (2 ^ Fintype.card ι * Real.exp (-(T / 16)))) ∧
      ∀ γ ∉ E, (∀ i r, γ i r ^ 2 ≤ τ) ∧ ∀ c : κ → ℝ, ∑ i, (∑ r, c r * γ i r) ^ 2 ≤ T * ∑ r, c r ^ 2 := by
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_net κ
  refine ⟨(⋃ q : ι × κ, {γ | τ < γ q.1 q.2 ^ 2}) ∪ ⋃ z ∈ S, {γ | T < ∑ i, (∑ r, z r * γ i r) ^ 2}, ?_, ?_, ?_⟩
  · refine (MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (by fun_prop)).union ?_
    exact S.measurableSet_biUnion fun z _ => measurableSet_lt measurable_const (by fun_prop)
  · refine (measure_union_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun q _ => entry_tail q.1 q.2 τ).trans (le_of_eq ?_))
      rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      simp
    · refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun z hz => block_tail z (hS2 z hz) T).trans ?_)
      rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (p := (5 : ℝ) ^ Fintype.card κ) (by positivity)]
      have hc : ((S.card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (5 ^ Fintype.card κ) := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]
        exact_mod_cast hS1
      gcongr
  · intro γ hγ
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hγ
    exact ⟨fun i r => hγ.1 (i, r), op_of_net hS3 γ hT fun z hz => hγ.2 z hz⟩

end Net
end BlindFit.BlkD
