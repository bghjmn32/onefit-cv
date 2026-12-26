import OneFit.FLogisticMany
/-! # The conditions of the spelled-out statements for logistic regression can be met

One constant feature and a label that is `true` with probability `9/10`. The four conditions of `logistic_regression_spelled` and
`logistic_regression_many_spelled` hold for this law, for every number of folds, every penalty and all large folds. The last statement contains no condition on the law or
on the learner any more. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace OneFit
namespace BlkF

/-- The logistic function. -/
noncomputable def sg (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

theorem sg_pos (t : ℝ) : 0 < sg t := by unfold sg; positivity

theorem sg_lt_one (t : ℝ) : sg t < 1 := by
  unfold sg; exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-t)])

theorem half_lt_sg {t : ℝ} (ht : 0 < t) : 1 / 2 < sg t := by
  have h : Real.exp (-t) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  unfold sg
  rw [one_div]
  exact inv_strictAnti₀ (by positivity) (by linarith)

theorem sg_le_half {t : ℝ} (ht : t ≤ 0) : sg t ≤ 1 / 2 := by
  have h : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
  unfold sg
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

theorem sg_mono {s t : ℝ} (h : s ≤ t) : sg s ≤ sg t := by
  unfold sg
  exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ -s)])

theorem sg_le {t : ℝ} (ht : 0 ≤ t) : sg t ≤ 1 / 2 + t / 2 := by
  rcases le_or_gt 1 t with h | h
  · linarith [sg_lt_one t]
  · have h1 := Real.add_one_le_exp (-t)
    unfold sg
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith

/-- The equation for a minimiser when all features are the same unit vector. -/
theorem stationary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v ξ : E} (hξ : ‖ξ‖ = 1) {y lam : ℝ}
    (h : ∀ w : E, Real.log (1 + Real.exp (inner ℝ ξ v)) - y * inner ℝ ξ v + lam / 2 * ‖v‖ ^ 2
      ≤ Real.log (1 + Real.exp (inner ℝ ξ w)) - y * inner ℝ ξ w + lam / 2 * ‖w‖ ^ 2) :
    sg (inner ℝ ξ v) + lam * inner ℝ ξ v = y := by
  set t : ℝ := inner ℝ ξ v with ht
  have hg : ∀ s : ℝ, Real.log (1 + Real.exp (t + 0)) - y * (t + 0) + lam / 2 * (‖v‖ ^ 2 + 2 * 0 * t + 0 ^ 2)
      ≤ Real.log (1 + Real.exp (t + s)) - y * (t + s) + lam / 2 * (‖v‖ ^ 2 + 2 * s * t + s ^ 2) := fun s => by
    have h1 := h (v + s • ξ)
    have e1 : inner ℝ ξ (v + s • ξ) = t + s := by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hξ]; ring
    have e2 : ‖v + s • ξ‖ ^ 2 = ‖v‖ ^ 2 + 2 * s * t + s ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, hξ, real_inner_comm, ← ht, mul_one, Real.norm_eq_abs, sq_abs]; ring
    rw [e1, e2] at h1
    simpa using h1
  have a1 : HasDerivAt (fun s : ℝ => t + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have a2 : HasDerivAt (fun s : ℝ => Real.log (1 + Real.exp (t + s))) (Real.exp (t + 0) * 1 / (1 + Real.exp (t + 0))) 0 :=
    (a1.exp.const_add 1).log (by positivity)
  have a4 : HasDerivAt (fun s : ℝ => ‖v‖ ^ 2 + 2 * s * t + s ^ 2) (2 * t) 0 := by
    have b1 : HasDerivAt (fun s : ℝ => 2 * s * t) (2 * 1 * t) 0 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const t
    have b2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * 0) 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact ((b1.const_add (‖v‖ ^ 2)).add b2).congr_deriv (by ring)
  have a5 := (a2.sub (a1.const_mul y)).add (a4.const_mul (lam / 2))
  have h0 := IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hg) a5
  have e : Real.exp (t + 0) * 1 / (1 + Real.exp (t + 0)) = sg t := by
    unfold sg
    rw [add_zero, mul_one, Real.exp_neg]
    have := Real.exp_pos t
    field_simp
    ring
  rw [e] at h0
  linarith

/-! ### The law -/

/-- The constant feature. -/
noncomputable def unitF : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

theorem norm_unitF : ‖unitF‖ = 1 := by simp [unitF]

/-- One constant feature and a label that is `true` with probability `9/10`. -/
noncomputable def coin : Measure (EuclideanSpace ℝ (Fin 1) × Bool) :=
  ENNReal.ofReal (9 / 10) • Measure.dirac (unitF, true) + ENNReal.ofReal (1 / 10) • Measure.dirac (unitF, false)

instance : IsProbabilityMeasure coin := ⟨by
  unfold coin
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

theorem integral_coin (f : EuclideanSpace ℝ (Fin 1) × Bool → ℝ) :
    ∫ z, f z ∂coin = 9 / 10 * f (unitF, true) + 1 / 10 * f (unitF, false) := by
  have hi : ∀ (c : ℝ) (a : EuclideanSpace ℝ (Fin 1) × Bool), Integrable f (ENNReal.ofReal c • Measure.dirac a) := fun c a =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold coin
  rw [integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]

theorem ae_coin {p : EuclideanSpace ℝ (Fin 1) × Bool → Prop} (h1 : p (unitF, true)) (h2 : p (unitF, false)) : ∀ᵐ z ∂coin, p z := by
  unfold coin
  rw [ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact h1) _, Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact h2) _⟩

/-- The label as a number. -/
noncomputable def lb (z : EuclideanSpace ℝ (Fin 1) × Bool) : ℝ := if z.2 then 1 else 0

theorem lb_mem (z : EuclideanSpace ℝ (Fin 1) × Bool) : 0 ≤ lb z ∧ lb z ≤ 1 ∧ lb z ^ 2 = lb z := by
  unfold lb; split_ifs <;> norm_num

theorem measurable_lb : Measurable lb := (measurable_of_finite fun y : Bool => if y then (1 : ℝ) else 0).comp measurable_snd

/-- Mean square error of the average label of a fold. -/
theorem integral_label_sq {K b : ℕ} (hb : 0 < b) (l : Fin K) :
    ∫ x, ((∑ i, lb (x (l, i))) / b - 9 / 10) ^ 2 ∂(Measure.pi fun _ : Fin K × Fin b => coin) = (9 / 100 / b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set X : Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool → ℝ := fun p z => if p.1 = l then lb z - 9 / 10 else 0 with hX
  have mX : ∀ p, Measurable (X p) := fun p => by
    by_cases h : p.1 = l
    · simpa only [hX, h, ite_true] using measurable_lb.sub_const _
    · simpa only [hX, h, ite_false] using measurable_const
  have bX : ∀ p z, ‖X p z‖ ≤ 1 := fun p z => by
    have h1 := lb_mem z
    by_cases h : p.1 = l
    · simp only [hX, h, ite_true, Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · simp only [hX, h, ite_false, norm_zero, zero_le_one]
  have hL : ∀ p, MemLp (X p) 2 coin := fun p => MemLp.of_bound (mX p).aestronglyMeasurable 1 (Filter.Eventually.of_forall (bX p))
  have m0 : ∀ p, ∫ z, X p z ∂coin = 0 := fun p => by
    rw [integral_coin]
    by_cases h : p.1 = l
    · simp only [hX, h, ite_true, lb]; norm_num
    · simp only [hX, h, ite_false]; norm_num
  have v0 : ∀ p, variance (X p) coin = if p.1 = l then 9 / 100 else 0 := fun p => by
    rw [variance_eq_integral (mX p).aemeasurable, m0 p, integral_coin]
    by_cases h : p.1 = l
    · simp only [hX, h, ite_true, lb]; norm_num
    · simp only [hX, h, ite_false]; norm_num
  have h := variance_sum_pi (μ := fun _ : Fin K × Fin b => coin) (X := X) hL
  have bp : ∀ p, CVNet.BM fun x : Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool => X p (x p) := fun p =>
    CVNet.BM.comp (⟨mX p, 1, fun z => bX p z⟩ : CVNet.BM (X p)) (measurable_pi_apply p)
  have bS : CVNet.BM fun x : Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool => ∑ p, X p (x p) := CVNet.BM.sum _ fun p _ => bp p
  have im : ∫ x, ∑ p, X p (x p) ∂(Measure.pi fun _ : Fin K × Fin b => coin) = 0 := by
    rw [integral_finsetSum _ fun p _ => (bp p).integrable]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h1 := integral_comp_eval (μ := fun _ : Fin K × Fin b => coin) (i := p) (f := X p) (mX p).aestronglyMeasurable
    rw [h1, m0]
  have e0 : (∑ p, fun x : Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool => X p (x p)) = fun x => ∑ p, X p (x p) := by ext x; simp
  have c : ∑ p : Fin K × Fin b, (if p.1 = l then (9 / 100 : ℝ) else 0) = b * (9 / 100) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
    · simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · intro l' _ hl; simp only [hl, ite_false, Finset.sum_const_zero]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [e0, variance_eq_integral bS.1.aemeasurable, im] at h
  simp only [sub_zero, v0] at h
  rw [c] at h
  have e1 : ∀ x : Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool,
      ((∑ i, lb (x (l, i))) / b - 9 / 10) ^ 2 = (∑ p, X p (x p)) ^ 2 * (1 / (b : ℝ) ^ 2) := fun x => by
    have e2 : ∑ p, X p (x p) = ∑ i, (lb (x (l, i)) - 9 / 10) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
      · simp only [hX, ite_true]
      · intro l' _ hl; simp only [hX, hl, ite_false, Finset.sum_const_zero]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [e2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp only [e1]
  rw [integral_mul_const, h]
  field_simp

/-! ### The score -/

/-- One model whose training labels have average `y`, evaluated on labels with average `Y`: both averages near `9/10` give a score below `1/4`. -/
theorem score_good {lam t y Y : ℝ} (hlam : 0 < lam) (h : sg t + lam * t = y) (y1 : 17 / 20 ≤ y) (y2 : y ≤ 19 / 20) (Y1 : 17 / 20 ≤ Y) :
    sg t ^ 2 - 2 * sg t * Y + Y ≤ 1 / 4 - (sg (7 / 20 / (1 / 2 + lam)) - 1 / 2) / 4 := by
  have t0 : 0 < t := by
    by_contra h0
    have h1 := sg_le_half (not_lt.mp h0)
    have h2 := mul_nonpos_of_nonneg_of_nonpos hlam.le (not_lt.mp h0)
    linarith
  have h1 := sg_le t0.le
  have h2 : 7 / 20 / (1 / 2 + lam) ≤ t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h3 := sg_mono h2
  have h4 := half_lt_sg (by positivity : 0 < 7 / 20 / (1 / 2 + lam))
  have h5 : sg t ≤ 19 / 20 := by nlinarith [mul_pos hlam t0]
  generalize sg (7 / 20 / (1 / 2 + lam)) = f₀ at h3 h4 ⊢
  generalize sg t = f at h3 h5 ⊢
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * f - 1) (by linarith : 0 ≤ Y - 17 / 20), mul_nonneg (by linarith : 0 ≤ f - 1 / 2) (by linarith : 0 ≤ 19 / 20 - f)]

/-- The score is at most one. -/
theorem score_le_one {f Y : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1) (Y0 : 0 ≤ Y) (Y1 : Y ≤ 1) : f ^ 2 - 2 * f * Y + Y ≤ 1 := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - Y) (by nlinarith : 0 ≤ 1 - f ^ 2), mul_nonneg Y0 (by nlinarith : 0 ≤ 1 - (1 - f) ^ 2)]

/-- **The cross-validated score for one sample.** -/
theorem score_bound {K b : ℕ} (hK : 2 ≤ K) (hb : 0 < b) {lam : ℝ} (hlam : 0 < lam) {x : Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool}
    (hx : ∀ p, (x p).1 = unitF) {θ : Fin K → EuclideanSpace ℝ (Fin 1)}
    (hθ : ∀ k w, (∑ p ∈ univ.filter (fun p : Fin K × Fin b => p.1 ≠ k),
        (Real.log (1 + Real.exp (inner ℝ (x p).1 (θ k))) - lb (x p) * inner ℝ (x p).1 (θ k))) / (((K : ℝ) - 1) * b) + lam / 2 * ‖θ k‖ ^ 2
      ≤ (∑ p ∈ univ.filter (fun p : Fin K × Fin b => p.1 ≠ k),
        (Real.log (1 + Real.exp (inner ℝ (x p).1 w)) - lb (x p) * inner ℝ (x p).1 w)) / (((K : ℝ) - 1) * b) + lam / 2 * ‖w‖ ^ 2) :
    (∑ p : Fin K × Fin b, (sg (inner ℝ (x p).1 (θ p.1)) - lb (x p)) ^ 2) / ((K : ℝ) * b)
      ≤ 1 / 4 - (sg (7 / 20 / (1 / 2 + lam)) - 1 / 2) / 4 + 400 * ∑ l, ((∑ i, lb (x (l, i))) / b - 9 / 10) ^ 2 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hm : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  set Y : Fin K → ℝ := fun l => (∑ i, lb (x (l, i))) / b with hY
  have sY : ∀ l, ∑ i, lb (x (l, i)) = b * Y l := fun l => by simp only [hY]; field_simp
  have Y0 : ∀ l, 0 ≤ Y l := fun l => div_nonneg (Finset.sum_nonneg fun i _ => (lb_mem _).1) hb'.le
  have Y1 : ∀ l, Y l ≤ 1 := fun l => by
    rw [div_le_one hb']
    refine (Finset.sum_le_sum fun i _ => (lb_mem (x (l, i))).2.1).trans (le_of_eq ?_)
    simp
  -- the score of fold `k`
  have a1 : ∀ k, ∑ i : Fin b, (sg (inner ℝ unitF (θ k)) - lb (x (k, i))) ^ 2
      = b * (sg (inner ℝ unitF (θ k)) ^ 2 - 2 * sg (inner ℝ unitF (θ k)) * Y k + Y k) := fun k => by
    have e : ∀ i, (sg (inner ℝ unitF (θ k)) - lb (x (k, i))) ^ 2
        = sg (inner ℝ unitF (θ k)) ^ 2 + (1 - 2 * sg (inner ℝ unitF (θ k))) * lb (x (k, i)) := fun i => by
      have := (lb_mem (x (k, i))).2.2
      linear_combination this
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sY, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have a2 : ∑ p : Fin K × Fin b, (sg (inner ℝ (x p).1 (θ p.1)) - lb (x p)) ^ 2
      = ∑ k, b * (sg (inner ℝ unitF (θ k)) ^ 2 - 2 * sg (inner ℝ unitF (θ k)) * Y k + Y k) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← a1 k]
    exact Finset.sum_congr rfl fun i _ => by rw [hx]
  -- the equation for the model of fold `k`
  have a3 : ∀ k (g : Fin K → ℝ), ∑ l, (if l ≠ k then g l else 0) = ∑ l ∈ univ.erase k, g l := fun k g => by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext l; simp [Finset.mem_erase]) fun _ _ => rfl
  have a4 : ∀ k w, (∑ p ∈ univ.filter (fun p : Fin K × Fin b => p.1 ≠ k),
      (Real.log (1 + Real.exp (inner ℝ (x p).1 w)) - lb (x p) * inner ℝ (x p).1 w)) / (((K : ℝ) - 1) * b)
        = Real.log (1 + Real.exp (inner ℝ unitF w)) - (∑ l ∈ univ.erase k, Y l) / ((K : ℝ) - 1) * inner ℝ unitF w := fun k w => by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have e : ∀ l, ∑ i : Fin b, (if (l, i).1 ≠ k then (Real.log (1 + Real.exp (inner ℝ (x (l, i)).1 w)) - lb (x (l, i)) * inner ℝ (x (l, i)).1 w) else 0)
        = if l ≠ k then b * (Real.log (1 + Real.exp (inner ℝ unitF w)) - Y l * inner ℝ unitF w) else 0 := fun l => by
      by_cases h : l ≠ k
      · simp only [hx, h, ne_eq, not_false_eq_true, ite_true]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sY, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      · simp only [h, ite_false, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun l _ => e l, a3, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    field_simp
  have a5 : ∀ k, sg (inner ℝ unitF (θ k)) + lam * inner ℝ unitF (θ k) = (∑ l ∈ univ.erase k, Y l) / ((K : ℝ) - 1) := fun k =>
    stationary norm_unitF fun w => by
      have h := hθ k w
      rwa [a4, a4] at h
  -- the two cases
  have a6 : ∀ k, sg (inner ℝ unitF (θ k)) ^ 2 - 2 * sg (inner ℝ unitF (θ k)) * Y k + Y k
      ≤ 1 / 4 - (sg (7 / 20 / (1 / 2 + lam)) - 1 / 2) / 4 + 400 * ∑ l, (Y l - 9 / 10) ^ 2 := by
    intro k
    by_cases h : ∀ l, |Y l - 9 / 10| ≤ 1 / 20
    · have h1 : ∀ l, 17 / 20 ≤ Y l ∧ Y l ≤ 19 / 20 := fun l => by have := abs_le.mp (h l); constructor <;> linarith
      have c1 : ((univ.erase k).card : ℝ) = (K : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      have h2 : 17 / 20 ≤ (∑ l ∈ univ.erase k, Y l) / ((K : ℝ) - 1) := by
        rw [le_div_iff₀ hm, ← c1, mul_comm, ← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun l _ => (h1 l).1
      have h3 : (∑ l ∈ univ.erase k, Y l) / ((K : ℝ) - 1) ≤ 19 / 20 := by
        rw [div_le_iff₀ hm, ← c1, mul_comm, ← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun l _ => (h1 l).2
      have h4 := score_good hlam (a5 k) h2 h3 (h1 k).1
      have h5 : 0 ≤ ∑ l, (Y l - 9 / 10) ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
      linarith
    · simp only [not_forall, not_le] at h
      obtain ⟨l, hl⟩ := h
      have h1 := score_le_one (sg_pos (inner ℝ unitF (θ k))).le (sg_lt_one (inner ℝ unitF (θ k))).le (Y0 k) (Y1 k)
      have h2 : (1 / 20 : ℝ) ^ 2 ≤ (Y l - 9 / 10) ^ 2 := by
        rw [← sq_abs (Y l - 9 / 10)]; exact pow_le_pow_left₀ (by norm_num) hl.le 2
      have h3 : (Y l - 9 / 10) ^ 2 ≤ ∑ l, (Y l - 9 / 10) ^ 2 :=
        Finset.single_le_sum (f := fun l => (Y l - 9 / 10) ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ l)
      have h4 := sg_lt_one (7 / 20 / (1 / 2 + lam))
      norm_num at h2
      linarith
  rw [a2, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (a6 k) hb'.le).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end BlkF

open BlkF

/-- **The four conditions can be met.** For every number of folds `K ≥ 2` and every penalty `lam > 0` there are a law `P` of (feature, label), a
number `μ > 0` and a fold size `b₁` such that for all folds with at least `b₁` points the four conditions of `logistic_regression_spelled` hold
with `d = 1`, `C₀ = 1`, `C₁ = 2` and `γ = 9 / 100`, for every choice `θ` of the minimisers. -/
theorem logistic_conditions_instance {K : ℕ} (hK : 2 ≤ K) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1) × Bool)) (μ : ℝ) (b₁ : ℕ), IsProbabilityMeasure P ∧ 0 < μ ∧
      -- Condition 2
      (∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ ≤ 1 → ∫⁻ z, ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / 2 ^ 2)) ∂P ≤ 2) ∧
      -- Condition 3
      (∃ π : EuclideanSpace ℝ (Fin 1) → ℝ, Measurable π ∧ (∀ ξ, 0 ≤ π ξ) ∧ (∀ ξ, π ξ ≤ 1) ∧
        (∀ g : EuclideanSpace ℝ (Fin 1) → ℝ, (Measurable g ∧ ∃ M, ∀ ξ, |g ξ| ≤ M) →
          ∫ z, g z.1 * (if z.2 then 1 else 0) ∂P = ∫ z, g z.1 * π z.1 ∂P) ∧ ∀ᵐ z ∂P, 9 / 100 ≤ π z.1 * (1 - π z.1)) ∧
      ∀ (b : ℕ) (n : ℝ), b₁ ≤ b → n = (K : ℝ) * b →
        -- Condition 1
        ((1 : ℕ) : ℝ) ≤ 1 * √n ∧
        -- Condition 4, for the exact fits `θ`
        ∀ (PX : Measure (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool)), (PX = Measure.pi fun _ => P) →
        ∀ (J : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) → Fin K → Finset (Fin K × Fin b) → EuclideanSpace ℝ (Fin 1) → ℝ)
          (θ : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) → Fin K → Finset (Fin K × Fin b) → EuclideanSpace ℝ (Fin 1)),
          (∀ x k B v, J x k B v = (∑ p ∈ univ.filter (fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B),
            (Real.log (1 + Real.exp (inner ℝ (x p).1 v)) - (if (x p).2 then 1 else 0) * inner ℝ (x p).1 v)) / (((K : ℝ) - 1) * b)
              + lam / 2 * ‖v‖ ^ 2) →
          (∀ x k B v, J x k B (θ x k B) ≤ J x k B v) →
        ∀ (S : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) × Bool → ℝ)
          (e : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) → Fin K × Fin b → ℝ),
          (∀ v z, S v z = ((1 + Real.exp (-inner ℝ z.1 v))⁻¹ - (if z.2 then 1 else 0)) ^ 2) →
          (∀ x p, e x p = S (θ x p.1 ∅) (x p)) →
          ∫ x, (∑ p, e x p) / n ∂PX ≤ 1 / 4 - μ := by
  set δ : ℝ := sg (7 / 20 / (1 / 2 + lam)) - 1 / 2 with hδ
  have hδ0 : 0 < δ := by have := half_lt_sg (by positivity : 0 < 7 / 20 / (1 / 2 + lam)); linarith
  have hδ1 : δ < 1 / 2 := by have := sg_lt_one (7 / 20 / (1 / 2 + lam)); linarith
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨coin, δ / 8, ⌈288 * K / δ⌉₊, inferInstance, by positivity, fun u hu => ?_, ⟨fun _ => 9 / 10, measurable_const, fun _ => by norm_num,
    fun _ => by norm_num, fun g _ => ?_, Filter.Eventually.of_forall fun _ => by norm_num⟩, ?_⟩
  · have h1 : ∀ᵐ z ∂coin, ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / 2 ^ 2)) ≤ 2 := by
      have h2 : (inner ℝ unitF u : ℝ) ^ 2 ≤ 1 := by
        have h3 := abs_real_inner_le_norm unitF u
        rw [norm_unitF, one_mul] at h3
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (h3.trans hu)
      have h4 : Real.exp ((inner ℝ unitF u : ℝ) ^ 2 / 2 ^ 2) ≤ 2 := by
        have h5 : (inner ℝ unitF u : ℝ) ^ 2 / 2 ^ 2 ≤ Real.log 2 := by
          have := Real.log_two_gt_d9
          rw [div_le_iff₀ (by norm_num)]; linarith
        exact (Real.exp_le_exp.mpr h5).trans (le_of_eq (Real.exp_log (by norm_num)))
      have h6 : ENNReal.ofReal (Real.exp ((inner ℝ unitF u : ℝ) ^ 2 / 2 ^ 2)) ≤ 2 := by
        exact (ENNReal.ofReal_le_ofReal h4).trans (le_of_eq (by simp))
      exact ae_coin h6 h6
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  · rw [integral_coin, integral_coin]; simp; ring
  · intro b n hb hn
    have h288 : 288 * K / δ ≤ (b : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hb)
    have hb0 : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) h288
    have hbn : 0 < b := by exact_mod_cast hb0
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hbn
    subst hn
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_one, one_mul]
      exact Real.one_le_sqrt.mpr (by nlinarith)
    · intro PX hPX J θ hJ hθ S e hS he
      subst hPX
      have ax : ∀ᵐ x ∂(Measure.pi fun _ : Fin K × Fin b => coin), ∀ p, (x p).1 = unitF := by
        rw [ae_all_iff]
        intro p
        exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin K × Fin b => coin) (i := p)).eventually
          (ae_coin (p := fun z => z.1 = unitF) rfl rfl)
      have bY : ∀ l : Fin K, CVNet.BM fun x : Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool => ((∑ i, lb (x (l, i))) / b - 9 / 10) ^ 2 := fun l =>
        (((CVNet.BM.sum _ fun i _ => CVNet.BM.comp (⟨measurable_lb, 1, fun z => abs_le.2 ⟨by linarith [(lb_mem z).1], (lb_mem z).2.1⟩⟩ : CVNet.BM lb)
          (measurable_pi_apply (l, i))).div_const _).sub (CVNet.BM.const _)).pow 2
      have bR := (CVNet.BM.const (X := Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) (1 / 4 - δ / 4)).add
        ((CVNet.BM.sum univ fun l _ => bY l).const_mul 400)
      have h1 : ∫ x, (∑ p, e x p) / ((K : ℝ) * b) ∂(Measure.pi fun _ : Fin K × Fin b => coin)
          ≤ ∫ x, (1 / 4 - δ / 4 + 400 * ∑ l : Fin K, ((∑ i : Fin b, lb (x (l, i))) / b - 9 / 10) ^ 2) ∂(Measure.pi fun _ : Fin K × Fin b => coin) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_) bR.integrable (ax.mono fun x hx => ?_)
        · exact div_nonneg (Finset.sum_nonneg fun p _ => by rw [he, hS]; exact sq_nonneg _) (by positivity)
        · have h2 := score_bound hK hbn hlam hx (θ := fun k => θ x k ∅) fun k w => by
            have h3 := hθ x k ∅ w
            rw [hJ, hJ] at h3
            simp only [Finset.notMem_empty, not_false_eq_true, and_true] at h3
            exact h3
          show (∑ p, e x p) / ((K : ℝ) * b) ≤ _
          simp only [he, hS]
          exact h2
      refine h1.trans ?_
      rw [integral_add (CVNet.BM.const _).integrable ((CVNet.BM.sum univ fun l _ => bY l).const_mul 400).integrable, integral_const_mul,
        integral_finsetSum _ fun l _ => (bY l).integrable]
      simp only [integral_label_sq hbn, integral_const, probReal_univ, smul_eq_mul, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h5 : 400 * ((K : ℝ) * (9 / 100 / b)) ≤ δ / 8 := by
        rw [div_le_iff₀ hδ0] at h288
        have e : 400 * ((K : ℝ) * (9 / 100 / b)) = 36 * K / b := by ring
        rw [e, div_le_iff₀ hb0]
        linarith
      linarith

/-- **An instance without any condition left.** For every number of folds `K ≥ 2` and every penalty `lam > 0` there is a law of (feature, label)
for which the conclusions of `logistic_regression_many_spelled` hold for exact ridge logistic regression: the relative error of the usual
variance estimate is read from `m + 1` fits, and the interval from `K + m` fits has the stated coverage. -/
theorem logistic_regression_many_instance (K : ℕ) (hK : 2 ≤ K) (lam : ℝ) (hlam : 0 < lam) :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1) × Bool)) (_ : IsProbabilityMeasure P) (C : ℝ) (b₀ : ℕ), ∀ (b : ℕ) (n : ℝ), b₀ ≤ b → n = (K : ℝ) * b →
    ∀ (PX : Measure (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool)), (PX = Measure.pi fun _ => P) →
    -- **Training.** `J x k B` is the penalised logistic loss on the data outside fold `k` without the points `B`, and `θ x k B` is its minimiser
    ∀ (J : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) → Fin K → Finset (Fin K × Fin b) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θ : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) → Fin K → Finset (Fin K × Fin b) → EuclideanSpace ℝ (Fin 1)),
      (∀ x k B v, J x k B v = (∑ p ∈ univ.filter (fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B),
        (Real.log (1 + Real.exp (inner ℝ (x p).1 v)) - (if (x p).2 then 1 else 0) * inner ℝ (x p).1 v)) / (((K : ℝ) - 1) * b)
          + lam / 2 * ‖v‖ ^ 2) →
      (∀ x k B v, J x k B (θ x k B) ≤ J x k B v) →
    -- **Evaluation.** `S v z` is the Brier score of the parameter `v` at the sample `z`: the squared difference of the predicted probability and
    -- the label. `e x p` is the held-out score of the point `p`, and `R x k` is the risk of the model of fold `k` at a new sample
    ∀ (S : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) × Bool → ℝ)
      (e : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) → Fin K × Fin b → ℝ)
      (R : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) → Fin K → ℝ),
      (∀ v z, S v z = ((1 + Real.exp (-inner ℝ z.1 v))⁻¹ - (if z.2 then 1 else 0)) ^ 2) →
      (∀ x p, e x p = S (θ x p.1 ∅) (x p)) → (∀ x k, R x k = ∫ z, S (θ x k ∅) z ∂P) →
    -- **`m` fits after a look.** `y = (x, u)` consists of the data and of `m` rows of independent uniform numbers, one number for each point of
    -- fold `k`
    ∀ k q : Fin K, k ≠ q → ∀ (h m : ℕ), n ^ (3 / 4 : ℝ) ≤ h → (h : ℝ) ≤ 2 * n ^ (3 / 4 : ℝ) → n ^ (1 / 4 : ℝ) ≤ m →
      ∀ (ν : Measure ((Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) × (Fin m → Fin b → ℝ)))
      (p : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) → Fin b → ℝ)
      (D : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) × (Fin m → Fin b → ℝ) → Fin m → Finset (Fin b))
      (v : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) × (Fin m → Fin b → ℝ) → Fin m → EuclideanSpace ℝ (Fin 1))
      (Ch : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) × (Fin m → Fin b → ℝ) → Fin m → ℝ)
      (V : (Fin K × Fin b → EuclideanSpace ℝ (Fin 1) × Bool) → Fin K → ℝ),
      (ν = PX.prod (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the look: in round `r` the point `i` of fold `k` enters the group `D y r` with a probability that grows linearly with its held-out score
      (∀ x i, p x i = h * (2 + e x (k, i)) / (3 * b)) → (∀ y r, D y r = univ.filter fun i => y.2 r i ≤ p y.1 i) →
      -- the fit of round `r`: the training set of fold `q` without the group `D y r`
      (∀ y r, v y r = θ y.1 q ({k} ×ˢ D y r)) →
      -- the reading of round `r`: the score of the new model on fold `q` against its score on the group, weighted by the inverse probabilities and
      -- corrected with the old scores of fold `k`
      (∀ y r, Ch y r = 3 * ((K : ℝ) - 1) * b / h * ((∑ i, e y.1 (k, i)) / b
        + (∑ i ∈ D y r, (S (v y r) (y.1 (k, i)) - e y.1 (k, i)) / p y.1 i) / b - (∑ j, S (v y r) (y.1 (q, j))) / b)) →
      -- `V x l` is the sample variance of the held-out scores of fold `l`
      (∀ x l, V x l = (∑ i, (e x (l, i) - (∑ j, e x (l, j)) / b) ^ 2) / ((b : ℝ) - 1)) →
      -- **`m + 1` fits in total.** `W` is the average variance of the score of a model at a new sample; the usual variance estimate, the average of
      -- the numbers `V x l`, estimates `W`. `T` is the variance of the cross-validation error, scaled by `n`. The relative error `(T - W) / W` of the
      -- usual estimate is read from the model of fold `k` and the `m` models `v y r`; no other model is used
      (∀ W T : ℝ, W = (∑ l, ∫ x, ∫ z, (S (θ x l ∅) z - R x l) ^ 2 ∂P ∂PX) / K →
        T = n * ∫ x, ((∑ p, e x p) / n - (∑ l, R x l) / K) ^ 2 ∂PX → ∀ t : ℝ, 0 < t →
          ν.real {y | t < |(∑ r, Ch y r) / m / V y.1 k - (T - W) / W|}
            ≤ C * Real.log (Real.exp 1 * n) ^ (3 / 2 : ℝ) / n ^ (1 / 4 : ℝ) * (1 + 1 / t)) ∧
    -- **`K` fits and `m` more.** `z` is the quantile of the normal law for the level `1 - α`
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      -- the interval for the average risk of the `K` models of the complete run; its variance is the average of the sample variances plus the average of
      -- the `m` readings
      |ν.real {y | |(∑ p, e y.1 p) / n - (∑ l, R y.1 l) / K| ≤ z * √(((∑ l, V y.1 l) / K + (∑ r, Ch y r) / m) / n)} - (1 - α)|
        ≤ C * Real.log (Real.exp 1 * n) ^ 2 / n ^ (1 / 8 : ℝ) := by
  obtain ⟨P, μ, b₁, iP, hμ, c2, c3, c4⟩ := logistic_conditions_instance hK hlam
  obtain ⟨C, b₀, H⟩ := logistic_regression_many_spelled K hK 1 2 (9 / 100) μ lam (by norm_num) (by norm_num) (by norm_num) hμ hlam
  refine ⟨P, iP, C, max b₀ b₁, ?_⟩
  intro b n hb hn PX hPX J θ hJ hθ S e R hS he hR
  obtain ⟨c1, c4⟩ := c4 b n ((le_max_right _ _).trans hb) hn
  exact H b 1 n ((le_max_left _ _).trans hb) hn P PX hPX c1 c2 c3 J θ hJ hθ S e R hS he hR (c4 PX hPX J θ hJ hθ S e hS he)

end OneFit
