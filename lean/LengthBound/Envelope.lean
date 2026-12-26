import LengthBound.Reduction
/-! # A quartic below the envelope

With `u = √(2 y)`, the least value over `v ≥ 0` of `v + exp y * ∫_v^∞ exp (-x² / 2) dx` is `u + exp y * ∫_u^∞ exp (-x² / 2) dx` for
`y ≥ 0`, and it is attained at `v = 0` for `y ≤ 0`. The quartic `quart` stays below it (`quart_le`). The difference, times `exp (-y)`,
has a derivative whose sign is that of an explicit polynomial with the zeros `7/4`, `2`, `9/4`, `7/2`, so only its values at `u = 7/4` and
`u = 9/4` have to be bounded. Both follow from the Taylor polynomial of the exponential function of degree 12. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open PriceOfTable (Phi Phi_zero)

namespace LengthBound

/-! ### Sign of the derivative -/

lemma le_of_deriv_nonneg {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → 0 ≤ f' x) : f a ≤ f b :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x).deriv]; have := interior_subset hx; exact h x this.1 this.2)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

lemma le_of_deriv_nonpos {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → f' x ≤ 0) : f b ≤ f a :=
  neg_le_neg_iff.1 (le_of_deriv_nonneg (fun x => (hd x).neg) hab fun x h1 h2 => neg_nonneg.2 (h x h1 h2))

/-! ### The tail as an integral of `exp (-x² / 2)` -/

/-- `√(π / 2)` times the two-sided normal tail, that is `∫_u^∞ exp (-x² / 2) dx`. -/
noncomputable def bell (u : ℝ) : ℝ := √(π / 2) * tail u

lemma bell_nonneg (u : ℝ) : 0 ≤ bell u := mul_nonneg (sqrt_nonneg _) (tail_nonneg u)

lemma bell_zero : bell 0 = √(π / 2) := by unfold bell; rw [tail_zero, mul_one]

lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (gaussianPDFReal 0 1 x) x := by
  have hi : Integrable (gaussianPDFReal 0 1) := integrable_gaussianPDFReal 0 1
  have h : ∀ y, Phi y = ∫ t in Iic y, gaussianPDFReal 0 1 t := fun y => by
    unfold Phi
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun t => gaussianPDFReal_nonneg 0 1 t)]
  have e : ∀ y, Phi y = Phi 0 + ∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t := fun y => by
    rw [h y, h 0, ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]; ring
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  exact ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (Phi 0)).congr_of_eventuallyEq (Eventually.of_forall e)

lemma hasDerivAt_bell (u : ℝ) : HasDerivAt bell (-exp (-(u ^ 2 / 2))) u := by
  have h := (((hasDerivAt_Phi u).const_sub 1).const_mul 2).const_mul (√(π / 2))
  refine h.congr_deriv ?_
  have h1 : √(2 * π) = 2 * √(π / 2) := by
    rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  have h2 : √(π / 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [h1, show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring]
  field_simp

/-- The tail is convex on the half line: it lies above its tangents. -/
lemma tangent_le_bell {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : bell u - exp (-(u ^ 2 / 2)) * (v - u) ≤ bell v := by
  have hd : ∀ x, HasDerivAt (fun x => bell x + exp (-(u ^ 2 / 2)) * x) (-exp (-(x ^ 2 / 2)) + exp (-(u ^ 2 / 2)) * 1) x := fun x =>
    (hasDerivAt_bell x).add ((hasDerivAt_id x).const_mul _)
  have key : bell u + exp (-(u ^ 2 / 2)) * u ≤ bell v + exp (-(u ^ 2 / 2)) * v := by
    rcases le_total u v with h | h
    · refine le_of_deriv_nonneg hd h fun x h1 _ => ?_
      have : exp (-(x ^ 2 / 2)) ≤ exp (-(u ^ 2 / 2)) := exp_le_exp.2 (by nlinarith)
      linarith
    · refine le_of_deriv_nonpos hd h fun x h1 h2 => ?_
      have : exp (-(u ^ 2 / 2)) ≤ exp (-(x ^ 2 / 2)) := exp_le_exp.2 (by nlinarith)
      linarith
  linarith

/-! ### Taylor polynomials -/

/-- The partial sums of `exp (-v)` are alternately above and below. -/
lemma taylor_exp_neg (n : ℕ) : ∀ v : ℝ, 0 ≤ v →
    0 ≤ (-1) ^ n * (∑ k ∈ Finset.range (n + 1), (-v) ^ k / (k.factorial : ℝ) - exp (-v)) := by
  induction n with
  | zero => intro v hv; simpa using hv
  | succ n ih =>
    intro v hv
    have hs : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range (n + 1 + 1), (-x) ^ k / (k.factorial : ℝ))
        (-∑ k ∈ Finset.range (n + 1), (-x) ^ k / (k.factorial : ℝ)) x := fun x => by
      have e : (fun x : ℝ => ∑ k ∈ Finset.range (n + 1 + 1), (-x) ^ k / (k.factorial : ℝ))
          = fun x => ∑ k ∈ Finset.range (n + 1), (-x) ^ (k + 1) / ((k + 1).factorial : ℝ) + (-x) ^ 0 / (Nat.factorial 0 : ℝ) :=
        funext fun x => Finset.sum_range_succ' _ _
      rw [e, ← Finset.sum_neg_distrib]
      refine ((HasDerivAt.fun_sum fun k _ => ?_).add_const _)
      refine (((hasDerivAt_neg x).pow (k + 1)).div_const _).congr_deriv ?_
      have : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by rw [Nat.factorial_succ]; push_cast; ring
      rw [this]
      have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
      have h2 : (k + 1 : ℝ) ≠ 0 := by positivity
      push_cast [Nat.add_sub_cancel]
      field_simp
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (-1) ^ (n + 1) * (∑ k ∈ Finset.range (n + 1 + 1), (-x) ^ k / (k.factorial : ℝ) - exp (-x)))
        ((-1) ^ n * (∑ k ∈ Finset.range (n + 1), (-x) ^ k / (k.factorial : ℝ) - exp (-x))) x := fun x => by
      refine (((hs x).sub (hasDerivAt_neg x).exp).const_mul _).congr_deriv ?_
      ring
    have h := le_of_deriv_nonneg hd hv fun x h1 _ => ih x h1
    refine le_trans (le_of_eq ?_) h
    simp [Finset.sum_range_succ']

lemma exp_neg_le {v : ℝ} (hv : 0 ≤ v) : exp (-v) ≤ ∑ k ∈ Finset.range 13, (-v) ^ k / (k.factorial : ℝ) := by
  have h := taylor_exp_neg 12 v hv
  norm_num at h ⊢
  linarith

/-- Lower bound for the tail, by integrating the Taylor polynomial of degree 12. -/
lemma bell_ge {u : ℝ} (hu : 0 ≤ u) : √(π / 2)
    - ∑ k ∈ Finset.range 13, (-1) ^ k * u ^ (2 * k + 1) / (2 ^ k * (k.factorial : ℝ) * (2 * k + 1)) ≤ bell u := by
  have hs : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range 13, (-1) ^ k * x ^ (2 * k + 1) / (2 ^ k * (k.factorial : ℝ) * (2 * k + 1)))
      (∑ k ∈ Finset.range 13, (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ)) x := fun x => by
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine (((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1) ^ k)).div_const _).congr_deriv ?_
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    have h3 : (-(x ^ 2 / 2)) ^ k = (-1) ^ k * x ^ (2 * k) / 2 ^ k := by rw [neg_pow, div_pow, ← pow_mul, mul_div_assoc]
    rw [h3]
    push_cast [Nat.add_sub_cancel]
    field_simp
  have h := le_of_deriv_nonneg (fun x => (hasDerivAt_bell x).add (hs x)) hu fun x _ _ => by
    linarith [exp_neg_le (v := x ^ 2 / 2) (by positivity)]
  simp only [Pi.add_apply] at h
  rw [bell_zero] at h
  have h0 : ∑ k ∈ Finset.range 13, (-1 : ℝ) ^ k * 0 ^ (2 * k + 1) / (2 ^ k * (k.factorial : ℝ) * (2 * k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ => by simp
  rw [h0] at h
  linarith

/-! ### The quartic -/

/-- The quartic, in the variable `y = u² / 2`. -/
noncomputable def quart (y : ℝ) : ℝ := 15073283 / 13277187 + 15073283 / 13277187 * y - 29175896 / 66385935 * y ^ 2
  + 756736 / 6035085 * y ^ 3 - 106496 / 7376215 * y ^ 4

lemma hasDerivAt_quartic (a b c d e y : ℝ) : HasDerivAt (fun y => a + b * y - c * y ^ 2 + d * y ^ 3 - e * y ^ 4)
    (b - 2 * c * y + 3 * d * y ^ 2 - 4 * e * y ^ 3) y := by
  have h := ((((hasDerivAt_id' y).const_mul b).const_add a).fun_sub ((hasDerivAt_pow 2 y).const_mul c)).fun_add
    ((hasDerivAt_pow 3 y).const_mul d) |>.fun_sub ((hasDerivAt_pow 4 y).const_mul e)
  convert h using 1
  norm_num; ring

lemma hasDerivAt_quart (y : ℝ) : HasDerivAt quart (quart y - y * (389849 / 193545 - 54148184 / 66385935 * y
    + 12157952 / 66385935 * y ^ 2 - 106496 / 7376215 * y ^ 3)) y := by
  have e : quart y - y * (389849 / 193545 - 54148184 / 66385935 * y + 12157952 / 66385935 * y ^ 2 - 106496 / 7376215 * y ^ 3)
      = 15073283 / 13277187 - 2 * (29175896 / 66385935) * y + 3 * (756736 / 6035085) * y ^ 2 - 4 * (106496 / 7376215) * y ^ 3 := by
    unfold quart; ring
  rw [e]
  exact hasDerivAt_quartic _ _ _ _ _ y

/-- `bell u - exp (-u² / 2) (quart (u² / 2) - u)`; it has to be nonnegative for `u ≥ 0`. -/
noncomputable def slack (u : ℝ) : ℝ := bell u - exp (-(u ^ 2 / 2)) * (quart (u ^ 2 / 2) - u)

lemma hasDerivAt_slack (u : ℝ) : HasDerivAt slack (-(6656 / 7376215 * exp (-(u ^ 2 / 2)) * u ^ 2
    * (u ^ 3 + 19 / 2 * u ^ 2 + 59797 / 1872 * u + 150535 / 3744) * ((u - 7 / 4) * (u - 2) * ((u - 9 / 4) * (u - 7 / 2))))) u := by
  have hy : HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u := ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by norm_num)
  have hq := (hasDerivAt_quart (u ^ 2 / 2)).comp u hy
  have h := (hasDerivAt_bell u).fun_sub (hy.fun_neg.exp.fun_mul (hq.fun_sub (hasDerivAt_id' u)))
  have e : ∀ E q : ℝ, -E - (E * -u * (q - u) + E * ((q - u ^ 2 / 2 * (389849 / 193545 - 54148184 / 66385935 * (u ^ 2 / 2)
      + 12157952 / 66385935 * (u ^ 2 / 2) ^ 2 - 106496 / 7376215 * (u ^ 2 / 2) ^ 3)) * u - 1))
      = -(6656 / 7376215 * E * u ^ 2 * (u ^ 3 + 19 / 2 * u ^ 2 + 59797 / 1872 * u + 150535 / 3744)
        * ((u - 7 / 4) * (u - 2) * ((u - 9 / 4) * (u - 7 / 2)))) := fun E q => by ring
  rw [← e _ (quart (u ^ 2 / 2))]
  exact h

/-- The sign of the derivative of `slack` is minus the sign of the product of the four linear factors. -/
lemma slack_deriv_nonpos {u : ℝ} (hu : 0 ≤ u) (h : 0 ≤ (u - 7 / 4) * (u - 2) * ((u - 9 / 4) * (u - 7 / 2))) :
    -(6656 / 7376215 * exp (-(u ^ 2 / 2)) * u ^ 2 * (u ^ 3 + 19 / 2 * u ^ 2 + 59797 / 1872 * u + 150535 / 3744)
      * ((u - 7 / 4) * (u - 2) * ((u - 9 / 4) * (u - 7 / 2)))) ≤ 0 := by
  have := exp_pos (-(u ^ 2 / 2))
  exact neg_nonpos.2 (mul_nonneg (by positivity) h)

lemma slack_deriv_nonneg {u : ℝ} (hu : 0 ≤ u) (h : (u - 7 / 4) * (u - 2) * ((u - 9 / 4) * (u - 7 / 2)) ≤ 0) :
    0 ≤ -(6656 / 7376215 * exp (-(u ^ 2 / 2)) * u ^ 2 * (u ^ 3 + 19 / 2 * u ^ 2 + 59797 / 1872 * u + 150535 / 3744)
      * ((u - 7 / 4) * (u - 2) * ((u - 9 / 4) * (u - 7 / 2)))) := by
  have := exp_pos (-(u ^ 2 / 2))
  exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)

lemma sqrt_half_pi_gt : 1.25331 < √(π / 2) := lt_sqrt_of_sq_lt (by have := pi_gt_d6; norm_num at this ⊢; linarith)

/-- The two values that have to be bounded. -/
lemma slack_nonneg_left : 0 ≤ slack (7 / 4) := by
  have h1 := bell_ge (u := 7 / 4) (by norm_num)
  have h2 := exp_neg_le (v := (7 / 4) ^ 2 / 2) (by norm_num)
  have h3 := sqrt_half_pi_gt
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2 h3
  unfold slack quart
  norm_num
  linarith

lemma slack_nonneg_right : 0 ≤ slack (9 / 4) := by
  have h1 := bell_ge (u := 9 / 4) (by norm_num)
  have h2 := exp_neg_le (v := (9 / 4) ^ 2 / 2) (by norm_num)
  have h3 := sqrt_half_pi_gt
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2 h3
  unfold slack quart
  norm_num
  linarith

/-- Beyond `u = 4` the quartic is below `u`. -/
lemma slack_nonneg_far {u : ℝ} (hu : 4 ≤ u) : 0 ≤ slack u := by
  have h : quart (u ^ 2 / 2) ≤ u := by
    obtain ⟨w, hw, e⟩ : ∃ w, 0 ≤ w ∧ u ^ 2 / 2 = 8 + w := ⟨u ^ 2 / 2 - 8, by nlinarith, by ring⟩
    have : quart (8 + w) ≤ 0 := by
      unfold quart
      nlinarith [pow_nonneg hw 2, pow_nonneg hw 3, pow_nonneg hw 4]
    rw [e]; linarith
  unfold slack
  linarith [bell_nonneg u, mul_nonpos_of_nonneg_of_nonpos (exp_pos (-(u ^ 2 / 2))).le (sub_nonpos.2 h)]

lemma slack_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ slack u := by
  rcases le_total u (7 / 4) with h1 | h1
  · exact slack_nonneg_left.trans (le_of_deriv_nonpos hasDerivAt_slack h1 fun x a b => slack_deriv_nonpos (hu.trans a)
      (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))))
  rcases le_total u 2 with h2 | h2
  · exact slack_nonneg_left.trans (le_of_deriv_nonneg hasDerivAt_slack h1 fun x a b => slack_deriv_nonneg (by linarith)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))))
  rcases le_total u (9 / 4) with h3 | h3
  · exact slack_nonneg_right.trans (le_of_deriv_nonpos hasDerivAt_slack h3 fun x a b => slack_deriv_nonpos (by linarith)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))))
  rcases le_total u (7 / 2) with h4 | h4
  · exact slack_nonneg_right.trans (le_of_deriv_nonneg hasDerivAt_slack h3 fun x a b => slack_deriv_nonneg (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))))
  rcases le_total u 4 with h5 | h5
  · exact (slack_nonneg_far le_rfl).trans (le_of_deriv_nonpos hasDerivAt_slack h5 fun x a b => slack_deriv_nonpos (by linarith)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))))
  · exact slack_nonneg_far h5

/-- For `y ≤ 0` the quartic is below `√(π / 2) exp y`, the value at `v = 0`. -/
lemma quart_le_exp {y : ℝ} (hy : y ≤ 0) : quart y ≤ √(π / 2) * exp y := by
  have hd : ∀ x, HasDerivAt (fun x => exp (-x) * quart x) (exp (-x) * (-x * (389849 / 193545 - 54148184 / 66385935 * x
      + 12157952 / 66385935 * x ^ 2 - 106496 / 7376215 * x ^ 3))) x := fun x =>
    ((hasDerivAt_neg x).exp.mul (hasDerivAt_quart x)).congr_deriv (by ring)
  have h := le_of_deriv_nonneg hd hy fun x _ hx => by
    have h3 : 0 ≤ -x ^ 3 := by rw [← neg_nonneg] at hx; have := pow_nonneg hx 3; linarith [show (-x) ^ 3 = -x ^ 3 by ring]
    exact mul_nonneg (exp_pos _).le (mul_nonneg (by linarith) (by nlinarith [sq_nonneg x]))
  have h0 : quart 0 ≤ √(π / 2) := by have := sqrt_half_pi_gt; unfold quart; norm_num at this ⊢; linarith
  simp only [neg_zero, exp_zero, one_mul] at h
  have e : quart y = exp y * (exp (-y) * quart y) := by rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  rw [e, mul_comm (√(π / 2))]
  exact mul_le_mul_of_nonneg_left (h.trans h0) (exp_pos y).le

/-- **The envelope, free of scale.** For all real `y` and all `v ≥ 0`, the quartic at `y` is at most `v + exp y * ∫_v^∞ exp (-x² / 2) dx`. -/
theorem quart_le (y : ℝ) {v : ℝ} (hv : 0 ≤ v) : quart y ≤ v + exp y * bell v := by
  rcases le_total 0 y with hy | hy
  · have hu : 0 ≤ √(2 * y) := sqrt_nonneg _
    have e : √(2 * y) ^ 2 / 2 = y := by rw [sq_sqrt (by linarith)]; ring
    have h1 := slack_nonneg hu
    have h2 := tangent_le_bell hu hv
    unfold slack at h1
    rw [e] at h1 h2
    have h3 : exp y * exp (-y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h4 := mul_le_mul_of_nonneg_left h2 (exp_pos y).le
    have h5 := mul_nonneg (exp_pos y).le h1
    rw [mul_sub, ← mul_assoc, h3, one_mul] at h4 h5
    linarith
  · have h1 := tangent_le_bell le_rfl hv
    rw [bell_zero, show exp (-((0 : ℝ) ^ 2 / 2)) = 1 by norm_num, one_mul, sub_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos y).le
    have h3 : exp y * v ≤ v := mul_le_of_le_one_left hv (exp_le_one_iff.2 hy)
    have h4 := quart_le_exp hy
    rw [mul_sub] at h2
    linarith

lemma sqrt_half_pi_lt : √(π / 2) < 1.253315 := (sqrt_lt' (by norm_num)).2 (by have := pi_lt_d6; norm_num at this ⊢; linarith)

lemma exp_shift_lt : exp 1.96 < 7.0999 := by
  have h1 : exp (-(0.04 : ℝ)) ≤ 0.9608 := by
    have h := taylor_exp_neg 2 0.04 (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
    linarith
  have h2 : exp 1.96 = exp 1 ^ 2 * exp (-(0.04 : ℝ)) := by rw [← exp_natCast_mul, ← exp_add]; norm_num
  have h3 : exp 1 ^ 2 < 2.7182818286 ^ 2 := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
  rw [h2]
  calc exp 1 ^ 2 * exp (-(0.04 : ℝ)) ≤ exp 1 ^ 2 * 0.9608 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ < 2.7182818286 ^ 2 * 0.9608 := mul_lt_mul_of_pos_right h3 (by norm_num)
    _ < 7.0999 := by norm_num

/-- **The envelope at `z = 1.96`, `s = 1.5991`, multiplier `7.26`**, with decimal coefficients. -/
theorem quartic_le_envelope (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    1.9606 + 0.3449 * t - 0.0286 * t ^ 2 + 0.0099 * t ^ 3 - 0.0118 * t ^ 4 ≤ x + 7.26 * exp t * tail (1.96 * (x / 1.5991)) := by
  have h1 := quart_le (t + 1.96) (v := 1.96 * (x / 1.5991)) (by positivity)
  have h2 : 1.9606 + 0.3449 * t - 0.0286 * t ^ 2 + 0.0099 * t ^ 3 - 0.0118 * t ^ 4 ≤ 1.5991 / 1.96 * quart (t + 1.96) := by
    unfold quart
    nlinarith [sq_nonneg (t - 0.077), sq_nonneg (t * (t + 1.2434)), sq_nonneg t, sq_nonneg (t ^ 2)]
  have h3 : 1.5991 / 1.96 * √(π / 2) * exp 1.96 ≤ 7.26 := by
    have a := sqrt_half_pi_lt
    have b := exp_shift_lt
    calc 1.5991 / 1.96 * √(π / 2) * exp 1.96 ≤ 1.5991 / 1.96 * 1.253315 * 7.0999 := by gcongr
      _ ≤ 7.26 := by norm_num
  have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1.5991 / 1.96 by norm_num)
  have h5 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (exp_pos t).le (tail_nonneg (1.96 * (x / 1.5991))))
  refine h2.trans (h4.trans ?_)
  have e : 1.5991 / 1.96 * (1.96 * (x / 1.5991) + exp (t + 1.96) * bell (1.96 * (x / 1.5991)))
      = x + 1.5991 / 1.96 * √(π / 2) * exp 1.96 * (exp t * tail (1.96 * (x / 1.5991))) := by
    unfold bell; rw [exp_add]; ring
  rw [e]
  linarith

end LengthBound
