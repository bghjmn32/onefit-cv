import CVNet.AnyLearner.Studentized.Defs
/-! # Stein's equation for the smoothed indicator: modulus of continuity of the derivative -/

open MeasureTheory ProbabilityTheory Set

namespace CVNet.AnyLearner

/-- Distance from `x` to the interval `[t, t + e]` on which the smoothed indicator decreases. -/
noncomputable def gap (t e x : ℝ) : ℝ := max 0 (max (t - x) (x - (t + e)))

theorem gap_nonneg (t e x : ℝ) : 0 ≤ gap t e x := le_max_left _ _

theorem measurable_gap (t e : ℝ) : Measurable (gap t e) := by unfold gap; fun_prop

theorem gap_le_add (t e x y : ℝ) : gap t e x ≤ gap t e y + |x - y| := by
  have h1 := neg_abs_le (x - y)
  have h2 := le_abs_self (x - y)
  have h3 : t - y ≤ gap t e y := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : y - (t + e) ≤ gap t e y := (le_max_right _ _).trans (le_max_right _ _)
  have h5 := gap_nonneg t e y
  refine max_le (by linarith [abs_nonneg (x - y)]) (max_le ?_ ?_) <;> linarith

theorem ramp_eq_of_lt_gap {t e x y : ℝ} (he : 0 < e) (h : |x - y| < gap t e x) :
    Stein.ramp t e x = Stein.ramp t e y := by
  have h0 := abs_nonneg (x - y)
  have h1 := neg_abs_le (x - y)
  have h2 := le_abs_self (x - y)
  rcases lt_max_iff.mp h with h3 | h3
  · linarith
  · rcases lt_max_iff.mp h3 with h4 | h4
    · rw [Stein.ramp_eq_one he (by linarith), Stein.ramp_eq_one he (by linarith)]
    · rw [Stein.ramp_eq_zero he (by linarith), Stein.ramp_eq_zero he (by linarith)]

/-- What the argument uses about the solution `g` of `g' w - w g w = H w - E H(N)`, where `H` is
the indicator of `(-∞, t]` smoothed over `[t, t + e]`. -/
structure SteinSol (t e : ℝ) (g g' : ℝ → ℝ) : Prop where
  deriv : ∀ w, HasDerivAt g (g' w) w
  cont : Continuous g'
  le : ∀ w, |g w| ≤ 2
  le' : ∀ w, |g' w| ≤ 3
  eqn : ∀ w, g' w - w * g w = Stein.ramp t e w - ∫ u, Stein.ramp t e u ∂gaussianReal 0 1
  mod_one : ∀ x y, |g' y - g' x| ≤ (2 + 3 * |x|) * |y - x| + if gap t e x ≤ |y - x| then 1 else 0
  mod_lip : ∀ x y, |g' y - g' x| ≤ (2 + 3 * |x|) * |y - x|
    + if gap t e x ≤ |y - x| then |y - x| / e else 0

theorem exists_steinSol (t : ℝ) {e : ℝ} (he : 0 < e) : ∃ g g' : ℝ → ℝ, SteinSol t e g g' := by
  obtain ⟨g, g', h1, h2, h3, h4, h5⟩ := Stein.exists_sol (h := Stein.ramp t e) (l := 1 / e)
    (by positivity) (Stein.ramp_nonneg t e) (Stein.ramp_le_one t e) (Stein.ramp_lip he t)
  have hcont : Continuous g' := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * (1 / e) + 3, by positivity⟩) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]; exact h4 x y
  have hlip : ∀ x y, |g y - g x| ≤ 3 * |y - x| := fun x y => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ) (f := g)
      (C := 3) (fun w _ => (h1 w).hasDerivWithinAt) (fun w _ => by rw [Real.norm_eq_abs]; exact h3 w)
      convex_univ (Set.mem_univ x) (Set.mem_univ y)
    simpa only [Real.norm_eq_abs] using h
  have key : ∀ x y, |g' y - g' x| ≤ (2 + 3 * |x|) * |y - x| + |Stein.ramp t e x - Stein.ramp t e y| := by
    intro x y
    have e1 : g' y - g' x = x * (g y - g x) + (y - x) * g y + (Stein.ramp t e y - Stein.ramp t e x) := by
      have a1 := h5 x
      have a2 := h5 y
      linear_combination a2 - a1
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_sub_comm]))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have b1 := mul_le_mul_of_nonneg_left (hlip x y) (abs_nonneg x)
    have b2 := mul_le_mul_of_nonneg_left (h2 y) (abs_nonneg (y - x))
    linarith
  have hr1 : ∀ x y, |Stein.ramp t e x - Stein.ramp t e y| ≤ 1 := fun x y => by
    rw [abs_le]
    constructor <;> linarith [Stein.ramp_nonneg t e x, Stein.ramp_nonneg t e y, Stein.ramp_le_one t e x,
      Stein.ramp_le_one t e y]
  refine ⟨g, g', h1, hcont, h2, h3, h5, fun x y => (key x y).trans ?_, fun x y => (key x y).trans ?_⟩
  · refine add_le_add le_rfl ?_
    split_ifs with h
    · exact hr1 x y
    · rw [ramp_eq_of_lt_gap he (by rw [abs_sub_comm]; exact not_le.mp h), sub_self, abs_zero]
  · refine add_le_add le_rfl ?_
    split_ifs with h
    · have h6 := Stein.ramp_lip he t x y
      rw [abs_sub_comm x y] at h6
      exact h6.trans (le_of_eq (by ring))
    · rw [ramp_eq_of_lt_gap he (by rw [abs_sub_comm]; exact not_le.mp h), sub_self, abs_zero]

namespace SteinSol
variable {t e : ℝ} {g g' : ℝ → ℝ}

theorem continuous (H : SteinSol t e g g') : Continuous g :=
  continuous_iff_continuousAt.mpr fun x => (H.deriv x).continuousAt

theorem lip (H : SteinSol t e g g') (x y : ℝ) : |g y - g x| ≤ 3 * |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.univ) (f := g)
    (C := 3) (fun w _ => (H.deriv w).hasDerivWithinAt) (fun w _ => by rw [Real.norm_eq_abs]; exact H.le' w)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs] using h

/-- First-order expansion of `g` at `x`. -/
theorem taylor (H : SteinSol t e g g') (he : 0 < e) (x y : ℝ) :
    |g y - g x - g' x * (y - x)| ≤ ((2 + 3 * |x|) * |y - x|
      + if gap t e x ≤ |y - x| then |y - x| / e else 0) * |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.uIcc x y)
    (f := fun u => g u - g' x * u) (f' := fun u => g' u - g' x)
    (C := (2 + 3 * |x|) * |y - x| + if gap t e x ≤ |y - x| then |y - x| / e else 0)
    (fun w _ => by
      have h1 := (H.deriv w).sub ((hasDerivAt_id w).const_mul (g' x))
      rw [mul_one] at h1
      exact h1.hasDerivWithinAt)
    (fun w hw => by
      rw [Real.norm_eq_abs]
      have h2 : |w - x| ≤ |y - x| := by
        have := Set.abs_sub_left_of_mem_uIcc hw
        exact this
      refine (H.mod_lip x w).trans (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) ?_)
      split_ifs with h3 h4 h4
      · exact div_le_div_of_nonneg_right h2 he.le
      · exact absurd (h3.trans h2) h4
      · positivity
      · exact le_rfl)
    (convex_uIcc x y) Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [Real.norm_eq_abs] at h
  refine le_trans (le_of_eq ?_) h
  congr 1; ring

end SteinSol

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Mass near the interval `[t, t + e]`, in terms of the distance to the normal law. -/
theorem prob_gap_le {W : X → ℝ} (hW : Measurable W) {d : ℝ}
    (hd : ∀ u : ℝ, |μ.real {x | W x ≤ u} - (gaussianReal 0 1).real (Iic u)| ≤ d) (t : ℝ) {e y : ℝ}
    (he : 0 < e) (hy : 0 ≤ y) : μ.real {x | gap t e (W x) ≤ y} ≤ e + 2 * y + 2 * d := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hsub : {x | gap t e (W x) ≤ y} ∪ {x | W x ≤ t - y - η} ⊆ {x | W x ≤ t + e + y} := by
    rintro x (hx | hx)
    · have h1 : W x - (t + e) ≤ gap t e (W x) := (le_max_right _ _).trans (le_max_right _ _)
      have h2 : gap t e (W x) ≤ y := hx
      show W x ≤ t + e + y
      linarith
    · have h2 : W x ≤ t - y - η := hx
      show W x ≤ t + e + y
      linarith
  have hdisj : Disjoint {x | gap t e (W x) ≤ y} {x | W x ≤ t - y - η} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : t - W x ≤ gap t e (W x) := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : gap t e (W x) ≤ y := hx
    have h3 : W x ≤ t - y - η := hx'
    linarith
  have h1 : μ.real {x | gap t e (W x) ≤ y} + μ.real {x | W x ≤ t - y - η} ≤ μ.real {x | W x ≤ t + e + y} := by
    rw [← measureReal_union hdisj (measurableSet_le hW measurable_const)]
    exact measureReal_mono hsub
  have h2 := (abs_le.mp (hd (t + e + y))).2
  have h3 := (abs_le.mp (hd (t - y - η))).1
  have h4 := Stein.gauss_lip (by linarith : t - y - η ≤ t + e + y)
  linarith

end

/-- Dyadic layers: a number `f ≤ τ` with `q f ≤ a τ²` is bounded by a sum over the scales
`q ≤ 2^j a τ`. -/
theorem dyadic_bound {τ a q f : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hf : f ≤ τ) (hqf : q * f ≤ a * τ ^ 2) (k : ℕ) :
    f ≤ ∑ j ∈ Finset.range k, 2 * (1 / 2) ^ j * τ * (if q ≤ 2 ^ j * (a * τ) then 1 else 0)
      + 2 * (1 / 2) ^ k * τ := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero]; linarith
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hS : 0 ≤ ∑ j ∈ Finset.range k, 2 * (1 / 2) ^ j * τ * (if q ≤ 2 ^ j * (a * τ) then 1 else 0) :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    have hp : 0 ≤ (1 / 2 : ℝ) ^ k * τ := by positivity
    have hp1 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k * (1 / 2) := pow_succ _ _
    split_ifs with h
    · rw [hp1]; linarith
    · rw [not_le] at h
      have h1 : f ≤ (1 / 2) ^ k * τ := by
        by_contra hc
        rw [not_le] at hc
        have h2 := mul_lt_mul'' h hc (by positivity) hp
        have h3 : 2 ^ k * (a * τ) * ((1 / 2) ^ k * τ) = a * τ ^ 2 := by
          have h4 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
          linear_combination (a * τ ^ 2) * h4
        linarith
      rw [hp1]; linarith

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The dyadic layers integrate to `4 τ (e + 2 d) + 4 k a τ²`. -/
theorem integral_layers_le {W : X → ℝ} (hW : Measurable W) {d : ℝ}
    (hd : ∀ u : ℝ, |μ.real {x | W x ≤ u} - (gaussianReal 0 1).real (Iic u)| ≤ d) (t : ℝ) {e τ a : ℝ}
    (he : 0 < e) (hτ : 0 ≤ τ) (ha : 0 ≤ a) (k : ℕ) :
    Integrable (fun x => ∑ j ∈ Finset.range k, 2 * (1 / 2) ^ j * τ
        * (if gap t e (W x) ≤ 2 ^ j * (a * τ) then (1 : ℝ) else 0)) μ ∧
      ∫ x, ∑ j ∈ Finset.range k, 2 * (1 / 2) ^ j * τ
        * (if gap t e (W x) ≤ 2 ^ j * (a * τ) then (1 : ℝ) else 0) ∂μ ≤ 4 * τ * (e + 2 * d) + 4 * k * a * τ ^ 2 := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 0)
  have hm : ∀ y, MeasurableSet {x | gap t e (W x) ≤ y} := fun y =>
    measurableSet_le ((measurable_gap t e).comp hW) measurable_const
  have hind : ∀ y, (fun x => if gap t e (W x) ≤ y then (1 : ℝ) else 0)
      = {x | gap t e (W x) ≤ y}.indicator 1 := fun y => by
    funext x; simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  have hi : ∀ y, Integrable (fun x => if gap t e (W x) ≤ y then (1 : ℝ) else 0) μ := fun y => by
    rw [hind]; exact (integrable_const (1 : ℝ)).indicator (hm y)
  have hv : ∀ y, ∫ x, (if gap t e (W x) ≤ y then (1 : ℝ) else 0) ∂μ = μ.real {x | gap t e (W x) ≤ y} := fun y => by
    rw [hind, integral_indicator_one (hm y)]
  refine ⟨integrable_finsetSum _ fun j _ => (hi _).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun j _ => (hi _).const_mul _]
  have h1 : ∀ j ∈ Finset.range k, ∫ x, 2 * (1 / 2) ^ j * τ * (if gap t e (W x) ≤ 2 ^ j * (a * τ) then (1 : ℝ) else 0) ∂μ
      ≤ 2 * τ * (e + 2 * d) * (1 / 2) ^ j + 4 * a * τ ^ 2 := by
    intro j _
    rw [integral_const_mul, hv]
    have h2 := prob_gap_le μ hW hd t (y := 2 ^ j * (a * τ)) he (by positivity)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    have h4 : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination (4 * a * τ ^ 2) * h4
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h5 : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
    have := sum_geometric_two_le k
    simpa using this
  have h6 : 0 ≤ 2 * τ * (e + 2 * d) := by positivity
  have h7 := mul_le_mul_of_nonneg_left h5 h6
  linarith

end

end CVNet.AnyLearner
