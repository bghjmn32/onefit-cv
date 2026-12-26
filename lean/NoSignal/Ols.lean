import NoSignal.NcmConv

/-! Least squares without intercept: deterministic comparison with the label-linear mean rule. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset NetPrice PolyPrice PriceOfTable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}

/-- entries of the Gram matrix of the training rows minus `#S` times the identity -/
noncomputable def exG (S : Finset ι) (X : ι → Fin p → ℝ) (l m : Fin p) : ℝ :=
  ∑ j ∈ S, (X j l * X j m - if l = m then 1 else 0)

/-- squared Frobenius norm -/
noncomputable def fro (S : Finset ι) (X : ι → Fin p → ℝ) : ℝ := ∑ l, dot (exG S X l) (exG S X l)

/-- product with a vector -/
noncomputable def exV (S : Finset ι) (X : ι → Fin p → ℝ) (u : Fin p → ℝ) (l : Fin p) : ℝ :=
  dot (exG S X l) u

lemma exG_symm (S : Finset ι) (X : ι → Fin p → ℝ) (l m : Fin p) : exG S X l m = exG S X m l := by
  unfold exG
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm (X j l)]
  by_cases h : l = m
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma dot_sq_le (u v : Fin p → ℝ) : dot u v ^ 2 ≤ dot u u * dot v v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ u v
  have e1 : ∑ i, u i ^ 2 = dot u u := by unfold dot; exact sum_congr rfl fun i _ => sq _
  have e2 : ∑ i, v i ^ 2 = dot v v := by unfold dot; exact sum_congr rfl fun i _ => sq _
  rw [e1, e2] at h
  exact h

lemma fro_nonneg (S : Finset ι) (X : ι → Fin p → ℝ) : 0 ≤ fro S X :=
  sum_nonneg fun _l _ => dot_self_nonneg' _

lemma exV_sq_le (S : Finset ι) (X : ι → Fin p → ℝ) (u : Fin p → ℝ) :
    dot (exV S X u) (exV S X u) ≤ fro S X * dot u u := by
  have e : dot (exV S X u) (exV S X u) = ∑ l, dot (exG S X l) u ^ 2 := by
    unfold dot; exact sum_congr rfl fun l _ => (sq _).symm
  rw [e]; unfold fro; rw [sum_mul]
  exact sum_le_sum fun l _ => dot_sq_le _ _

lemma exV_adj (S : Finset ι) (X : ι → Fin p → ℝ) (x u : Fin p → ℝ) :
    dot (exV S X u) x = dot (exV S X x) u := by
  unfold exV dot
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  rw [exG_symm S X m l]; ring

lemma normal_eq {S : Finset ι} {X : ι → Fin p → ℝ} {y : ι → ℝ} {θ : Fin p → ℝ}
    (hθ : ∀ l, ∑ j ∈ S, (y j - dot (X j) θ) * X j l = 0) (l : Fin p) :
    vS S X y l = #S * θ l + exV S X θ l := by
  have h1 : exV S X θ l = ∑ j ∈ S, (dot (X j) θ * X j l - θ l) := by
    unfold exV exG
    show ∑ m, (∑ j ∈ S, (X j l * X j m - if l = m then 1 else 0)) * θ m = _
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have h3 : ∀ m, (X j l * X j m - if l = m then 1 else 0) * θ m =
        X j m * θ m * X j l - if l = m then θ m else 0 := by
      intro m; by_cases h : l = m
      · rw [ite_eq_left h, ite_eq_left h]; ring
      · rw [ite_eq_right h, ite_eq_right h]; ring
    simp_rw [h3]
    rw [sum_sub_distrib, ← sum_mul, sum_ite_eq, ite_eq_left (mem_univ _)]
    rfl
  have h2 := hθ l
  simp_rw [sub_mul] at h2
  rw [sum_sub_distrib] at h2
  rw [h1, sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold vS
  linarith

/-- one held-out point, one labelling: least squares against the label-linear mean rule -/
lemma ols_row_bound {S : Finset ι} {X : ι → Fin p → ℝ} {y : ι → ℝ} {θ : Fin p → ℝ}
    (hθ : ∀ l, ∑ j ∈ S, (y j - dot (X j) θ) * X j l = 0) (x : Fin p → ℝ) (hL : 0 < (#S : ℝ))
    {t a c : ℝ} (ht : 0 < t) (ha : 0 < a) (hc : 0 < c) (hac : a * c = (#S : ℝ) ^ 2 * t ^ 2 / 4) :
    (sgn (dot x θ) - sgn (dot (vS S X y) x)) ^ 2 ≤
      4 * (if |dot (vS S X y) x| ≤ t then (1:ℝ) else 0) + 16 * fro S X / (#S : ℝ) ^ 2 +
        4 * dot (exV S X x) (exV S X x) / a + 4 * dot (vS S X y) (vS S X y) / c := by
  set L : ℝ := (#S : ℝ) with hLd
  set v := vS S X y with hv
  have p1 : 0 ≤ 16 * fro S X / L ^ 2 := by have := fro_nonneg S X; positivity
  have p2 : 0 ≤ 4 * dot (exV S X x) (exV S X x) / a := by
    have := dot_self_nonneg' (exV S X x); positivity
  have p3 : 0 ≤ 4 * dot v v / c := by have := dot_self_nonneg' v; positivity
  have h0 := sgn_diff_sq_le (dot x θ) (dot v x)
  by_cases hg : |dot v x| ≤ t
  · rw [ite_eq_left hg]; linarith
  rw [ite_eq_right hg]
  by_cases hE : fro S X ≤ L ^ 2 / 4
  · -- the coefficient vector is controlled by `v`
    have hθ0 := dot_self_nonneg' θ
    have h1 : L ^ 2 * dot θ θ ≤ 2 * dot v v + 2 * dot (exV S X θ) (exV S X θ) := by
      unfold dot
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun l _ => ?_
      have h2 := normal_eq hθ l
      have h3 : L * θ l = v l - exV S X θ l := by rw [hv, h2]; ring
      calc L ^ 2 * (θ l * θ l) = (L * θ l) ^ 2 := by ring
        _ = (v l - exV S X θ l) ^ 2 := by rw [h3]
        _ ≤ _ := by nlinarith [sq_nonneg (v l + exV S X θ l)]
    have h4 : dot (exV S X θ) (exV S X θ) ≤ L ^ 2 / 4 * dot θ θ :=
      (exV_sq_le S X θ).trans (mul_le_mul_of_nonneg_right hE hθ0)
    have h5 : L ^ 2 * dot θ θ ≤ 4 * dot v v := by linarith
    have h6 : L * dot x θ = dot v x + -dot (exV S X x) θ := by
      rw [← exV_adj]
      have : dot v x = L * dot x θ + dot (exV S X θ) x := by
        unfold dot
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [hv, normal_eq hθ l]; ring
      rw [this]; ring
    have h7 : dot (exV S X x) θ ^ 2 * L ^ 2 ≤ dot (exV S X x) (exV S X x) * (4 * dot v v) := by
      calc _ ≤ dot (exV S X x) (exV S X x) * dot θ θ * L ^ 2 :=
            mul_le_mul_of_nonneg_right (dot_sq_le _ _) (by positivity)
        _ = dot (exV S X x) (exV S X x) * (L ^ 2 * dot θ θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (dot_self_nonneg' _)
    by_cases hr : dot (exV S X x) θ ^ 2 < t ^ 2
    · have h8 : |-dot (exV S X x) θ| < |dot v x| := by
        rw [abs_neg]
        exact (abs_lt_of_sq_lt_sq hr ht.le).trans (not_le.1 hg)
      have h9 : sgn (dot x θ) = sgn (dot v x) := by
        rw [← sgn_mul_pos (f := dot x θ) hL, h6]; exact sgn_add_small h8
      rw [h9, sub_self, zero_pow two_ne_zero]; linarith
    · set U := dot (exV S X x) (exV S X x) / a with hU
      set W := dot v v / c with hW
      have hU0 : 0 ≤ U := div_nonneg (dot_self_nonneg' _) ha.le
      have hW0 : 0 ≤ W := div_nonneg (dot_self_nonneg' _) hc.le
      have h8 : 1 ≤ U * W := by
        rw [hU, hW, div_mul_div_comm, le_div_iff₀ (by positivity), hac, one_mul]
        have h9 : t ^ 2 * L ^ 2 ≤ dot (exV S X x) θ ^ 2 * L ^ 2 :=
          mul_le_mul_of_nonneg_right (not_lt.1 hr) (by positivity)
        linarith
      have h9 : 1 ≤ U + W := by
        by_contra hlt
        have hlt := not_le.1 hlt
        nlinarith
      have e1 : 4 * dot (exV S X x) (exV S X x) / a = 4 * U := by rw [hU]; ring
      have e2 : 4 * dot v v / c = 4 * W := by rw [hW]; ring
      rw [e1, e2]; linarith
  · have h1 : 4 ≤ 16 * fro S X / L ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith [not_le.1 hE]
    linarith

end NoSignal
