import NoSignal.PairBound

/-! Powers of nearby complex numbers in the unit disc, and elementary functions with a truncated
fourth-power error. -/

namespace NoSignal
open Finset Complex

lemma norm_pow_sub_pow_le {x c : ℂ} (hx : ‖x‖ ≤ 1) (hc : ‖c‖ ≤ 1) (k : ℕ) :
    ‖x ^ k - c ^ k‖ ≤ k * ‖x - c‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x ^ (k + 1) - c ^ (k + 1) = (x ^ k - c ^ k) * x + c ^ k * (x - c) := by ring
    rw [e]
    have h1 : ‖(x ^ k - c ^ k) * x‖ ≤ k * ‖x - c‖ := by
      rw [norm_mul]
      calc _ ≤ (k * ‖x - c‖) * 1 := mul_le_mul ih hx (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    have h2 : ‖c ^ k * (x - c)‖ ≤ ‖x - c‖ := by
      rw [norm_mul, norm_pow]
      calc _ ≤ 1 * ‖x - c‖ :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hc) (norm_nonneg _)
        _ = _ := one_mul _
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ k * ‖x - c‖ + ‖x - c‖ := add_le_add h1 h2
      _ = _ := by push_cast; ring

lemma abs_re_pow_le {x : ℂ} (hx : ‖x‖ ≤ 1) (k : ℕ) : |(x ^ k).re| ≤ 1 :=
  (abs_re_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)

lemma abs_im_pow_le {x : ℂ} (hx : ‖x‖ ≤ 1) (k : ℕ) : |(x ^ k).im| ≤ k * |x.im| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_im]
    have h1 : |(x ^ k).re * x.im| ≤ |x.im| := by
      rw [abs_mul]
      calc _ ≤ 1 * |x.im| := mul_le_mul_of_nonneg_right (abs_re_pow_le hx k) (abs_nonneg _)
        _ = _ := one_mul _
    have h2 : |(x ^ k).im * x.re| ≤ k * |x.im| := by
      rw [abs_mul]
      calc _ ≤ (k * |x.im|) * 1 :=
            mul_le_mul ih ((abs_re_le_norm _).trans hx) (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ |x.im| + k * |x.im| := add_le_add h1 h2
      _ = _ := by push_cast; ring

/-- first-order expansion of `(x ^ p - x' ^ p) / 2` -/
lemma pow_diff_le {x x' : ℂ} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) {p : ℕ} (hp : 1 ≤ p) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {s r : ℝ} (hre : x.re - x'.re = 2 * s) (him : x.im - x'.im = -(2 * r))
    {ε ζ : ℝ} (h1 : p * ‖x - c‖ ≤ ε) (h2 : p * ‖x' - c‖ ≤ ε) (h3 : |x.im| ≤ ζ) (h4 : |x'.im| ≤ ζ) :
    |((x ^ p).re - (x' ^ p).re) / 2 - p * s * c ^ (p - 1)| ≤ p * |s| * ε + |r| * (p ^ 2 * ζ) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hc : ‖(c:ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1
  have hζ : 0 ≤ ζ := (abs_nonneg _).trans h3
  set y : ℕ → ℂ := fun m => x ^ m * x' ^ (p - 1 - m) with hy
  have hgeom : (∑ m ∈ range p, y m) * (x - x') = x ^ p - x' ^ p := by
    rw [hy]; exact (Commute.all x x').geom_sum₂_mul p
  have hy1 : ∀ m ∈ range p, ‖y m - (c ^ (p - 1) : ℝ)‖ ≤ ε := by
    intro m hm
    have hm' := mem_range.1 hm
    obtain ⟨n, hn⟩ : ∃ n, p - 1 = m + n := ⟨p - 1 - m, by omega⟩
    have hn2 : p - 1 - m = n := by omega
    simp only [hy]
    rw [hn2, hn]
    push_cast
    have e : x ^ m * x' ^ n - (c:ℂ) ^ (m + n) =
        (x ^ m - (c:ℂ) ^ m) * x' ^ n + (c:ℂ) ^ m * (x' ^ n - (c:ℂ) ^ n) := by ring
    rw [e]
    have b1 : ‖(x ^ m - (c:ℂ) ^ m) * x' ^ n‖ ≤ m * ‖x - c‖ := by
      rw [norm_mul, norm_pow]
      calc _ ≤ (m * ‖x - c‖) * 1 := mul_le_mul (norm_pow_sub_pow_le hx hc m)
            (pow_le_one₀ (norm_nonneg _) hx') (by positivity) (by positivity)
        _ = _ := mul_one _
    have b2 : ‖(c:ℂ) ^ m * (x' ^ n - (c:ℂ) ^ n)‖ ≤ n * ‖x' - c‖ := by
      rw [norm_mul, norm_pow]
      calc _ ≤ 1 * (n * ‖x' - c‖) := mul_le_mul (pow_le_one₀ (norm_nonneg _) hc)
            (norm_pow_sub_pow_le hx' hc n) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have b3 : (p:ℝ) * (m * ‖x - c‖ + n * ‖x' - c‖) ≤ p * ε := by
      have hmn : (m:ℝ) + n ≤ p := by
        have : m + n ≤ p := by omega
        exact_mod_cast this
      have hε : 0 ≤ ε := (mul_nonneg hp0.le (norm_nonneg _)).trans h1
      calc (p:ℝ) * (m * ‖x - c‖ + n * ‖x' - c‖) = m * (p * ‖x - c‖) + n * (p * ‖x' - c‖) := by ring
        _ ≤ m * ε + n * ε := by gcongr
        _ = (m + n) * ε := by ring
        _ ≤ p * ε := mul_le_mul_of_nonneg_right hmn hε
    exact (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_mul_le_mul_left b3 hp0))
  have hy2 : ∀ m ∈ range p, |(y m).im| ≤ p * ζ := by
    intro m hm
    have hm' := mem_range.1 hm
    simp only [hy]
    rw [mul_im]
    have b1 : |(x ^ m).re * (x' ^ (p - 1 - m)).im| ≤ ((p - 1 - m : ℕ) : ℝ) * ζ := by
      rw [abs_mul]
      calc _ ≤ 1 * (((p - 1 - m : ℕ) : ℝ) * |x'.im|) :=
            mul_le_mul (abs_re_pow_le hx m) (abs_im_pow_le hx' _) (abs_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; gcongr
    have b2 : |(x ^ m).im * (x' ^ (p - 1 - m)).re| ≤ (m:ℝ) * ζ := by
      rw [abs_mul]
      calc _ ≤ ((m:ℝ) * |x.im|) * 1 :=
            mul_le_mul (abs_im_pow_le hx m) (abs_re_pow_le hx' _) (abs_nonneg _) (by positivity)
        _ ≤ _ := by rw [mul_one]; gcongr
    have b3 : ((p - 1 - m : ℕ) : ℝ) + m ≤ p := by
      have : p - 1 - m + m ≤ p := by omega
      exact_mod_cast this
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ((p - 1 - m : ℕ) : ℝ) * ζ + m * ζ := add_le_add b1 b2
      _ = (((p - 1 - m : ℕ) : ℝ) + m) * ζ := by ring
      _ ≤ p * ζ := mul_le_mul_of_nonneg_right b3 hζ
  set S := ∑ m ∈ range p, y m with hS
  have hre2 : ((x ^ p).re - (x' ^ p).re) / 2 = s * S.re + r * S.im := by
    have h5 : (x ^ p).re - (x' ^ p).re = (S * (x - x')).re := by rw [hgeom, sub_re]
    rw [h5, mul_re, sub_re, sub_im, hre, him]; ring
  have hSre : |S.re - p * c ^ (p - 1)| ≤ p * ε := by
    have e : S.re - p * c ^ (p - 1) = ∑ m ∈ range p, ((y m).re - c ^ (p - 1)) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hS, re_sum]
    rw [e]
    calc _ ≤ ∑ m ∈ range p, |(y m).re - c ^ (p - 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ range p, ε := by
          refine sum_le_sum fun m hm => ?_
          have h6 := (abs_re_le_norm (y m - (c ^ (p - 1) : ℝ))).trans (hy1 m hm)
          rwa [sub_re, ofReal_re] at h6
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hSim : |S.im| ≤ p * (p * ζ) := by
    rw [hS, im_sum]
    calc _ ≤ ∑ m ∈ range p, |(y m).im| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ range p, p * ζ := sum_le_sum hy2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [hre2]
  have e : s * S.re + r * S.im - p * s * c ^ (p - 1) =
      s * (S.re - p * c ^ (p - 1)) + r * S.im := by ring
  rw [e]
  calc _ ≤ |s * (S.re - p * c ^ (p - 1))| + |r * S.im| := abs_add_le _ _
    _ = |s| * |S.re - p * c ^ (p - 1)| + |r| * |S.im| := by rw [abs_mul, abs_mul]
    _ ≤ |s| * (p * ε) + |r| * (p * (p * ζ)) := by gcongr
    _ = _ := by ring

/-! ### truncated fourth power -/

/-- `min (4 z², z⁴)` -/
noncomputable def mm (z : ℝ) : ℝ := min (4 * z ^ 2) (z ^ 4)

lemma mm_nonneg (z : ℝ) : 0 ≤ mm z := le_min (by positivity) (by positivity)
lemma mm_le_sq (z : ℝ) : mm z ≤ 4 * z ^ 2 := min_le_left _ _
lemma mm_le_four (z : ℝ) : mm z ≤ z ^ 4 := min_le_right _ _
lemma measurable_mm : Measurable mm := by unfold mm; fun_prop
lemma mm_neg (z : ℝ) : mm (-z) = mm z := by unfold mm; congr 1 <;> ring

lemma sin_sub_sq_le (z : ℝ) : (Real.sin z - z) ^ 2 ≤ mm z := by
  rcases eq_or_ne z 0 with h | h
  · rw [h]; simp [mm]
  · have h1 := abs_sinc_sub_one_le z h
    have h2 := abs_sinc_le_one z
    set e := Real.sin z / z - 1 with he
    have h3 : Real.sin z - z = z * e := by rw [he]; field_simp
    have h4 : |e| ≤ 2 := by
      rw [he]
      calc _ ≤ |Real.sin z / z| + |(1:ℝ)| := abs_sub _ _
        _ ≤ 1 + 1 := by gcongr; simp
        _ = 2 := by norm_num
    have h5 : e ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg e]
    have h6 : e ^ 2 ≤ z ^ 2 := by
      rcases le_total 4 (z ^ 2) with h7 | h7
      · linarith
      · have h8 : e ^ 2 ≤ (z ^ 2 / 6) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        nlinarith [sq_nonneg z]
    rw [h3, mul_pow]
    refine le_min ?_ ?_
    · nlinarith [sq_nonneg z]
    · calc z ^ 2 * e ^ 2 ≤ z ^ 2 * z ^ 2 := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
        _ = z ^ 4 := by ring

lemma cos_sub_one_sq_le (z : ℝ) : (Real.cos z - 1) ^ 2 ≤ mm z := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := z)
  have h2 := Real.cos_le_one z
  have h3 := Real.neg_one_le_cos z
  refine le_min ?_ ?_
  · nlinarith [sq_nonneg z]
  · have : (Real.cos z - 1) ^ 2 ≤ (z ^ 2 / 2) ^ 2 := by
      rw [← neg_sq]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg (z ^ 2)]

lemma abs_cos_quad_le (z : ℝ) : |Real.cos z - (1 - z ^ 2 / 2)| ≤ mm z / 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := z)
  have h2 := Real.cos_le_one z
  rw [abs_of_nonneg (by linarith), le_div_iff₀ (by norm_num)]
  refine le_min ?_ ?_
  · nlinarith [sq_nonneg z]
  · have h3 := (abs_le.1 (abs_cos_sub_exp_le z)).2
    have h4 := exp_neg_le_quad (t := z ^ 2 / 2) (by positivity)
    nlinarith

lemma mm_add_le (x y : ℝ) : mm (x + y) ≤ 16 * (mm x + mm y) := by
  have key : ∀ x y : ℝ, y ^ 2 ≤ x ^ 2 → mm (x + y) ≤ 16 * mm x := by
    intro x y h
    have h1 : (x + y) ^ 2 ≤ 4 * x ^ 2 := by nlinarith [sq_nonneg (x - y)]
    unfold mm
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
    refine min_le_min ?_ ?_
    · nlinarith [sq_nonneg x]
    · calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
        _ ≤ (4 * x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = _ := by ring
  rcases le_total (y ^ 2) (x ^ 2) with h | h
  · have := key x y h; linarith [mm_nonneg y]
  · have := key y x h; rw [add_comm y x] at this; linarith [mm_nonneg x]

end NoSignal
