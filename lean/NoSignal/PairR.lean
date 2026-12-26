import NoSignal.PairQ

/-! The joint sine moment of two scores: main term and explicit error. -/

namespace NoSignal
open Finset MeasureTheory ProbabilityTheory

/-- the elementary inequality collecting all error terms -/
lemma collect {m l τ B P : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) (hτ : 0 ≤ τ) (hB : 0 ≤ B) (hP : 0 ≤ P) :
    (8 * ((τ * m * (1 + m)) ^ 2 + (τ * l * (1 + l)) ^ 2) + B * (m * l) +
        (m ^ 2 + l ^ 2) ^ 2 * (P / 8) + τ * (m * l) * ((1 + m) + (1 + l))) +
      τ * (1 + m) * (τ * (m * l) * ((1 + m) + (1 + l))) + τ * ((1 + m) + (1 + l)) +
        (m ^ 2 + l ^ 2) * (P / 2) ≤
      ((1 + m) * (1 + l)) ^ 4 * (18 * τ ^ 2 + 4 * τ + B + P) := by
  set U := 1 + m with hU
  set V := 1 + l with hV
  have hU1 : 1 ≤ U := by linarith
  have hV1 : 1 ≤ V := by linarith
  set Q := U * V with hQ
  have hUQ : U ≤ Q := by rw [hQ]; nlinarith
  have hVQ : V ≤ Q := by rw [hQ]; nlinarith
  have hQ1 : 1 ≤ Q := hU1.trans hUQ
  have hQ0 : 0 ≤ Q := by linarith
  have p1 : Q ≤ Q ^ 2 := by nlinarith
  have p2 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ hQ1 (by norm_num)
  have p3 : Q ^ 3 ≤ Q ^ 4 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hml : m * l ≤ Q := by rw [hQ, hU, hV]; nlinarith
  have hml0 : 0 ≤ m * l := mul_nonneg hm hl
  have g1 : ∀ x : ℝ, 0 ≤ x → 1 + x ≤ Q → (x * (1 + x)) ^ 2 ≤ Q ^ 4 := by
    intro x hx hxQ
    have : x * (1 + x) ≤ Q * Q := mul_le_mul (by linarith) hxQ (by linarith) hQ0
    calc _ ≤ (Q * Q) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  have f1 := g1 m hm hUQ
  have f2 := g1 l hl hVQ
  have f3 : m * l ≤ Q ^ 4 := by linarith
  have f0 : m ^ 2 + l ^ 2 ≤ Q ^ 2 := by
    have : m + l ≤ Q := by rw [hQ, hU, hV]; nlinarith
    calc m ^ 2 + l ^ 2 ≤ (m + l) ^ 2 := by nlinarith
      _ ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) this 2
  have f4 : (m ^ 2 + l ^ 2) ^ 2 ≤ Q ^ 4 := by
    calc _ ≤ (Q ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) f0 2
      _ = _ := by ring
  have f5 : m * l * (U + V) ≤ 2 * Q ^ 4 := by
    calc _ ≤ Q * (2 * Q) := mul_le_mul hml (by linarith) (by linarith) hQ0
      _ = 2 * Q ^ 2 := by ring
      _ ≤ _ := by linarith
  have f6 : U * (m * l * (U + V)) ≤ 2 * Q ^ 4 := by
    calc _ ≤ Q * (Q * (2 * Q)) := mul_le_mul hUQ
          (mul_le_mul hml (by linarith) (by linarith) hQ0) (by positivity) hQ0
      _ = 2 * Q ^ 3 := by ring
      _ ≤ _ := by linarith
  have f7 : U + V ≤ 2 * Q ^ 4 := by linarith
  have f8 : m ^ 2 + l ^ 2 ≤ Q ^ 4 := f0.trans p2
  have t1 := mul_le_mul_of_nonneg_left f1 (sq_nonneg τ)
  have t2 := mul_le_mul_of_nonneg_left f2 (sq_nonneg τ)
  have t3 := mul_le_mul_of_nonneg_left f3 hB
  have t4 := mul_le_mul_of_nonneg_right f4 (by positivity : 0 ≤ P / 8)
  have t5 := mul_le_mul_of_nonneg_left f5 hτ
  have t6 := mul_le_mul_of_nonneg_left f6 (sq_nonneg τ)
  have t7 := mul_le_mul_of_nonneg_left f7 hτ
  have t8 := mul_le_mul_of_nonneg_right f8 (by positivity : 0 ≤ P / 2)
  have t9 : 0 ≤ Q ^ 4 * P := by positivity
  have e1 : (τ * m * U) ^ 2 = τ ^ 2 * (m * (1 + m)) ^ 2 := by rw [hU]; ring
  have e2 : (τ * l * V) ^ 2 = τ ^ 2 * (l * (1 + l)) ^ 2 := by rw [hV]; ring
  rw [e1, e2]
  linarith

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {fold : ι → κ} {T : κ → (ι → ℝ) → ℝ}

/-- law of the `p` columns -/
noncomputable abbrev matLaw (ι : Type*) [Fintype ι] (ν : Measure ℝ) (p : ℕ) :
    Measure (Fin p → ι → ℝ) := Measure.pi fun _ => colLaw ι ν

/-- signed score of point `i` -/
noncomputable def zs (fold : ι → κ) (T : κ → (ι → ℝ) → ℝ) {p : ℕ} (W : Fin p → ι → ℝ) (i : ι) : ℝ :=
  (∑ a, Ac fold T i (W a)) / √(p:ℝ)

variable (hν : SymLaw ν) (hT : SelRule fold ν T) {p : ℕ} {τ : ℝ}
include hT

lemma measurable_zs (i : ι) : Measurable fun W : Fin p → ι → ℝ => zs fold T W i := by
  unfold zs
  exact (Finset.measurable_sum _ fun a _ => (measurable_Ac hT i).comp (measurable_pi_apply a)).div_const _

/-- exact formula -/
lemma int_sin_sin (i j : ι) (u v : ℝ) :
    ∫ W, Real.sin (u * zs fold T W i) * Real.sin (v * zs fold T W j) ∂matLaw ι ν p =
      ((chr (colLaw ι ν) (ph fold T p i j u v) ^ p).re -
        (chr (colLaw ι ν) (ph fold T p i j u (-v)) ^ p).re) / 2 := by
  have h1 := int_cos_sum (μ := colLaw ι ν) (measurable_ph (p := p) hT i j u v) p
  have h2 := int_cos_sum (μ := colLaw ι ν) (measurable_ph (p := p) hT i j u (-v)) p
  have hm : ∀ v : ℝ, Measurable fun W : Fin p → ι → ℝ => ∑ a, ph fold T p i j u v (W a) := fun v =>
    Finset.measurable_sum _ fun a _ => (measurable_ph hT i j u v).comp (measurable_pi_apply a)
  rw [← h1, ← h2, ← integral_sub (integrable_cos (hm v)) (integrable_cos (hm (-v))), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  have e : ∀ v : ℝ, ∑ a, ph fold T p i j u v (W a) = u * zs fold T W i - v * zs fold T W j := by
    intro v
    unfold ph zs
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]; ring
  show Real.sin (u * zs fold T W i) * Real.sin (v * zs fold T W j) =
    (Real.cos (∑ a, ph fold T p i j u v (W a)) - Real.cos (∑ a, ph fold T p i j u (-v) (W a))) / 2
  rw [e, e, Real.cos_sub, neg_mul, sub_neg_eq_add, Real.cos_add]; ring

include hν
variable {b : ℕ} (hcard : ∀ k, #{i | fold i = k} = b) {i j : ι} (hij : fold i ≠ fold j)
  (hp : 1 ≤ p) (ht : TailBd fold ν T p τ)
include hcard hij hp ht

/-- **joint sine moment of two scores in different folds** -/
theorem sin_pair_le (hb : 1 ≤ b) (u v : ℝ) :
    |∫ W, Real.sin (u * zs fold T W i) * Real.sin (v * zs fold T W j) ∂matLaw ι ν p -
      u * v * (∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν) * Real.exp (-((u ^ 2 + v ^ 2) / 2))| ≤
      1 / b * (|u| * |v|) * (((1 + |u|) * (1 + |v|)) ^ 4 *
        (18 * τ ^ 2 + 4 * τ + 1 / b + 1 / p)) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hτ := ht.nonneg
  have hsb : 1 / √(b:ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 hb0)]
    exact Real.one_le_sqrt.2 (by exact_mod_cast hb)
  have hsb0 : 0 ≤ 1 / √(b:ℝ) := by positivity
  have hsb2 : 1 / √(b:ℝ) * (1 / √(b:ℝ)) = 1 / b := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hb0.le]
  set x := chr (colLaw ι ν) (ph fold T p i j u v) with hx
  set x' := chr (colLaw ι ν) (ph fold T p i j u (-v)) with hx'
  set s := ∫ w, Real.sin (u / √(p:ℝ) * Ac fold T i w) * Real.sin (v / √(p:ℝ) * Ac fold T j w)
    ∂colLaw ι ν with hs
  set r := ∫ w, Real.cos (u / √(p:ℝ) * Ac fold T i w) * Real.sin (v / √(p:ℝ) * Ac fold T j w)
    ∂colLaw ι ν with hr
  set c := Real.exp (-((u ^ 2 + v ^ 2) / (2 * p))) with hc
  set I3 := ∫ w, Ac fold T i w * Ac fold T j w ∂colLaw ι ν with hI3
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
  have hmi : Measurable fun w => u / √(p:ℝ) * Ac fold T i w := (measurable_Ac hT i).const_mul _
  have hmj : Measurable fun w => v / √(p:ℝ) * Ac fold T j w := (measurable_Ac hT j).const_mul _
  have hre : x.re - x'.re = 2 * s := by
    rw [hx, hx', chr_re (measurable_ph hT i j u v), chr_re (measurable_ph hT i j u (-v)),
      ← integral_sub (integrable_cos (measurable_ph hT i j u v))
        (integrable_cos (measurable_ph hT i j u (-v))), hs, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show Real.cos (ph fold T p i j u v w) - Real.cos (ph fold T p i j u (-v) w) =
      2 * (Real.sin (u / √(p:ℝ) * Ac fold T i w) * Real.sin (v / √(p:ℝ) * Ac fold T j w))
    rw [ph_neg, Real.cos_add]; unfold ph; rw [Real.cos_sub]; ring
  have him : x.im - x'.im = -(2 * r) := by
    rw [hx, hx', chr_im (measurable_ph hT i j u v), chr_im (measurable_ph hT i j u (-v)),
      ← integral_sub (integrable_sin (measurable_ph hT i j u v))
        (integrable_sin (measurable_ph hT i j u (-v))), hr, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show Real.sin (ph fold T p i j u v w) - Real.sin (ph fold T p i j u (-v) w) =
      -(2 * (Real.cos (u / √(p:ℝ) * Ac fold T i w) * Real.sin (v / √(p:ℝ) * Ac fold T j w)))
    rw [ph_neg, Real.sin_add]; unfold ph; rw [Real.sin_sub]; ring
  -- imaginary parts and radii
  set Z := τ * (|u| * |v|) * ((1 + |u|) + (1 + |v|)) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set R := 8 * ((τ * |u| * (1 + |u|)) ^ 2 + (τ * |v| * (1 + |v|)) ^ 2) + 1 / b * (|u| * |v|) +
        (u ^ 2 + v ^ 2) ^ 2 / (8 * p) with hR
  have hR0 : 0 ≤ R := by positivity
  have k1 := im_le hν hT hcard hij hp ht hb u v
  have k2 := im_le hν hT hcard hij hp ht hb u (-v)
  have k3 := re_le hν hT hcard hij hp ht hb u v
  have k4 := re_le hν hT hcard hij hp ht hb u (-v)
  rw [abs_neg] at k2 k4
  rw [neg_sq] at k4
  have him1 : |x.im| ≤ 1 / √(b:ℝ) * Z / p := by rw [le_div_iff₀ hp0, mul_comm]; exact k1
  have him2 : |x'.im| ≤ 1 / √(b:ℝ) * Z / p := by rw [le_div_iff₀ hp0, mul_comm]; exact k2
  have hrad : ∀ y : ℂ, (p:ℝ) * |y.re - c| ≤ R → (p:ℝ) * |y.im| ≤ 1 / √(b:ℝ) * Z →
      (p:ℝ) * ‖y - c‖ ≤ R + Z := by
    intro y h1 h2
    have h3 := Complex.norm_le_abs_re_add_abs_im (y - c)
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h3
    calc _ ≤ (p:ℝ) * (|y.re - c| + |y.im|) := mul_le_mul_of_nonneg_left h3 hp0.le
      _ = (p:ℝ) * |y.re - c| + (p:ℝ) * |y.im| := mul_add _ _ _
      _ ≤ R + 1 / √(b:ℝ) * Z := add_le_add h1 h2
      _ ≤ R + 1 * Z := by gcongr
      _ = _ := by rw [one_mul]
  have main := pow_diff_le (norm_chr_le _) (norm_chr_le _) hp hc0 hc1 hre him
    (hrad x k3 k1) (hrad x' k4 k2) him1 him2
  rw [int_sin_sin hT i j u v]
  -- replace `p s c^(p-1)` by the limit
  have hcp : c ^ (p - 1) * c = Real.exp (-((u ^ 2 + v ^ 2) / 2)) := by
    rw [← pow_succ, Nat.sub_add_cancel hp, hc, ← Real.exp_natCast_mul]
    congr 1; field_simp
  have hcq0 : 0 ≤ c ^ (p - 1) := pow_nonneg hc0 _
  have hcq1 : c ^ (p - 1) ≤ 1 := pow_le_one₀ hc0 hc1
  have h1c : 1 - c ≤ (u ^ 2 + v ^ 2) / (2 * p) := by
    have := Real.one_sub_le_exp_neg ((u ^ 2 + v ^ 2) / (2 * p)); linarith
  have hcov : |I3| ≤ 1 / b := cov_abs_le hν hT hcard hij
  have hs1 : (p:ℝ) * |s| ≤ 1 / b * (|u| * |v|) := s1_le hν hT hcard hij hp u v
  have hr1 : (p:ℝ) * |r| ≤ 1 / √(b:ℝ) * (τ * |u| * (1 + |u|) * |v|) := c1_le hν hT hcard hij hp u v ht
  have hs2 : |(p:ℝ) * s - u * v * I3| ≤ 1 / b * (τ * |u| * |v| * ((1 + |u|) + (1 + |v|))) :=
    s1_sub_le hν hT hcard hij hp u v ht
  have hlast : |(p:ℝ) * s * c ^ (p - 1) - u * v * I3 * Real.exp (-((u ^ 2 + v ^ 2) / 2))| ≤
      1 / b * (τ * |u| * |v| * ((1 + |u|) + (1 + |v|))) +
        |u| * |v| * (1 / b) * ((u ^ 2 + v ^ 2) / (2 * p)) := by
    rw [← hcp]
    have e : (p:ℝ) * s * c ^ (p - 1) - u * v * I3 * (c ^ (p - 1) * c) =
        ((p:ℝ) * s - u * v * I3) * c ^ (p - 1) + u * v * I3 * (c ^ (p - 1) * (1 - c)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hcq0]
      calc _ ≤ |(p:ℝ) * s - u * v * I3| * 1 := by gcongr
        _ ≤ _ := by rw [mul_one]; exact hs2
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hcq0 (by linarith : 0 ≤ 1 - c))]
      have : c ^ (p - 1) * (1 - c) ≤ (u ^ 2 + v ^ 2) / (2 * p) := by
        calc _ ≤ 1 * (1 - c) := by gcongr
          _ ≤ _ := by rw [one_mul]; exact h1c
      have h0 : 0 ≤ c ^ (p - 1) * (1 - c) := mul_nonneg hcq0 (by linarith)
      gcongr
  have hr2 : |r| * ((p:ℝ) ^ 2 * (1 / √(b:ℝ) * Z / p)) ≤ 1 / b * (|u| * |v|) *
      (τ * (1 + |u|) * Z) := by
    calc |r| * ((p:ℝ) ^ 2 * (1 / √(b:ℝ) * Z / p)) = ((p:ℝ) * |r|) * (1 / √(b:ℝ) * Z) := by
          field_simp
      _ ≤ (1 / √(b:ℝ) * (τ * |u| * (1 + |u|) * |v|)) * (1 / √(b:ℝ) * Z) := by gcongr
      _ = (1 / √(b:ℝ) * (1 / √(b:ℝ))) * ((|u| * |v|) * (τ * (1 + |u|) * Z)) := by ring
      _ = _ := by rw [hsb2]; ring
  have hs3 : (p:ℝ) * |s| * (R + Z) ≤ 1 / b * (|u| * |v|) * (R + Z) := by gcongr
  have hcol := collect (m := |u|) (l := |v|) (τ := τ) (B := 1 / b) (P := 1 / p) (abs_nonneg u)
    (abs_nonneg v) hτ (by positivity) (by positivity)
  have hfac : 0 ≤ 1 / (b:ℝ) * (|u| * |v|) := by positivity
  have hfin := mul_le_mul_of_nonneg_left hcol hfac
  have e2 : ((x ^ p).re - (x' ^ p).re) / 2 - u * v * I3 * Real.exp (-((u ^ 2 + v ^ 2) / 2)) =
      (((x ^ p).re - (x' ^ p).re) / 2 - (p:ℝ) * s * c ^ (p - 1)) +
      ((p:ℝ) * s * c ^ (p - 1) - u * v * I3 * Real.exp (-((u ^ 2 + v ^ 2) / 2))) := by ring
  rw [e2]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ((p:ℝ) * |s| * (R + Z) + |r| * ((p:ℝ) ^ 2 * (1 / √(b:ℝ) * Z / p))) +
        (1 / b * (τ * |u| * |v| * ((1 + |u|) + (1 + |v|))) +
          |u| * |v| * (1 / b) * ((u ^ 2 + v ^ 2) / (2 * p))) := add_le_add main hlast
    _ ≤ (1 / b * (|u| * |v|) * (R + Z) + 1 / b * (|u| * |v|) * (τ * (1 + |u|) * Z)) +
        (1 / b * (τ * |u| * |v| * ((1 + |u|) + (1 + |v|))) +
          |u| * |v| * (1 / b) * ((u ^ 2 + v ^ 2) / (2 * p))) := by gcongr
    _ = 1 / b * (|u| * |v|) * ((8 * ((τ * |u| * (1 + |u|)) ^ 2 + (τ * |v| * (1 + |v|)) ^ 2) +
          1 / b * (|u| * |v|) + (|u| ^ 2 + |v| ^ 2) ^ 2 * (1 / p / 8) +
          τ * (|u| * |v|) * ((1 + |u|) + (1 + |v|))) +
        τ * (1 + |u|) * (τ * (|u| * |v|) * ((1 + |u|) + (1 + |v|))) +
        τ * ((1 + |u|) + (1 + |v|)) + (|u| ^ 2 + |v| ^ 2) * (1 / p / 2)) := by
          rw [hR, hZ, sq_abs, sq_abs]; ring
    _ ≤ _ := hfin

end NoSignal
