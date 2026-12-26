import NoSignal.Signs
import NoSignal.Arc

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### products of cosines against Gaussians -/

lemma abs_prod_sub_prod_le' (T : Finset ι) (f g : ι → ℝ) (hf : ∀ l ∈ T, |f l| ≤ 1)
    (hg : ∀ l ∈ T, |g l| ≤ 1) : |∏ l ∈ T, f l - ∏ l ∈ T, g l| ≤ ∑ l ∈ T, |f l - g l| := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have h1 := ih (fun l hl => hf l (mem_insert_of_mem hl)) (fun l hl => hg l (mem_insert_of_mem hl))
    have h2 := hf a (mem_insert_self a T)
    have h3 : |∏ l ∈ T, g l| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun l _ => abs_nonneg _) fun l hl => hg l (mem_insert_of_mem hl)
    have h4 : f a * ∏ l ∈ T, f l - g a * ∏ l ∈ T, g l =
        f a * (∏ l ∈ T, f l - ∏ l ∈ T, g l) + (f a - g a) * ∏ l ∈ T, g l := by ring
    rw [h4]
    calc _ ≤ |f a * (∏ l ∈ T, f l - ∏ l ∈ T, g l)| + |(f a - g a) * ∏ l ∈ T, g l| := abs_add_le _ _
      _ = |f a| * |∏ l ∈ T, f l - ∏ l ∈ T, g l| + |f a - g a| * |∏ l ∈ T, g l| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * |∏ l ∈ T, f l - ∏ l ∈ T, g l| + |f a - g a| * 1 := by gcongr
      _ ≤ _ := by linarith

lemma abs_prod_cos_sub_exp (T : Finset ι) (x : ι → ℝ) :
    |∏ l ∈ T, Real.cos (x l) - Real.exp (-(∑ l ∈ T, x l ^ 2 / 2))| ≤ ∑ l ∈ T, x l ^ 4 / 8 := by
  have h : Real.exp (-(∑ l ∈ T, x l ^ 2 / 2)) = ∏ l ∈ T, Real.exp (-(x l ^ 2 / 2)) := by
    rw [← sum_neg_distrib, Real.exp_sum]
  rw [h]
  refine (abs_prod_sub_prod_le' T _ _ (fun l _ => Real.abs_cos_le_one _) fun l _ => ?_).trans ?_
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by have := sq_nonneg (x l); linarith)
  · exact sum_le_sum fun l _ => abs_cos_sub_exp_le (x l)

/-! ### one row -/

lemma sum_pow_four_le {a : ι → ℝ} {η : ℝ} (ha : ∀ l, |a l| ≤ η) (h1 : ∑ l, a l ^ 2 = 1) :
    ∑ l, a l ^ 4 ≤ η ^ 2 := by
  calc ∑ l, a l ^ 4 ≤ ∑ l, η ^ 2 * a l ^ 2 := by
        refine sum_le_sum fun l _ => ?_
        have h : a l ^ 2 ≤ η ^ 2 := by
          rw [← sq_abs (a l)]
          exact pow_le_pow_left₀ (abs_nonneg _) (ha l) 2
        nlinarith [sq_nonneg (a l)]
    _ = η ^ 2 := by rw [← mul_sum, h1, mul_one]

/-- small-ball bound, read off from the Fourier form of the Lorentzian -/
lemma avg_lorentz_le {a : ι → ℝ} {η δ : ℝ} (hδ : 0 < δ) (ha : ∀ l, |a l| ≤ η)
    (h1 : ∑ l, a l ^ 2 = 1) :
    avg (fun s => δ ^ 2 / (δ ^ 2 + lin a s ^ 2)) ≤ δ * √(2 * Real.pi) / 2 + 3 * η ^ 2 / δ ^ 4 := by
  have hint : ∀ s : ι → Bool, Integrable
      (fun u : ℝ => Real.cos (u * lin a s) * Real.exp (-(δ * |u|))) := by
    intro s
    refine (integrable_exp_abs hδ).mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have e1 : ∀ s : ι → Bool, δ ^ 2 / (δ ^ 2 + lin a s ^ 2) =
      δ / 2 * ∫ u : ℝ, Real.cos (u * lin a s) * Real.exp (-(δ * |u|)) := by
    intro s
    rw [integral_cos_exp_abs hδ]; ring
  have e2 : avg (fun s => δ ^ 2 / (δ ^ 2 + lin a s ^ 2)) =
      δ / 2 * ∫ u : ℝ, (∏ l, Real.cos (u * a l)) * Real.exp (-(δ * |u|)) := by
    simp_rw [e1]
    rw [avg_const_mul]
    congr 1
    unfold avg
    rw [← integral_finsetSum _ fun s _ => hint s, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show (∑ s, Real.cos (u * lin a s) * Real.exp (-(δ * |u|))) / 2 ^ Fintype.card ι =
      (∏ l, Real.cos (u * a l)) * Real.exp (-(δ * |u|))
    rw [← avg_cos_lin (fun l => u * a l), ← sum_mul]
    unfold avg
    have : ∀ s, u * lin a s = lin (fun l => u * a l) s := by
      intro s; unfold lin; rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    simp_rw [this]
    ring
  have hg : Integrable (fun u : ℝ => Real.exp (-(1 / 2) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h4 := (integrable_abs_pow_exp 4 hδ).const_mul (η ^ 2 / 8)
  have e3 : ∫ u : ℝ, (∏ l, Real.cos (u * a l)) * Real.exp (-(δ * |u|)) ≤
      √(2 * Real.pi) + η ^ 2 / 8 * (2 * (Nat.factorial 4 / δ ^ (4 + 1))) := by
    calc _ ≤ ∫ u : ℝ, (Real.exp (-(1 / 2) * u ^ 2) +
          η ^ 2 / 8 * (|u| ^ 4 * Real.exp (-(δ * |u|)))) := by
          refine integral_mono ?_ (hg.add h4) fun u => ?_
          · refine (integrable_exp_abs hδ).mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
            · exact (Measurable.aestronglyMeasurable (by fun_prop))
            · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_prod]
              exact mul_le_of_le_one_left (Real.exp_pos _).le
                (prod_le_one₀ (fun l _ => abs_nonneg _) fun l _ => Real.abs_cos_le_one _)
          · show (∏ l, Real.cos (u * a l)) * Real.exp (-(δ * |u|)) ≤
              Real.exp (-(1 / 2) * u ^ 2) + η ^ 2 / 8 * (|u| ^ 4 * Real.exp (-(δ * |u|)))
            have b1 := abs_prod_cos_sub_exp univ (fun l => u * a l)
            have b2 : ∑ l, (u * a l) ^ 2 / 2 = u ^ 2 / 2 := by
              rw [← sum_div]; simp_rw [mul_pow]; rw [← mul_sum, h1, mul_one]
            have b3 : ∑ l, (u * a l) ^ 4 / 8 ≤ η ^ 2 / 8 * |u| ^ 4 := by
              have e4 : |u| ^ 4 = u ^ 4 := by
                rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
              rw [← sum_div, e4]; simp_rw [mul_pow]; rw [← mul_sum]
              have := sum_pow_four_le ha h1
              have h5 : 0 ≤ u ^ 4 := by positivity
              nlinarith
            rw [b2] at b1
            have b4 := (abs_le.1 (b1.trans b3)).2
            have b5 : Real.exp (-(u ^ 2 / 2)) = Real.exp (-(1 / 2) * u ^ 2) := by congr 1; ring
            rw [b5] at b4
            have he0 : 0 < Real.exp (-(δ * |u|)) := Real.exp_pos _
            have he1 : Real.exp (-(δ * |u|)) ≤ 1 :=
              Real.exp_le_one_iff.2 (by have := mul_nonneg hδ.le (abs_nonneg u); linarith)
            have hG : 0 < Real.exp (-(1 / 2) * u ^ 2) := Real.exp_pos _
            calc _ ≤ (Real.exp (-(1 / 2) * u ^ 2) + η ^ 2 / 8 * |u| ^ 4) *
                  Real.exp (-(δ * |u|)) := by
                  apply mul_le_mul_of_nonneg_right _ he0.le
                  linarith
              _ = Real.exp (-(1 / 2) * u ^ 2) * Real.exp (-(δ * |u|)) +
                  η ^ 2 / 8 * (|u| ^ 4 * Real.exp (-(δ * |u|))) := by ring
              _ ≤ _ := by
                  have := mul_le_of_le_one_right hG.le he1
                  linarith
      _ = _ := by
          rw [integral_add hg h4, integral_const_mul, integral_abs_pow_exp 4 hδ, integral_gaussian]
          congr 2
          ring
  rw [e2]
  calc _ ≤ δ / 2 * (√(2 * Real.pi) + η ^ 2 / 8 * (2 * (Nat.factorial 4 / δ ^ (4 + 1)))) := by
        gcongr
    _ = _ := by
        have : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
        rw [this]
        field_simp
        ring

/-! ### pairs of rows -/

lemma pair_trig {a c : ι → ℝ} {i j : ι} (hij : i ≠ j) (hai : a i = 0) (hcj : c j = 0)
    (u v : ℝ) :
    avg (fun s => sg (s i) * sg (s j) * (Real.sin (u * lin a s) * Real.sin (v * lin c s))) =
      Real.sin (u * a j) * Real.sin (v * c i) *
        ((∏ l ∈ (univ.erase i).erase j, Real.cos (u * a l - v * c l)) +
          ∏ l ∈ (univ.erase i).erase j, Real.cos (u * a l + v * c l)) / 2 := by
  have e : ∀ s : ι → Bool, sg (s i) * sg (s j) * (Real.sin (u * lin a s) * Real.sin (v * lin c s)) =
      (1 / 2) * (sg (s i) * sg (s j) * Real.cos (lin (fun l => u * a l - v * c l) s)) -
      (1 / 2) * (sg (s i) * sg (s j) * Real.cos (lin (fun l => u * a l + v * c l) s)) := by
    intro s
    have h1 : lin (fun l => u * a l - v * c l) s = u * lin a s - v * lin c s := by
      unfold lin; rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring
    have h2 : lin (fun l => u * a l + v * c l) s = u * lin a s + v * lin c s := by
      unfold lin; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [e]
  rw [avg_sub, avg_const_mul, avg_const_mul, avg_sg_sg_cos _ hij, avg_sg_sg_cos _ hij]
  simp only [hai, hcj, mul_zero, zero_sub, zero_add, sub_zero, add_zero, Real.sin_neg]
  ring

/-- the product of cosines over the other coordinates is close to the Gaussian kernel -/
lemma abs_prod_cos_sub_gq {a c : ι → ℝ} {i j : ι} (hij : i ≠ j) (hai : a i = 0) (hcj : c j = 0)
    {η : ℝ} (ha : ∀ l, |a l| ≤ η) (hc : ∀ l, |c l| ≤ η)
    (ha1 : ∑ l, a l ^ 2 = 1) (hc1 : ∑ l, c l ^ 2 = 1) (u : ℝ × ℝ) :
    |∏ l ∈ (univ.erase i).erase j, Real.cos (u.1 * a l + u.2 * c l) - gq (∑ l, a l * c l) u| ≤
      η ^ 2 * ((|u.1| ^ 2 + |u.2| ^ 2) / 2 + (|u.1| ^ 4 + |u.2| ^ 4)) := by
  set x : ι → ℝ := fun l => u.1 * a l + u.2 * c l with hx
  have hη : 0 ≤ η := (abs_nonneg _).trans (ha i)
  have hji : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  have hsum : ∑ l, x l ^ 2 = u.1 ^ 2 + 2 * (∑ l, a l * c l) * (u.1 * u.2) + u.2 ^ 2 := by
    have : ∀ l, x l ^ 2 = u.1 ^ 2 * a l ^ 2 + 2 * (u.1 * u.2) * (a l * c l) + u.2 ^ 2 * c l ^ 2 := by
      intro l; simp only [hx]; ring
    simp_rw [this]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ha1, hc1]
    ring
  have hsplit : ∑ l, x l ^ 2 / 2 =
      x i ^ 2 / 2 + (x j ^ 2 / 2 + ∑ l ∈ (univ.erase i).erase j, x l ^ 2 / 2) := by
    rw [← add_sum_erase univ (fun l => x l ^ 2 / 2) (mem_univ i),
      ← add_sum_erase (univ.erase i) (fun l => x l ^ 2 / 2) hji]
  have hgq : gq (∑ l, a l * c l) u = Real.exp (-(x i ^ 2 / 2 + x j ^ 2 / 2)) *
      Real.exp (-(∑ l ∈ (univ.erase i).erase j, x l ^ 2 / 2)) := by
    unfold gq
    rw [← Real.exp_add, ← hsum, sum_div, hsplit]
    congr 1; ring
  have hxi : x i ^ 2 ≤ η ^ 2 * |u.2| ^ 2 := by
    have h : c i ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs (c i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
    simp only [hx, hai, mul_zero, zero_add, mul_pow, sq_abs]
    nlinarith [sq_nonneg u.2]
  have hxj : x j ^ 2 ≤ η ^ 2 * |u.1| ^ 2 := by
    have h : a j ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs (a j)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
    simp only [hx, hcj, mul_zero, add_zero, mul_pow, sq_abs]
    nlinarith [sq_nonneg u.1]
  -- fourth powers
  have h4 : ∑ l ∈ (univ.erase i).erase j, x l ^ 4 / 8 ≤ η ^ 2 * (|u.1| ^ 4 + |u.2| ^ 4) := by
    calc ∑ l ∈ (univ.erase i).erase j, x l ^ 4 / 8 ≤ ∑ l, x l ^ 4 / 8 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => by positivity
      _ ≤ ∑ l, (|u.1| ^ 4 * a l ^ 4 + |u.2| ^ 4 * c l ^ 4) := by
          refine sum_le_sum fun l _ => ?_
          have e1 : |u.1| ^ 4 = u.1 ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
          have e2 : |u.2| ^ 4 = u.2 ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
          rw [e1, e2, ← mul_pow, ← mul_pow]
          simp only [hx]
          set p := u.1 * a l
          set q := u.2 * c l
          nlinarith [sq_nonneg (p - q), sq_nonneg (p + q), sq_nonneg (p ^ 2 - q ^ 2),
            sq_nonneg ((p - q) ^ 2), sq_nonneg ((p + q) ^ 2), mul_nonneg (sq_nonneg (p - q)) (sq_nonneg (p + q)),
            sq_nonneg (p ^ 2 + q ^ 2), mul_nonneg (sq_nonneg (p - q)) (add_nonneg (sq_nonneg p) (sq_nonneg q))]
      _ = |u.1| ^ 4 * ∑ l, a l ^ 4 + |u.2| ^ 4 * ∑ l, c l ^ 4 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ |u.1| ^ 4 * η ^ 2 + |u.2| ^ 4 * η ^ 2 := by
          gcongr
          · exact sum_pow_four_le ha ha1
          · exact sum_pow_four_le hc hc1
      _ = _ := by ring
  have h5 := abs_prod_cos_sub_exp ((univ.erase i).erase j) x
  have h6 : |Real.exp (-(∑ l ∈ (univ.erase i).erase j, x l ^ 2 / 2)) - gq (∑ l, a l * c l) u| ≤
      x i ^ 2 / 2 + x j ^ 2 / 2 := by
    rw [hgq]
    set E := Real.exp (-(∑ l ∈ (univ.erase i).erase j, x l ^ 2 / 2)) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ ∑ l ∈ (univ.erase i).erase j, x l ^ 2 / 2 := sum_nonneg fun l _ => by positivity
      linarith)
    have hF1 := Real.add_one_le_exp (-(x i ^ 2 / 2 + x j ^ 2 / 2))
    have hF2 : Real.exp (-(x i ^ 2 / 2 + x j ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := sq_nonneg (x i); have := sq_nonneg (x j); linarith)
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  calc _ ≤ |∏ l ∈ (univ.erase i).erase j, Real.cos (x l) -
          Real.exp (-(∑ l ∈ (univ.erase i).erase j, x l ^ 2 / 2))| +
        |Real.exp (-(∑ l ∈ (univ.erase i).erase j, x l ^ 2 / 2)) - gq (∑ l, a l * c l) u| :=
        abs_sub_le _ _ _
    _ ≤ η ^ 2 * (|u.1| ^ 4 + |u.2| ^ 4) + (η ^ 2 * |u.2| ^ 2 / 2 + η ^ 2 * |u.1| ^ 2 / 2) := by
        gcongr
        · exact h5.trans h4
        · refine h6.trans ?_
          linarith
    _ = _ := by ring

/-- the Fourier-side integrand of a pair -/
noncomputable def pairJ (a c : ι → ℝ) (i j : ι) (u : ℝ × ℝ) : ℝ :=
  Real.sin (u.1 * a j) / u.1 * (Real.sin (u.2 * c i) / u.2) *
    (((∏ l ∈ (univ.erase i).erase j, Real.cos (u.1 * a l - u.2 * c l)) +
      ∏ l ∈ (univ.erase i).erase j, Real.cos (u.1 * a l + u.2 * c l)) / 2)

lemma measurable_pairJ (a c : ι → ℝ) (i j : ι) : Measurable (pairJ a c i j) := by
  unfold pairJ; fun_prop

lemma pair_integral {a c : ι → ℝ} {i j : ι} (hij : i ≠ j) (hai : a i = 0) (hcj : c j = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    avg (fun s => sg (s i) * sg (s j) *
        ((2 * Real.arctan (lin a s / δ)) * (2 * Real.arctan (lin c s / δ)))) =
      ∫ u, pairJ a c i j u * damp δ u ∂(volume.prod volume) := by
  have hint : ∀ s : ι → Bool, Integrable (fun u : ℝ × ℝ =>
      (Real.sin (u.1 * lin a s) / u.1 * Real.exp (-(δ * |u.1|))) *
        (Real.sin (u.2 * lin c s) / u.2 * Real.exp (-(δ * |u.2|)))) (volume.prod volume) :=
    fun s => (integrable_sin_div hδ _).mul_prod (integrable_sin_div hδ _)
  have e1 : ∀ s : ι → Bool,
      sg (s i) * sg (s j) * ((2 * Real.arctan (lin a s / δ)) * (2 * Real.arctan (lin c s / δ))) =
      ∫ u : ℝ × ℝ, sg (s i) * sg (s j) *
        ((Real.sin (u.1 * lin a s) / u.1 * Real.exp (-(δ * |u.1|))) *
        (Real.sin (u.2 * lin c s) / u.2 * Real.exp (-(δ * |u.2|)))) ∂(volume.prod volume) := by
    intro s
    rw [integral_const_mul, ← integral_sin_div hδ, ← integral_sin_div hδ, ← integral_prod_mul]
  simp_rw [e1]
  unfold avg
  rw [← integral_finsetSum _ fun s _ => (hint s).const_mul _, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show (∑ s, sg (s i) * sg (s j) *
        ((Real.sin (u.1 * lin a s) / u.1 * Real.exp (-(δ * |u.1|))) *
        (Real.sin (u.2 * lin c s) / u.2 * Real.exp (-(δ * |u.2|))))) / 2 ^ Fintype.card ι = _
  have h := pair_trig hij hai hcj u.1 u.2
  unfold avg at h
  have e2 : ∑ s, sg (s i) * sg (s j) *
        ((Real.sin (u.1 * lin a s) / u.1 * Real.exp (-(δ * |u.1|))) *
        (Real.sin (u.2 * lin c s) / u.2 * Real.exp (-(δ * |u.2|)))) =
      (∑ s, sg (s i) * sg (s j) * (Real.sin (u.1 * lin a s) * Real.sin (u.2 * lin c s))) *
        (damp δ u / (u.1 * u.2)) := by
    rw [sum_mul]
    refine sum_congr rfl fun s _ => ?_
    unfold damp
    ring
  rw [e2, mul_div_right_comm, h]
  unfold pairJ
  rw [div_mul_div_comm]
  ring

/-- everything that the pair error is integrated against -/
lemma integral_poly_damp {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun u : ℝ × ℝ => (2 / 3 * (|u.1| ^ 2 + |u.2| ^ 2) + (|u.1| ^ 4 + |u.2| ^ 4)) *
        damp δ u) (volume.prod volume) ∧
      ∫ u : ℝ × ℝ, (2 / 3 * (|u.1| ^ 2 + |u.2| ^ 2) + (|u.1| ^ 4 + |u.2| ^ 4)) * damp δ u
        ∂(volume.prod volume) = 32 / (3 * δ ^ 4) + 192 / δ ^ 6 := by
  have i1 : ∀ m : ℕ, Integrable (fun u : ℝ × ℝ => (|u.1| ^ m * Real.exp (-(δ * |u.1|))) *
      Real.exp (-(δ * |u.2|))) (volume.prod volume) :=
    fun m => (integrable_abs_pow_exp m hδ).mul_prod (integrable_exp_abs hδ)
  have i2 : ∀ m : ℕ, Integrable (fun u : ℝ × ℝ => Real.exp (-(δ * |u.1|)) *
      (|u.2| ^ m * Real.exp (-(δ * |u.2|)))) (volume.prod volume) :=
    fun m => (integrable_exp_abs hδ).mul_prod (integrable_abs_pow_exp m hδ)
  have v1 : ∀ m : ℕ, ∫ u : ℝ × ℝ, (|u.1| ^ m * Real.exp (-(δ * |u.1|))) *
      Real.exp (-(δ * |u.2|)) ∂(volume.prod volume) =
        2 * (m.factorial / δ ^ (m + 1)) * (2 / δ) := by
    intro m
    rw [integral_prod_mul (fun x : ℝ => |x| ^ m * Real.exp (-(δ * |x|)))
      (fun x : ℝ => Real.exp (-(δ * |x|))), integral_abs_pow_exp m hδ, integral_exp_abs hδ]
  have v2 : ∀ m : ℕ, ∫ u : ℝ × ℝ, Real.exp (-(δ * |u.1|)) *
      (|u.2| ^ m * Real.exp (-(δ * |u.2|))) ∂(volume.prod volume) =
        (2 / δ) * (2 * (m.factorial / δ ^ (m + 1))) := by
    intro m
    rw [integral_prod_mul (fun x : ℝ => Real.exp (-(δ * |x|)))
      (fun x : ℝ => |x| ^ m * Real.exp (-(δ * |x|))), integral_abs_pow_exp m hδ,
      integral_exp_abs hδ]
  have e : ∀ u : ℝ × ℝ, (2 / 3 * (|u.1| ^ 2 + |u.2| ^ 2) + (|u.1| ^ 4 + |u.2| ^ 4)) * damp δ u =
      (2 / 3 * ((|u.1| ^ 2 * Real.exp (-(δ * |u.1|))) * Real.exp (-(δ * |u.2|))) +
        2 / 3 * (Real.exp (-(δ * |u.1|)) * (|u.2| ^ 2 * Real.exp (-(δ * |u.2|))))) +
      ((|u.1| ^ 4 * Real.exp (-(δ * |u.1|))) * Real.exp (-(δ * |u.2|)) +
        Real.exp (-(δ * |u.1|)) * (|u.2| ^ 4 * Real.exp (-(δ * |u.2|)))) := by
    intro u; unfold damp; ring
  simp_rw [e]
  have j1 : Integrable (fun u : ℝ × ℝ =>
      2 / 3 * ((|u.1| ^ 2 * Real.exp (-(δ * |u.1|))) * Real.exp (-(δ * |u.2|))) +
        2 / 3 * (Real.exp (-(δ * |u.1|)) * (|u.2| ^ 2 * Real.exp (-(δ * |u.2|)))))
      (volume.prod volume) := ((i1 2).const_mul (2 / 3)).add ((i2 2).const_mul (2 / 3))
  have j2 : Integrable (fun u : ℝ × ℝ =>
      (|u.1| ^ 4 * Real.exp (-(δ * |u.1|))) * Real.exp (-(δ * |u.2|)) +
        Real.exp (-(δ * |u.1|)) * (|u.2| ^ 4 * Real.exp (-(δ * |u.2|))))
      (volume.prod volume) := (i1 4).add (i2 4)
  refine ⟨j1.add j2, ?_⟩
  rw [integral_add j1 j2, integral_add ((i1 2).const_mul (2 / 3)) ((i2 2).const_mul (2 / 3)),
    integral_add (i1 4) (i2 4), integral_const_mul, integral_const_mul, v1, v2, v1, v2]
  have f2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  have f4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [f2, f4]
  field_simp
  ring

lemma gq_le_one' {ρ : ℝ} (hρ : |ρ| < 1) (u : ℝ × ℝ) : gq ρ u ≤ 1 := by
  refine (gq_le hρ u).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_one_iff.2
  have : 0 < (1 - |ρ|) / 2 := by linarith
  nlinarith [mul_nonneg this.le (sq_nonneg u.1), mul_nonneg this.le (sq_nonneg u.2)]

/-- the pair integrand against the Gaussian kernel -/
lemma abs_pairJ_sub {a c : ι → ℝ} {i j : ι} (hij : i ≠ j) (hai : a i = 0) (hcj : c j = 0)
    {η : ℝ} (ha : ∀ l, |a l| ≤ η) (hc : ∀ l, |c l| ≤ η)
    (ha1 : ∑ l, a l ^ 2 = 1) (hc1 : ∑ l, c l ^ 2 = 1) (_hρ : |∑ l, a l * c l| < 1)
    (u : ℝ × ℝ) (hu1 : u.1 ≠ 0) (hu2 : u.2 ≠ 0) :
    |pairJ a c i j u - a j * c i * ((gq (-∑ l, a l * c l) u + gq (∑ l, a l * c l) u) / 2)| ≤
      |a j * c i| * η ^ 2 * (2 / 3 * (|u.1| ^ 2 + |u.2| ^ 2) + (|u.1| ^ 4 + |u.2| ^ 4)) := by
  set ρ := ∑ l, a l * c l with hρdef
  have hp := abs_prod_cos_sub_gq hij hai hcj ha hc ha1 hc1 u
  have hm := abs_prod_cos_sub_gq (a := a) (c := fun l => -c l) hij hai (by simp [hcj]) ha
    (fun l => by rw [abs_neg]; exact hc l) ha1 (by simpa using hc1) u
  have hρ' : ∑ l, a l * -c l = -ρ := by simp [hρdef]
  rw [hρ'] at hm
  rw [← hρdef] at hp
  have hcong : ∏ l ∈ (univ.erase i).erase j, Real.cos (u.1 * a l + u.2 * -c l) =
      ∏ l ∈ (univ.erase i).erase j, Real.cos (u.1 * a l - u.2 * c l) :=
    prod_congr rfl fun l _ => by congr 1; ring
  rw [hcong] at hm
  set Pm := ∏ l ∈ (univ.erase i).erase j, Real.cos (u.1 * a l - u.2 * c l) with hPm
  set Pp := ∏ l ∈ (univ.erase i).erase j, Real.cos (u.1 * a l + u.2 * c l) with hPp
  have hPm1 : |Pm| ≤ 1 := by
    rw [hPm, abs_prod]; exact prod_le_one₀ (fun l _ => abs_nonneg _) fun l _ => Real.abs_cos_le_one _
  have hPp1 : |Pp| ≤ 1 := by
    rw [hPp, abs_prod]; exact prod_le_one₀ (fun l _ => abs_nonneg _) fun l _ => Real.abs_cos_le_one _
  -- write the two sine quotients as a coefficient times a sinc
  obtain ⟨S1, hS1, hS1b, hS1c⟩ : ∃ S : ℝ, Real.sin (u.1 * a j) / u.1 = a j * S ∧ |S| ≤ 1 ∧
      |S - 1| ≤ η ^ 2 * |u.1| ^ 2 / 6 := by
    rcases eq_or_ne (a j) 0 with h0 | h0
    · exact ⟨1, by simp [h0], by simp, by simp; positivity⟩
    · refine ⟨Real.sin (u.1 * a j) / (u.1 * a j), by field_simp, abs_sinc_le_one _, ?_⟩
      refine (abs_sinc_sub_one_le _ (mul_ne_zero hu1 h0)).trans ?_
      have h : a j ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs (a j)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha j) 2
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg u.1]
  obtain ⟨S2, hS2, hS2b, hS2c⟩ : ∃ S : ℝ, Real.sin (u.2 * c i) / u.2 = c i * S ∧ |S| ≤ 1 ∧
      |S - 1| ≤ η ^ 2 * |u.2| ^ 2 / 6 := by
    rcases eq_or_ne (c i) 0 with h0 | h0
    · exact ⟨1, by simp [h0], by simp, by simp; positivity⟩
    · refine ⟨Real.sin (u.2 * c i) / (u.2 * c i), by field_simp, abs_sinc_le_one _, ?_⟩
      refine (abs_sinc_sub_one_le _ (mul_ne_zero hu2 h0)).trans ?_
      have h : c i ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs (c i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg u.2]
  have hPav : |(Pm + Pp) / 2| ≤ 1 := by
    rw [abs_le] at hPm1 hPp1 ⊢
    constructor <;> linarith [hPm1.1, hPm1.2, hPp1.1, hPp1.2]
  have hPd : |(Pm + Pp) / 2 - (gq (-ρ) u + gq ρ u) / 2| ≤
      η ^ 2 * ((|u.1| ^ 2 + |u.2| ^ 2) / 2 + (|u.1| ^ 4 + |u.2| ^ 4)) := by
    rw [abs_le] at hp hm ⊢
    constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]
  have key : pairJ a c i j u - a j * c i * ((gq (-ρ) u + gq ρ u) / 2) =
      a j * c i * ((S1 - 1) * (S2 * ((Pm + Pp) / 2)) + ((S2 - 1) * ((Pm + Pp) / 2) +
        ((Pm + Pp) / 2 - (gq (-ρ) u + gq ρ u) / 2))) := by
    unfold pairJ
    rw [hS1, hS2]
    ring
  rw [key, abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc _ ≤ |(S1 - 1) * (S2 * ((Pm + Pp) / 2))| + (|(S2 - 1) * ((Pm + Pp) / 2)| +
        |(Pm + Pp) / 2 - (gq (-ρ) u + gq ρ u) / 2|) :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ η ^ 2 * |u.1| ^ 2 / 6 * 1 + (η ^ 2 * |u.2| ^ 2 / 6 * 1 +
        η ^ 2 * ((|u.1| ^ 2 + |u.2| ^ 2) / 2 + (|u.1| ^ 4 + |u.2| ^ 4))) := by
        rw [abs_mul, abs_mul (S2 - 1)]
        gcongr
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hS2b).trans hPav
    _ = _ := by ring

end NoSignal
