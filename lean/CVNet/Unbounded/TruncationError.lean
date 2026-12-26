import CVNet.Unbounded.Defs
/-! # The error of the truncation -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

theorem cut_abs_le {m : ℝ} (hm : 1 ≤ m) (s : ℝ) : |m * cutφ (s / m)| ≤ |s| := by
  have hm0 : 0 < m := by linarith
  rw [abs_mul, abs_of_pos hm0]
  calc m * |cutφ (s / m)| ≤ m * |s / m| := mul_le_mul_of_nonneg_left (abs_cutφ_le _) hm0.le
    _ = |s| := by rw [abs_div, abs_of_pos hm0]; field_simp

theorem cut_err_le {m : ℝ} (hm : 1 ≤ m) (s : ℝ) (q : ℕ) : |s - m * cutφ (s / m)| ≤ |s| ^ (q + 1) / m ^ q := by
  have hm0 : 0 < m := by linarith
  have h1 : s - m * cutφ (s / m) = m * (s / m - cutφ (s / m)) := by field_simp
  rw [h1, abs_mul, abs_of_pos hm0]
  calc m * |s / m - cutφ (s / m)| ≤ m * |s / m| ^ (q + 1) := mul_le_mul_of_nonneg_left (abs_sub_cutφ_le _ q) hm0.le
    _ = |s| ^ (q + 1) / m ^ q := by rw [abs_div, abs_of_pos hm0, div_pow, pow_succ m q]; field_simp

theorem cut_eq {m : ℝ} (hm : 1 ≤ m) {s : ℝ} (h : |s| ≤ m) : m * cutφ (s / m) = s := by
  have hm0 : 0 < m := by linarith
  rw [cutφ_eq (by rw [abs_div, abs_of_pos hm0]; exact div_le_one_of_le₀ h hm0.le)]; field_simp

theorem pow_le_one_add {t : ℝ} (ht : 0 ≤ t) {r N : ℕ} (hr : r ≤ N) : t ^ r ≤ 1 + t ^ N := by
  rcases le_total t 1 with h | h
  · have h1 : t ^ r ≤ 1 := pow_le_one₀ ht h
    have h2 : 0 ≤ t ^ N := pow_nonneg ht N
    linarith
  · have h1 : t ^ r ≤ t ^ N := pow_le_pow_right₀ h hr
    linarith

theorem abs_sum_le_card {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (h : ∀ i ∈ s, |f i| ≤ c) : |∑ i ∈ s, f i| ≤ s.card * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]

/-- Homogeneous of degree two and dominated by the square of the largest entry. -/
structure Quad {ι : Type*} (F : (ι → ℝ) → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  hom : ∀ (t : ℝ) (v : ι → ℝ), F (fun i => t * v i) = t ^ 2 * F v
  le : ∀ (v : ι → ℝ) (U : ℝ), 0 ≤ U → (∀ i, |v i| ≤ U) → |F v| ≤ c * U ^ 2

theorem Quad.diff {ι : Type*} {F : (ι → ℝ) → ℝ} {c : ℝ} (hF : Quad F c) {v w : ι → ℝ} {m U : ℝ} (hm : 0 < m) (hU : 0 ≤ U)
    (hv : ∀ i, |v i| ≤ U) (hw : ∀ i, |m * w i| ≤ U) (heq : U < m → ∀ i, m * w i = v i) (q : ℕ) :
    |F v - m ^ 2 * F w| ≤ 2 * c * U ^ (q + 2) / m ^ q := by
  have hc := hF.nonneg
  rw [← hF.hom m w]
  by_cases h : U < m
  · have h1 : (fun i => m * w i) = v := funext (heq h)
    rw [h1, sub_self, abs_zero]; positivity
  · have h1 : 1 ≤ (U / m) ^ q := one_le_pow₀ (by rw [le_div_iff₀ hm]; linarith)
    calc |F v - F (fun i => m * w i)| ≤ |F v| + |F (fun i => m * w i)| := abs_sub _ _
      _ ≤ c * U ^ 2 + c * U ^ 2 := add_le_add (hF.le v U hU hv) (hF.le _ U hU hw)
      _ = 2 * c * U ^ 2 * 1 := by ring
      _ ≤ 2 * c * U ^ 2 * (U / m) ^ q := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * c * U ^ (q + 2) / m ^ q := by rw [div_pow]; ring

section
variable {K b : ℕ}

/-- `D̂` as a function of the loss table. -/
noncomputable def dhatL (K b : ℕ) (e : Pt K b → ℝ) : ℝ :=
  (∑ k : Fin K, (∑ i : Fin b, (e (k, i) - (∑ u : Fin b, e (k, u)) / b) ^ 2) / ((b : ℝ) - 1)) / K

theorem quad_dhatL (hK : 1 ≤ K) (hb : 2 ≤ b) : Quad (dhatL K b) 8 where
  nonneg := by norm_num
  hom t v := by
    unfold dhatL
    have h1 : ∀ k : Fin K, (∑ i : Fin b, (t * v (k, i) - (∑ u : Fin b, t * v (k, u)) / b) ^ 2) / ((b : ℝ) - 1)
        = t ^ 2 * ((∑ i : Fin b, (v (k, i) - (∑ u : Fin b, v (k, u)) / b) ^ 2) / ((b : ℝ) - 1)) := by
      intro k
      have h2 : ∑ i : Fin b, (t * v (k, i) - (∑ u : Fin b, t * v (k, u)) / b) ^ 2
          = t ^ 2 * ∑ i : Fin b, (v (k, i) - (∑ u : Fin b, v (k, u)) / b) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, mul_div_assoc, ← mul_sub, mul_pow]
      rw [h2, mul_div_assoc]
    simp only [h1]
    rw [← Finset.mul_sum, mul_div_assoc]
  le v U hU hv := by
    have hb1 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    unfold dhatL
    have h1 : ∀ k : Fin K, |(∑ i : Fin b, (v (k, i) - (∑ u : Fin b, v (k, u)) / b) ^ 2) / ((b : ℝ) - 1)| ≤ 8 * U ^ 2 := by
      intro k
      have h2 : |(∑ u : Fin b, v (k, u)) / b| ≤ U := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < b), div_le_iff₀ (by linarith)]
        refine (abs_sum_le_card univ fun u _ => hv (k, u)).trans (le_of_eq ?_)
        rw [Finset.card_univ, Fintype.card_fin]; ring
      have h3 : ∀ i ∈ (univ : Finset (Fin b)), |(v (k, i) - (∑ u : Fin b, v (k, u)) / b) ^ 2| ≤ 4 * U ^ 2 := by
        intro i _
        have h4 : |v (k, i) - (∑ u : Fin b, v (k, u)) / b| ≤ 2 * U := (abs_sub _ _).trans (by linarith [hv (k, i)])
        rw [abs_pow]
        calc _ ≤ (2 * U) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
          _ = _ := by ring
      have h5 := abs_sum_le_card univ h3
      rw [Finset.card_univ, Fintype.card_fin] at h5
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < b - 1), div_le_iff₀ (by linarith)]
      refine h5.trans ?_
      have h6 : 0 ≤ U ^ 2 := sq_nonneg U
      nlinarith
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < K), div_le_iff₀ (by linarith)]
    refine (abs_sum_le_card univ fun k _ => h1 k).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]; ring

theorem center_smul (t : ℝ) (T : Pt K b → Pt K b → ℝ) (p q : Pt K b) :
    center (fun p q => t * T p q) p q = t * center T p q := by
  unfold center
  rw [← Finset.mul_sum, mul_div_assoc, ← mul_sub]

theorem abs_center_le (hb : 2 ≤ b) {T : Pt K b → Pt K b → ℝ} {U : ℝ} (q : Pt K b) (h : ∀ p, |T p q| ≤ U) (p : Pt K b) :
    |center T p q| ≤ 2 * U := by
  have hb1 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  unfold center
  have h1 : |(∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), T (p.1, u) q) / ((b : ℝ) - 1)| ≤ U := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < b - 1), div_le_iff₀ (by linarith)]
    refine (abs_sum_le_card _ fun u _ => h (p.1, u)).trans (le_of_eq ?_)
    rw [Finset.filter_ne' univ p.2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)]
    push_cast; ring
  exact (abs_sub _ _).trans (by linarith [h p])

theorem card_pt' (K b : ℕ) : ((univ : Finset (Pt K b)).card : ℝ) = (K : ℝ) * b := by
  rw [Finset.card_univ]; exact NormalApprox.card_pt

theorem Qform_err (hn : 0 < (K : ℝ) * b) {T T' : Pt K b → Pt K b → ℝ} {a d : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ p q, |T p q| ≤ a) (h2 : ∀ p q, |T' p q| ≤ a) (h3 : ∀ p q, |T p q - T' p q| ≤ d) :
    |Qform T - Qform T'| ≤ 2 * a * d * ((K : ℝ) * b) := by
  unfold Qform
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn, ← Finset.sum_sub_distrib]
  have h4 : ∀ p ∈ (univ : Finset (Pt K b)), |(∑ q : Pt K b, if p.1 = q.1 then 0 else T p q * T q p)
      - ∑ q : Pt K b, if p.1 = q.1 then 0 else T' p q * T' q p| ≤ ((K : ℝ) * b) * (2 * a * d) := by
    intro p _
    rw [← Finset.sum_sub_distrib]
    refine (abs_sum_le_card univ (c := 2 * a * d) fun q _ => ?_).trans (le_of_eq (by rw [card_pt']))
    have hd : 0 ≤ d := (abs_nonneg _).trans (h3 p q)
    split_ifs with h
    · rw [sub_zero, abs_zero]; positivity
    · have h5 : T p q * T q p - T' p q * T' q p = T p q * (T q p - T' q p) + (T p q - T' p q) * T' q p := by ring
      rw [h5]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h6 := mul_le_mul (h1 p q) (h3 q p) (abs_nonneg _) ha
      have h7 := mul_le_mul (h3 p q) (h2 q p) (abs_nonneg _) hd
      linarith
  refine (abs_sum_le_card univ h4).trans (le_of_eq ?_)
  rw [card_pt']; ring

theorem Qform_smul (t : ℝ) (T : Pt K b → Pt K b → ℝ) : Qform (fun p q => t * T p q) = t ^ 2 * Qform T := by
  unfold Qform
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · rw [mul_zero]
  · ring

theorem abs_Qform_le (hn : 0 < (K : ℝ) * b) {T : Pt K b → Pt K b → ℝ} {a : ℝ} (ha : 0 ≤ a) (h1 : ∀ p q, |T p q| ≤ a) :
    |Qform T| ≤ a ^ 2 * ((K : ℝ) * b) := by
  unfold Qform
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  have h4 : ∀ p ∈ (univ : Finset (Pt K b)), |∑ q : Pt K b, if p.1 = q.1 then 0 else T p q * T q p| ≤ ((K : ℝ) * b) * a ^ 2 := by
    intro p _
    refine (abs_sum_le_card univ (c := a ^ 2) fun q _ => ?_).trans (le_of_eq (by rw [card_pt']))
    split_ifs with h
    · rw [abs_zero]; positivity
    · rw [abs_mul, sq]; exact mul_le_mul (h1 p q) (h1 q p) (abs_nonneg _) ha
  refine (abs_sum_le_card univ h4).trans (le_of_eq ?_)
  rw [card_pt']; ring

theorem quad_Qcen (hK : 1 ≤ K) (hb : 2 ≤ b) :
    Quad (fun v : Pt K b × Pt K b → ℝ => Qform (center fun p q => v (p, q))) (4 * ((K : ℝ) * b)) where
  nonneg := by positivity
  hom t v := by
    have h1 : (center fun p q => t * v (p, q)) = fun p q => t * center (fun p q => v (p, q)) p q := by
      funext p q; exact center_smul t (fun p q => v (p, q)) p q
    show Qform (center fun p q => t * v (p, q)) = _
    rw [h1, Qform_smul]
  le v U hU hv := by
    have hn : 0 < (K : ℝ) * b := by
      have h1 : (0 : ℝ) < K := by exact_mod_cast hK
      have h2 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      positivity
    refine (abs_Qform_le hn (a := 2 * U) (by positivity) fun p q => abs_center_le hb q (fun p => hv (p, q)) p).trans (le_of_eq ?_)
    ring

theorem measurable_Qform {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Pt K b → Pt K b → ℝ} (h : ∀ p q, Measurable fun x => T x p q) :
    Measurable fun x => Qform (T x) := by
  unfold Qform
  refine (Finset.measurable_fun_sum _ fun p _ => Finset.measurable_fun_sum _ fun q _ => ?_).div_const _
  split_ifs
  · exact measurable_const
  · exact (h p q).mul (h q p)

theorem measurable_center {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Pt K b → Pt K b → ℝ} (q : Pt K b)
    (h : ∀ p, Measurable fun x => T x p q) (p : Pt K b) : Measurable fun x => center (T x) p q := by
  unfold center
  exact (h p).sub ((Finset.measurable_fun_sum _ fun u _ => h (p.1, u)).div_const _)

end

section
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ}

/-- A moment envelope. -/
structure Env (A : CVArray Z K b) (P : Measure Z) (N J : ℕ) (R : ℝ) (Y : (Pt K b → Z) → ℝ) : Prop where
  meas : Measurable Y
  one_le : ∀ x, 1 ≤ Y x
  loss_le : ∀ x p B, B.card ≤ 1 → |A.loss x p B| ≤ Y x
  int : ∀ x k B, B.card ≤ 1 → Integrable (fun ζ => |A.φ x k B ζ| ^ N) P
  risk_le : ∀ x k B, B.card ≤ 1 → ∫ ζ, |A.φ x k B ζ| ^ N ∂P ≤ Y x
  intY : Integrable (fun x => Y x ^ J) (sampleLaw K b P)
  momY : ∫ x, Y x ^ J ∂sampleLaw K b P ≤ R

/-- `A'` is `A` with the evaluation score cut off at level `m` and divided by `m`. -/
structure IsCut (A A' : CVArray Z K b) (m : ℝ) : Prop where
  one_le : 1 ≤ m
  eq : ∀ x k B ζ, A'.φ x k B ζ = cutφ (A.φ x k B ζ / m)

namespace Env
variable {A A' : CVArray Z K b} {P : Measure Z} [IsProbabilityMeasure P] {N J : ℕ} {R m : ℝ} {Y : (Pt K b → Z) → ℝ}

omit [IsProbabilityMeasure P] in
theorem int_le (E : Env A P N J R Y) {f : (Pt K b → Z) → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : k ≤ J)
    (h : ∀ x, |f x| ≤ c * Y x ^ k) : Integrable f (sampleLaw K b P) ∧ ∫ x, |f x| ∂sampleLaw K b P ≤ c * R := by
  have h1 : ∀ x, |f x| ≤ c * Y x ^ J := fun x =>
    (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (E.one_le x) hk) hc)
  have h2 : Integrable f (sampleLaw K b P) := (E.intY.const_mul c).mono' hf.aestronglyMeasurable (ae_of_all _ h1)
  refine ⟨h2, (integral_mono h2.abs (E.intY.const_mul c) h1).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left E.momY hc

omit [IsProbabilityMeasure P] in
theorem meas_phi (A : CVArray Z K b) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) : Measurable fun ζ => A.φ x k B ζ :=
  (A.meas k B).comp (measurable_const.prodMk measurable_id)

theorem int_pow (E : Env A P N J R Y) {r : ℕ} (hr : r ≤ N) (x : Pt K b → Z) (k : Fin K) {B : Finset (Pt K b)} (hB : B.card ≤ 1) :
    Integrable (fun ζ => |A.φ x k B ζ| ^ r) P ∧ ∫ ζ, |A.φ x k B ζ| ^ r ∂P ≤ 2 * Y x := by
  have h1 : ∀ ζ, |A.φ x k B ζ| ^ r ≤ 1 + |A.φ x k B ζ| ^ N := fun ζ => pow_le_one_add (abs_nonneg _) hr
  have h2 : Integrable (fun ζ => 1 + |A.φ x k B ζ| ^ N) P := (integrable_const _).add (E.int x k B hB)
  have h3 : Integrable (fun ζ => |A.φ x k B ζ| ^ r) P :=
    h2.mono' ((meas_phi A x k B).abs.pow_const r).aestronglyMeasurable (ae_of_all _ fun ζ => by
      rw [Real.norm_of_nonneg (by positivity)]; exact h1 ζ)
  refine ⟨h3, (integral_mono h3 h2 h1).trans ?_⟩
  rw [integral_add (integrable_const _) (E.int x k B hB), integral_const, probReal_univ, one_smul]
  linarith [E.risk_le x k B hB, E.one_le x]

theorem int_phi (E : Env A P N J R Y) (hN : 1 ≤ N) (x : Pt K b → Z) (k : Fin K) {B : Finset (Pt K b)} (hB : B.card ≤ 1) :
    Integrable (fun ζ => A.φ x k B ζ) P := by
  have h := (E.int_pow hN x k hB).1
  simp only [pow_one] at h
  exact (integrable_norm_iff (meas_phi A x k B).aestronglyMeasurable).mp h

omit [IsProbabilityMeasure P] in
theorem int_phi' [IsFiniteMeasure P] (hc : IsCut A A' m) (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) :
    Integrable (fun ζ => A'.φ x k B ζ) P :=
  Integrable.of_bound (meas_phi A' x k B).aestronglyMeasurable 2 (ae_of_all _ fun ζ => by
    rw [hc.eq]; exact abs_cutφ_le_two _)

theorem abs_risk_le (E : Env A P N J R Y) (hN : 1 ≤ N) (x : Pt K b → Z) (k : Fin K) {B : Finset (Pt K b)} (hB : B.card ≤ 1) :
    |A.risk P x k B| ≤ 2 * Y x := by
  have h := (E.int_pow hN x k hB).2
  simp only [pow_one] at h
  exact abs_integral_le_integral_abs.trans h

theorem abs_risk'_le (E : Env A P N J R Y) (hc : IsCut A A' m) (hN : 1 ≤ N) (x : Pt K b → Z) (k : Fin K) {B : Finset (Pt K b)}
    (hB : B.card ≤ 1) : |m * A'.risk P x k B| ≤ 2 * Y x := by
  have h := (E.int_pow hN x k hB)
  simp only [pow_one] at h
  unfold CVArray.risk
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((int_phi' hc x k B).const_mul m).abs h.1 fun ζ => ?_).trans h.2)
  show |m * A'.φ x k B ζ| ≤ |A.φ x k B ζ|
  rw [hc.eq]; exact cut_abs_le hc.one_le _

theorem risk_err (E : Env A P N J R Y) (hc : IsCut A A' m) {q : ℕ} (hq : q + 1 ≤ N) (x : Pt K b → Z) (k : Fin K)
    {B : Finset (Pt K b)} (hB : B.card ≤ 1) : |A.risk P x k B - m * A'.risk P x k B| ≤ 2 * Y x / m ^ q := by
  have hm0 : 0 < m := by linarith [hc.one_le]
  have h := E.int_pow hq x k hB
  have hi := (E.int_phi (by omega) x k hB).sub ((int_phi' (P := P) hc x k B).const_mul m)
  unfold CVArray.risk
  rw [← integral_const_mul, ← integral_sub (E.int_phi (by omega) x k hB) ((int_phi' hc x k B).const_mul m)]
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs (h.1.div_const (m ^ q)) fun ζ => ?_).trans ?_)
  · show |A.φ x k B ζ - m * A'.φ x k B ζ| ≤ |A.φ x k B ζ| ^ (q + 1) / m ^ q
    rw [hc.eq]; exact cut_err_le hc.one_le _ q
  · rw [integral_div]; exact div_le_div_of_nonneg_right h.2 (by positivity)

theorem abs_J_le (E : Env A P N J R Y) (hN : 1 ≤ N) (x : Pt K b → Z) (p : Pt K b) {B : Finset (Pt K b)} (hB : B.card ≤ 1) :
    |A.J P x p B| ≤ 3 * Y x := by
  unfold CVArray.J
  refine (abs_sub _ _).trans ?_
  linarith [E.loss_le x p B hB, E.abs_risk_le hN x p.1 hB]

theorem abs_J'_le (E : Env A P N J R Y) (hc : IsCut A A' m) (hN : 1 ≤ N) (x : Pt K b → Z) (p : Pt K b) {B : Finset (Pt K b)}
    (hB : B.card ≤ 1) : |m * A'.J P x p B| ≤ 3 * Y x := by
  unfold CVArray.J
  rw [mul_sub]
  refine (abs_sub _ _).trans ?_
  have h1 : |m * A'.loss x p B| ≤ Y x := by
    unfold CVArray.loss; rw [hc.eq]
    exact (cut_abs_le hc.one_le _).trans (E.loss_le x p B hB)
  linarith [E.abs_risk'_le hc hN x p.1 hB]

theorem J_err (E : Env A P N J R Y) (hc : IsCut A A' m) {q : ℕ} (hq : q + 1 ≤ N) (x : Pt K b → Z) (p : Pt K b)
    {B : Finset (Pt K b)} (hB : B.card ≤ 1) : |A.J P x p B - m * A'.J P x p B| ≤ 3 * Y x ^ (q + 1) / m ^ q := by
  have hm0 : 0 < m := by linarith [hc.one_le]
  unfold CVArray.J
  have h1 : |A.loss x p B - m * A'.loss x p B| ≤ Y x ^ (q + 1) / m ^ q := by
    unfold CVArray.loss; rw [hc.eq]
    refine (cut_err_le hc.one_le _ q).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_left₀ (abs_nonneg _) (E.loss_le x p B hB) _
  have h2 := E.risk_err hc hq x p.1 hB
  have h3 : A.loss x p B - A.risk P x p.1 B - m * (A'.loss x p B - A'.risk P x p.1 B)
      = (A.loss x p B - m * A'.loss x p B) - (A.risk P x p.1 B - m * A'.risk P x p.1 B) := by ring
  rw [h3]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h4 : Y x ≤ Y x ^ (q + 1) := le_self_pow₀ (E.one_le x) (by omega)
  linarith

end Env
end

end CVNet
