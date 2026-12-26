import NoSignal.VarianceBound

/-! Deterministic part of the nearest-mean theorem: `h` symmetric, zero inside a fold, all row
norms close to a common value `s`. -/

set_option linter.unusedSectionVars false

namespace NoSignal
open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- squared relative deviation of the squared row norm from `s` -/
noncomputable def devV (h : ι → ι → ℝ) (s : ℝ) (i : ι) : ℝ := ((∑ j, h i j ^ 2) / s - 1) ^ 2
/-- fourth powers of a row, relative to `s²` -/
noncomputable def devD (h : ι → ι → ℝ) (s : ℝ) (i : ι) : ℝ := (∑ j, h i j ^ 4) / s ^ 2
/-- inner product of two rows, relative to `s` -/
noncomputable def devN (h : ι → ι → ℝ) (s : ℝ) (i j : ι) : ℝ := (∑ m, h i m * h j m) / s

lemma devV_nonneg (h : ι → ι → ℝ) (s : ℝ) (i : ι) : 0 ≤ devV h s i := sq_nonneg _
lemma devD_nonneg (h : ι → ι → ℝ) (s : ℝ) (i : ι) : 0 ≤ devD h s i :=
  div_nonneg (sum_nonneg fun j _ => by positivity) (sq_nonneg _)

/-- a row with small squared norm has a large deviation -/
lemma one_le_devV {h : ι → ι → ℝ} {s : ℝ} (hs : 0 < s) {i : ι} (hi : ∑ j, h i j ^ 2 < s / 2) :
    1 ≤ 4 * devV h s i := by
  unfold devV
  have h1 : (∑ j, h i j ^ 2) / s < 1 / 2 := by rw [div_lt_iff₀ hs]; linarith
  nlinarith

lemma nrm_sq (h : ι → ι → ℝ) (i j : ι) : nrm h i j ^ 2 = h i j ^ 2 / ∑ m, h i m ^ 2 := by
  unfold nrm
  rw [div_pow, Real.sq_sqrt (sum_nonneg fun m _ => sq_nonneg _)]

lemma sum_mul_le_card (h : ι → ι → ℝ) :
    ∑ i, ∑ j, nrm h i j * nrm h j i ≤ (Fintype.card ι : ℝ) :=
  (sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_abs_self _).trans
    (sum_abs_mul_le (nrm_sq_sum_le h))

/-- the reciprocal weight sum is close to the number of points -/
lemma card_sub_sum_mul_le {h : ι → ι → ℝ} (hsym : ∀ i j, h i j = h j i) {s : ℝ} (hs : 0 < s) :
    (Fintype.card ι : ℝ) - ∑ i, ∑ j, nrm h i j * nrm h j i ≤ 3 * ∑ i, devV h s i := by
  set v : ι → ℝ := fun i => ∑ m, h i m ^ 2 with hv
  have hv0 : ∀ i, 0 ≤ v i := fun i => sum_nonneg fun m _ => sq_nonneg _
  set r : ι → ℝ := fun i => (√(v i))⁻¹ with hr
  set c : ℝ := (√s)⁻¹ with hc
  have hw : ∀ i j, nrm h i j = h i j * r i := fun i j => by simp only [nrm, hr, hv]; rw [div_eq_mul_inv]
  have h1 : ∀ i j, h i j ^ 2 * (r i ^ 2 / 2 - (r i - c) ^ 2) + h j i ^ 2 * (r j ^ 2 / 2 - (r j - c) ^ 2)
      ≤ nrm h i j * nrm h j i := by
    intro i j
    rw [hw, hw, hsym j i]
    have : h i j * r i * (h i j * r j) - (h i j ^ 2 * (r i ^ 2 / 2 - (r i - c) ^ 2) +
        h i j ^ 2 * (r j ^ 2 / 2 - (r j - c) ^ 2)) = h i j ^ 2 * ((r i + r j - 2 * c) ^ 2 / 2) := by ring
    have h2 : 0 ≤ h i j ^ 2 * ((r i + r j - 2 * c) ^ 2 / 2) := by positivity
    linarith
  have h2 : ∑ i, ∑ j, (h i j ^ 2 * (r i ^ 2 / 2 - (r i - c) ^ 2) +
      h j i ^ 2 * (r j ^ 2 / 2 - (r j - c) ^ 2)) = ∑ i, v i * (r i ^ 2 - 2 * (r i - c) ^ 2) := by
    simp_rw [sum_add_distrib]
    rw [sum_comm (f := fun i j => h j i ^ 2 * (r j ^ 2 / 2 - (r j - c) ^ 2)), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]
    show v i * _ + v i * _ = _
    ring
  have h3 : ∀ i, 1 - 3 * devV h s i ≤ v i * (r i ^ 2 - 2 * (r i - c) ^ 2) := by
    intro i
    have hd : devV h s i = (v i / s - 1) ^ 2 := rfl
    rw [hd]
    rcases eq_or_lt_of_le (hv0 i) with h0 | h0
    · rw [← h0]; norm_num
    · have ha : 0 < √(v i) := Real.sqrt_pos.2 h0
      have hb : 0 < √s := Real.sqrt_pos.2 hs
      have ha2 : √(v i) ^ 2 = v i := Real.sq_sqrt h0.le
      have hb2 : √s ^ 2 = s := Real.sq_sqrt hs.le
      set u := √(v i) / √s with hu
      have hu0 : 0 ≤ u := by positivity
      have e1 : v i * r i ^ 2 = 1 := by
        simp only [hr]; rw [inv_pow, ha2]; exact mul_inv_cancel₀ h0.ne'
      have e2 : v i * (r i - c) ^ 2 = (1 - u) ^ 2 := by
        simp only [hr, hc, hu]
        nth_rw 1 [← ha2]
        field_simp
      have e3 : v i / s = u ^ 2 := by rw [hu, div_pow, ha2, hb2]
      have e4 : v i * (r i ^ 2 - 2 * (r i - c) ^ 2) = 1 - 2 * (1 - u) ^ 2 := by
        rw [mul_sub, e1, ← e2]; ring
      rw [e4, e3]
      have e5 : (u ^ 2 - 1) ^ 2 = (1 - u) ^ 2 * (1 + u) ^ 2 := by ring
      have e6 : (1 - u) ^ 2 * 1 ≤ (1 - u) ^ 2 * (1 + u) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      nlinarith [sq_nonneg (1 - u)]
  have h4 : ∑ i, (1 - 3 * devV h s i) ≤ ∑ i, ∑ j, nrm h i j * nrm h j i :=
    (sum_le_sum fun i _ => h3 i).trans (h2 ▸ sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one] at h4
  linarith

lemma corr_nrm_sq_le_one (h : ι → ι → ℝ) (i j : ι) : corr (nrm h) i j ^ 2 ≤ 1 := by
  unfold corr
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have h1 := nrm_sq_sum_le h i
  have h2 := nrm_sq_sum_le h j
  have h3 : 0 ≤ ∑ m, nrm h j m ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  exact (mul_le_of_le_one_left h3 h1).trans h2

lemma corr_nrm_sq (h : ι → ι → ℝ) {s : ℝ} (hs : 0 < s) (i j : ι) :
    corr (nrm h) i j ^ 2 = devN h s i j ^ 2 * (s / (∑ m, h i m ^ 2) * (s / ∑ m, h j m ^ 2)) := by
  have h1 : corr (nrm h) i j = (∑ m, h i m * h j m) / (√(∑ m, h i m ^ 2) * √(∑ m, h j m ^ 2)) := by
    unfold corr nrm
    rw [sum_div]
    refine sum_congr rfl fun m _ => ?_
    rw [div_mul_div_comm]
  rw [h1, div_pow, mul_pow, Real.sq_sqrt (sum_nonneg fun m _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun m _ => sq_nonneg _)]
  unfold devN
  rw [div_pow, div_mul_div_comm, div_mul_div_comm, ← sq s, mul_comm (s ^ 2),
    mul_div_mul_right _ _ (by positivity)]

/-- squared correlations of reciprocal pairs are small on average -/
lemma sum_corr_le {fold : ι → κ} {h : ι → ι → ℝ} (hh : ∀ i j, fold i = fold j → h i j = 0)
    (hsym : ∀ i j, h i j = h j i) {s : ℝ} (hs : 0 < s) {τ : ℝ} (hτ : 0 < τ) :
    ∑ i, ∑ j, (nrm h j i * corr (nrm h) i j) ^ 2 ≤
      4 * ∑ j, devV h s j + τ * ∑ i, devD h s i +
        (1 / τ) * (Fintype.card ι * (4 * ∑ i, devV h s i) +
          4 * ∑ i, ∑ j, if fold i = fold j then 0 else devN h s i j ^ 2) := by
  have key : ∀ i j, (nrm h j i * corr (nrm h) i j) ^ 2 ≤
      4 * devV h s j * nrm h j i ^ 2 + τ * (h i j ^ 4 / s ^ 2) +
        (1 / τ) * (4 * devV h s i + 4 * if fold i = fold j then 0 else devN h s i j ^ 2) := by
    intro i j
    have hVi := devV_nonneg h s i
    have hVj := devV_nonneg h s j
    have hN : (0:ℝ) ≤ if fold i = fold j then 0 else devN h s i j ^ 2 := by
      split_ifs
      · exact le_rfl
      · positivity
    have t1 : 0 ≤ 4 * devV h s j * nrm h j i ^ 2 := by positivity
    have t2 : 0 ≤ τ * (h i j ^ 4 / s ^ 2) := by positivity
    have t3 : 0 ≤ (1 / τ) * (4 * devV h s i + 4 * if fold i = fold j then 0 else devN h s i j ^ 2) := by
      positivity
    have hc1 := corr_nrm_sq_le_one h i j
    have hc0 := sq_nonneg (corr (nrm h) i j)
    rw [mul_pow]
    by_cases hf : fold i = fold j
    · have : nrm h j i = 0 := by unfold nrm; rw [hh j i hf.symm, zero_div]
      rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      rw [this] at t1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at t1
      linarith
    by_cases hj : ∑ m, h j m ^ 2 < s / 2
    · have h1 := one_le_devV hs hj
      have h2 : nrm h j i ^ 2 * corr (nrm h) i j ^ 2 ≤ nrm h j i ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hc1 (sq_nonneg _)
      have h3 : nrm h j i ^ 2 * 1 ≤ nrm h j i ^ 2 * (4 * devV h s j) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      linarith
    · have hj' : s / 2 ≤ ∑ m, h j m ^ 2 := not_lt.1 hj
      set a := h i j ^ 2 / s with ha
      have ha0 : 0 ≤ a := by positivity
      have h1 : nrm h j i ^ 2 ≤ 2 * a := by
        rw [nrm_sq, hsym j i, ha, div_le_iff₀ (by linarith)]
        have : h i j ^ 2 = 2 * (h i j ^ 2 / s) * (s / 2) := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left hj' (show 0 ≤ 2 * (h i j ^ 2 / s) by positivity)]
      have h2 : corr (nrm h) i j ^ 2 ≤
          4 * devV h s i + 4 * if fold i = fold j then 0 else devN h s i j ^ 2 := by
        by_cases hi : ∑ m, h i m ^ 2 < s / 2
        · have := one_le_devV hs hi
          linarith
        · have hi' : s / 2 ≤ ∑ m, h i m ^ 2 := not_lt.1 hi
          rw [ite_eq_right hf, corr_nrm_sq h hs]
          have e1 : s / ∑ m, h i m ^ 2 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          have e2 : s / ∑ m, h j m ^ 2 ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          have e3 : 0 ≤ s / ∑ m, h j m ^ 2 := div_nonneg hs.le (by linarith)
          have e4 : s / (∑ m, h i m ^ 2) * (s / ∑ m, h j m ^ 2) ≤ 2 * 2 :=
            mul_le_mul e1 e2 e3 (by norm_num)
          have := mul_le_mul_of_nonneg_left e4 (sq_nonneg (devN h s i j))
          linarith
      set c := corr (nrm h) i j ^ 2 with hc
      set M := 4 * devV h s i + 4 * if fold i = fold j then 0 else devN h s i j ^ 2 with hM
      have h3 : nrm h j i ^ 2 * c ≤ 2 * a * c := mul_le_mul_of_nonneg_right h1 hc0
      have h4 : 2 * a * c ≤ τ * a ^ 2 + 1 / τ * c ^ 2 := by
        have : 0 ≤ 1 / τ * (τ * a - c) ^ 2 := by positivity
        have e : 1 / τ * (τ * a - c) ^ 2 = τ * a ^ 2 + 1 / τ * c ^ 2 - 2 * a * c := by
          field_simp
          ring
        linarith
      have h5 : 1 / τ * c ^ 2 ≤ 1 / τ * M := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
      have h6 : a ^ 2 = h i j ^ 4 / s ^ 2 := by rw [ha, div_pow]; ring
      rw [h6] at h4
      linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => key i j).trans ?_
  simp_rw [sum_add_distrib, ← mul_sum]
  have e1 : ∑ i, ∑ j, 4 * devV h s j * nrm h j i ^ 2 ≤ 4 * ∑ j, devV h s j := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_left (nrm_sq_sum_le h j)
      (show 0 ≤ 4 * devV h s j by have := devV_nonneg h s j; positivity)
    linarith
  have e2 : ∑ i, ∑ j, h i j ^ 4 / s ^ 2 = ∑ i, devD h s i := by
    refine sum_congr rfl fun i _ => ?_
    unfold devD; rw [sum_div]
  have e3 : ∑ i, ∑ j, (4 * devV h s i + 4 * if fold i = fold j then 0 else devN h s i j ^ 2) =
      Fintype.card ι * (4 * ∑ i, devV h s i) +
          4 * ∑ i, ∑ j, if fold i = fold j then 0 else devN h s i j ^ 2 := by
    simp_rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [e2, e3]
  linarith

/-- `A` against the plain reciprocal weight sum -/
lemma abs_factorA_sub_le [Nonempty ι] {fold : ι → κ} {h : ι → ι → ℝ}
    (hh : ∀ i j, fold i = fold j → h i j = 0) :
    |factorA h - (∑ i, ∑ j, nrm h i j * nrm h j i) / Fintype.card ι| ≤
      √(Fintype.card κ) * √((∑ i, ∑ j, (nrm h j i * corr (nrm h) i j) ^ 2) / Fintype.card ι) := by
  have hn : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hw : ∀ i j, fold i = fold j → nrm h i j = 0 := fun i j hij => by
    unfold nrm; rw [hh i j hij, zero_div]
  have hle := nrm_sq_sum_le h
  have h1 : ∀ i j, |nrm h i j * nrm h j i / √(1 - corr (nrm h) i j ^ 2) - nrm h i j * nrm h j i| ≤
      |nrm h i j * nrm h j i| * |corr (nrm h) i j| / √(1 - corr (nrm h) i j ^ 2) := by
    intro i j
    rcases eq_or_ne (nrm h i j) 0 with h0 | h0
    · simp [h0]
    · have hlt := corr_sq_lt_one hw hle h0
      set ρ := corr (nrm h) i j with hρ
      have hq : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by linarith)
      have hq2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
      set q := √(1 - ρ ^ 2) with hqdef
      have hq1 : q ≤ 1 := by nlinarith [sq_nonneg ρ]
      have e : nrm h i j * nrm h j i / q - nrm h i j * nrm h j i =
          nrm h i j * nrm h j i * ((1 - q) / q) := by field_simp
      rw [e, abs_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (div_nonneg (by linarith) hq.le)]
      have hρ1 : |ρ| ≤ 1 := by
        rw [← sq_abs] at hlt; nlinarith [abs_nonneg ρ]
      have : 1 - q ≤ |ρ| := by
        have h5 : |ρ| ^ 2 ≤ |ρ| := by nlinarith [abs_nonneg ρ]
        rw [sq_abs] at h5
        nlinarith
      gcongr
  have h2 := sum_div_sqrt_le hw hle (univ ×ˢ univ) univ (fun q _ => mem_univ _) (corr (nrm h))
  rw [sum_product, sum_product] at h2
  have h3 : |(∑ i, ∑ j, nrm h i j * nrm h j i / √(1 - corr (nrm h) i j ^ 2)) -
      ∑ i, ∑ j, nrm h i j * nrm h j i| ≤ √(Fintype.card ι * Fintype.card κ) *
        √(∑ i, ∑ j, (nrm h j i * corr (nrm h) i j) ^ 2) := by
    rw [← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j _ => h1 i j)).trans ?_)
    rw [card_univ] at h2
    exact h2
  have h4 : factorA h = (∑ i, ∑ j, nrm h i j * nrm h j i / √(1 - corr (nrm h) i j ^ 2)) /
      Fintype.card ι := rfl
  rw [h4, ← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine h3.trans (le_of_eq ?_)
  have hsq : √(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ) = Fintype.card ι :=
    Real.mul_self_sqrt hn.le
  have hpos : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 hn
  rw [Real.sqrt_mul hn.le, Real.sqrt_div' _ hn.le]
  set a := √(Fintype.card ι : ℝ) with ha
  rw [← hsq]
  field_simp

/-- number of rows whose largest normalized weight may exceed `η` -/
lemma card_bad_le {h : ι → ι → ℝ} {s : ℝ} (hs : 0 < s) {η : ℝ} (hη : 0 < η) :
    ∃ G : Finset ι, (∀ i ∈ G, 0 < ∑ m, h i m ^ 2 ∧ ∀ l, |nrm h i l| ≤ η) ∧
      (#(univ \ G) : ℝ) ≤ 4 * ∑ i, devV h s i + 4 / η ^ 4 * ∑ i, devD h s i := by
  classical
  refine ⟨univ.filter fun i => s / 2 ≤ ∑ m, h i m ^ 2 ∧ devD h s i ≤ η ^ 4 / 4, fun i hi => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
    have hv : 0 < ∑ m, h i m ^ 2 := by linarith
    refine ⟨hv, fun l => ?_⟩
    refine abs_le_of_sq_le_sq ?_ hη.le
    rw [nrm_sq, div_le_iff₀ hv]
    have h3 : h i l ^ 4 / s ^ 2 ≤ η ^ 4 / 4 := by
      refine le_trans ?_ h2
      unfold devD
      gcongr
      exact single_le_sum (f := fun j => h i j ^ 4) (fun j _ => by positivity) (mem_univ l)
    have h4 : h i l ^ 2 ≤ η ^ 2 / 2 * s := by
      rw [div_le_iff₀ (by positivity)] at h3
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (h i l ^ 2) ^ 2 = h i l ^ 4 := by ring
        _ ≤ η ^ 4 / 4 * s ^ 2 := h3
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg η)]
  · have h5 : ∀ i ∈ univ \ (univ.filter fun i => s / 2 ≤ ∑ m, h i m ^ 2 ∧ devD h s i ≤ η ^ 4 / 4),
        (1:ℝ) ≤ 4 * devV h s i + 4 / η ^ 4 * devD h s i := by
      intro i hi
      have hi' : ¬ (s / 2 ≤ ∑ m, h i m ^ 2 ∧ devD h s i ≤ η ^ 4 / 4) := by
        simpa using (mem_sdiff.1 hi).2
      have hD := devD_nonneg h s i
      have hV := devV_nonneg h s i
      have hη4 : 0 < η ^ 4 := by positivity
      by_cases h6 : s / 2 ≤ ∑ m, h i m ^ 2
      · have h7 : η ^ 4 / 4 < devD h s i := by
          by_contra h8; exact hi' ⟨h6, not_lt.1 h8⟩
        have h8 : 4 / η ^ 4 * (η ^ 4 / 4) ≤ 4 / η ^ 4 * devD h s i :=
          mul_le_mul_of_nonneg_left h7.le (by positivity)
        have h9 : 4 / η ^ 4 * (η ^ 4 / 4) = 1 := by field_simp
        linarith
      · have := one_le_devV hs (not_le.1 h6)
        have h8 : 0 ≤ 4 / η ^ 4 * devD h s i := by positivity
        linarith
    calc (#(univ \ (univ.filter fun i => s / 2 ≤ ∑ m, h i m ^ 2 ∧ devD h s i ≤ η ^ 4 / 4)) : ℝ) =
        ∑ i ∈ univ \ (univ.filter fun i => s / 2 ≤ ∑ m, h i m ^ 2 ∧ devD h s i ≤ η ^ 4 / 4), (1:ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ univ \ (univ.filter fun i => s / 2 ≤ ∑ m, h i m ^ 2 ∧ devD h s i ≤ η ^ 4 / 4),
          (4 * devV h s i + 4 / η ^ 4 * devD h s i) := sum_le_sum h5
      _ ≤ ∑ i, (4 * devV h s i + 4 / η ^ 4 * devD h s i) := by
          refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ?_
          have hD := devD_nonneg h s i
          have hV := devV_nonneg h s i
          positivity
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]

end NoSignal
