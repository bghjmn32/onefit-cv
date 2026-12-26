import NoSignal.Det
import NoSignal.Feat

/-! Expectations over independent standard normal features for the rule `h i j = ⟨x_i, x_j⟩`. -/

namespace NoSignal
open MeasureTheory ProbabilityTheory Finset
open NetPrice (gs dot c4 c4_nonneg integral_sqrt_le measurable_dot dot_comm)
open PolyPrice (Mo m4 m4_eq one_le_m4)
open PriceOfTable (gaussCoord)

variable {K b p : ℕ}

/-- scores of the nearest-mean rule with `K` folds of `b` points each: inner products of the
features with those of the training points, zero inside the fold -/
noncomputable def meanRule (X : Fin K × Fin b → Fin p → ℝ) (i j : Fin K × Fin b) : ℝ :=
  if i.1 = j.1 then 0 else dot (X i) (X j)

lemma meanRule_same (X : Fin K × Fin b → Fin p → ℝ) (i j : Fin K × Fin b) (h : i.1 = j.1) :
    meanRule X i j = 0 := ite_eq_left h

lemma meanRule_symm (X : Fin K × Fin b → Fin p → ℝ) (i j : Fin K × Fin b) :
    meanRule X i j = meanRule X j i := by
  unfold meanRule
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), dot_comm]

lemma Mo.congr' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (h : Mo μ f)
    (e : ∀ x, f x = g x) : Mo μ g := by
  have : f = g := funext e
  exact this ▸ h

lemma mo_meanRule (i j : Fin K × Fin b) :
    Mo (gaussCoord (Fin K × Fin b) (Fin p)) (fun X => meanRule X i j) := by
  unfold meanRule
  by_cases h : i.1 = j.1
  · simp only [ite_eq_left h]; exact Mo.const 0
  · simp only [ite_eq_right h]; exact mo_dot_rows i j

/-- training points of `i` -/
def off (i : Fin K × Fin b) : Finset (Fin K × Fin b) := univ.filter fun j => j.1 ≠ i.1

lemma card_off (i : Fin K × Fin b) : #(off i) = (K - 1) * b := by
  have : off i = (univ.erase i.1) ×ˢ (univ : Finset (Fin b)) := by
    ext j; simp [off]
  rw [this, card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ, Fintype.card_fin,
    Fintype.card_fin]

lemma not_mem_off (i : Fin K × Fin b) : i ∉ off i := by simp [off]

lemma sum_meanRule_pow (X : Fin K × Fin b → Fin p → ℝ) (i : Fin K × Fin b) {k : ℕ} (hk : k ≠ 0) :
    ∑ j, meanRule X i j ^ k = ∑ j ∈ off i, dot (X i) (X j) ^ k := by
  unfold off
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold meanRule
  by_cases h : i.1 = j.1
  · rw [ite_eq_left h, ite_eq_right (not_not.2 h.symm), zero_pow hk]
  · rw [ite_eq_right h, ite_eq_left (Ne.symm h)]

/-- the constant `m₄ (1 + c₄)` with `m₄ = E N⁴ = 3`, `c₄ = E (N² - 1)² = 2` -/
noncomputable def cst : ℝ := m4 * (1 + c4)

lemma one_le_cst : 1 ≤ cst := by
  unfold cst; nlinarith [one_le_m4, c4_nonneg]

lemma c4_le_cst : c4 ≤ cst := by
  unfold cst; nlinarith [one_le_m4, c4_nonneg]

lemma c4_mul_le_cst : c4 * (1 + c4) ≤ cst := by
  unfold cst; rw [m4_eq]; nlinarith [c4_nonneg]

/-- number of training points as a real number -/
noncomputable def trn (K b : ℕ) : ℝ := ((K - 1 : ℕ) : ℝ) * b

/-- the small parameter of the theorem -/
noncomputable def smq (K b p : ℕ) : ℝ := cst * (1 / trn K b + 1 / p)

section
variable (hK : 2 ≤ K) (hb : 1 ≤ b) (hp : 1 ≤ p)
include hK hb

lemma trn_pos : 0 < trn K b := by
  unfold trn
  have h1 : 1 ≤ K - 1 := by omega
  have h2 : (1:ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : (1:ℝ) ≤ b := by exact_mod_cast hb
  positivity

lemma card_le_two_trn : (K:ℝ) * b ≤ 2 * trn K b := by
  unfold trn
  have h1 : K ≤ 2 * (K - 1) := by omega
  have h2 : (K:ℝ) ≤ 2 * ((K - 1 : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : (0:ℝ) ≤ b := by positivity
  nlinarith

include hp

lemma smq_pos : 0 < smq K b p := by
  have h1 := trn_pos hK hb
  have h2 := one_le_cst
  have h3 : (0:ℝ) < p := by exact_mod_cast hp
  unfold smq; positivity

/-- `E V_i ≤ q` -/
lemma integral_devV_le (i : Fin K × Fin b) :
    ∫ X, devV (meanRule X) (trn K b * p) i ∂gaussCoord (Fin K × Fin b) (Fin p) ≤ smq K b p := by
  have hL := trn_pos hK hb
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hcard : (#(off i) : ℝ) = trn K b := by rw [card_off]; unfold trn; push_cast; rfl
  have e : ∀ X : Fin K × Fin b → Fin p → ℝ, devV (meanRule X) (trn K b * p) i =
      (1 / (trn K b * p) ^ 2) * (∑ j ∈ off i, (dot (X i) (X j) ^ 2 - p)) ^ 2 := by
    intro X
    unfold devV
    rw [sum_meanRule_pow X i two_ne_zero, sum_sub_distrib, sum_const, nsmul_eq_mul, hcard]
    field_simp
  simp_rw [e]
  rw [integral_const_mul, second_moment_v (not_mem_off i), hcard]
  have h1 : 1 / (trn K b * p) ^ 2 * (trn K b * c4 * ((p:ℝ) ^ 2 + c4 * p) + trn K b ^ 2 * (c4 * p)) =
      c4 * (1 + c4 / p) / trn K b + c4 / p := by field_simp
  rw [h1]
  have h2 : c4 / p ≤ c4 := div_le_self c4_nonneg hp'
  have h3 : c4 * (1 + c4 / p) / trn K b ≤ cst / trn K b := by
    refine div_le_div_of_nonneg_right ?_ hL.le
    refine le_trans ?_ c4_mul_le_cst
    exact mul_le_mul_of_nonneg_left (by linarith) c4_nonneg
  have h4 : c4 / p ≤ cst / p := div_le_div_of_nonneg_right c4_le_cst hp0.le
  have h5 : smq K b p = cst / trn K b + cst / p := by unfold smq; ring
  rw [h5]; linarith

/-- `E D_i ≤ C / L` -/
lemma integral_devD_le (i : Fin K × Fin b) :
    ∫ X, devD (meanRule X) (trn K b * p) i ∂gaussCoord (Fin K × Fin b) (Fin p) ≤
      cst / trn K b := by
  have hL := trn_pos hK hb
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hcard : (#(off i) : ℝ) = trn K b := by rw [card_off]; unfold trn; push_cast; rfl
  have e : ∀ X : Fin K × Fin b → Fin p → ℝ, devD (meanRule X) (trn K b * p) i =
      (1 / (trn K b * p) ^ 2) * ∑ j ∈ off i, dot (X i) (X j) ^ 4 := by
    intro X
    unfold devD
    rw [sum_meanRule_pow X i four_ne_zero]
    ring
  simp_rw [e]
  rw [integral_const_mul, fourth_moment_row (not_mem_off i), hcard]
  have h1 : 1 / (trn K b * p) ^ 2 * (trn K b * m4 * ((p:ℝ) ^ 2 + c4 * p)) =
      m4 * (1 + c4 / p) / trn K b := by field_simp
  rw [h1]
  have h2 : c4 / p ≤ c4 := div_le_self c4_nonneg hp'
  have hm := one_le_m4
  refine div_le_div_of_nonneg_right ?_ hL.le
  unfold cst
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- `E N_ij² ≤ q` for points of different folds -/
lemma integral_devN_sq_le (i j : Fin K × Fin b) :
    ∫ X, (if i.1 = j.1 then 0 else devN (meanRule X) (trn K b * p) i j ^ 2)
      ∂gaussCoord (Fin K × Fin b) (Fin p) ≤ smq K b p := by
  have hL := trn_pos hK hb
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  by_cases hij : i.1 = j.1
  · simp only [ite_eq_left hij, integral_zero]; exact (smq_pos hK hb hp).le
  simp only [ite_eq_right hij]
  set S : Finset (Fin K × Fin b) := univ.filter fun m => i.1 ≠ m.1 ∧ j.1 ≠ m.1 with hS
  have hcard : (#S : ℝ) ≤ trn K b := by
    have h1 : S ⊆ off i := by
      intro m hm
      have := (mem_filter.1 hm).2.1
      exact mem_filter.2 ⟨mem_univ _, Ne.symm this⟩
    have h2 := card_le_card h1
    rw [card_off] at h2
    unfold trn
    exact_mod_cast h2
  have hS0 : (0:ℝ) ≤ #S := by positivity
  have hi : i ∉ S := by simp [hS]
  have hj : j ∉ S := by simp [hS]
  have hne : i ≠ j := fun h => hij (by rw [h])
  have e : ∀ X : Fin K × Fin b → Fin p → ℝ, devN (meanRule X) (trn K b * p) i j ^ 2 =
      (1 / (trn K b * p) ^ 2) * (∑ m ∈ S, dot (X i) (X m) * dot (X j) (X m)) ^ 2 := by
    intro X
    unfold devN
    have : ∑ m, meanRule X i m * meanRule X j m = ∑ m ∈ S, dot (X i) (X m) * dot (X j) (X m) := by
      rw [hS, sum_filter]
      refine sum_congr rfl fun m _ => ?_
      unfold meanRule
      by_cases h1 : i.1 = m.1
      · have h3 : ¬ (i.1 ≠ m.1 ∧ j.1 ≠ m.1) := fun h => h.1 h1
        rw [ite_eq_left h1, ite_eq_right h3, zero_mul]
      · by_cases h2 : j.1 = m.1
        · have h3 : ¬ (i.1 ≠ m.1 ∧ j.1 ≠ m.1) := fun h => h.2 h2
          rw [ite_eq_left h2, ite_eq_right h3, mul_zero]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨h1, h2⟩]
    rw [this]; ring
  simp_rw [e]
  rw [integral_const_mul]
  have hm := one_le_m4
  have hc := c4_nonneg
  have h0 := second_moment_N (p := p) hne hi hj
  have h1 : #S * m4 * ((p:ℝ) ^ 2 + c4 * p) + (#S:ℝ) ^ 2 * p ≤
      trn K b * m4 * ((p:ℝ) ^ 2 + c4 * p) + trn K b ^ 2 * p := by gcongr
  have h2 : 1 / (trn K b * p) ^ 2 * (trn K b * m4 * ((p:ℝ) ^ 2 + c4 * p) + trn K b ^ 2 * p) =
      m4 * (1 + c4 / p) / trn K b + 1 / p := by field_simp
  have h3 : c4 / p ≤ c4 := div_le_self c4_nonneg hp'
  have h4 : m4 * (1 + c4 / p) / trn K b ≤ cst / trn K b := by
    refine div_le_div_of_nonneg_right ?_ hL.le
    unfold cst
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : (1:ℝ) / p ≤ cst / p := div_le_div_of_nonneg_right one_le_cst hp0.le
  have h6 : smq K b p = cst / trn K b + cst / p := by unfold smq; ring
  have h7 := mul_le_mul_of_nonneg_left (h0.trans h1)
    (show 0 ≤ 1 / (trn K b * p) ^ 2 by positivity)
  rw [h2] at h7
  rw [h6]; linarith

end

end NoSignal
