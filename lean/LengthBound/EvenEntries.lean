import LengthBound.Scaled
/-! # The numbers of the two pairs of three by three matrices: entries

When the new fold takes 20 rows from each of ten folds of 200 rows, the covariance matrices of the 2,200 observations are determined by a block
`foldBlock` for one fold and a block `crossBlock` for two different folds, see `EvenMatrix`. For the second learner the entries are explicit
rational numbers; for the first one three numbers are only known to lie in short intervals. The traces of the powers of
`1 - U₁⁻¹ U₀` are bounded by moving each entry to a decimal centre: the error of the `k`-th power of a matrix is at most
`(B + E) ^ k - B ^ k`, where `B` bounds the entries of the centre and `E` the distance to it (`abs_pow_sub_pow_entry_le`). -/

open Matrix

namespace LengthBound

/-- One fold: the 180 rows left out of the new fold, the 20 rows in it, the same 20 rows scored by the new model. -/
def foldBlock (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + 180 * 1000, 60 * 1000, 0; 60 * 1000, 1 + 20 * 1000, r; 0, r, 1 + 20 * 1000]

/-- Two different folds. -/
def crossBlock (c₀ c₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![180 * c₀, 60 * c₀, 60 * c₁; 60 * c₀, 20 * c₀, 0; 60 * c₁, 0, 20 * 1000]

section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma abs_pow_entry_le {C B : Matrix n n ℝ} (h : ∀ i j, |C i j| ≤ B i j) (k : ℕ) : ∀ i j, |(C ^ k) i j| ≤ (B ^ k) i j := by
  induction k with
  | zero => intro i j; by_cases e : i = j <;> simp [e]
  | succ k ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (ih i l) (h l j) (abs_nonneg _) ((abs_nonneg _).trans (ih i l))

/-- The powers of two matrices whose entries are close. -/
lemma abs_pow_sub_pow_entry_le {A C B E : Matrix n n ℝ} (hC : ∀ i j, |C i j| ≤ B i j) (hA : ∀ i j, |A i j - C i j| ≤ E i j) (k : ℕ) :
    ∀ i j, |(A ^ k) i j - (C ^ k) i j| ≤ ((B + E) ^ k) i j - (B ^ k) i j := by
  have hA' : ∀ i j, |A i j| ≤ (B + E) i j := fun i j => by
    rw [Matrix.add_apply]
    calc |A i j| = |C i j + (A i j - C i j)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hC i j) (hA i j))
  induction k with
  | zero => intro i j; simp
  | succ k ih =>
    intro i j
    have e1 : (A ^ (k + 1)) i j - (C ^ (k + 1)) i j
        = ∑ l, (((A ^ k) i l - (C ^ k) i l) * A l j + (C ^ k) i l * (A l j - C l j)) := by
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e2 : ((B + E) ^ (k + 1)) i j - (B ^ (k + 1)) i j
        = ∑ l, ((((B + E) ^ k) i l - (B ^ k) i l) * (B + E) l j + (B ^ k) i l * E l j) := by
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [Matrix.add_apply]; ring
    rw [e1, e2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => (abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul]
    have b := abs_pow_entry_le hC k i l
    exact add_le_add (mul_le_mul (ih i l) (hA' l j) (abs_nonneg _) ((abs_nonneg _).trans (ih i l)))
      (mul_le_mul b (hA l j) (abs_nonneg _) ((abs_nonneg _).trans b))

lemma abs_trace_pow_sub_le {A C B E : Matrix n n ℝ} (hC : ∀ i j, |C i j| ≤ B i j) (hA : ∀ i j, |A i j - C i j| ≤ E i j) (k : ℕ) :
    |(A ^ k).trace - (C ^ k).trace| ≤ ((B + E) ^ k).trace - (B ^ k).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_pow_sub_pow_entry_le hC hA k i i)

end

/-! ### The second learner: explicit rational numbers -/

/-- The curve of the second learner at `1620`, and its increments at `1600` and at `1620`. -/
lemma opponent_numbers (ϱ₁ : ℕ → ℝ)
    (hϱ₁ : ∀ c : ℕ, ϱ₁ c = 0.18 * ((c.choose 5 : ℝ) / (Nat.choose 1800 5 : ℝ)) + 0.82 * ((c.choose 6 : ℝ) / (Nat.choose 1800 6 : ℝ))) :
    ϱ₁ 1620 = 1510250681607822 / 2788498659448375 ∧ ϱ₁ 1601 - ϱ₁ 1600 = 35773084797801 / 19519490616138625 ∧
    ϱ₁ 1621 - ϱ₁ 1620 = 434149168609233 / 223079892755870000 := by
  simp only [hϱ₁]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

section
variable {r₁ d₀ d₁ : ℝ} (hr₁ : r₁ = 1510250681607822 / 2788498659448375) (hd₀ : d₀ = 35773084797801 / 19519490616138625)
  (hd₁ : d₁ = 434149168609233 / 223079892755870000)
include hr₁ hd₀ hd₁

lemma inv_trivial_block : (foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁)⁻¹ =
    (6476039808410157205738836797291785333842370923212104523277 : ℝ)⁻¹ •
      !![647633229010593996870663579525039375536212008352626409200, -1942802548556887809708588962315814188831063288425498799400,
          1858025016419053144370078284225081325770235386018500;
        -1942802548556887809708588962315814188831063288425498799400, 5828440025276707560184157913231274342282064964822618906425,
          -5574673157172548086626933985427720087856585475818000;
        1858025016419053144370078284225081325770235386018500, -5574673157172548086626933985427720087856585475818000,
          32380042474813589090623060919790460850307801863750000] := by
  subst hr₁ hd₀ hd₁
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [foldBlock, crossBlock, Matrix.mul_apply, Fin.sum_univ_three]

lemma inv_standard_block : (foldBlock r₁ - crossBlock d₀ d₁)⁻¹ =
    (67675663460754162209568320678700365172878866026139551 : ℝ)⁻¹ •
      !![9714129372417082490231790185008921970191180189227600, -29141389166100111918646472769913651646657341500400200,
          16917289375183543518599156762237972624047888290400500;
        -29141389166100111918646472769913651646657341500400200, 87424554417391357104685345793800752413803793647737275,
          -50751961033776085205729685998234199108622940155614000;
        16917289375183543518599156762237972624047888290400500, -50751961033776085205729685998234199108622940155614000,
          97138347189805915715818674667492375925189128691250000] := by
  subst hr₁ hd₀ hd₁
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [foldBlock, crossBlock, Matrix.mul_apply, Fin.sum_univ_three]

/-- The variance of the error given all observations, under the second learner. -/
lemma conditional_variance_ge : 4.29 ≤ 1 + 1800 * d₀ - ![3 * (1 + 1800 * d₀), 1 + 1800 * d₀, r₁ + 1620 * d₁]
    ⬝ᵥ (foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁)⁻¹ *ᵥ ![3 * (1 + 1800 * d₀), 1 + 1800 * d₀, r₁ + 1620 * d₁] / 10 := by
  rw [inv_trivial_block hr₁ hd₀ hd₁, hr₁, hd₀, hd₁]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ### The first learner: three numbers in short intervals -/

variable {r₀ c₀ c₁ : ℝ} (hc₀ : |1800 * c₀ - 0.388163| ≤ 0.00388163) (hc₁ : |1800 * c₁ - 0.408019| ≤ 0.00408019)
include hc₀ hc₁

/-- The entries of the trivial block are close to zero. -/
lemma trivial_block_entries (hr₀ : |r₀ - 0.545978| ≤ 0.0005) (i j : Fin 3) :
    |(1 - (foldBlock r₁ + (9 : ℝ) • crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ + (9 : ℝ) • crossBlock c₀ c₁)) i j - (0 : Matrix (Fin 3) (Fin 3) ℝ) i j|
      ≤ (!![0.000014, 0.000005, 0.094443; 0.000005, 0.000002, 0.283313; 0.000006, 0.000001, 0.000001] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [inv_trivial_block hr₁ hd₀ hd₁]
  rw [abs_le] at hr₀ hc₀ hc₁
  obtain ⟨a1, a2⟩ := hr₀; obtain ⟨b1, b2⟩ := hc₀; obtain ⟨d1, d2⟩ := hc₁
  fin_cases i <;> fin_cases j <;> norm_num [foldBlock, crossBlock, Matrix.mul_apply, Fin.sum_univ_three, abs_le] <;>
    constructor <;> linarith

/-- The entries of the standard block, for the lower half of the range of `r₀`. -/
lemma standard_block_entries_low (h₁ : 0.545478 ≤ r₀) (h₂ : r₀ ≤ 0.545978) (i j : Fin 3) :
    |(1 - (foldBlock r₁ - crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ - crossBlock c₀ c₁)) i j
        - (!![-0.02579, -0.00103, -0.01303; 0.07737, 0.0031, 0.03909; -0.14808, -0.00593, -0.02269] : Matrix (Fin 3) (Fin 3) ℝ) i j|
      ≤ (!![0.00004, 0.00007, 0.00013; 0.00011, 0.0002, 0.00039; 0.0002, 0.00037, 0.00023] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [inv_standard_block hr₁ hd₀ hd₁]
  rw [abs_le] at hc₀ hc₁
  obtain ⟨b1, b2⟩ := hc₀; obtain ⟨d1, d2⟩ := hc₁
  fin_cases i <;> fin_cases j <;> norm_num [foldBlock, crossBlock, Matrix.mul_apply, Fin.sum_univ_three, abs_le] <;>
    constructor <;> linarith

/-- The entries of the standard block, for the upper half of the range of `r₀`. -/
lemma standard_block_entries_high (h₁ : 0.545978 ≤ r₀) (h₂ : r₀ ≤ 0.546478) (i j : Fin 3) :
    |(1 - (foldBlock r₁ - crossBlock d₀ d₁)⁻¹ * (foldBlock r₀ - crossBlock c₀ c₁)) i j
        - (!![-0.02579, -0.00116, -0.01282; 0.07737, 0.00347, 0.03845; -0.14808, -0.00664, -0.02232] : Matrix (Fin 3) (Fin 3) ℝ) i j|
      ≤ (!![0.00004, 0.00007, 0.00014; 0.00011, 0.00019, 0.00039; 0.0002, 0.00037, 0.00023] : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  rw [inv_standard_block hr₁ hd₀ hd₁]
  rw [abs_le] at hc₀ hc₁
  obtain ⟨b1, b2⟩ := hc₀; obtain ⟨d1, d2⟩ := hc₁
  fin_cases i <;> fin_cases j <;> norm_num [foldBlock, crossBlock, Matrix.mul_apply, Fin.sum_univ_three, abs_le] <;>
    constructor <;> linarith

end

end LengthBound
