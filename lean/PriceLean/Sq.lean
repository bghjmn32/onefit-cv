import PriceLean.Perturb
import PriceLean.Moment
/-! # Ridge regression with the squared loss -/
open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace PriceOfTable

section Solve
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℝ}

/-- The quadratic form is nonnegative. -/
def QNonneg (G : Matrix ι ι ℝ) : Prop := ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (G *ᵥ v)

lemma quad_add (lam : ℝ) (G : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((lam • (1 : Matrix ι ι ℝ) + G) *ᵥ v) = lam * (v ⬝ᵥ v) + v ⬝ᵥ (G *ᵥ v) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

lemma dot_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _i _ => mul_self_nonneg _

lemma dot_self_pos {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dot_self_nonneg v) fun h => hv (dotProduct_self_eq_zero.1 h.symm)

lemma det_ne (hG : QNonneg G) {lam : ℝ} (hl : 0 < lam) : (lam • (1 : Matrix ι ι ℝ) + G).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 := quad_add lam G v
  rw [h0, dotProduct_zero] at h1
  have h2 := hG v
  have h3 := mul_pos hl (dot_self_pos hv)
  linarith

lemma solve_eq (hG : QNonneg G) {lam : ℝ} (hl : 0 < lam) (m : ι → ℝ) :
    (lam • (1 : Matrix ι ι ℝ) + G) *ᵥ ((lam • (1 : Matrix ι ι ℝ) + G)⁻¹ *ᵥ m) = m := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne hG hl)), Matrix.one_mulVec]

lemma solve_unique (hG : QNonneg G) {lam : ℝ} (hl : 0 < lam) {m a : ι → ℝ}
    (h : (lam • (1 : Matrix ι ι ℝ) + G) *ᵥ a = m) : (lam • (1 : Matrix ι ι ℝ) + G)⁻¹ *ᵥ m = a := by
  rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_ne hG hl)), Matrix.one_mulVec]

lemma solve_bound (hG : QNonneg G) (m : ι → ℝ) (i : ι) :
    |(((1 : ℝ) • (1 : Matrix ι ι ℝ) + G)⁻¹ *ᵥ m) i| ≤ 1 + ∑ j, m j ^ 2 := by
  set v := ((1 : ℝ) • (1 : Matrix ι ι ℝ) + G)⁻¹ *ᵥ m with hv
  have h1 := quad_add 1 G v
  rw [solve_eq hG one_pos m, one_mul] at h1
  have h2 := hG v
  have h3 : 2 * (v ⬝ᵥ m) ≤ v ⬝ᵥ v + ∑ j, m j ^ 2 := by
    have : 0 ≤ ∑ j, (v j - m j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have e : ∑ j, (v j - m j) ^ 2 = v ⬝ᵥ v + ∑ j, m j ^ 2 - 2 * (v ⬝ᵥ m) := by
      simp only [dotProduct, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have h4 : v i * v i ≤ v ⬝ᵥ v := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  have h5 : v i ^ 2 ≤ ∑ j, m j ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v i + 1), sq_nonneg (v i - 1)]

end Solve

section Learner
variable {ι : Type*} [Fintype ι]

/-- Squared loss `½(y - ⟨x,w⟩)²`. -/
noncomputable def sqLoss (w : ι → ℝ) (z : ℝ × (ι → ℝ)) : ℝ := (z.1 - ∑ i, z.2 i * w i) ^ 2 / 2

/-- Objective of ridge regression, `mean_S ½(y - ⟨x,w⟩)² + (lam/2)|w|²`. -/
noncomputable def sqObj (lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) : ℝ :=
  (S.map (sqLoss w)).sum / Multiset.card S + lam / 2 * ∑ i, w i ^ 2

/-- `mean xxᵀ` over the training sample. -/
noncomputable def gramS (S : Multiset (ℝ × (ι → ℝ))) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (S.map fun z => z.2 i * z.2 j).sum / Multiset.card S

/-- `mean y·x` over the training sample. -/
noncomputable def xyS (S : Multiset (ℝ × (ι → ℝ))) : ι → ℝ :=
  fun i => (S.map fun z => z.1 * z.2 i).sum / Multiset.card S

lemma sum_quad (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) : (S.map fun z => (∑ i, z.2 i * w i) ^ 2).sum
    = ∑ i, ∑ j, (S.map fun z => z.2 i * z.2 j).sum * (w i * w j) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma gramS_quad (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) :
    w ⬝ᵥ (gramS S *ᵥ w) = (S.map fun z => (∑ i, z.2 i * w i) ^ 2).sum / Multiset.card S := by
  rw [sum_quad, Finset.sum_div]
  simp only [dotProduct, Matrix.mulVec, gramS, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma gramS_nonneg (S : Multiset (ℝ × (ι → ℝ))) : QNonneg (gramS S) := fun w => by
  rw [gramS_quad]
  refine div_nonneg (Multiset.sum_nonneg fun x hx => ?_) (Nat.cast_nonneg _)
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hx
  exact sq_nonneg _

lemma sum_sqLoss (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) : (S.map (sqLoss w)).sum
    = (S.map fun z => z.1 ^ 2).sum / 2 - ∑ i, (S.map fun z => z.1 * z.2 i).sum * w i
      + (S.map fun z => (∑ i, z.2 i * w i) ^ 2).sum / 2 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, add_mul, Finset.sum_add_distrib, sqLoss]
    have : ∑ i, a.1 * a.2 i * w i = a.1 * ∑ i, a.2 i * w i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring

variable [DecidableEq ι]

/-- The ridge solution `(lam·I + mean xxᵀ)⁻¹ mean(y·x)`. -/
noncomputable def sqFit (lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) : ι → ℝ :=
  (lam • (1 : Matrix ι ι ℝ) + gramS S)⁻¹ *ᵥ xyS S

lemma sqObj_eq (lam : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) :
    sqObj lam S w = (S.map fun z => z.1 ^ 2).sum / 2 / Multiset.card S - w ⬝ᵥ xyS S
      + (w ⬝ᵥ ((lam • (1 : Matrix ι ι ℝ) + gramS S) *ᵥ w)) / 2 := by
  have e1 : w ⬝ᵥ xyS S = (∑ i, (S.map fun z => z.1 * z.2 i).sum * w i) / Multiset.card S := by
    simp only [dotProduct, xyS]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : w ⬝ᵥ w = ∑ i, w i ^ 2 := Finset.sum_congr rfl fun i _ => (pow_two _).symm
  rw [quad_add, gramS_quad, e1, e2, sqObj, sum_sqLoss]
  ring

lemma gramS_symm (S : Multiset (ℝ × (ι → ℝ))) (lam : ℝ) (v w : ι → ℝ) :
    v ⬝ᵥ ((lam • (1 : Matrix ι ι ℝ) + gramS S) *ᵥ w) = w ⬝ᵥ ((lam • (1 : Matrix ι ι ℝ) + gramS S) *ᵥ v) := by
  have h : (lam • (1 : Matrix ι ι ℝ) + gramS S)ᵀ = lam • (1 : Matrix ι ι ℝ) + gramS S := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, gramS, Matrix.of_apply]
    simp only [mul_comm]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, dotProduct_comm]

theorem sqFit_lt {lam : ℝ} (hl : 0 < lam) (S : Multiset (ℝ × (ι → ℝ))) {w : ι → ℝ} (hw : w ≠ sqFit lam S) :
    sqObj lam S (sqFit lam S) < sqObj lam S w := by
  set v := sqFit lam S with hv
  set M := lam • (1 : Matrix ι ι ℝ) + gramS S with hM
  have h1 : M *ᵥ v = xyS S := solve_eq (gramS_nonneg S) hl _
  obtain ⟨d, hd⟩ : ∃ d, w = v + d := ⟨w - v, by abel⟩
  have d0 : d ≠ 0 := by rintro rfl; exact hw (by rw [hd, add_zero])
  have h2 : 0 < d ⬝ᵥ (M *ᵥ d) := by
    rw [hM, quad_add]
    have := mul_pos hl (dot_self_pos d0)
    linarith [gramS_nonneg S d]
  have h3 : v ⬝ᵥ (M *ᵥ d) = d ⬝ᵥ (M *ᵥ v) := gramS_symm S lam v d
  rw [sqObj_eq, sqObj_eq, ← hM, hd]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [h3, h1]
  linarith

/-- The learning rule: ridge regression on `S`, followed by the squared loss at the test point. -/
noncomputable def sqRidge (ι : Type*) [Fintype ι] [DecidableEq ι] (lam : ℝ) : Rule (ℝ × (ι → ℝ)) :=
  fun S z => sqLoss (sqFit lam S) z

/-- Affine change of the data, `(o, x) ↦ (1/ε + εo, √lam·εx)`. -/
noncomputable def sc (lam ε : ℝ) (z : ℝ × (ι → ℝ)) : ℝ × (ι → ℝ) := (1 / ε + ε * z.1, fun i => √lam * ε * z.2 i)

/-- `mean_S (1+ε²o)x`. -/
noncomputable def mS (ε : ℝ) (S : Multiset (ℝ × (ι → ℝ))) : ι → ℝ :=
  fun i => (S.map fun z => (1 + ε ^ 2 * z.1) * z.2 i).sum / Multiset.card S

/-- `v_ε = (I + ε² mean xxᵀ)⁻¹ mean((1+ε²o)x)`. -/
noncomputable def vS (ε : ℝ) (S : Multiset (ℝ × (ι → ℝ))) : ι → ℝ :=
  ((1 : ℝ) • (1 : Matrix ι ι ℝ) + ε ^ 2 • gramS S)⁻¹ *ᵥ mS ε S

lemma smul_gram_nonneg (ε : ℝ) (S : Multiset (ℝ × (ι → ℝ))) : QNonneg (ε ^ 2 • gramS S) := fun v => by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (sq_nonneg _) (gramS_nonneg S v)

lemma sqFit_scaled {lam ε : ℝ} (hl : 0 < lam) (hε : ε ≠ 0) (S : Multiset (ℝ × (ι → ℝ))) :
    sqFit lam (S.map (sc lam ε)) = (√lam)⁻¹ • vS ε S := by
  have hs : √lam ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have ss : √lam * √lam = lam := Real.mul_self_sqrt hl.le
  have e1 : gramS (S.map (sc lam ε)) = lam • (ε ^ 2 • gramS S) := by
    ext i j
    simp only [gramS, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Multiset.map_map, Function.comp_def, sc,
      Multiset.card_map]
    have : ∀ z : ℝ × (ι → ℝ), √lam * ε * z.2 i * (√lam * ε * z.2 j) = lam * ε ^ 2 * (z.2 i * z.2 j) := fun z => by
      linear_combination (ε ^ 2 * z.2 i * z.2 j) * ss
    simp only [this]
    rw [Multiset.sum_map_mul_left]; ring
  have e2 : xyS (S.map (sc lam ε)) = √lam • mS ε S := by
    funext i
    simp only [xyS, mS, Pi.smul_apply, smul_eq_mul, Multiset.map_map, Function.comp_def, sc, Multiset.card_map]
    have : ∀ z : ℝ × (ι → ℝ), (1 / ε + ε * z.1) * (√lam * ε * z.2 i) = √lam * ((1 + ε ^ 2 * z.1) * z.2 i) := fun z => by
      field_simp
    simp only [this]
    rw [Multiset.sum_map_mul_left]; ring
  have h1 : ((1 : ℝ) • (1 : Matrix ι ι ℝ) + ε ^ 2 • gramS S) *ᵥ vS ε S = mS ε S :=
    solve_eq (smul_gram_nonneg ε S) one_pos _
  unfold sqFit
  refine solve_unique (gramS_nonneg _) hl ?_
  have e3 : lam • (1 : Matrix ι ι ℝ) + gramS (S.map (sc lam ε))
      = lam • ((1 : ℝ) • (1 : Matrix ι ι ℝ) + ε ^ 2 • gramS S) := by
    rw [e1, one_smul, smul_add]
  rw [e3, e2, Matrix.mulVec_smul, Matrix.smul_mulVec, h1, smul_smul]
  congr 1
  rw [mul_comm, ← div_eq_mul_inv, Real.div_sqrt]

/-- The residual `r = o - ⟨x, v_ε⟩`. -/
noncomputable def rS (ε : ℝ) (S : Multiset (ℝ × (ι → ℝ))) (z : ℝ × (ι → ℝ)) : ℝ := z.1 - ∑ i, z.2 i * vS ε S i

theorem sq_scaled {lam ε : ℝ} (hl : 0 < lam) (hε : ε ≠ 0) (S : Multiset (ℝ × (ι → ℝ))) (z : ℝ × (ι → ℝ)) :
    sqRidge ι lam (S.map (sc lam ε)) (sc lam ε z) = 1 / (2 * ε ^ 2) + (rS ε S z + ε ^ 2 * rS ε S z ^ 2 / 2) := by
  have hs : √lam ≠ 0 := (Real.sqrt_pos.2 hl).ne'
  have e : ∑ i, (sc lam ε z).2 i * sqFit lam (S.map (sc lam ε)) i = ε * ∑ i, z.2 i * vS ε S i := by
    rw [sqFit_scaled hl hε, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sc, Pi.smul_apply, smul_eq_mul]
    field_simp
  unfold sqRidge sqLoss
  rw [e]
  unfold rS
  simp only [sc]
  field_simp
  ring

lemma vS_zero (S : Multiset (ℝ × (ι → ℝ))) : vS 0 S = fun i => (S.map fun z => z.2 i).sum / Multiset.card S := by
  unfold vS
  rw [show ((0 : ℝ) ^ 2) • gramS S = 0 by simp, add_zero, one_smul, inv_one, Matrix.one_mulVec]
  funext i
  simp [mS]

lemma rS_zero (S : Multiset (ℝ × (ι → ℝ))) (z : ℝ × (ι → ℝ)) : rS 0 S z = ridge ι S z := by
  unfold rS ridge affLoss ridgeFit
  rw [vS_zero]
  simp only [mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

end Learner

end PriceOfTable
