import Ladder.AnyEffects
/-! # The disagreement envelope, for every learner

For every `K`-fold procedure (`Ladder.KFold`) with square-integrable losses:

* `s2_eq_D_add_C`: `s² = D + C`;
* `C_identity`: `C = (K-1)/2 · meanGap - (2K)⁻¹ ∑_{k ≠ l} (common k l + asym k l / b)`; the last sum is what the envelope drops;
* `disagreement_envelope`: `|C| ≤ (K-1)/2 · meanGap` and `|C| ≤ (K-1) · D`.

No symmetry of the learner, no stability, no bound on the loss is assumed, and the folds may be treated differently. -/

open MeasureTheory ProbabilityTheory Finset
set_option linter.unusedSectionVars false

namespace Ladder
namespace KFold
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {K b : ℕ} (A : KFold Z Ω K b) {P : Measure Z} {ν : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hA : A.SqInt P ν)
include hA

/-! ## Two folds -/

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] hA in
lemma infl_eq (k l : Fin K) (s : (Pt K b → Z) × Ω) : A.infl P k l s.1 s.2 = ∑ i : Fin b, diag (k, i) (A.U P k l) s := rfl

lemma memLp_dU (k l : Fin K) (i : Fin b) : MemLp (diag (k, i) (A.U P k l)) 2 ((dataLaw K b P).prod ν) :=
  memLp_diag P ν (A.U_free rfl) (A.measurable_U P k l) (A.memLp_U hA k l)

lemma memLp_infl (k l : Fin K) : MemLp (fun s : (Pt K b → Z) × Ω => A.infl P k l s.1 s.2) 2 ((dataLaw K b P).prod ν) :=
  memLp_finsetSum _ fun i _ => A.memLp_dU hA k l i

lemma dU_orth (k l : Fin K) {i j : Fin b} (hij : i ≠ j) :
    ∫ s, diag (k, i) (A.U P k l) s * diag (k, j) (A.U P k l) s ∂(dataLaw K b P).prod ν = 0 := by
  have hne : ((k, j) : Pt K b) ≠ (k, i) := fun e => hij (congrArg Prod.snd e).symm
  have hf : Free ((k, i) : Pt K b) (A.U P k l) := A.U_free (p := (k, i)) rfl
  have hi : Integrable (fun s => diag (k, i) (A.U P k l) s * diag (k, j) (A.U P k l) s) ((dataLaw K b P).prod ν) :=
    int_mul (A.memLp_dU hA k l i) (A.memLp_dU hA k l j)
  have hH : ∀ (x : Pt K b → Z) (z : Z) (r : Ω),
      diag (k, j) (A.U P k l) (Function.update x (k, i) z, r) = diag (k, j) (A.U P k l) (x, r) := fun x z r => by
    show A.U P k l (Function.update x (k, i) z, (r, Function.update x (k, i) z (k, j))) = A.U P k l (x, (r, x (k, j)))
    rw [Function.update_of_ne hne]
    exact hf x z r _
  exact orth_diag P ν (p := (k, i)) (φ := A.U P k l) (H := diag (k, j) (A.U P k l)) hf hi (A.U_mean hA k l) hH

lemma infl_sq (k l : Fin K) : ∫ s, A.infl P k l s.1 s.2 ^ 2 ∂(dataLaw K b P).prod ν
    = b * ∫ q, A.U P k l q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) := by
  have h1 : ∀ i ∈ (univ : Finset (Fin b)), ∀ j ∈ (univ : Finset (Fin b)), i ≠ j →
      ∫ s, diag (k, i) (A.U P k l) s * diag (k, j) (A.U P k l) s ∂(dataLaw K b P).prod ν = 0 :=
    fun i _ j _ hij => A.dU_orth hA k l hij
  have h2 := integral_sq_sum_orth (μ := (dataLaw K b P).prod ν) (univ : Finset (Fin b))
    (f := fun i => diag (k, i) (A.U P k l)) (fun i _ => A.memLp_dU hA k l i) h1
  refine h2.trans ?_
  have h3 : ∀ i : Fin b, ∫ s, diag (k, i) (A.U P k l) s ^ 2 ∂(dataLaw K b P).prod ν
      = ∫ q, A.U P k l q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) := fun i =>
    integral_diag_sq P ν (A.U_free rfl) (A.measurable_U P k l)
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The mean product of the held-out totals of two folds is the mean product of their mutual effects. -/
lemma fold_cross {k l : Fin K} (h : k ≠ l) :
    ∑ i : Fin b, ∑ j : Fin b, ∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν
      = ∫ s, A.infl P k l s.1 s.2 * A.infl P l k s.1 s.2 ∂(dataLaw K b P).prod ν := by
  simp only [A.infl_eq]
  rw [integral_sum_mul_sum univ univ (fun i _ => A.memLp_dU hA k l i) fun j _ => A.memLp_dU hA l k j]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => A.J_cross hA (p := (k, i)) (q := (l, j)) h

/-- Orthogonal decomposition of the disagreement. -/
lemma gap_eq (k l : Fin K) : A.gap P ν k l = ∫ q, A.U P k l q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)
    + ∫ q, A.U P l k q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) + A.common P ν k l := by
  have mu := A.memLp_U hA k l
  have mv := A.memLp_U hA l k
  have mw : MemLp (fun q => A.M P k l q - A.M P l k q) 2 ((dataLaw K b P).prod (ν.prod P)) :=
    (A.memLp_M hA k l).sub (A.memLp_M hA l k)
  have c1 : ∀ᵐ q ∂(dataLaw K b P).prod (ν.prod P), ∫ y, A.U P k l (put (foldSet K b l) q.1 y, q.2) ∂dataLaw K b P = 0 :=
    avgOver_sub P (ν.prod P) (foldSet K b l) ((A.memLp_F hA k).integrable one_le_two)
  have c2 : ∀ᵐ q ∂(dataLaw K b P).prod (ν.prod P), ∫ y, A.U P l k (put (foldSet K b k) q.1 y, q.2) ∂dataLaw K b P = 0 :=
    avgOver_sub P (ν.prod P) (foldSet K b k) ((A.memLp_F hA l).integrable one_le_two)
  have z1 : ∫ q, A.U P k l q * A.U P l k q ∂(dataLaw K b P).prod (ν.prod P) = 0 :=
    orth_put P (ν.prod P) (foldSet K b l) (int_mul mu mv) c1 fun x y r => A.U_put x y r
  have z2 : ∫ q, A.U P k l q * (A.M P k l q - A.M P l k q) ∂(dataLaw K b P).prod (ν.prod P) = 0 :=
    orth_put P (ν.prod P) (foldSet K b l) (int_mul mu mw) c1 fun x y r => by
      rw [A.M_put (Or.inr rfl), A.M_put (Or.inl rfl)]
  have z3 : ∫ q, A.U P l k q * (A.M P k l q - A.M P l k q) ∂(dataLaw K b P).prod (ν.prod P) = 0 :=
    orth_put P (ν.prod P) (foldSet K b k) (int_mul mv mw) c2 fun x y r => by
      rw [A.M_put (Or.inl rfl), A.M_put (Or.inr rfl)]
  have e : ∀ q : (Pt K b → Z) × (Ω × Z), (A.cent P k q.1 q.2.1 q.2.2 - A.cent P l q.1 q.2.1 q.2.2) ^ 2
      = (A.U P k l q ^ 2 + A.U P l k q ^ 2 + (A.M P k l q - A.M P l k q) ^ 2)
        + ((-2) * (A.U P k l q * A.U P l k q) + 2 * (A.U P k l q * (A.M P k l q - A.M P l k q))
          + (-2) * (A.U P l k q * (A.M P k l q - A.M P l k q))) := fun q => by
    have e1 : A.cent P k q.1 q.2.1 q.2.2 = A.U P k l q + A.M P k l q := by unfold U; rw [sub_add_cancel]; rfl
    have e2 : A.cent P l q.1 q.2.1 q.2.2 = A.U P l k q + A.M P l k q := by unfold U; rw [sub_add_cancel]; rfl
    rw [e1, e2]; ring
  have i1 := mu.integrable_sq
  have i2 := mv.integrable_sq
  have i3 := mw.integrable_sq
  have j1 := (int_mul mu mv).const_mul (-2)
  have j2 := (int_mul mu mw).const_mul 2
  have j3 := (int_mul mv mw).const_mul (-2)
  have hc : A.common P ν k l = ∫ q, (A.M P k l q - A.M P l k q) ^ 2 ∂(dataLaw K b P).prod (ν.prod P) := rfl
  unfold gap
  simp only [e]
  rw [integral_comb6 i1 i2 i3 j1 j2 j3, integral_const_mul, integral_const_mul, integral_const_mul, z1, z2, z3, hc]
  ring

/-- **Two folds, exactly**: the mean product of the held-out totals in terms of the disagreement. -/
theorem pair_identity {k l : Fin K} (h : k ≠ l) :
    ∑ i : Fin b, ∑ j : Fin b, ∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν
      = (b * (A.gap P ν k l - A.common P ν k l) - A.asym P ν k l) / 2 := by
  have mx := A.memLp_infl hA k l
  have my := A.memLp_infl hA l k
  have e : ∀ s : (Pt K b → Z) × Ω, (A.infl P k l s.1 s.2 - A.infl P l k s.1 s.2) ^ 2
      = (A.infl P k l s.1 s.2 ^ 2 + A.infl P l k s.1 s.2 ^ 2) + (-2) * (A.infl P k l s.1 s.2 * A.infl P l k s.1 s.2) :=
    fun s => by ring
  have h1 : A.asym P ν k l = b * ∫ q, A.U P k l q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)
      + b * ∫ q, A.U P l k q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)
      + (-2) * ∫ s, A.infl P k l s.1 s.2 * A.infl P l k s.1 s.2 ∂(dataLaw K b P).prod ν := by
    unfold asym
    simp only [e]
    rw [integral_comb3 mx.integrable_sq my.integrable_sq ((int_mul mx my).const_mul _), integral_const_mul,
      A.infl_sq hA, A.infl_sq hA]
  rw [A.fold_cross hA h, A.gap_eq hA k l, h1]
  ring

omit hA in
lemma common_nonneg (k l : Fin K) : 0 ≤ A.common P ν k l := integral_nonneg fun _ => sq_nonneg _
omit hA in
lemma asym_nonneg (k l : Fin K) : 0 ≤ A.asym P ν k l := integral_nonneg fun _ => sq_nonneg _
omit hA in
lemma gap_nonneg (k l : Fin K) : 0 ≤ A.gap P ν k l := integral_nonneg fun _ => sq_nonneg _

lemma abs_fold_cross_le {k l : Fin K} (h : k ≠ l) :
    |∑ i : Fin b, ∑ j : Fin b, ∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν|
      ≤ b * (∫ q, A.U P k l q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) + ∫ q, A.U P l k q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)) / 2 := by
  have mx := A.memLp_infl hA k l
  have my := A.memLp_infl hA l k
  rw [A.fold_cross hA h, mul_add, ← A.infl_sq hA, ← A.infl_sq hA, ← integral_add mx.integrable_sq my.integrable_sq]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_div]
  refine integral_mono (int_mul mx my).abs ((mx.integrable_sq.add my.integrable_sq).div_const _) fun s => ?_
  show |A.infl P k l s.1 s.2 * A.infl P l k s.1 s.2| ≤ (A.infl P k l s.1 s.2 ^ 2 + A.infl P l k s.1 s.2 ^ 2) / 2
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (A.infl P k l s.1 s.2 + A.infl P l k s.1 s.2)]
  · nlinarith [sq_nonneg (A.infl P k l s.1 s.2 - A.infl P l k s.1 s.2)]

/-- **One pair of folds**: the covariance of the held-out totals is at most `b/2` times the disagreement. -/
theorem abs_pair_le_gap {k l : Fin K} (h : k ≠ l) :
    |∑ i : Fin b, ∑ j : Fin b, ∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν|
      ≤ b / 2 * A.gap P ν k l := by
  refine (A.abs_fold_cross_le hA h).trans ?_
  rw [A.gap_eq hA k l]
  have h1 := A.common_nonneg (P := P) (ν := ν) k l
  have h2 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith [mul_nonneg h2 h1]

lemma U_sq_le (k l : Fin K) : ∫ q, A.U P k l q ^ 2 ∂(dataLaw K b P).prod (ν.prod P)
    ≤ ∫ q, A.F P k q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) := by
  have mu := A.memLp_U hA k l
  have mm := A.memLp_M hA k l
  have c1 : ∀ᵐ q ∂(dataLaw K b P).prod (ν.prod P), ∫ y, A.U P k l (put (foldSet K b l) q.1 y, q.2) ∂dataLaw K b P = 0 :=
    avgOver_sub P (ν.prod P) (foldSet K b l) ((A.memLp_F hA k).integrable one_le_two)
  have z1 : ∫ q, A.U P k l q * A.M P k l q ∂(dataLaw K b P).prod (ν.prod P) = 0 :=
    orth_put P (ν.prod P) (foldSet K b l) (int_mul mu mm) c1 fun x y r => A.M_put (Or.inr rfl) x y r
  have e : ∀ q : (Pt K b → Z) × (Ω × Z), A.F P k q ^ 2 = (A.U P k l q ^ 2 + A.M P k l q ^ 2) + 2 * (A.U P k l q * A.M P k l q) :=
    fun q => by unfold U; ring
  simp only [e]
  rw [integral_comb3 mu.integrable_sq mm.integrable_sq ((int_mul mu mm).const_mul _), integral_const_mul, z1]
  have : 0 ≤ ∫ q, A.M P k l q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) := integral_nonneg fun _ => sq_nonneg _
  linarith

/-! ## Summing over folds -/

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] hA in
lemma C_eq_folds : A.C P ν = (∑ k, ∑ l, if k = l then 0 else
    ∑ i : Fin b, ∑ j : Fin b, ∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν) / ((K : ℝ) * b) := by
  unfold C
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : k = l
  · simp [h]
  · simp [h]

/-- **The envelope is an identity with two nonnegative terms left out** (`b ≥ 1`, `K ≥ 2`):
`C = (K-1)/2 · meanGap - (2K)⁻¹ ∑_{k ≠ l} (common k l + asym k l / b)`. -/
theorem C_identity (hK : 2 ≤ K) (hb : 1 ≤ b) : A.C P ν = ((K : ℝ) - 1) / 2 * A.meanGap P ν
    - (∑ k, ∑ l, if k = l then 0 else (A.common P ν k l + A.asym P ν k l / b)) / (2 * K) := by
  have hK0 : (K : ℝ) ≠ 0 := by have : K ≠ 0 := by omega
                               exact_mod_cast this
  have hK1 : (K : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ K := by exact_mod_cast hK
                                   linarith
  have hb0 : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  have e : ∀ k l : Fin K, (if k = l then (0 : ℝ) else
      ∑ i : Fin b, ∑ j : Fin b, ∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν)
      = b / 2 * (if k = l then 0 else A.gap P ν k l) - b / 2 * (if k = l then 0 else (A.common P ν k l + A.asym P ν k l / b)) := by
    intro k l
    by_cases h : k = l
    · simp [h]
    · simp only [h, ite_false]
      rw [A.pair_identity hA h]
      field_simp
      ring
  rw [A.C_eq_folds]
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold meanGap
  field_simp

/-- **The disagreement envelope, for every learner.** For every `K`-fold procedure with square-integrable losses, the cross-fold
part of the variance is at most `(K-1)/2` times the mean disagreement of two fold models on one fresh observation,
and at most `(K-1)` times the within-fold part. -/
theorem disagreement_envelope (hK : 2 ≤ K) (hb : 1 ≤ b) :
    |A.C P ν| ≤ ((K : ℝ) - 1) / 2 * A.meanGap P ν ∧ |A.C P ν| ≤ ((K : ℝ) - 1) * A.D P ν := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := mul_pos hK0 hb0
  constructor
  · rw [A.C_eq_folds, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    have h1 : |∑ k, ∑ l, if k = l then (0 : ℝ) else
        ∑ i : Fin b, ∑ j : Fin b, ∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν|
        ≤ ∑ k, ∑ l, b / 2 * (if k = l then 0 else A.gap P ν k l) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
      by_cases h : k = l
      · simp [h]
      · simp only [h, ite_false]; exact A.abs_pair_le_gap hA h
    refine h1.trans (le_of_eq ?_)
    simp only [← Finset.mul_sum]
    unfold meanGap
    field_simp
  · rw [A.C_eq_folds, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    set V : Fin K → ℝ := fun k => ∫ q, A.F P k q ^ 2 ∂(dataLaw K b P).prod (ν.prod P) with hV
    have h1 : |∑ k, ∑ l, if k = l then (0 : ℝ) else
        ∑ i : Fin b, ∑ j : Fin b, ∫ s, A.J P s.1 s.2 (k, i) * A.J P s.1 s.2 (l, j) ∂(dataLaw K b P).prod ν|
        ≤ ∑ k, ∑ l, if k = l then 0 else b / 2 * (V k + V l) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
      by_cases h : k = l
      · simp [h]
      · simp only [h, ite_false]
        refine (A.abs_fold_cross_le hA h).trans ?_
        have a1 := A.U_sq_le hA k l
        have a2 := A.U_sq_le hA l k
        have a3 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hb0.le
        linarith
    refine h1.trans (le_of_eq ?_)
    have h2 : ∀ k l : Fin K, (if k = l then (0 : ℝ) else b / 2 * (V k + V l))
        = b / 2 * (V k + V l) - (if k = l then b / 2 * (V k + V l) else 0) := fun k l => by
      by_cases h : k = l <;> simp [h]
    have hD : A.D P ν = (∑ k, V k) / K := rfl
    simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hD]
    field_simp
    ring

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] hA in
lemma Rhat_sub_Rbar (hb : 1 ≤ b) (x : Pt K b → Z) (ω : Ω) :
    A.Rhat x ω - A.Rbar P x ω = (∑ p, A.J P x ω p) / ((K : ℝ) * b) := by
  have hb' : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  have h : ∑ p : Pt K b, A.risk P p.1 x ω = b * ∑ k, A.risk P k x ω := by
    rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
  have e : ∑ p, A.J P x ω p = ∑ p : Pt K b, A.loss p.1 x ω (x p) - b * ∑ k, A.risk P k x ω := by
    rw [← h, ← Finset.sum_sub_distrib]; rfl
  unfold Rhat Rbar
  rw [e, sub_div, mul_comm (K : ℝ) b, mul_div_mul_left _ _ hb']

/-- **`s² = D + C`** for every `K`-fold procedure with square-integrable losses. -/
theorem s2_eq_D_add_C (hK : 1 ≤ K) (hb : 1 ≤ b) : A.s2 P ν = A.D P ν + A.C P ν := by
  have hK0 : (K : ℝ) ≠ 0 := by have : K ≠ 0 := by omega
                               exact_mod_cast this
  have hb0 : (b : ℝ) ≠ 0 := by have : b ≠ 0 := by omega
                               exact_mod_cast this
  have h1 : A.s2 P ν = (∫ s, (∑ p, A.J P s.1 s.2 p) ^ 2 ∂(dataLaw K b P).prod ν) / ((K : ℝ) * b) := by
    unfold s2
    simp only [A.Rhat_sub_Rbar hb, div_pow]
    rw [integral_div]
    field_simp
  have h2 : ∫ s, (∑ p, A.J P s.1 s.2 p) ^ 2 ∂(dataLaw K b P).prod ν
      = ∑ p, ∑ q, ∫ s, A.J P s.1 s.2 p * A.J P s.1 s.2 q ∂(dataLaw K b P).prod ν := by
    simp only [sq]
    exact integral_sum_mul_sum univ univ (fun p _ => A.memLp_J hA p) fun q _ => A.memLp_J hA q
  have h3 : ∀ p q : Pt K b, ∫ s, A.J P s.1 s.2 p * A.J P s.1 s.2 q ∂(dataLaw K b P).prod ν
      = (if p = q then ∫ r, A.F P p.1 r ^ 2 ∂(dataLaw K b P).prod (ν.prod P) else 0)
        + (if p.1 = q.1 then 0 else ∫ s, A.J P s.1 s.2 p * A.J P s.1 s.2 q ∂(dataLaw K b P).prod ν) := by
    intro p q
    by_cases h : p = q
    · subst h
      simp only [ite_true, add_zero, ← sq]
      exact A.J_sq hA p
    · by_cases h' : p.1 = q.1
      · simp only [h, h', ite_true, ite_false, add_zero]; exact A.J_same hA h h'
      · simp only [h, h', ite_false, zero_add]
  rw [h1, h2, Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => h3 p q]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [add_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hD : A.D P ν = (∑ k, ∫ r, A.F P k r ^ 2 ∂(dataLaw K b P).prod (ν.prod P)) / K := rfl
  rw [hD, mul_comm (K : ℝ) b, mul_div_mul_left _ _ hb0]

/-- The variance is at most the within-fold part plus `(K-1)/2` times the mean disagreement. -/
theorem s2_le (hK : 2 ≤ K) (hb : 1 ≤ b) : A.s2 P ν ≤ A.D P ν + ((K : ℝ) - 1) / 2 * A.meanGap P ν := by
  rw [A.s2_eq_D_add_C hA (by omega) hb]
  have := (abs_le.1 (A.disagreement_envelope hA hK hb).1).2
  linarith

end KFold
end Ladder
