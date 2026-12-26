import CVNet.AnyLearner.NewPoint
import CVNet.AnyLearner.DeletedVariance
/-! # Mean squared error of the variance estimate

Everything follows from the stability of `V̂` on the good event, by the Efron–Stein inequality, and from
two comparisons: `D̂` with the average conditional variance, and `Q(P_b d)` with `Q(Δ)`. -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

namespace CVArray.DeletionTables
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ)
include T

omit [IsProbabilityMeasure P] in
theorem A₀_nonneg (hK : 2 ≤ K) (_hb : 2 ≤ b) [IsProbabilityMeasure P] : 0 ≤ A₀ := by
  have : Nonempty Z := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact (IsProbabilityMeasure.ne_zero P) (Measure.eq_zero_of_isEmpty P)
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  exact (abs_nonneg _).trans (T.bdd (fun _ => z) ⟨0, by omega⟩ ∅ z)

/-- The exceptional term, multiplied by a power of `n`. -/
theorem pow_mul_slack_le (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω) {j : ℕ} (hj : j ≤ 7) :
    ((K : ℝ) * b) ^ j * ∫ x, slack P T.good x ∂sampleLaw K b P
      ≤ (1 + K) * Cω * (ℓ ^ 2 / ((K : ℝ) * b)) := by
  have hn := four_le_size hK hb
  have h1 := T.integral_slack_le
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have h2 : n ^ j ≤ n ^ 7 := pow_le_pow_right₀ (by linarith) hj
  have h3 : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
  calc _ ≤ n ^ 7 * ((1 + K) * (Cω / n ^ 8)) :=
        mul_le_mul h2 h1 (integral_nonneg fun x => slack_nonneg P x) (by positivity)
    _ = (1 + K) * Cω * (1 / n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hn0.le) (by positivity)

theorem prob_mul_le (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω) {j : ℕ} (hj : j ≤ 7) :
    ((K : ℝ) * b) ^ j * (sampleLaw K b P).real T.goodᶜ ≤ Cω * (ℓ ^ 2 / ((K : ℝ) * b)) := by
  have hn := four_le_size hK hb
  have h1 := T.prob
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have h2 : n ^ j ≤ n ^ 7 := pow_le_pow_right₀ (by linarith) hj
  have h3 : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
  calc _ ≤ n ^ 7 * (Cω / n ^ 8) := mul_le_mul h2 h1 measureReal_nonneg (by positivity)
    _ = Cω * (1 / n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hn0.le) hC

/-- Efron–Stein, from stability on the good event and a crude bound on the bad event. -/
theorem var_le_of_stable {f : (Pt K b → Z) → ℝ} (hf : BM f) {g : Pt K b → (Pt K b → Z) → ℝ}
    (hg : ∀ r, BM (g r)) (hup : ∀ r x z, g r (Function.update x r z) = g r x) {V B : ℝ} (hV : 0 ≤ V)
    (h1 : ∀ x ∈ T.good, ∑ r, (f x - g r x) ^ 2 ≤ V) (h2 : ∀ x, ∑ r, (f x - g r x) ^ 2 ≤ B) :
    ∫ x, (f x - ∫ y, f y ∂sampleLaw K b P) ^ 2 ∂sampleLaw K b P ≤ V + B * (sampleLaw K b P).real T.goodᶜ := by
  refine (efronStein_fintype' P hf hg hup).trans ?_
  rw [← integral_finsetSum _ fun r _ => ((hf.sub (hg r)).pow 2).integrable]
  have b1 := bm_indicator_one T.measurable_good.compl
  have h3 : ∀ x, ∑ r, (f x - g r x) ^ 2 ≤ V + B * T.goodᶜ.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ T.good
    · simpa [hx] using h1 x hx
    · have := h2 x
      simp only [Set.mem_compl_iff, hx, not_false_eq_true, Set.indicator_of_mem, mul_one]
      linarith
  refine (integral_mono (BM.sum _ fun r _ => (hf.sub (hg r)).pow 2).integrable
    ((BM.const V).add (b1.const_mul B)).integrable h3).trans (le_of_eq ?_)
  rw [integral_add (BM.const V).integrable (b1.const_mul B).integrable, integral_const_mul,
    integral_indicator_const _ T.measurable_good.compl]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
  rfl

end CVArray.DeletionTables

/-! ### Crude bounds -/

theorem abs_withinForm_le {K b : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) (u : Pt K b → ℝ) {M : ℝ}
    (hu : ∀ p, |u p| ≤ M) : |withinForm u| ≤ 2 * M ^ 2 := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hd : (0 : ℝ) < ((b : ℝ) - 1) * K := by nlinarith
  have h1 := foldCenter_sq_le hb u
  have h2 : ∑ p, u p ^ 2 ≤ ((K : ℝ) * b) * M ^ 2 := by
    calc _ ≤ ∑ _p : Pt K b, M ^ 2 := Finset.sum_le_sum fun p _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu p) 2
      _ = _ := by simp [Pt, Fintype.card_prod]
  rw [withinForm_eq, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun p _ => mul_self_nonneg _) hd.le),
    div_le_iff₀ hd]
  have h3 : ∑ p, foldCenter u p * foldCenter u p = ∑ p, foldCenter u p ^ 2 :=
    Finset.sum_congr rfl fun p _ => (sq _).symm
  rw [h3]
  nlinarith [sq_nonneg M, mul_nonneg (sq_nonneg M) (by linarith : (0 : ℝ) ≤ K)]

theorem abs_Qform_center_le {K b : ℕ} (hK : 2 ≤ K) (hb : 2 ≤ b) (S : Pt K b → Pt K b → ℝ) {M : ℝ}
    (hS : ∀ p q, |S p q| ≤ M) : |Qform (center S)| ≤ 4 * M ^ 2 * ((K : ℝ) * b) := by
  have hn := four_le_size hK hb
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  set w : Pt K b × Pt K b → ℝ := fun s => S s.1 s.2 with hw
  have h1 := tableCenter_sq_le hb w
  have h2 := tableCenterT_sq_le hb w
  have h3 : ∑ s, w s ^ 2 ≤ n * n * M ^ 2 := by
    calc _ ≤ ∑ _s : Pt K b × Pt K b, M ^ 2 := Finset.sum_le_sum fun s _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hS s.1 s.2) 2
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
          simp [Pt, Fintype.card_prod, hnd]
  rw [Qform_center_eq, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  have h4 := Finset.sum_mul_sq_le_sq_mul_sq univ (tableCenter w) (tableCenterT w)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ (4 * (n * n * M ^ 2)) * (4 * (n * n * M ^ 2)) :=
        h4.trans (mul_le_mul (h1.trans (by linarith)) (h2.trans (by linarith))
          (Finset.sum_nonneg fun s _ => sq_nonneg _) (by positivity))
    _ = _ := by ring

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) {M : ℝ}
  (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

theorem bm_lossDel (r p : Pt K b) : BM fun x => A.lossDel x r p :=
  BM.ite _ (fun _ => A.bm_loss hM p {r}) fun _ => BM.const 0

theorem bm_tableDel (r p q : Pt K b) : BM fun x => A.tableDel x r p q :=
  BM.ite _ (fun _ => (A.bm_loss hM p {r}).sub (A.bm_loss hM p {q, r})) fun _ => BM.const 0

theorem abs_lossDel_le (hM0 : 0 ≤ M) (x : Pt K b → Z) (r p : Pt K b) : |A.lossDel x r p| ≤ M := by
  unfold lossDel
  by_cases h : p = r
  · simpa [h] using hM0
  · simp only [h, ite_false]
    exact hM x p.1 {r} (x p)

theorem abs_tableDel_le (hM0 : 0 ≤ M) (x : Pt K b → Z) (r p q : Pt K b) : |A.tableDel x r p q| ≤ 2 * M := by
  unfold tableDel
  by_cases h : p.1 = q.1 ∨ p = r ∨ q = r
  · simpa [h] using hM0
  · simp only [h, ite_false]
    have h1 : ∀ B, |A.loss x p B| ≤ M := fun B => hM x p.1 B (x p)
    exact (abs_sub _ _).trans (by linarith [h1 {r}, h1 {q, r}])

theorem abs_delTable_le (hM0 : 0 ≤ M) (x : Pt K b → Z) (p q : Pt K b) : |A.delTable x p q| ≤ 2 * M := by
  unfold delTable
  by_cases h : p.1 = q.1
  · simpa [h] using hM0
  · simp only [h, ite_false]
    have h1 : ∀ B, |A.loss x p B| ≤ M := fun B => hM x p.1 B (x p)
    exact (abs_sub _ _).trans (by linarith [h1 ∅, h1 {q}])

omit [MeasurableSpace Z] hM in
theorem _root_.CVNet.bm_withinForm {X : Type*} [MeasurableSpace X] {K b : ℕ} {u : X → Pt K b → ℝ}
    (hu : ∀ p, BM fun x => u x p) : BM fun x => withinForm (u x) :=
  (BM.sum _ fun k _ => (BM.sum _ fun i _ => ((hu (k, i)).sub
    ((BM.sum _ fun v _ => hu (k, v)).div_const _)).pow 2).div_const _).div_const _

omit [MeasurableSpace Z] hM in
theorem _root_.CVNet.bm_Qform_center {X : Type*} [MeasurableSpace X] {K b : ℕ} {S : X → Pt K b → Pt K b → ℝ}
    (hS : ∀ p q, BM fun x => S x p q) : BM fun x => Qform (center (S x)) := by
  have hc : ∀ p q, BM fun x => center (S x) p q := fun p q =>
    (hS p q).sub ((BM.sum _ fun u _ => hS (p.1, u) q).div_const _)
  exact (BM.sum _ fun p _ => BM.sum _ fun q _ => BM.ite _ (fun _ => (hc p q).mul (hc q p))
    fun _ => BM.const 0).div_const _

theorem bm_VhatDel (r : Pt K b) : BM (A.VhatDel r) :=
  (bm_withinForm fun p => A.bm_lossDel hM r p).add (bm_Qform_center fun p q => A.bm_tableDel hM r p q)

end CVArray

namespace CVArray.DeletionTables
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {A : CVArray Z K b} {P : Measure Z}
  [IsProbabilityMeasure P] {A₀ c₀ Cω ℓ : ℝ} (T : A.DeletionTables P A₀ c₀ Cω ℓ)
include T

/-- Variance of the within-fold part. -/
theorem var_Dhat (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω) :
    ∫ x, (A.Dhat x - ∫ y, A.Dhat y ∂sampleLaw K b P) ^ 2 ∂sampleLaw K b P
      ≤ (4 * (2 * A₀ ^ 2 + 2 * K) * (12 * A₀ ^ 2 + 6 * K) + 16 * A₀ ^ 4 * Cω) * ℓ ^ 4 / ((K : ℝ) * b) := by
  have hn := four_le_size hK hb
  have hM0 := T.A₀_nonneg hK hb
  have h7 := T.prob_mul_le hK hb hC (j := 1) (by norm_num)
  have hst := fun x hx => (T.stable_parts hK hb (x := x) hx).1
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have hl : 1 ≤ ℓ ^ 2 := one_le_pow₀ T.one_le
  have hl4 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ T.one_le (by norm_num)
  have hbad : ∀ x, ∑ r, (A.Dhat x - withinForm (A.lossDel x r)) ^ 2 ≤ n * (16 * A₀ ^ 4) := by
    intro x
    have h1 : ∀ r ∈ (univ : Finset (Pt K b)), (A.Dhat x - withinForm (A.lossDel x r)) ^ 2 ≤ 16 * A₀ ^ 4 := by
      intro r _
      have h2 : |A.Dhat x| ≤ 2 * A₀ ^ 2 := by
        rw [A.Dhat_eq_withinForm]; exact abs_withinForm_le hK hb _ fun p => T.abs_loss_le x p ∅
      have h3 := abs_withinForm_le hK hb (A.lossDel x r) fun p => A.abs_lossDel_le T.bdd hM0 x r p
      have h4 : |A.Dhat x - withinForm (A.lossDel x r)| ≤ 4 * A₀ ^ 2 := (abs_sub _ _).trans (by linarith)
      have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      rw [sq_abs] at h5
      linarith [h5, (by ring : (4 * A₀ ^ 2) ^ 2 = 16 * A₀ ^ 4)]
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Pt, Fintype.card_prod, hnd]
  have h := T.var_le_of_stable (A.bm_Dhat T.bdd) (fun r => bm_withinForm fun p => A.bm_lossDel T.bdd r p)
    (fun r x z => by rw [show A.lossDel (Function.update x r z) r = A.lossDel x r from
      funext fun p => A.lossDel_update x r p z]) (by positivity) hst hbad
  refine h.trans ?_
  rw [pow_one] at h7
  have h8 : n * (16 * A₀ ^ 4) * (sampleLaw K b P).real T.goodᶜ ≤ 16 * A₀ ^ 4 * Cω * (ℓ ^ 4 / n) := by
    calc _ = 16 * A₀ ^ 4 * (n * (sampleLaw K b P).real T.goodᶜ) := by ring
      _ ≤ 16 * A₀ ^ 4 * (Cω * (ℓ ^ 2 / n)) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ 16 * A₀ ^ 4 * (Cω * (ℓ ^ 4 / n)) := by gcongr
      _ = _ := by ring
  have h9 : 4 * (2 * A₀ ^ 2 + 2 * K * ℓ ^ 2) * (6 * A₀ ^ 2 + 3 * (2 * A₀ ^ 2 + 2 * K * ℓ ^ 2)) / n
      ≤ 4 * (2 * A₀ ^ 2 + 2 * K) * (12 * A₀ ^ 2 + 6 * K) * ℓ ^ 4 / n := by
    refine div_le_div_of_nonneg_right ?_ hn0.le
    have e1 : 2 * A₀ ^ 2 + 2 * K * ℓ ^ 2 ≤ (2 * A₀ ^ 2 + 2 * K) * ℓ ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg A₀) (by linarith : (0 : ℝ) ≤ ℓ ^ 2 - 1)]
    have e2 : 6 * A₀ ^ 2 + 3 * (2 * A₀ ^ 2 + 2 * K * ℓ ^ 2) ≤ (12 * A₀ ^ 2 + 6 * K) * ℓ ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg A₀) (by linarith : (0 : ℝ) ≤ ℓ ^ 2 - 1)]
    calc _ ≤ 4 * ((2 * A₀ ^ 2 + 2 * K) * ℓ ^ 2) * ((12 * A₀ ^ 2 + 6 * K) * ℓ ^ 2) := by gcongr
      _ = _ := by ring
  calc _ ≤ 4 * (2 * A₀ ^ 2 + 2 * K) * (12 * A₀ ^ 2 + 6 * K) * ℓ ^ 4 / n + 16 * A₀ ^ 4 * Cω * (ℓ ^ 4 / n) :=
        add_le_add h9 h8
    _ = _ := by ring

/-- Variance of the between-fold part. -/
theorem var_Qcenter (hK : 2 ≤ K) (hb : 2 ≤ b) (hC : 0 ≤ Cω) :
    ∫ x, (Qform (center (A.delTable x)) - ∫ y, Qform (center (A.delTable y)) ∂sampleLaw K b P) ^ 2
        ∂sampleLaw K b P
      ≤ (16 * (6 + 3 * K) * (24 + 9 * K) + 1024 * A₀ ^ 4 * Cω) * ℓ ^ 4 / ((K : ℝ) * b) := by
  have hn := four_le_size hK hb
  have hM0 := T.A₀_nonneg hK hb
  have h7 := T.prob_mul_le hK hb hC (j := 3) (by norm_num)
  have hst := fun x hx => (T.stable_parts hK hb (x := x) hx).2
  set n : ℝ := (K : ℝ) * b with hnd
  have hn0 : 0 < n := by linarith
  have hl4 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ T.one_le (by norm_num)
  have hbad : ∀ x, ∑ r, (Qform (center (A.delTable x)) - Qform (center (A.tableDel x r))) ^ 2
      ≤ n * ((32 * A₀ ^ 2 * n) ^ 2) := by
    intro x
    have h1 : ∀ r ∈ (univ : Finset (Pt K b)), (Qform (center (A.delTable x)) - Qform (center (A.tableDel x r))) ^ 2
        ≤ (32 * A₀ ^ 2 * n) ^ 2 := by
      intro r _
      have h2 := abs_Qform_center_le hK hb (A.delTable x) fun p q => A.abs_delTable_le T.bdd hM0 x p q
      have h3 := abs_Qform_center_le hK hb (A.tableDel x r) fun p q => A.abs_tableDel_le T.bdd hM0 x r p q
      rw [← hnd] at h2 h3
      have h4 : |Qform (center (A.delTable x)) - Qform (center (A.tableDel x r))| ≤ 32 * A₀ ^ 2 * n :=
        (abs_sub _ _).trans (by nlinarith)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Pt, Fintype.card_prod, hnd]
  have h := T.var_le_of_stable (A.bm_Qcenter T.bdd)
    (fun r => bm_Qform_center fun p q => A.bm_tableDel T.bdd r p q)
    (fun r x z => by rw [show A.tableDel (Function.update x r z) r = A.tableDel x r from
      funext fun p => funext fun q => A.tableDel_update x r p q z]) (by positivity) hst hbad
  refine h.trans ?_
  have h8 : n * ((32 * A₀ ^ 2 * n) ^ 2) * (sampleLaw K b P).real T.goodᶜ ≤ 1024 * A₀ ^ 4 * Cω * (ℓ ^ 4 / n) := by
    calc _ = 1024 * A₀ ^ 4 * (n ^ 3 * (sampleLaw K b P).real T.goodᶜ) := by ring
      _ ≤ 1024 * A₀ ^ 4 * (Cω * (ℓ ^ 2 / n)) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ 1024 * A₀ ^ 4 * (Cω * (ℓ ^ 4 / n)) := by gcongr
      _ = _ := by ring
  calc _ ≤ 16 * (6 * ℓ ^ 2 + 3 * K * ℓ ^ 2) * (6 * ℓ ^ 2 + 3 * (6 * ℓ ^ 2 + 3 * K * ℓ ^ 2)) / n
        + 1024 * A₀ ^ 4 * Cω * (ℓ ^ 4 / n) := by linarith
    _ = _ := by ring

end CVArray.DeletionTables

end CVNet
