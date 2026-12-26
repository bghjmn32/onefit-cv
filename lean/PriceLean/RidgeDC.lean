import PriceLean.Ridge
/-! # The ridge-type learner on an arbitrary population: `D` and `C` -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {ι : Type*} [Fintype ι] {K b : ℕ}

/-- Mean of the features. -/
noncomputable def xm (P : Measure (ℝ × (ι → ℝ))) (i : ι) : ℝ := ∫ z, z.2 i ∂P

/-- Mean of the label. -/
noncomputable def ym (P : Measure (ℝ × (ι → ℝ))) : ℝ := ∫ z, z.1 ∂P

/-- One-body term `A(z) = (y - Ey) - ⟨x - Ex, Ex⟩`. -/
noncomputable def ridgeA (P : Measure (ℝ × (ι → ℝ))) (z : ℝ × (ι → ℝ)) : ℝ :=
  (z.1 - ym P) - ∑ i, (z.2 i - xm P i) * xm P i

/-- Two-body kernel `k(z,z') = ⟨x - Ex, x' - Ex⟩`. -/
noncomputable def ridgeK (P : Measure (ℝ × (ι → ℝ))) (z z' : ℝ × (ι → ℝ)) : ℝ :=
  ∑ i, (z.2 i - xm P i) * (z'.2 i - xm P i)

/-- Squared Frobenius norm of the feature covariance, `∑_{ij} Cov(x_i, x_j)²`. -/
noncomputable def covSq (P : Measure (ℝ × (ι → ℝ))) : ℝ :=
  ∑ i, ∑ j, (∫ z, (z.2 i - xm P i) * (z.2 j - xm P j) ∂P) ^ 2

/-- The label and every feature are square integrable. -/
structure RidgeSq (P : Measure (ℝ × (ι → ℝ))) : Prop where
  y : MemLp (fun z : ℝ × (ι → ℝ) => z.1) 2 P
  x : ∀ i, MemLp (fun z : ℝ × (ι → ℝ) => z.2 i) 2 P

variable {P : Measure (ℝ × (ι → ℝ))} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma covSq_nonneg : 0 ≤ covSq P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma ridge_foldRisk (h : RidgeSq P) (x : Pt K b → ℝ × (ι → ℝ)) (k : Fin K) :
    foldRisk (ridge ι) P x k
      = ym P - (∑ a ∈ outFold K b k, ∑ i, xm P i * (x a).2 i) / (((K - 1) * b : ℕ) : ℝ) := by
  unfold foldRisk ridge affLoss
  have i1 : Integrable (fun z : ℝ × (ι → ℝ) => z.1) P := h.y.integrable one_le_two
  have i2 : ∀ i, Integrable (fun z : ℝ × (ι → ℝ) => z.2 i) P := fun i => (h.x i).integrable one_le_two
  rw [integral_add i1 (integrable_finsetSum _ fun i _ => (i2 i).mul_const _),
    integral_finsetSum _ fun i _ => (i2 i).mul_const _]
  simp only [integral_mul_const, ridgeFit_trainSet, sub_eq_add_neg]
  congr 1
  rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]; unfold xm; ring

lemma ridge_resid (hK : 2 ≤ K) (hb : 1 ≤ b) (h : RidgeSq P) (x : Pt K b → ℝ × (ι → ℝ)) (p : Pt K b) :
    resid (ridge ι) P x p = twoBody K b (ridgeA P) (ridgeK P) x p := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  unfold resid
  rw [ridge_table, ridge_foldRisk h]
  unfold twoBody ridgeA ridgeK
  have e : ∑ a ∈ outFold K b p.1, ∑ i, ((x p).2 i - xm P i) * ((x a).2 i - xm P i)
      = ∑ a ∈ outFold K b p.1, ∑ i, (x p).2 i * (x a).2 i - ∑ a ∈ outFold K b p.1, ∑ i, xm P i * (x a).2 i
        - (((K - 1) * b : ℕ) : ℝ) * ∑ i, ((x p).2 i - xm P i) * xm P i := by
    rw [← card_outFold (b := b) p.1, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  field_simp
  ring

lemma memLp_tensor {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsProbabilityMeasure Q] {f g : Z → ℝ}
    (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) : MemLp (fun q : Z × Z => f q.1 * g q.2) 2 (Q.prod Q) := by
  have m1 : AEStronglyMeasurable (fun q : Z × Z => f q.1) (Q.prod Q) :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have m2 : AEStronglyMeasurable (fun q : Z × Z => g q.2) (Q.prod Q) :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have m : AEStronglyMeasurable (fun q : Z × Z => f q.1 * g q.2) (Q.prod Q) := m1.mul m2
  rw [memLp_two_iff_integrable_sq m]
  refine (hf.integrable_sq.mul_prod hg.integrable_sq).congr (ae_of_all _ fun q => ?_)
  simp only [mul_pow]

section Degen
variable (h : RidgeSq P)
include h

omit [Fintype ι] in
lemma RidgeSq.fx (i : ι) : MemLp (fun z : ℝ × (ι → ℝ) => z.2 i - xm P i) 2 P := (h.x i).sub (memLp_const _)

omit [Fintype ι] in
lemma RidgeSq.fx0 (i : ι) : ∫ z : ℝ × (ι → ℝ), (z.2 i - xm P i) ∂P = 0 := by
  rw [integral_sub ((h.x i).integrable one_le_two) (integrable_const _)]
  simp [xm]

lemma RidgeSq.degen : Degen P (ridgeA P) (ridgeK P) where
  A2 := (h.y.sub (memLp_const _)).sub (memLp_finsetSum _ fun i _ => (h.fx i).mul_const _)
  A0 := by
    unfold ridgeA
    have i1 : Integrable (fun z : ℝ × (ι → ℝ) => z.1 - ym P) P :=
      (h.y.sub (memLp_const _)).integrable one_le_two
    have i2 : ∀ i, Integrable (fun z : ℝ × (ι → ℝ) => (z.2 i - xm P i) * xm P i) P := fun i =>
      ((h.fx i).integrable one_le_two).mul_const _
    rw [integral_sub i1 (integrable_finsetSum _ fun i _ => i2 i), integral_finsetSum _ fun i _ => i2 i,
      integral_sub (h.y.integrable one_le_two) (integrable_const _)]
    simp only [integral_mul_const, h.fx0]
    simp [ym]
  k2 := memLp_finsetSum _ fun i _ => memLp_tensor (h.fx i) (h.fx i)
  symm z z' := Finset.sum_congr rfl fun i _ => mul_comm _ _
  k0 z' := by
    unfold ridgeK
    rw [integral_finsetSum _ fun i _ => ((h.fx i).integrable one_le_two).mul_const _]
    simp only [integral_mul_const, h.fx0, zero_mul, Finset.sum_const_zero]

lemma RidgeSq.ksq : ∫ q, ridgeK P q.1 q.2 ^ 2 ∂(P.prod P) = covSq P := by
  have e : ∀ q : (ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ)), ridgeK P q.1 q.2 ^ 2
      = ∑ i, ∑ j, ((q.1.2 i - xm P i) * (q.1.2 j - xm P j)) * ((q.2.2 i - xm P i) * (q.2.2 j - xm P j)) := by
    intro q
    unfold ridgeK
    rw [pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have int : ∀ i j, Integrable (fun z : ℝ × (ι → ℝ) => (z.2 i - xm P i) * (z.2 j - xm P j)) P := fun i j =>
    (h.fx i).integrable_mul (h.fx j)
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (int i j).mul_prod (int i j)]
  unfold covSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (int i j).mul_prod (int i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_prod_mul (fun z : ℝ × (ι → ℝ) => (z.2 i - xm P i) * (z.2 j - xm P j))
    (fun z : ℝ × (ι → ℝ) => (z.2 i - xm P i) * (z.2 j - xm P j)), pow_two]

theorem ridge_Dn (hK : 2 ≤ K) (hb : 1 ≤ b) :
    Dn K b (ridge ι) P = ∫ z, ridgeA P z ^ 2 ∂P + covSq P / (((K - 1) * b : ℕ) : ℝ) := by
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  unfold Dn
  simp only [ridge_resid hK hb h, h.degen.sq hK hb, h.ksq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  field_simp

theorem ridge_Cn (hK : 2 ≤ K) (hb : 1 ≤ b) :
    Cn K b (ridge ι) P = covSq P / (((K - 1) * b : ℕ) : ℝ) := by
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  have hn : (K : ℝ) * b ≠ 0 := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  unfold Cn
  have e : ∀ p : Pt K b, (∑ q : Pt K b, if p.1 = q.1 then 0
      else ∫ x, resid (ridge ι) P x p * resid (ridge ι) P x q ∂sampleLaw K b P)
      = covSq P / (((K - 1) * b : ℕ) : ℝ) := by
    intro p
    have e1 : ∀ q : Pt K b, (if p.1 = q.1 then 0
        else ∫ x, resid (ridge ι) P x p * resid (ridge ι) P x q ∂sampleLaw K b P)
        = if q.1 ≠ p.1 then covSq P / (((K - 1) * b : ℕ) : ℝ) ^ 2 else 0 := by
      intro q
      by_cases hq : p.1 = q.1
      · simp [hq]
      · simp only [hq, ne_eq, ite_false, ridge_resid hK hb h, h.degen.cross hq, h.ksq]
        rw [ite_eq_left (fun hh => hq hh.symm)]
    simp only [e1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := card_outFold (b := b) p.1
    unfold outFold at this
    rw [this]
    field_simp
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  field_simp

theorem ridge_Cn_mem (hK : 2 ≤ K) (hb : 1 ≤ b) :
    0 ≤ Cn K b (ridge ι) P ∧ Cn K b (ridge ι) P ≤ Dn K b (ridge ι) P := by
  rw [ridge_Dn h hK hb, ridge_Cn h hK hb]
  have h1 : 0 ≤ covSq P / (((K - 1) * b : ℕ) : ℝ) := div_nonneg covSq_nonneg (Nat.cast_nonneg _)
  have h2 : 0 ≤ ∫ z, ridgeA P z ^ 2 ∂P := integral_nonneg fun z => sq_nonneg _
  exact ⟨h1, by linarith⟩

end Degen

end PriceOfTable
