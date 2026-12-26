import CVNet.StatBase
/-! # A first-order lower bound for the true variance -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

namespace CVArray
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- Mean loss function: loss at `ζ` of the fold-`k` model, averaged over the training set. -/
noncomputable def meanLoss (k : Fin K) (ζ : Z) : ℝ := ∫ x, A.φ x k ∅ ζ ∂sampleLaw K b P

/-- Variance of the mean loss function at a new point. -/
noncomputable def varMean (k : Fin K) : ℝ :=
  ∫ ζ, (A.meanLoss P k ζ - ∫ u, A.meanLoss P k u ∂P) ^ 2 ∂P

variable [IsProbabilityMeasure P] {M : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ M)
include hM

omit [IsProbabilityMeasure P] in
theorem nd_bm_phi_left (k : Fin K) (B : Finset (Pt K b)) (ζ : Z) : BM fun x : Pt K b → Z => A.φ x k B ζ :=
  ⟨(A.meas k B).comp (measurable_id.prodMk measurable_const), M, fun x => hM x k B ζ⟩

theorem nd_bm_meanLoss (k : Fin K) : BM (A.meanLoss P k) :=
  BM.integral_right (F := fun q : Z × (Pt K b → Z) => A.φ q.2 k ∅ q.1)
    ⟨(A.meas k ∅).comp measurable_swap, M, fun q => hM q.2 k ∅ q.1⟩ (sampleLaw K b P)

theorem nd_bm_g (k : Fin K) : BM fun ζ => A.meanLoss P k ζ - ∫ u, A.meanLoss P k u ∂P :=
  (A.nd_bm_meanLoss P hM k).sub (BM.const _)

theorem nd_integral_g (k : Fin K) : ∫ ζ, (A.meanLoss P k ζ - ∫ u, A.meanLoss P k u ∂P) ∂P = 0 := by
  rw [integral_sub (A.nd_bm_meanLoss P hM k).integrable (BM.const _).integrable]
  simp

theorem nd_integral_J_g_self (p : Pt K b) :
    ∫ x, A.J P x p ∅ * (A.meanLoss P p.1 (x p) - ∫ u, A.meanLoss P p.1 u ∂P) ∂sampleLaw K b P
      = A.varMean P p.1 := by
  set m := ∫ u, A.meanLoss P p.1 u ∂P with hm
  have bg : BM fun ζ => A.meanLoss P p.1 ζ - m := A.nd_bm_g P hM p.1
  have hg0 : ∫ ζ, (A.meanLoss P p.1 ζ - m) ∂P = 0 := A.nd_integral_g P hM p.1
  have bF : BM fun x : Pt K b → Z => A.J P x p ∅ * (A.meanLoss P p.1 (x p) - m) :=
    (A.bm_J P hM p ∅).mul (bg.comp (measurable_pi_apply p))
  have h1 : ∫ x, A.J P x p ∅ * (A.meanLoss P p.1 (x p) - m) ∂sampleLaw K b P
      = ∫ x, ∫ z, A.φ x p.1 ∅ z * (A.meanLoss P p.1 z - m) ∂P ∂sampleLaw K b P := by
    unfold sampleLaw
    rw [integral_resample P p bF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ∫ z, A.J P (Function.update x p z) p ∅ * (A.meanLoss P p.1 (Function.update x p z p) - m) ∂P = _
    simp only [A.J_update_self, Function.update_self, sub_mul]
    rw [integral_sub ((A.bm_phi hM x p.1 ∅).mul bg).integrable (bg.const_mul _).integrable,
      integral_const_mul, hg0, mul_zero, sub_zero]
  have bG : BM fun q : (Pt K b → Z) × Z => A.φ q.1 p.1 ∅ q.2 * (A.meanLoss P p.1 q.2 - m) :=
    BM.mul ⟨A.meas p.1 ∅, M, fun q => hM q.1 p.1 ∅ q.2⟩ (bg.comp measurable_snd)
  rw [h1, integral_integral_swap (f := fun x z => A.φ x p.1 ∅ z * (A.meanLoss P p.1 z - m)) bG.integrable]
  have h2 : ∀ z, ∫ x, A.φ x p.1 ∅ z * (A.meanLoss P p.1 z - m) ∂sampleLaw K b P
      = (A.meanLoss P p.1 z - m) ^ 2 + m * (A.meanLoss P p.1 z - m) := by
    intro z
    rw [integral_mul_const]
    show A.meanLoss P p.1 z * _ = _
    ring
  simp only [h2]
  rw [integral_add (bg.pow 2).integrable (bg.const_mul m).integrable, integral_const_mul, hg0, mul_zero, add_zero]
  rfl

theorem nd_integral_J_g_ne {p q : Pt K b} (hpq : p ≠ q) :
    ∫ x, A.J P x p ∅ * (A.meanLoss P q.1 (x q) - ∫ u, A.meanLoss P q.1 u ∂P) ∂sampleLaw K b P = 0 := by
  obtain ⟨hm, G, hG⟩ := (A.nd_bm_g P hM q.1).comp (measurable_pi_apply (X := fun _ : Pt K b => Z) q)
  refine A.integral_J_mul P hM p ∅ hm hG fun x z => ?_
  rw [Function.update_of_ne (Ne.symm hpq)]

theorem nd_integral_sum_g_sq :
    ∫ x : Pt K b → Z, (∑ q : Pt K b, (A.meanLoss P q.1 (x q) - ∫ u, A.meanLoss P q.1 u ∂P)) ^ 2 ∂sampleLaw K b P
      = ∑ q : Pt K b, A.varMean P q.1 := by
  have bc : ∀ q : Pt K b, BM fun x : Pt K b → Z => A.meanLoss P q.1 (x q) - ∫ u, A.meanLoss P q.1 u ∂P := fun q =>
    (A.nd_bm_g P hM q.1).comp (measurable_pi_apply (X := fun _ : Pt K b => Z) q)
  rw [integral_sq_sum_orth (μ := sampleLaw K b P) univ (fun q _ => bc q)]
  · refine Finset.sum_congr rfl fun q _ => ?_
    unfold sampleLaw
    rw [integral_resample P q ((bc q).pow 2)]
    simp only [Function.update_self]
    simp [varMean]
  · intro p _ q _ hpq
    unfold sampleLaw
    rw [integral_resample P p ((bc p).mul (bc q))]
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hpq)]
    simp only [integral_mul_const, A.nd_integral_g P hM p.1, zero_mul, integral_zero]

theorem s2_ge_varMean (hK : K ≠ 0) (hb : b ≠ 0) : (∑ k, A.varMean P k) / K ≤ A.s2 P := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hbr : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  set g : Pt K b → (Pt K b → Z) → ℝ := fun q x => A.meanLoss P q.1 (x q) - ∫ u, A.meanLoss P q.1 u ∂P with hg
  have bg : ∀ q : Pt K b, BM (g q) := fun q =>
    (A.nd_bm_g P hM q.1).comp (measurable_pi_apply (X := fun _ : Pt K b => Z) q)
  have bJ : ∀ p : Pt K b, BM fun x => A.J P x p ∅ := fun p => A.bm_J P hM p ∅
  have bSJ : BM fun x => ∑ p, A.J P x p ∅ := BM.sum _ fun p _ => bJ p
  have bSg : BM fun x => ∑ q, g q x := BM.sum _ fun q _ => bg q
  have hcross : ∫ x, (∑ p, A.J P x p ∅) * (∑ q, g q x) ∂sampleLaw K b P = ∑ q : Pt K b, A.varMean P q.1 := by
    simp only [Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun p _ => (BM.sum _ fun q _ => (bJ p).mul (bg q)).integrable]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => ((bJ p).mul (bg q)).integrable,
      Finset.sum_eq_single_of_mem p (Finset.mem_univ p) fun q _ hqp => A.nd_integral_J_g_ne P hM (Ne.symm hqp)]
    exact A.nd_integral_J_g_self P hM p
  have hgg : ∫ x, (∑ q, g q x) ^ 2 ∂sampleLaw K b P = ∑ q : Pt K b, A.varMean P q.1 := A.nd_integral_sum_g_sq P hM
  -- `(∑J)² ≥ 2 (∑J)(∑g) - (∑g)²`
  have hmono : ∫ x, (2 * ((∑ p, A.J P x p ∅) * (∑ q, g q x)) - (∑ q, g q x) ^ 2) ∂sampleLaw K b P
      ≤ ∫ x, (∑ p, A.J P x p ∅) ^ 2 ∂sampleLaw K b P := by
    refine integral_mono (((bSJ.mul bSg).const_mul 2).sub (bSg.pow 2)).integrable (bSJ.pow 2).integrable fun x => ?_
    show 2 * ((∑ p, A.J P x p ∅) * (∑ q, g q x)) - (∑ q, g q x) ^ 2 ≤ (∑ p, A.J P x p ∅) ^ 2
    nlinarith [sq_nonneg ((∑ p, A.J P x p ∅) - ∑ q, g q x)]
  rw [integral_sub ((bSJ.mul bSg).const_mul 2).integrable (bSg.pow 2).integrable, integral_const_mul, hcross,
    hgg] at hmono
  rw [A.s2_eq P hK hb, div_le_div_iff₀ hKr (mul_pos hKr hbr)]
  have hsum : ∑ q : Pt K b, A.varMean P q.1 = b * ∑ k, A.varMean P k := by
    rw [Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  rw [hsum] at hmono
  nlinarith

end CVArray
end CVNet
