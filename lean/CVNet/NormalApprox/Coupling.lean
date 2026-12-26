import CVNet.NormalApprox.SteinToChar
import CVNet.NormalApprox.Defs
/-! # The Stein coupling -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.NormalApprox
universe u
open CVArray

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- `W^{[i]}`: the point `i` removed altogether, as a validation point and as a training point. -/
noncomputable def Wd (i : Pt K b) (x : Pt K b → Z) : ℝ :=
  (√((K : ℝ) * b))⁻¹ * ∑ j ∈ univ.erase i, A.J P x j {i}

lemma dJ_empty (x : Pt K b → Z) (j i : Pt K b) : A.dJ P x j i ∅ = A.J P x j ∅ - A.J P x j {i} := by
  simp [CVArray.dJ]

variable [IsProbabilityMeasure P]

lemma TT_erase (i : Pt K b) (x : Pt K b → Z) : TT A P i x = ∑ j ∈ univ.erase i, A.dJ P x j i ∅ := by
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_erase, mem_univ, and_true]
    rintro rfl; exact hj rfl
  · intro j _ hj
    simp only [mem_filter, mem_univ, true_and, not_not] at hj
    exact dJ_same A P x j i ∅ hj.symm

lemma W_sub_Wd (hK : 2 ≤ K) (hb : 2 ≤ b) (i : Pt K b) (x : Pt K b → Z) :
    W A P x - Wd A P i x = (√((K : ℝ) * b))⁻¹ * (A.J P x i ∅ + TT A P i x) := by
  rw [W_eq A P hK hb, Wd, ← mul_sub, ← Finset.add_sum_erase _ _ (mem_univ i), TT_erase]
  simp_rw [dJ_empty, Finset.sum_sub_distrib]
  ring

lemma Wd_update (i : Pt K b) (x : Pt K b → Z) (z : Z) : Wd A P i (Function.update x i z) = Wd A P i x := by
  unfold Wd
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  exact A.J_update P x j {i} i z (Finset.ne_of_mem_erase hj).symm (Or.inr (mem_singleton_self i))

theorem stein {M Λ : ℝ} (hK : 2 ≤ K) (hb : 2 ≤ b) (hS : A.Stab P M Λ) :
    SteinId (sampleLaw K b P) (W A P) (Lam A P) (4 * M * (4 * M ^ 2 + K * Λ) / √((K : ℝ) * b)) := by
  intro φ φ' L hL0 hd hL hφ1 hφ'1
  have hn := npos hK hb
  have hM0 : 0 ≤ M := M_nonneg A P hK hS
  set μ := sampleLaw K b P with hμ
  set q : ℝ := (√((K : ℝ) * b))⁻¹ with hq
  have hq0 : 0 < q := inv_pos.mpr (Real.sqrt_pos.mpr hn)
  have hqq : q ^ 2 * ((K : ℝ) * b) = 1 := by
    rw [hq, inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  have hφm : Measurable φ := (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).measurable
  have hφ'm : Measurable φ' := by
    have h1 : φ' = deriv φ := funext fun x => (hd x).deriv.symm
    rw [h1]; exact measurable_deriv φ
  have bJ : ∀ i, BM (fun x => A.J P x i ∅) := fun i => BM_J A P hS.bdd i ∅
  have bT : ∀ i, BM (TT A P i) := BM_TT A P hS.bdd
  have bW : BM (W A P) := BM_W A P hS.bdd hK hb
  have bL : BM (Lam A P) := BM_Lam A P hS.bdd
  have bWd : ∀ i, BM (Wd A P i) := fun i =>
    (BM.const _).mul (BM.sum _ fun j _ => BM_J A P hS.bdd j {i})
  have bφ : BM (fun x => φ (W A P x)) := BM.comp hφm hφ1 bW
  have bφ' : BM (fun x => φ' (W A P x)) := BM.comp hφ'm hφ'1 bW
  have bφd : ∀ i, BM (fun x => φ (Wd A P i x)) := fun i => BM.comp hφm hφ1 (bWd i)
  have hz : ∀ i, ∫ x, A.J P x i ∅ * φ (Wd A P i x) ∂μ = 0 := fun i =>
    J_mean A P hS.bdd i ∅ (bφd i) (fun x z => by rw [Wd_update])
  let R : Pt K b → (Pt K b → Z) → ℝ := fun i x =>
    φ (W A P x) - φ (Wd A P i x) - φ' (W A P x) * (W A P x - Wd A P i x)
  have bR : ∀ i, BM (R i) := fun i => (bφ.sub (bφd i)).sub (bφ'.mul (bW.sub (bWd i)))
  have e1 : ∀ x, W A P x * φ (W A P x) - φ' (W A P x) * Lam A P x
      = q * ∑ i, A.J P x i ∅ * R i x + q * ∑ i, A.J P x i ∅ * φ (Wd A P i x) := by
    intro x
    have h1 : W A P x * φ (W A P x) = q * ∑ i, A.J P x i ∅ * φ (W A P x) := by
      rw [← Finset.sum_mul, ← mul_assoc, ← W_eq A P hK hb]
    have h2 : φ' (W A P x) * Lam A P x
        = q * ∑ i, A.J P x i ∅ * (φ' (W A P x) * (W A P x - Wd A P i x)) := by
      have h3 : ∀ i, A.J P x i ∅ * (φ' (W A P x) * (W A P x - Wd A P i x))
          = (q * φ' (W A P x)) * (A.J P x i ∅ * (A.J P x i ∅ + TT A P i x)) := by
        intro i; rw [W_sub_Wd A P hK hb]; ring
      simp_rw [h3]
      rw [← Finset.mul_sum, Lam, div_eq_mul_inv]
      have h4 : ((K : ℝ) * b)⁻¹ = q ^ 2 := by
        rw [hq, inv_pow, Real.sq_sqrt hn.le]
      rw [h4]; ring
    rw [h1, h2, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [R]; ring
  have bJR : BM (fun x => q * ∑ i, A.J P x i ∅ * R i x) :=
    (BM.const _).mul (BM.sum _ fun i _ => (bJ i).mul (bR i))
  have bJd : BM (fun x => q * ∑ i, A.J P x i ∅ * φ (Wd A P i x)) :=
    (BM.const _).mul (BM.sum _ fun i _ => (bJ i).mul (bφd i))
  have e2 : ∫ x, q * ∑ i, A.J P x i ∅ * φ (Wd A P i x) ∂μ = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => ((bJ i).mul (bφd i)).integrable μ]
    simp [hz]
  have e3 : ∫ x, W A P x * φ (W A P x) ∂μ - ∫ x, φ' (W A P x) * Lam A P x ∂μ
      = ∫ x, q * ∑ i, A.J P x i ∅ * R i x ∂μ := by
    rw [← integral_sub ((bW.mul bφ).integrable μ) ((bφ'.mul bL).integrable μ)]
    simp_rw [e1]
    rw [integral_add (bJR.integrable μ) (bJd.integrable μ), e2, add_zero]
  rw [e3]
  have hbd : ∀ x, |q * ∑ i, A.J P x i ∅ * R i x|
      ≤ (q ^ 3 * (4 * M * L)) * ∑ i, (4 * M ^ 2 + TT A P i x ^ 2) := by
    intro x
    rw [abs_mul, abs_of_pos hq0]
    have h1 : ∀ i, |A.J P x i ∅ * R i x| ≤ (q ^ 2 * (4 * M * L)) * (4 * M ^ 2 + TT A P i x ^ 2) := by
      intro i
      have h2 := A.abs_J_le P hS.bdd x i ∅
      have h3 := taylor_lip hd hL hL0 (W A P x) (Wd A P i x)
      rw [W_sub_Wd A P hK hb, ← hq] at h3
      have h4 : |R i x| ≤ L * (q * (A.J P x i ∅ + TT A P i x)) ^ 2 := by
        simp only [R]; rw [W_sub_Wd A P hK hb, ← hq]; exact h3
      have h5 : A.J P x i ∅ ^ 2 ≤ 4 * M ^ 2 := by
        have h6 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs] at h6; linarith [h6, (by ring : (2 * M) ^ 2 = 4 * M ^ 2)]
      have h7 : (A.J P x i ∅ + TT A P i x) ^ 2 ≤ 2 * (4 * M ^ 2 + TT A P i x ^ 2) := by
        nlinarith [sq_nonneg (A.J P x i ∅ - TT A P i x)]
      rw [abs_mul]
      calc |A.J P x i ∅| * |R i x| ≤ (2 * M) * (L * (q * (A.J P x i ∅ + TT A P i x)) ^ 2) :=
            mul_le_mul h2 h4 (abs_nonneg _) (by positivity)
        _ = (2 * M * L * q ^ 2) * (A.J P x i ∅ + TT A P i x) ^ 2 := by ring
        _ ≤ (2 * M * L * q ^ 2) * (2 * (4 * M ^ 2 + TT A P i x ^ 2)) :=
            mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = _ := by ring
    calc q * |∑ i, A.J P x i ∅ * R i x| ≤ q * ∑ i, |A.J P x i ∅ * R i x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hq0.le
      _ ≤ q * ∑ i, (q ^ 2 * (4 * M * L)) * (4 * M ^ 2 + TT A P i x ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h1 i) hq0.le
      _ = _ := by rw [← Finset.mul_sum]; ring
  have bS : BM (fun x => ∑ i, (4 * M ^ 2 + TT A P i x ^ 2)) :=
    BM.sum _ fun i _ => (BM.const _).add ((bT i).pow 2)
  calc |∫ x, q * ∑ i, A.J P x i ∅ * R i x ∂μ|
      ≤ ∫ x, |q * ∑ i, A.J P x i ∅ * R i x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (q ^ 3 * (4 * M * L)) * ∑ i, (4 * M ^ 2 + TT A P i x ^ 2) ∂μ :=
        integral_mono (bJR.abs.integrable μ) (((BM.const _).mul bS).integrable μ) hbd
    _ = (q ^ 3 * (4 * M * L)) * ∑ i, (4 * M ^ 2 + ∫ x, TT A P i x ^ 2 ∂μ) := by
        rw [integral_const_mul,
          integral_finsetSum _ fun i _ => ((BM.const _).add ((bT i).pow 2)).integrable μ]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_add (integrable_const _) (((bT i).pow 2).integrable μ)]
        simp
    _ ≤ (q ^ 3 * (4 * M * L)) * ∑ _i : Pt K b, (4 * M ^ 2 + K * Λ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        exact add_le_add le_rfl (TT_sq_le A P hK hb hS i)
    _ = L * (4 * M * (4 * M ^ 2 + K * Λ) / √((K : ℝ) * b)) := by
        rw [Finset.sum_const, card_univ, nsmul_eq_mul, card_pt, div_eq_mul_inv, ← hq]
        calc q ^ 3 * (4 * M * L) * ((K : ℝ) * b * (4 * M ^ 2 + K * Λ))
            = (q ^ 2 * ((K : ℝ) * b)) * (L * (4 * M * (4 * M ^ 2 + K * Λ) * q)) := by ring
          _ = _ := by rw [hqq, one_mul]

end

end CVNet.NormalApprox
