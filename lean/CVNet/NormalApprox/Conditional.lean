import CVNet.NormalApprox.TermOne
import CVNet.NormalApprox.TermThree
/-! # Mean squared error of the Stein factor -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.NormalApprox
universe u
open CVArray

theorem Lam_L2 (K : ℕ) (hK : 2 ≤ K) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ℕ) (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (A : CVArray Z K b) (Λ : ℝ), 2 ≤ b → A.Stab P M Λ →
        ∫ x, (Lam A P x - A.s2 P) ^ 2 ∂sampleLaw K b P ≤ C * Λ / ((K : ℝ) * b) := by
  obtain ⟨C₂, h20, h2⟩ := condVar_L2.{u} K hK M
  obtain ⟨C₄, h40, h4⟩ := Qdelta_L2.{u} K hK M
  refine ⟨4 * ((16 * M ^ 4 + 32 * M ^ 2 + 2) + C₂ + (12 * M ^ 2 + 7) + C₄), by positivity, ?_⟩
  intro b Z _ P _ A Λ hb hS
  have hn := npos hK hb
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have t1 := term1 A P hK hb hS
  have t3 := term3 A P hK hb hS
  have t2 := h2 b Z P A Λ hb hS
  have t4 := h4 b Z P A Λ hb hS
  have hs2 := (s2_decomp hK (by omega : 1 ≤ b) P A hS.bdd).1
  have bJ := BM_J A P hS.bdd
  have bd := BM_dJ A P hS.bdd
  have bC := BM_condVar A P hS.bdd
  set μ := sampleLaw K b P with hμ
  let a1 : (Pt K b → Z) → ℝ := fun x => ∑ j : Pt K b, (A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅)
  let c2 : Fin K → (Pt K b → Z) → ℝ := fun k x => A.condVar P x k ∅ - ∫ y, A.condVar P y k ∅ ∂μ
  let a3 : (Pt K b → Z) → ℝ := fun x => ∑ j : Pt K b, mm A P j x
  let a4 : (Pt K b → Z) → ℝ := fun x => Qform (A.Delta P x) - A.Cn P
  have b1 : BM a1 := BM.sum _ fun j _ => ((bJ j ∅).pow 2).sub (bC j.1 ∅)
  have b2 : ∀ k, BM (c2 k) := fun k => (bC k ∅).sub (BM.const _)
  have b3 : BM a3 := BM.sum _ fun j _ => BM.sum _ fun i _ => (bd j i ∅).mul (bJ i {j})
  have bD : ∀ p q, BM (fun x => A.Delta P x p q) := by
    intro p q
    by_cases h : p.1 = q.1
    · simp only [CVArray.Delta, h, ite_true]; exact BM.const _
    · simp only [CVArray.Delta, h, ite_false]; exact bd p q ∅
  have b4 : BM a4 := by
    refine BM.sub ?_ (BM.const _)
    unfold Qform
    refine BM.div_const (BM.sum _ fun p _ => BM.sum _ fun q _ => ?_) _
    by_cases h : p.1 = q.1
    · simp only [h, ite_true]; exact BM.const _
    · simp only [h, ite_false]; exact (bD p q).mul (bD q p)
  have key : ∀ x, Lam A P x - A.s2 P
      = a1 x / ((K : ℝ) * b) + (∑ k, c2 k x) / K + a3 x / ((K : ℝ) * b) + a4 x := by
    intro x
    have e1 : a1 x = ∑ j, A.J P x j ∅ ^ 2 - (b : ℝ) * ∑ k, A.condVar P x k ∅ := by
      simp only [a1]
      rw [Finset.sum_sub_distrib, sum_fst (fun k => A.condVar P x k ∅)]
    have e2 : (∑ k, c2 k x) / K = (∑ k, A.condVar P x k ∅) / K - A.Dn P := by
      simp only [c2]
      rw [Finset.sum_sub_distrib, sub_div]; rfl
    have e3 : a3 x = ∑ i, A.J P x i ∅ * TT A P i x - ((K : ℝ) * b) * Qform (A.Delta P x) :=
      sum_mm A P hK hb x
    have e4 : Lam A P x = (∑ i, A.J P x i ∅ ^ 2 + ∑ i, A.J P x i ∅ * TT A P i x) / ((K : ℝ) * b) := by
      rw [Lam, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e1, e2, e3, e4, hs2]
    simp only [a4]
    field_simp
    ring
  have hsq : ∀ x, (Lam A P x - A.s2 P) ^ 2
      ≤ 4 * (a1 x / ((K : ℝ) * b)) ^ 2 + 4 * ((∑ k, c2 k x) / K) ^ 2
        + 4 * (a3 x / ((K : ℝ) * b)) ^ 2 + 4 * a4 x ^ 2 := by
    intro x
    rw [key]
    set p := a1 x / ((K : ℝ) * b)
    set q := (∑ k, c2 k x) / K
    set r := a3 x / ((K : ℝ) * b)
    set s := a4 x
    nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s), sq_nonneg (q - r),
      sq_nonneg (q - s), sq_nonneg (r - s)]
  have i1 : BM (fun x => 4 * (a1 x / ((K : ℝ) * b)) ^ 2) := (BM.const _).mul ((b1.div_const _).pow 2)
  have i2 : BM (fun x => 4 * ((∑ k, c2 k x) / K) ^ 2) :=
    (BM.const _).mul (((BM.sum _ fun k _ => b2 k).div_const _).pow 2)
  have i3 : BM (fun x => 4 * (a3 x / ((K : ℝ) * b)) ^ 2) := (BM.const _).mul ((b3.div_const _).pow 2)
  have i4 : BM (fun x => 4 * a4 x ^ 2) := (BM.const _).mul (b4.pow 2)
  have j1 : ∫ x, 4 * (a1 x / ((K : ℝ) * b)) ^ 2 ∂μ
      ≤ 4 * ((16 * M ^ 4 + 32 * M ^ 2 + 2) * (Λ / ((K : ℝ) * b))) := by
    simp_rw [div_pow]
    rw [integral_const_mul, integral_div]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    refine t1.trans (le_of_eq ?_)
    field_simp
  have j3 : ∫ x, 4 * (a3 x / ((K : ℝ) * b)) ^ 2 ∂μ
      ≤ 4 * ((12 * M ^ 2 + 7) * (Λ / ((K : ℝ) * b))) := by
    simp_rw [div_pow]
    rw [integral_const_mul, integral_div]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    refine t3.trans (le_of_eq ?_)
    field_simp
  have j2 : ∫ x, 4 * ((∑ k, c2 k x) / K) ^ 2 ∂μ ≤ 4 * (C₂ * (Λ / ((K : ℝ) * b))) := by
    have h5 : ∀ x, 4 * ((∑ k, c2 k x) / K) ^ 2 ≤ 4 * ((∑ k, c2 k x ^ 2) / K) := by
      intro x
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h6 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin K))) (f := fun k => c2 k x)
      simp only [card_univ, Fintype.card_fin] at h6
      rw [div_pow, div_le_div_iff₀ (by positivity) hK0]
      calc (∑ k, c2 k x) ^ 2 * K ≤ (K * ∑ k, c2 k x ^ 2) * K := mul_le_mul_of_nonneg_right h6 hK0.le
        _ = _ := by ring
    have b5 : BM (fun x => 4 * ((∑ k, c2 k x ^ 2) / K)) :=
      (BM.const _).mul ((BM.sum _ fun k _ => (b2 k).pow 2).div_const _)
    refine (integral_mono (i2.integrable μ) (b5.integrable μ) h5).trans ?_
    rw [integral_const_mul, integral_div, integral_finsetSum _ fun k _ => ((b2 k).pow 2).integrable μ]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_iff₀ hK0]
    calc ∑ k, ∫ x, c2 k x ^ 2 ∂μ ≤ ∑ _k : Fin K, C₂ * Λ / ((K : ℝ) * b) :=
          Finset.sum_le_sum fun k _ => t2 k
      _ = _ := by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have j4 : ∫ x, 4 * a4 x ^ 2 ∂μ ≤ 4 * (C₄ * (Λ / ((K : ℝ) * b))) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (t4.trans (le_of_eq ?_)) (by norm_num)
    ring
  calc ∫ x, (Lam A P x - A.s2 P) ^ 2 ∂μ
      ≤ ∫ x, (4 * (a1 x / ((K : ℝ) * b)) ^ 2 + 4 * ((∑ k, c2 k x) / K) ^ 2
        + 4 * (a3 x / ((K : ℝ) * b)) ^ 2 + 4 * a4 x ^ 2) ∂μ :=
        integral_mono ((((BM_Lam A P hS.bdd).sub (BM.const _)).pow 2).integrable μ)
          ((((i1.add i2).add i3).add i4).integrable μ) hsq
    _ = ∫ x, 4 * (a1 x / ((K : ℝ) * b)) ^ 2 ∂μ + ∫ x, 4 * ((∑ k, c2 k x) / K) ^ 2 ∂μ
        + ∫ x, 4 * (a3 x / ((K : ℝ) * b)) ^ 2 ∂μ + ∫ x, 4 * a4 x ^ 2 ∂μ := by
        rw [integral_add (((i1.add i2).add i3).integrable μ) (i4.integrable μ),
          integral_add ((i1.add i2).integrable μ) (i3.integrable μ),
          integral_add (i1.integrable μ) (i2.integrable μ)]
    _ ≤ _ := add_le_add (add_le_add (add_le_add j1 j2) j3) j4
    _ = _ := by ring

end CVNet.NormalApprox
