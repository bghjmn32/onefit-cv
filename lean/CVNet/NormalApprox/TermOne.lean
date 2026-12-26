import CVNet.NormalApprox.Sums
/-! # The Stein factor: empirical second moment against conditional variance -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet.NormalApprox
universe u
open CVArray

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

variable [IsProbabilityMeasure P] {M Λ : ℝ}

theorem term1 (hK : 2 ≤ K) (hb : 2 ≤ b) (hS : A.Stab P M Λ) :
    ∫ x, (∑ j : Pt K b, (A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅)) ^ 2 ∂sampleLaw K b P
      ≤ (16 * M ^ 4 + 32 * M ^ 2 + 2) * Λ * ((K : ℝ) * b) := by
  have hn := npos hK hb
  have hn1 : 1 ≤ (K : ℝ) * b := by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    have h2 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    nlinarith
  have hΛ1 := hS.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hM0 : 0 ≤ M := M_nonneg A P hK hS
  have bJ := BM_J A P hS.bdd
  have bC := BM_condVar A P hS.bdd
  have bd := BM_dJ A P hS.bdd
  set μ := sampleLaw K b P with hμ
  have hmain := ortho μ (fun j x => A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅)
    (fun j j' x => A.J P x j {j'} ^ 2 - A.condVar P x j.1 {j'})
    (fun j => ((bJ j ∅).pow 2).sub (bC j.1 ∅)) (fun j j' => ((bJ j {j'}).pow 2).sub (bC j.1 {j'}))
    ?_ ?_ ?_
  · refine hmain.trans ?_
    have hdiag : ∀ j : Pt K b, ∫ x, (A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅) ^ 2 ∂μ ≤ 16 * M ^ 4 := by
      intro j
      have h1 : ∀ x, (A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅) ^ 2 ≤ 16 * M ^ 4 := by
        intro x
        have h2 := A.abs_J_le P hS.bdd x j ∅
        have h3 := A.condVar_le P hS.bdd x j.1 ∅
        have h4 : A.J P x j ∅ ^ 2 ≤ 4 * M ^ 2 := by
          have h6 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          rw [sq_abs] at h6; linarith [h6, (by ring : (2 * M) ^ 2 = 4 * M ^ 2)]
        have h5 : |A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅| ≤ 4 * M ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (A.J P x j ∅), sq_nonneg M, h3.1, h3.2]
        have h7 := pow_le_pow_left₀ (abs_nonneg _) h5 2
        rw [sq_abs] at h7
        linarith [h7, (by ring : (4 * M ^ 2) ^ 2 = 16 * M ^ 4)]
      calc ∫ x, (A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅) ^ 2 ∂μ ≤ ∫ _x, 16 * M ^ 4 ∂μ :=
            integral_mono (((((bJ j ∅).pow 2).sub (bC j.1 ∅)).pow 2).integrable μ) (integrable_const _) h1
        _ = 16 * M ^ 4 := by simp
    have hoff : ∀ j : Pt K b, ∑ j' ∈ univ.erase j, ∫ x, (A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅
        - (A.J P x j {j'} ^ 2 - A.condVar P x j.1 {j'})) ^ 2 ∂μ ≤ (32 * M ^ 2 + 2) * Λ := by
      intro j
      rw [sum_erase_eq j]
      · have h1 : ∀ j' ∈ univ.filter (fun j' : Pt K b => j'.1 ≠ j.1),
            ∫ x, (A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅
              - (A.J P x j {j'} ^ 2 - A.condVar P x j.1 {j'})) ^ 2 ∂μ
            ≤ 32 * M ^ 2 * (Λ / ((K : ℝ) * b))
              + 2 * ∫ x, (A.condVar P x j.1 ∅ - A.condVar P x j.1 {j'}) ^ 2 ∂μ := by
          intro j' hj'
          simp only [mem_filter, mem_univ, true_and] at hj'
          have h2 : ∀ x, (A.J P x j ∅ ^ 2 - A.condVar P x j.1 ∅
              - (A.J P x j {j'} ^ 2 - A.condVar P x j.1 {j'})) ^ 2
              ≤ 32 * M ^ 2 * A.dJ P x j j' ∅ ^ 2
                + 2 * (A.condVar P x j.1 ∅ - A.condVar P x j.1 {j'}) ^ 2 := by
            intro x
            have h3 : A.dJ P x j j' ∅ = A.J P x j ∅ - A.J P x j {j'} := by simp [CVArray.dJ]
            have h4 := A.abs_J_le P hS.bdd x j ∅
            have h5 := A.abs_J_le P hS.bdd x j {j'}
            have h6 : |A.J P x j ∅ + A.J P x j {j'}| ≤ 4 * M :=
              (abs_add_le _ _).trans (by linarith)
            have h7 : (A.J P x j ∅ + A.J P x j {j'}) ^ 2 ≤ 16 * M ^ 2 := by
              have h8 := pow_le_pow_left₀ (abs_nonneg _) h6 2
              rw [sq_abs] at h8; linarith [h8, (by ring : (4 * M) ^ 2 = 16 * M ^ 2)]
            set a := A.J P x j ∅
            set a' := A.J P x j {j'}
            set c := A.condVar P x j.1 ∅ - A.condVar P x j.1 {j'} with hc
            have h9 : a ^ 2 - A.condVar P x j.1 ∅ - (a' ^ 2 - A.condVar P x j.1 {j'})
                = (a - a') * (a + a') - c := by rw [hc]; ring
            rw [h9, h3]
            have h10 : ((a - a') * (a + a')) ^ 2 ≤ 16 * M ^ 2 * (a - a') ^ 2 := by
              rw [mul_pow, mul_comm]
              exact mul_le_mul_of_nonneg_right h7 (sq_nonneg _)
            nlinarith [sq_nonneg ((a - a') * (a + a') + c)]
          have h11 := dJ_sq_le A P hK hb hS j j' ∅ (Ne.symm hj') (by simp)
          calc _ ≤ ∫ x, (32 * M ^ 2 * A.dJ P x j j' ∅ ^ 2
                + 2 * (A.condVar P x j.1 ∅ - A.condVar P x j.1 {j'}) ^ 2) ∂μ :=
                integral_mono (((((bJ j ∅).pow 2).sub (bC j.1 ∅)).sub
                    (((bJ j {j'}).pow 2).sub (bC j.1 {j'}))).pow 2 |>.integrable μ)
                  ((((BM.const _).mul ((bd j j' ∅).pow 2)).add
                    ((BM.const _).mul (((bC j.1 ∅).sub (bC j.1 {j'})).pow 2))).integrable μ) h2
            _ = 32 * M ^ 2 * ∫ x, A.dJ P x j j' ∅ ^ 2 ∂μ
                + 2 * ∫ x, (A.condVar P x j.1 ∅ - A.condVar P x j.1 {j'}) ^ 2 ∂μ := by
                rw [integral_add (((BM.const _).mul ((bd j j' ∅).pow 2)).integrable μ)
                  (((BM.const _).mul (((bC j.1 ∅).sub (bC j.1 {j'})).pow 2)).integrable μ),
                  integral_const_mul, integral_const_mul]
            _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h11 (by positivity)) le_rfl
        refine (Finset.sum_le_sum h1).trans ?_
        rw [Finset.sum_add_distrib]
        have h16 : ∑ j' ∈ univ.filter (fun j' : Pt K b => j'.1 ≠ j.1),
            2 * ∫ x, (A.condVar P x j.1 ∅ - A.condVar P x j.1 {j'}) ^ 2 ∂μ
            = 2 * ∑ j' ∈ univ.filter (fun j' : Pt K b => j'.1 ≠ j.1),
              ∫ x, (A.condVar P x j.1 ∅ - A.condVar P x j.1 {j'}) ^ 2 ∂μ := (Finset.mul_sum _ _ _).symm
        rw [h16]
        have h12 := sum_filter_const_le (univ.filter (fun j' : Pt K b => j'.1 ≠ j.1))
          (c := 32 * M ^ 2 * (Λ / ((K : ℝ) * b))) (by positivity)
        have h13 : ((K : ℝ) * b) * (32 * M ^ 2 * (Λ / ((K : ℝ) * b))) = 32 * M ^ 2 * Λ := by
          field_simp
        have h14 := hS.var j.1
        have h15 : Λ / ((K : ℝ) * b) ≤ Λ := div_le_self hΛ hn1
        linarith
      · intro j' _ hj'
        have h1 : ∀ x, A.J P x j {j'} = A.J P x j ∅ := fun x => A.J_insert_same P x j ∅ j' hj'
        have h2 : ∀ x, A.condVar P x j.1 {j'} = A.condVar P x j.1 ∅ := fun x =>
          condVar_same A P x j.1 ∅ j' hj'
        simp [h1, h2]
    calc _ ≤ ∑ _j : Pt K b, 16 * M ^ 4 + ∑ _j : Pt K b, (32 * M ^ 2 + 2) * Λ :=
          add_le_add (Finset.sum_le_sum fun j _ => hdiag j) (Finset.sum_le_sum fun j _ => hoff j)
      _ = ((K : ℝ) * b) * (16 * M ^ 4 + (32 * M ^ 2 + 2) * Λ) := by
          rw [Finset.sum_const, Finset.sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, card_pt]; ring
      _ ≤ ((K : ℝ) * b) * ((16 * M ^ 4 + 32 * M ^ 2 + 2) * Λ) := by
          refine mul_le_mul_of_nonneg_left ?_ hn.le
          have : 16 * M ^ 4 ≤ 16 * M ^ 4 * Λ := le_mul_of_one_le_right (by positivity) hΛ1
          linarith
      _ = _ := by ring
  ·
    intro j j' hjj x z
    rw [A.J_update P x j {j'} j' z hjj.symm (Or.inr (mem_singleton_self _)),
      A.condVar_update P x j.1 {j'} j' z (Or.inr (mem_singleton_self _))]
  · intro j g hg hup
    obtain ⟨hgm, G, hG⟩ := hg
    have h1 := A.integral_J_sq_mul P hS.bdd j ∅ hgm hG hup
    have bg : BM g := ⟨hgm, G, hG⟩
    simp_rw [sub_mul]
    rw [integral_sub ((((bJ j ∅).pow 2).mul bg).integrable μ) (((bC j.1 ∅).mul bg).integrable μ), h1, sub_self]
  · intro j j' _ g hg hup
    obtain ⟨hgm, G, hG⟩ := hg
    have h1 := A.integral_J_sq_mul P hS.bdd j {j'} hgm hG hup
    have bg : BM g := ⟨hgm, G, hG⟩
    simp_rw [sub_mul]
    rw [integral_sub ((((bJ j {j'}).pow 2).mul bg).integrable μ) (((bC j.1 {j'}).mul bg).integrable μ), h1,
      sub_self]

end

end CVNet.NormalApprox
