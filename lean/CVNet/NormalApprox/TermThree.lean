import CVNet.NormalApprox.Sums
/-! # The Stein factor: cross term against the quadratic form -/

open MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet.NormalApprox
universe u
open CVArray

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z)

/-- `m_j = ∑_{i in another fold} Δ_{ji} J_i^{{j}}`. -/
noncomputable def mm (j : Pt K b) (x : Pt K b → Z) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), A.dJ P x j i ∅ * A.J P x i {j}

/-- `m_j^{[j']}`: `m_j` with the point `j'` removed. -/
noncomputable def mm' (j j' : Pt K b) (x : Pt K b → Z) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j'), A.dJ P x j i {j'} * A.J P x i {j, j'}

lemma sum_mm (hK : 2 ≤ K) (hb : 2 ≤ b) (x : Pt K b → Z) :
    ∑ j, mm A P j x = ∑ i, A.J P x i ∅ * TT A P i x - ((K : ℝ) * b) * Qform (A.Delta P x) := by
  have hn := npos hK hb
  have h1 : ∀ j, mm A P j x
      = ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), A.dJ P x j i ∅ * A.J P x i ∅
        - ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1), A.dJ P x j i ∅ * A.dJ P x i j ∅ := by
    intro j
    rw [mm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : A.dJ P x i j ∅ = A.J P x i ∅ - A.J P x i {j} := by simp [CVArray.dJ]
    rw [h2]; ring
  simp_rw [h1, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm' (t' := univ) (s' := fun i => univ.filter (fun j : Pt K b => j.1 ≠ i.1))]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [TT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · intro i j
      simp only [mem_univ, mem_filter, true_and, and_true]
      exact ne_comm
  · rw [Qform, mul_div_cancel₀ _ hn.ne']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.1 = j.1
    · simp [h]
    · have h' : ¬ j.1 = i.1 := fun h2 => h h2.symm
      simp [CVArray.Delta, h, h']

variable [IsProbabilityMeasure P] {M Λ : ℝ}

lemma diff_same (j j' : Pt K b) (h : j'.1 = j.1) (x : Pt K b → Z) :
    mm A P j x - mm' A P j j' x
      = ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j'),
        (A.J P x i {j} - A.J P x i {j, j'}) * A.dJ P x j i {j'} := by
  have h1 : univ.filter (fun i : Pt K b => i.1 ≠ j.1)
      = univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j') := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hi; exact ⟨hi, fun h2 => hi (h2 ▸ h)⟩
    · exact fun hi => hi.1
  rw [mm, mm', h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : A.J P x j {j'} = A.J P x j ∅ := A.J_insert_same P x j ∅ j' h
  have h3 : A.J P x j (insert i {j'}) = A.J P x j {i} := by
    rw [Finset.pair_comm]; exact A.J_insert_same P x j {i} j' h
  have h4 : A.dJ P x j i {j'} = A.dJ P x j i ∅ := by
    rw [CVArray.dJ, CVArray.dJ, h2, h3]; simp
  rw [h4]; ring

lemma diff_ne (j j' : Pt K b) (h : j'.1 ≠ j.1) (x : Pt K b → Z) :
    mm A P j x - mm' A P j j' x
      = A.dJ P x j j' ∅ * A.J P x j' {j}
        + ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j'), A.J P x i {j} * A.ddJ P x j i j' ∅
        + ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j'),
          (A.J P x i {j} - A.J P x i {j, j'}) * A.dJ P x j i {j'} := by
  have h1 : univ.filter (fun i : Pt K b => i.1 ≠ j.1)
      = insert j' (univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j')) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro hi
      by_cases h2 : i = j'
      · exact Or.inl h2
      · exact Or.inr ⟨hi, h2⟩
    · rintro (h2 | h2)
      · rw [h2]; exact h
      · exact h2.1
  have h2 : j' ∉ univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j') := by simp
  rw [mm, mm', h1, Finset.sum_insert h2, add_sub_assoc, ← Finset.sum_sub_distrib, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : A.ddJ P x j i j' ∅ = A.dJ P x j i ∅ - A.dJ P x j i {j'} := by
    simp only [CVArray.ddJ, CVArray.dJ, insert_empty_eq]; ring
  rw [h3]; ring

theorem term3 (hK : 2 ≤ K) (hb : 2 ≤ b) (hS : A.Stab P M Λ) :
    ∫ x, (∑ j : Pt K b, mm A P j x) ^ 2 ∂sampleLaw K b P ≤ (12 * M ^ 2 + 7) * Λ * ((K : ℝ) * b) := by
  have hn := npos hK hb
  have hΛ : 0 ≤ Λ := zero_le_one.trans hS.one_le
  have hM0 : 0 ≤ M := M_nonneg A P hK hS
  have bJ := BM_J A P hS.bdd
  have bd := BM_dJ A P hS.bdd
  have bdd : ∀ p r j : Pt K b, BM (fun x => A.ddJ P x p r j ∅) := fun p r j =>
    (((bJ p ∅).sub (bJ p (insert r ∅))).sub (bJ p (insert j ∅))).add (bJ p (insert r (insert j ∅)))
  have bm : ∀ j, BM (mm A P j) := fun j => BM.sum _ fun i _ => (bd j i ∅).mul (bJ i {j})
  have bm' : ∀ j j', BM (mm' A P j j') := fun j j' =>
    BM.sum _ fun i _ => (bd j i {j'}).mul (bJ i {j, j'})
  set μ := sampleLaw K b P with hμ
  have hmain := ortho μ (mm A P) (mm' A P) bm bm' ?_ ?_ ?_
  · refine hmain.trans ?_
    have hdiag : ∀ j : Pt K b, ∫ x, mm A P j x ^ 2 ∂μ ≤ Λ := by
      intro j
      refine le_trans (le_of_eq ?_) (hS.grp7 j)
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [mm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    let t2 : Pt K b → Pt K b → (Pt K b → Z) → ℝ := fun j j' x =>
      ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j'), A.J P x i {j} * A.ddJ P x j i j' ∅
    let t3 : Pt K b → Pt K b → (Pt K b → Z) → ℝ := fun j j' x =>
      ∑ i ∈ univ.filter (fun i : Pt K b => i.1 ≠ j.1 ∧ i ≠ j'),
        (A.J P x i {j} - A.J P x i {j, j'}) * A.dJ P x j i {j'}
    have b2 : ∀ j j', BM (t2 j j') := fun j j' => BM.sum _ fun i _ => (bJ i {j}).mul (bdd j i j')
    have b3 : ∀ j j', BM (t3 j j') := fun j j' =>
      BM.sum _ fun i _ => ((bJ i {j}).sub (bJ i {j, j'})).mul (bd j i {j'})
    have h3 : ∀ j j', j ≠ j' → ∫ x, t3 j j' x ^ 2 ∂μ ≤ Λ / ((K : ℝ) * b) := fun j j' h => hS.grp6 j j' h
    let F : Pt K b → Pt K b → ℝ := fun j j' =>
      if j'.1 = j.1 then 0 else 12 * M ^ 2 * (Λ / ((K : ℝ) * b)) + 3 * ∫ x, t2 j j' x ^ 2 ∂μ
    have hpair : ∀ j, ∀ j' ∈ univ.erase j, ∫ x, (mm A P j x - mm' A P j j' x) ^ 2 ∂μ
        ≤ 3 * (Λ / ((K : ℝ) * b)) + F j j' := by
      intro j j' hj'
      have hne : j ≠ j' := (Finset.ne_of_mem_erase hj').symm
      have hq : 0 ≤ Λ / ((K : ℝ) * b) := by positivity
      by_cases h : j'.1 = j.1
      · have e1 : ∀ x, mm A P j x - mm' A P j j' x = t3 j j' x := diff_same A P j j' h
        simp_rw [e1]
        simp only [F, h, ite_true]
        linarith [h3 j j' hne]
      · have e1 : ∀ x, mm A P j x - mm' A P j j' x
            = A.dJ P x j j' ∅ * A.J P x j' {j} + t2 j j' x + t3 j j' x := diff_ne A P j j' h
        simp_rw [e1]
        simp only [F, h, ite_false]
        have e2 : ∀ x, (A.dJ P x j j' ∅ * A.J P x j' {j} + t2 j j' x + t3 j j' x) ^ 2
            ≤ 12 * M ^ 2 * A.dJ P x j j' ∅ ^ 2 + 3 * t2 j j' x ^ 2 + 3 * t3 j j' x ^ 2 := by
          intro x
          have h4 := pow_le_pow_left₀ (abs_nonneg _) (A.abs_J_le P hS.bdd x j' {j}) 2
          rw [sq_abs] at h4
          have h5 : (A.dJ P x j j' ∅ * A.J P x j' {j}) ^ 2 ≤ 4 * M ^ 2 * A.dJ P x j j' ∅ ^ 2 := by
            rw [mul_pow, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            linarith [h4, (by ring : (2 * M) ^ 2 = 4 * M ^ 2)]
          set a := A.dJ P x j j' ∅ * A.J P x j' {j}
          nlinarith [sq_nonneg (a - t2 j j' x), sq_nonneg (a - t3 j j' x), sq_nonneg (t2 j j' x - t3 j j' x)]
        have h11 := dJ_sq_le A P hK hb hS j j' ∅ (Ne.symm h) (by simp)
        have i1 : BM (fun x => 12 * M ^ 2 * A.dJ P x j j' ∅ ^ 2) := (BM.const _).mul ((bd j j' ∅).pow 2)
        have i2 : BM (fun x => 3 * t2 j j' x ^ 2) := (BM.const _).mul ((b2 j j').pow 2)
        have i3 : BM (fun x => 3 * t3 j j' x ^ 2) := (BM.const _).mul ((b3 j j').pow 2)
        calc _ ≤ ∫ x, (12 * M ^ 2 * A.dJ P x j j' ∅ ^ 2 + 3 * t2 j j' x ^ 2 + 3 * t3 j j' x ^ 2) ∂μ :=
              integral_mono (((((bd j j' ∅).mul (bJ j' {j})).add (b2 j j')).add (b3 j j')).pow 2 |>.integrable μ)
                (((i1.add i2).add i3).integrable μ) e2
          _ = 12 * M ^ 2 * ∫ x, A.dJ P x j j' ∅ ^ 2 ∂μ + 3 * ∫ x, t2 j j' x ^ 2 ∂μ
              + 3 * ∫ x, t3 j j' x ^ 2 ∂μ := by
              rw [integral_add ((i1.add i2).integrable μ) (i3.integrable μ),
                integral_add (i1.integrable μ) (i2.integrable μ), integral_const_mul, integral_const_mul,
                integral_const_mul]
          _ ≤ 12 * M ^ 2 * (Λ / ((K : ℝ) * b)) + 3 * ∫ x, t2 j j' x ^ 2 ∂μ + 3 * (Λ / ((K : ℝ) * b)) :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left h11 (by positivity)) le_rfl)
                (mul_le_mul_of_nonneg_left (h3 j j' hne) (by norm_num))
          _ = _ := by ring
    have hoff : ∀ j : Pt K b, ∑ j' ∈ univ.erase j, ∫ x, (mm A P j x - mm' A P j j' x) ^ 2 ∂μ
        ≤ (12 * M ^ 2 + 6) * Λ := by
      intro j
      refine (Finset.sum_le_sum (hpair j)).trans ?_
      rw [Finset.sum_add_distrib]
      have c1 := sum_filter_const_le (univ.erase j) (c := 3 * (Λ / ((K : ℝ) * b))) (by positivity)
      have c1' : ((K : ℝ) * b) * (3 * (Λ / ((K : ℝ) * b))) = 3 * Λ := by field_simp
      have c2 : ∑ j' ∈ univ.erase j, F j j' = ∑ j' ∈ univ.filter (fun j' : Pt K b => j'.1 ≠ j.1),
          (12 * M ^ 2 * (Λ / ((K : ℝ) * b)) + 3 * ∫ x, t2 j j' x ^ 2 ∂μ) := by
        rw [sum_erase_eq j]
        · refine Finset.sum_congr rfl fun j' hj' => ?_
          simp only [mem_filter, mem_univ, true_and] at hj'
          simp only [F, hj', ite_false]
        · intro j' _ hj'
          simp only [F, hj', ite_true]
      have c3 : ∑ j' ∈ univ.filter (fun j' : Pt K b => j'.1 ≠ j.1),
          (12 * M ^ 2 * (Λ / ((K : ℝ) * b)) + 3 * ∫ x, t2 j j' x ^ 2 ∂μ)
          = ∑ _j' ∈ univ.filter (fun j' : Pt K b => j'.1 ≠ j.1), 12 * M ^ 2 * (Λ / ((K : ℝ) * b))
            + 3 * ∑ j' ∈ univ.filter (fun j' : Pt K b => j'.1 ≠ j.1), ∫ x, t2 j j' x ^ 2 ∂μ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum (f := fun j' => ∫ x, t2 j j' x ^ 2 ∂μ)]
      have c4 := sum_filter_const_le (univ.filter (fun j' : Pt K b => j'.1 ≠ j.1))
        (c := 12 * M ^ 2 * (Λ / ((K : ℝ) * b))) (by positivity)
      have c4' : ((K : ℝ) * b) * (12 * M ^ 2 * (Λ / ((K : ℝ) * b))) = 12 * M ^ 2 * Λ := by field_simp
      have c5 : ∑ j' ∈ univ.filter (fun j' : Pt K b => j'.1 ≠ j.1), ∫ x, t2 j j' x ^ 2 ∂μ ≤ Λ := hS.grp5 j
      rw [c2, c3]
      linarith
    calc _ ≤ ∑ _j : Pt K b, Λ + ∑ _j : Pt K b, (12 * M ^ 2 + 6) * Λ :=
          add_le_add (Finset.sum_le_sum fun j _ => hdiag j) (Finset.sum_le_sum fun j _ => hoff j)
      _ = _ := by
          rw [Finset.sum_const, Finset.sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, card_pt]; ring
  ·
    intro j j' hjj x z
    unfold mm'
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [dJ_update A P x j i {j'} j' z hjj.symm (Or.inr (mem_singleton_self _)),
      A.J_update P x i {j, j'} j' z hi.2.symm (Or.inr (by simp))]
  · intro j g hg hup
    unfold mm
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i _ => ((bd j i ∅).mul ((bJ i {j}).mul hg)).integrable μ]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    refine dJ_mean A P hS.bdd j i ∅ ((bJ i {j}).mul hg) fun x z => ?_
    rw [hup, A.J_update P x i {j} j z (fun h => hi (h ▸ rfl)) (Or.inr (mem_singleton_self _))]
  · intro j j' _ g hg hup
    unfold mm'
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i _ => ((bd j i {j'}).mul ((bJ i {j, j'}).mul hg)).integrable μ]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi
    refine dJ_mean A P hS.bdd j i {j'} ((bJ i {j, j'}).mul hg) fun x z => ?_
    rw [hup, A.J_update P x i {j, j'} j z (fun h => hi.1 (h ▸ rfl)) (Or.inr (mem_insert_self _ _))]

end

end CVNet.NormalApprox
