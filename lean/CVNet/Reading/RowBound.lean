import CVNet.Reading.BiasL1
/-! # Foldwise reading: operator bound on the side of the readouts -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

theorem sum_center_sq_le {b : ℕ} (hb : 2 ≤ b) (g : Fin b → ℝ) :
    ∑ j, (g j - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ j), g u) / ((b : ℝ) - 1)) ^ 2 ≤ 4 * ∑ j, g j ^ 2 := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hB0 : 0 < (b : ℝ) - 1 := by linarith
  have h1 : ∀ j, (g j - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ j), g u) / ((b : ℝ) - 1)) ^ 2
      ≤ 2 * g j ^ 2 + 2 * ((∑ u ∈ univ.filter (fun u : Fin b => u ≠ j), g u ^ 2) / ((b : ℝ) - 1)) := by
    intro j
    have h2 : ((∑ u ∈ univ.filter (fun u : Fin b => u ≠ j), g u) / ((b : ℝ) - 1)) ^ 2
        ≤ (∑ u ∈ univ.filter (fun u : Fin b => u ≠ j), g u ^ 2) / ((b : ℝ) - 1) := by
      have h3 := sq_sum_le_card_mul_sum_sq (s := univ.filter fun u : Fin b => u ≠ j) (f := g)
      rw [CVArray.card_ne j] at h3
      rw [div_pow, div_le_div_iff₀ (by positivity) hB0]
      nlinarith [sum_nonneg fun u (_ : u ∈ univ.filter fun u : Fin b => u ≠ j) => sq_nonneg (g u)]
    nlinarith [sq_nonneg (g j + (∑ u ∈ univ.filter (fun u : Fin b => u ≠ j), g u) / ((b : ℝ) - 1))]
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div]
  have h4 : ∑ j : Fin b, ∑ u ∈ univ.filter (fun u : Fin b => u ≠ j), g u ^ 2 = ((b : ℝ) - 1) * ∑ j, g j ^ 2 := by
    simp only [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    have h5 : (univ.filter fun j : Fin b => u ≠ j) = univ.filter fun j : Fin b => j ≠ u := by
      ext j; simp [ne_comm]
    rw [h5]; exact CVArray.card_ne u
  rw [h4, mul_div_cancel_left₀ _ hB0.ne']
  linarith

theorem dual_sq_le {α β : Type*} (A : Finset α) (C : Finset β) (M : β → α → ℝ) {c : ℝ} (_hc : 0 ≤ c)
    (h : ∀ z : α → ℝ, ∑ j ∈ C, (∑ i ∈ A, z i * M j i) ^ 2 ≤ c ^ 2 * ∑ i ∈ A, z i ^ 2) (y : β → ℝ) :
    ∑ i ∈ A, (∑ j ∈ C, M j i * y j) ^ 2 ≤ c ^ 2 * ∑ j ∈ C, y j ^ 2 := by
  obtain ⟨z, hz⟩ : ∃ z : α → ℝ, ∀ i, z i = ∑ j ∈ C, M j i * y j := ⟨_, fun _ => rfl⟩
  simp only [← hz]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ A, z i ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ j ∈ C, y j ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ Y := by rw [hY]; exact sum_nonneg fun _ _ => sq_nonneg _
  have h1 : S = ∑ j ∈ C, y j * ∑ i ∈ A, z i * M j i := by
    rw [hS]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sq]
    nth_rewrite 2 [hz]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h2 := sum_mul_sq_le_sq_mul_sq C y fun j => ∑ i ∈ A, z i * M j i
  rw [← h1, ← hY] at h2
  have h3 := mul_le_mul_of_nonneg_left (h z) hY0
  rw [← hS] at h3
  rw [← hS, ← hY]
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h4 : S * S ≤ (c ^ 2 * Y) * S := by nlinarith
    exact le_of_mul_le_mul_right h4 h0

theorem dual_sq_le_vec {α β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Finset α) (C : Finset β) (M : β → α → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z : α → ℝ, ∑ j ∈ C, (∑ i ∈ A, z i * M j i) ^ 2 ≤ c ^ 2 * ∑ i ∈ A, z i ^ 2) (v : β → E) :
    ∑ i ∈ A, ‖∑ j ∈ C, M j i • v j‖ ^ 2 ≤ c ^ 2 * ∑ j ∈ C, ‖v j‖ ^ 2 := by
  have hb : ∀ w : E, ‖w‖ ^ 2 = ∑ e, (inner ℝ (stdOrthonormalBasis ℝ E e) w) ^ 2 := fun w => by
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right w]
    exact sum_congr rfl fun e _ => by rw [Real.norm_eq_abs, sq_abs]
  simp only [hb]
  rw [sum_comm, sum_comm (s := C), mul_sum]
  refine sum_le_sum fun e _ => ?_
  have h1 := dual_sq_le A C M hc h fun j => inner ℝ (stdOrthonormalBasis ℝ E e) (v j)
  refine le_trans (le_of_eq ?_) h1
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  congr 1
  exact sum_congr rfl fun j _ => real_inner_smul_right _ _ _

theorem Qm_dom : ∃ Qm : (I : Inst.{u} κ) → Fin κ.K → I.Ω → ℝ, Dom Qm 0 ∧ (∀ I k x, 0 ≤ Qm I k x) ∧
    ∀ (I : Inst.{u} κ) (k : Fin κ.K) (i : Fin I.b) (x : I.Ω), I.Qs x k ∅ (x (k, i)) ≤ Qm I k x := by
  obtain ⟨m, dm, m0, hm⟩ := Dom.exists_max (ι := fun _ : Inst.{u} κ => Fin κ.K) (F := fun I : Inst.{u} κ => Pt κ.K I.b) 1 1
    (fun I => CondsAux.card_le_one I) (X := fun I k p x => I.Qs x k ∅ (x (k, p.2)))
    ((CondsAux.Qs_pt_dom.{u} (κ := κ)).reindex (ι' := fun I : Inst.{u} κ => Fin κ.K × Pt κ.K I.b) fun I i => ((i.1, i.2.2), ∅))
  exact ⟨m, dm, m0, fun I k i x => (le_abs_self _).trans (hm I k (k, i) x)⟩

theorem row_dom : ∃ R : (I : Inst.{u} κ) → Fin κ.K × Fin κ.K × Finset (Fin I.b) → I.Ω → ℝ, Dom R 0 ∧
    (∀ I q x, 0 ≤ R I q x) ∧ ∀ (I : Inst.{u} κ) (k l : Fin κ.K) (A : Finset (Fin I.b)) (x : I.Ω), k ≠ l →
      ∀ (C : Finset (Fin I.b)) (v : Fin I.b → I.E),
        ∑ i ∈ A, ‖∑ j ∈ C, center (tabB I x A) (l, j) (k, i) • v j‖ ^ 2 ≤ R I (k, l, A) x ^ 2 * ∑ j ∈ C, ‖v j‖ ^ 2 := by
  obtain ⟨Qm, dQm, Qm0, hQm⟩ := Qm_dom.{u} (κ := κ)
  obtain ⟨Tg, dT, hT⟩ := tan_grp_dom.{u} (κ := κ) κ.T le_rfl
  have one3 : |(1 : ℝ)| ≤ 3 := by norm_num
  have dT' := dT.reindex (ι' := fun I : Inst.{u} κ => Fin κ.K × Fin κ.K × Finset (Fin I.b))
    fun I q => (q.2.1, GB q.1 q.2.2, ⟨1, one3⟩)
  have dQ' := dQm.reindex (ι' := fun I : Inst.{u} κ => Fin κ.K × Fin κ.K × Finset (Fin I.b)) fun I q => q.2.1
  refine ⟨fun I q x => 2 * (Qm I q.2.1 x * (I.X x * Tg I (q.2.1, GB q.1 q.2.2, ⟨1, one3⟩) x)),
    ((dQ'.mul (X_dom'.mul dT')).grp_const_mul 2).cast (by norm_num), fun I q x => ?_, fun I k l A x hkl C v => ?_⟩
  · have h1 := Qm0 I q.2.1 x
    have h2 := I.X_nonneg x
    have h3 := (hT I (q.2.1, GB q.1 q.2.2, ⟨1, one3⟩) x).1
    positivity
  have hQ0 := Qm0 I l x
  have hX := I.X_nonneg x
  obtain ⟨hT0, hT1⟩ := hT I (l, GB k A, ⟨1, one3⟩) x
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Tg I (l, GB k A, ⟨1, one3⟩) x := ⟨_, rfl⟩
  rw [← hτ] at hT0
  simp only [← hτ] at hT1 ⊢
  refine dual_sq_le_vec A C (fun j i => center (tabB I x A) (l, j) (k, i)) (by positivity) (fun z => ?_) v
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ i ∈ A, z i • I.S.tan 1 x l (GB k A) (k, i) κ.T := ⟨_, rfl⟩
  have hWle : ‖W‖ ≤ τ * √(∑ i ∈ A, z i ^ 2) := by
    have h1 := hT1 (fun p => if p.1 = k ∧ p.2 ∈ A then z p.2 else 0) fun j hj => ite_eq_right fun h =>
      hkl (h.1.symm.trans hj)
    have e1 : ∑ p : Pt κ.K I.b, (if p.1 = k ∧ p.2 ∈ A then z p.2 else 0) • I.S.tan 1 x l (GB k A) p κ.T = W := by
      rw [hW, Fintype.sum_prod_type, sum_eq_single_of_mem k (mem_univ k)]
      · simp only [true_and, ite_smul, zero_smul]
        rw [sum_ite_mem, univ_inter]
      · intro k' _ hk'
        exact sum_eq_zero fun i _ => by simp [hk']
    have e2 : ∑ p : Pt κ.K I.b, (if p.1 = k ∧ p.2 ∈ A then z p.2 else 0) ^ 2 = ∑ i ∈ A, z i ^ 2 := by
      rw [Fintype.sum_prod_type, sum_eq_single_of_mem k (mem_univ k)]
      · simp only [true_and, ite_pow, zero_pow (two_ne_zero)]
        rw [sum_ite_mem, univ_inter]
      · intro k' _ hk'
        exact sum_eq_zero fun i _ => by simp [hk']
    rw [e2] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [← e1]
  obtain ⟨g, hg⟩ : ∃ g : Fin I.b → ℝ, ∀ j, g j = ∑ i ∈ A, z i * tabB I x A (l, j) (k, i) := ⟨_, fun _ => rfl⟩
  have hg1 : ∀ j, g j = fderiv ℝ (I.S.score (x (l, j))) (I.S.read (x (l, j)) (I.S.par x l ∅ κ.T))
      (I.S.read (x (l, j)) W.1) := by
    intro j
    rw [hg, hW, Prod.fst_sum, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Prod.smul_fst, map_smul, map_smul, smul_eq_mul, tabB_eq I x A (p := (l, j)) (q := (k, i)) (Ne.symm hkl)]
  have hg2 : ∀ j, |g j| ≤ Qm I l x * ‖I.S.read (x (l, j)) W.1‖ := by
    intro j
    rw [hg1, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (((I.score_norms x l ∅ (x (l, j))).1).trans (hQm I l j x)) (norm_nonneg _))
  have hsum : ∑ j, g j ^ 2 ≤ Qm I l x ^ 2 * (I.X x * ‖W‖) ^ 2 := by
    have h1 : ∑ j, g j ^ 2 ≤ Qm I l x ^ 2 * ∑ j : Fin I.b, ‖I.S.read (x (l, j)) W.1‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg2 j) 2
    have h2 : ∑ j : Fin I.b, ‖I.S.read (x (l, j)) W.1‖ ^ 2 ≤ ∑ s, ‖I.S.read (x s) W.1‖ ^ 2 := by
      rw [Fintype.sum_prod_type (f := fun s : Pt κ.K I.b => ‖I.S.read (x s) W.1‖ ^ 2)]
      exact single_le_sum (f := fun l => ∑ j : Fin I.b, ‖I.S.read (x (l, j)) W.1‖ ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ l)
    have h3 : ∑ s, ‖I.S.read (x s) W.1‖ ^ 2 ≤ (I.X x * ‖W‖) ^ 2 := by
      have h4 := I.sum_read_le x W.1
      have h5 : √(∑ s, ‖I.S.read (x s) W.1‖ ^ 2) ≤ I.X x * ‖W‖ :=
        h4.trans (mul_le_mul_of_nonneg_left (norm_fst_le W) hX)
      calc _ = √(∑ s, ‖I.S.read (x s) W.1‖ ^ 2) ^ 2 := (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg _))
  have hcen : ∀ j, ∑ i ∈ A, z i * center (tabB I x A) (l, j) (k, i)
      = g j - (∑ u ∈ univ.filter (fun u : Fin I.b => u ≠ j), g u) / ((I.b : ℝ) - 1) := by
    intro j
    unfold center
    simp only [mul_sub, sum_sub_distrib, hg]
    congr 1
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, mul_div_assoc]
  simp only [hcen]
  have hz0 : 0 ≤ ∑ i ∈ A, z i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hW2 : (I.X x * ‖W‖) ^ 2 ≤ (I.X x * τ) ^ 2 * ∑ i ∈ A, z i ^ 2 := by
    calc (I.X x * ‖W‖) ^ 2 ≤ (I.X x * (τ * √(∑ i ∈ A, z i ^ 2))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hWle hX) 2
      _ = _ := by rw [← mul_assoc, mul_pow, Real.sq_sqrt hz0]
  calc ∑ j ∈ C, (g j - (∑ u ∈ univ.filter (fun u : Fin I.b => u ≠ j), g u) / ((I.b : ℝ) - 1)) ^ 2
      ≤ ∑ j, (g j - (∑ u ∈ univ.filter (fun u : Fin I.b => u ≠ j), g u) / ((I.b : ℝ) - 1)) ^ 2 :=
        sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ ≤ 4 * ∑ j, g j ^ 2 := sum_center_sq_le I.two_le_b g
    _ ≤ 4 * (Qm I l x ^ 2 * ((I.X x * τ) ^ 2 * ∑ i ∈ A, z i ^ 2)) := by
        have h1 := hsum.trans (mul_le_mul_of_nonneg_left hW2 (sq_nonneg (Qm I l x)))
        linarith
    _ = _ := by ring

end Reading
end CVNet
