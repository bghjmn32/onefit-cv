import CVNet.Reading.MeanTable
/-! # Foldwise reading: averaged table against table of deletions -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

/-- Index: number `h` of sources per fold, fold `k`, source `q` outside the fold. -/
structure BIx (I : Inst.{u} κ) where
  h : ℕ
  k : Fin κ.K
  q : Pt κ.K I.b
  one_le : 1 ≤ h
  h_le : h ≤ I.b
  hq : q.1 ≠ k

/-- Index of the number of sources per fold. -/
abbrev HIx (I : Inst.{u} κ) := {h : ℕ // 1 ≤ h ∧ h ≤ I.b}

theorem Vb_dom : Dom (ι := fun I : Inst.{u} κ => BIx I)
    (fun I q x => (I.b : ℝ) / q.h * ‖Vb I q.h x q.k q.q‖) (-1 / 2) := by
  classical
  have hstep : ∀ u, ∃ g : (I : Inst.{u} κ) → BIx I → I.Ω → ℝ, (u < κ.T → Dom g (-1 / 2)) ∧
      ∀ (I : Inst.{u} κ) (q : BIx I) (x : I.Ω), u < κ.T →
        ‖∑ B ∈ (univ : Finset (Fin I.b)).powersetCard q.h, wB q.h q.q.2 B • dcB I x q.k q.q B u‖
          ≤ (q.h : ℝ) / I.b * g I q x := by
    intro u
    by_cases hu : u < κ.T
    swap
    · exact ⟨fun _ _ _ => 0, fun h => absurd h hu, fun _ _ _ h => absurd h hu⟩
    obtain ⟨ρ, Q, dQ, hLoc⟩ := loc_dom.{u} (κ := κ) u hu
    have d1 : Dom (ι := fun I : Inst.{u} κ => (BIx I × Pt κ.K I.b) × Finset (Fin I.b))
        (fun I i x => if i.1.2 ≠ i.1.1.q ∧ i.1.1.q.2 ∈ i.2 then
          ‖I.S.read (x i.1.2) (I.S.tan 1 x i.1.1.k (GB i.1.1.q.1 i.2) i.1.1.q u).1‖ else 0) (-1 / 2) := by
      refine CondsAux.dom_of_cases (read_tan_dom.{u} (κ := κ) u hu.le) fun I i => ?_
      by_cases hi : i.1.2 ≠ i.1.1.q ∧ i.1.1.q.2 ∈ i.2
      · exact Or.inr ⟨⟨i.1.1.k, i.1.1.q, GB i.1.1.q.1 i.2, i.1.2, i.1.1.hq, mem_GB.2 ⟨rfl, hi.2⟩, hi.1⟩,
          fun x => by rw [ite_eq_left hi]⟩
      · exact Or.inl fun x => ite_eq_right hi
    have d2 := Dom.wavg (ι := fun I : Inst.{u} κ => BIx I × Pt κ.K I.b) (F := fun I : Inst.{u} κ => Finset (Fin I.b))
      (X := fun I i B x => if i.2 ≠ i.1.q ∧ i.1.q.2 ∈ B then
          ‖I.S.read (x i.2) (I.S.tan 1 x i.1.k (GB i.1.q.1 B) i.1.q u).1‖ else 0) d1
      (fun I i B => if B ∈ (univ : Finset (Fin I.b)).powersetCard i.1.h then
        (I.b : ℝ) / i.1.h * (wB i.1.h i.1.q.2 B * if i.2.1 = i.1.q.1 ∧ i.2 ≠ i.1.q ∧ i.2.2 ∈ B then 1 else 0) else 0)
      (fun I i B => by
        have := wB_nonneg i.1.h i.1.q.2 B
        split_ifs <;> positivity)
      (fun I i => by
        have hh0 : (0 : ℝ) < i.1.h := by exact_mod_cast i.1.one_le
        have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
        rw [sum_ite_mem, univ_inter, ← mul_sum]
        by_cases hc : i.2.1 = i.1.q.1 ∧ i.2 ≠ i.1.q
        · have hne : i.1.q.2 ≠ i.2.2 := fun h => hc.2 (Prod.ext hc.1 h.symm)
          have e : ∀ B : Finset (Fin I.b), (if i.2.1 = i.1.q.1 ∧ i.2 ≠ i.1.q ∧ i.2.2 ∈ B then (1 : ℝ) else 0)
              = if i.2.2 ∈ B then 1 else 0 := fun B => by simp only [hc.1, hc.2, ne_eq, not_false_eq_true, true_and]
          simp only [e]
          refine (mul_le_mul_of_nonneg_left (sum_wB_two i.1.one_le i.1.h_le I.two_le_b hne) (by positivity)).trans
            (le_of_eq ?_)
          field_simp
        · have e : ∀ B : Finset (Fin I.b), (if i.2.1 = i.1.q.1 ∧ i.2 ≠ i.1.q ∧ i.2.2 ∈ B then (1 : ℝ) else 0) = 0 :=
            fun B => ite_eq_right fun h => hc ⟨h.1, h.2.1⟩
          simp only [e, mul_zero, sum_const_zero]
          exact zero_le_one)
    obtain ⟨ν, dν, ν0, hν⟩ := Dom.exists_max (ι := fun I : Inst.{u} κ => BIx I)
      (F := fun I : Inst.{u} κ => Pt κ.K I.b) 1 1 (fun I => CondsAux.card_le_one I)
      (X := fun I (q : BIx I) (s : Pt κ.K I.b) x => ∑ B, (if B ∈ (univ : Finset (Fin I.b)).powersetCard q.h then
        (I.b : ℝ) / q.h * (wB q.h q.q.2 B * if s.1 = q.q.1 ∧ s ≠ q.q ∧ s.2 ∈ B then 1 else 0) else 0)
        * |if s ≠ q.q ∧ q.q.2 ∈ B then ‖I.S.read (x s) (I.S.tan 1 x q.k (GB q.q.1 B) q.q u).1‖ else 0|) d2
    have dQ' := dQ.reindex (ι' := fun I : Inst.{u} κ => BIx I) fun I q => (q.k, ∅)
    refine ⟨fun I q x => (I.L)⁻¹ * (I.X x * (√I.n * (Q I (q.k, ∅) x * ν I q x))), fun _ => ?_, fun I q x _ => ?_⟩
    · exact (Dom.grp_Linv.mul (X_dom'.mul (Dom.grp_sqrtn_dom.mul (dQ'.mul dν)))).cast (by norm_num)
    · have hh0 : (0 : ℝ) < q.h := by exact_mod_cast q.one_le
      have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
      refine (avg_dcB_le I q.h x q.k q.hq u (η := (q.h : ℝ) / I.b * ν I q x) (hLoc I q.k ∅ x).2
        (mul_nonneg (by positivity) (ν0 I q x)) fun s => ?_).trans (le_of_eq (by ring))
      have h1 := (le_abs_self _).trans (hν I q s x)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (q.h : ℝ) / I.b))
      simp only [ite_mul, zero_mul]
      rw [sum_ite_mem, univ_inter, mul_sum]
      refine sum_congr rfl fun B _ => ?_
      by_cases hB : q.q.2 ∈ B
      · by_cases hs : s.1 = q.q.1 ∧ s ≠ q.q ∧ s.2 ∈ B
        · simp only [ite_eq_left hs, ite_eq_left (show s ≠ q.q ∧ q.q.2 ∈ B from ⟨hs.2.1, hB⟩), abs_norm]
          field_simp
        · simp only [ite_eq_right hs]; ring
      · rw [wB_zero q.h hB]; ring
  choose g hg1 hg2 using hstep
  obtain ⟨P, dP, hP⟩ := tanF_stable.{u} (κ := κ) κ.T le_rfl
  have dP' := dP.reindex (ι' := fun I : Inst.{u} κ => BIx I) fun I q => q.k
  refine ((dP'.mul (Dom.sum_range κ.T hg1)).cast (show (0 : ℝ) + -1 / 2 = -1 / 2 by norm_num)).of_le
    (fun I q x => by positivity) fun I q x => ?_
  have hh0 : (0 : ℝ) < q.h := by exact_mod_cast q.one_le
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have h1 : ‖Vb I q.h x q.k q.q‖ ≤ P I q.k x * ((q.h : ℝ) / I.b * ∑ u ∈ range κ.T, |g u I q x|) := by
    rw [Vb_eq]
    refine ((hP I q.k x).2 {q.q} _).trans (mul_le_mul_of_nonneg_left ?_ (hP I q.k x).1)
    rw [mul_sum]
    exact sum_le_sum fun u hu => (hg2 u I q x (mem_range.1 hu)).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The difference table averaged over the source design. -/
noncomputable def mbar (I : Inst.{u} κ) (h : ℕ) (x : I.Ω) (p q : Pt κ.K I.b) : ℝ :=
  ∑ B ∈ (univ : Finset (Fin I.b)).powersetCard h, wB h q.2 B * tabB I x B p q

theorem mbar_sub (I : Inst.{u} κ) {h : ℕ} (hh : 1 ≤ h) (hb : h ≤ I.b) (x : I.Ω) {p q : Pt κ.K I.b} (hpq : p.1 ≠ q.1) :
    mbar I h x p q - tabB I x {q.2} p q = fderiv ℝ (I.S.score (x p)) (I.S.read (x p) (I.S.par x p.1 ∅ κ.T))
      (I.S.read (x p) (Vb I h x p.1 q).1) := by
  have h1 : tabB I x {q.2} p q = ∑ B ∈ (univ : Finset (Fin I.b)).powersetCard h, wB h q.2 B * tabB I x {q.2} p q := by
    rw [← sum_mul, sum_wB hh hb, one_mul]
  rw [h1]
  unfold mbar Vb
  rw [← sum_sub_distrib, Prod.fst_sum, map_sum, map_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [Prod.smul_fst, map_smul, map_smul, Prod.fst_sub, map_sub, map_sub, tabB_eq I x B hpq, tabB_eq I x {q.2} hpq,
    GB_single, smul_eq_mul]
  ring

theorem Vb_update (I : Inst.{u} κ) (h : ℕ) (x : I.Ω) (k : Fin κ.K) {q : Pt κ.K I.b} (hq : q.1 ≠ k) (s : Pt κ.K I.b)
    (hs : s.1 = k) (z : I.Z) : Vb I h (Function.update x s z) k q = Vb I h x k q := by
  unfold Vb
  refine sum_congr rfl fun B _ => ?_
  rw [tan_update I 1 x k _ q κ.T hq s hs z, tan_update I 1 x k _ q κ.T hq s hs z]

theorem measurable_Vb (I : Inst.{u} κ) (h : ℕ) (k : Fin κ.K) (q : Pt κ.K I.b) :
    Measurable fun x : I.Ω => Vb I h x k q := by
  unfold Vb
  refine Finset.measurable_fun_sum _ fun B _ => ?_
  have h1 := (measurable_tan I 1 k (GB q.1 B) q κ.T).sub (measurable_tan I 1 k {q} q κ.T)
  exact h1.const_smul (wB h q.2 B)

theorem bias_max : ∃ m : (I : Inst.{u} κ) → HIx I → I.Ω → ℝ, Dom m (-1 / 2) ∧ (∀ I h x, 0 ≤ m I h x) ∧
    ∀ (I : Inst.{u} κ) (h : HIx I) (x : I.Ω) (p q : Pt κ.K I.b),
      |mbar I h.1 x p q - I.cv.delTable x p q| ≤ ((h.1 : ℝ) / I.b + √(1 / I.b)) * m I h x := by
  classical
  have r1 := Dom.indep_one (ι := fun I : Inst.{u} κ => BIx I × Fin I.b) (fun I i => (i.1.k, i.2))
    (fun I i x => ((I.b : ℝ) / i.1.h) • (Vb I i.1.h x i.1.k i.1.q).1)
    (fun I i => (measurable_Vb I i.1.h i.1.k i.1.q).fst.const_smul _)
    (fun I i x z => by rw [Vb_update I i.1.h x i.1.k i.1.hq (i.1.k, i.2) rfl z])
    (a := -1 / 2) (((Vb_dom.{u} (κ := κ)).reindex fun I (i : BIx I × Fin I.b) => i.1).of_le (fun _ _ _ => norm_nonneg _)
      fun I i x => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_fst_le _) (by positivity))
  have s1 := (CondsAux.Qs_pt_dom.{u} (κ := κ)).reindex (ι' := fun I : Inst.{u} κ => BIx I × Fin I.b)
    fun I i => ((i.1.k, i.2), ∅)
  have c1 := (s1.mul r1).cast (show (0 : ℝ) + -1 / 2 = -1 / 2 by norm_num)
  have d1 : Dom (ι := fun I : Inst.{u} κ => HIx I × (Pt κ.K I.b × Pt κ.K I.b)) (fun I i x =>
      if i.2.1.1 = i.2.2.1 then 0 else I.Qs x i.2.1.1 ∅ (x i.2.1)
        * ‖I.S.read (x i.2.1) (((I.b : ℝ) / i.1.1) • (Vb I i.1.1 x i.2.1.1 i.2.2).1)‖) (-1 / 2) := by
    refine CondsAux.dom_of_cases c1 fun I i => ?_
    by_cases hi : i.2.1.1 = i.2.2.1
    · exact Or.inl fun x => ite_eq_left hi
    · exact Or.inr ⟨(⟨i.1.1, i.2.1.1, i.2.2, i.1.2.1, i.1.2.2, Ne.symm hi⟩, i.2.1.2), fun x => by rw [ite_eq_right hi]⟩
  obtain ⟨m₁, dm₁, m₁0, hm₁⟩ := Dom.exists_max (ι := fun I : Inst.{u} κ => HIx I)
    (F := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b) 2 1 (fun I => CondsAux.card_le_two I)
    (X := fun I (h : HIx I) (i : Pt κ.K I.b × Pt κ.K I.b) x => if i.1.1 = i.2.1 then 0 else I.Qs x i.1.1 ∅ (x i.1)
        * ‖I.S.read (x i.1) (((I.b : ℝ) / h.1) • (Vb I h.1 x i.1.1 i.2).1)‖) d1
  obtain ⟨e, de, e0, he⟩ := err_max.{u} (κ := κ)
  have d2 : Dom (ι := fun I : Inst.{u} κ => HIx I × Pt κ.K I.b) (fun I i x => e I ⟨1, fun _ => {i.2.2}, le_rfl,
      by have := I.two_le_b; omega, fun _ => card_singleton _⟩ x) (-1 / 2) := de.reindex _
  obtain ⟨m₂, dm₂, m₂0, hm₂⟩ := Dom.exists_max (ι := fun I : Inst.{u} κ => HIx I)
    (F := fun I : Inst.{u} κ => Pt κ.K I.b) 1 1 (fun I => CondsAux.card_le_one I)
    (X := fun I (_ : HIx I) (q : Pt κ.K I.b) x => e I ⟨1, fun _ => {q.2}, le_rfl,
      by have := I.two_le_b; omega, fun _ => card_singleton _⟩ x) d2
  refine ⟨fun I h x => m₁ I h x + m₂ I h x, dm₁.add dm₂, fun I h x => add_nonneg (m₁0 I h x) (m₂0 I h x),
    fun I h x p q => ?_⟩
  have hh0 : (0 : ℝ) < h.1 := by exact_mod_cast h.2.1
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hr : (0 : ℝ) ≤ (h.1 : ℝ) / I.b := by positivity
  have hs : (0 : ℝ) ≤ √(1 / I.b) := Real.sqrt_nonneg _
  have n1 := m₁0 I h x
  have n2 := m₂0 I h x
  by_cases hpq : p.1 = q.1
  · have z1 : mbar I h.1 x p q = 0 := by
      unfold mbar tabB
      exact sum_eq_zero fun B _ => by rw [dfold_same I x _ hpq, mul_zero]
    have z2 : I.cv.delTable x p q = 0 := by unfold CVArray.delTable; exact ite_eq_left hpq
    rw [z1, z2, sub_zero, abs_zero]
    positivity
  · have b1 : |mbar I h.1 x p q - tabB I x {q.2} p q| ≤ (h.1 : ℝ) / I.b * m₁ I h x := by
      rw [mbar_sub I h.2.1 h.2.2 x hpq]
      have a1 := hm₁ I h (p, q) x
      rw [ite_eq_right hpq] at a1
      have a2 := (le_abs_self _).trans a1
      have a3 := (I.score_norms x p.1 ∅ (x p)).1
      have a4 : ‖I.S.read (x p) (((I.b : ℝ) / h.1) • (Vb I h.1 x p.1 q).1)‖
          = (I.b : ℝ) / h.1 * ‖I.S.read (x p) (Vb I h.1 x p.1 q).1‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [a4] at a2
      rw [← Real.norm_eq_abs]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right a3 (norm_nonneg _))).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a2 hr)
      field_simp
    have b2 : |tabB I x {q.2} p q - I.cv.delTable x p q| ≤ √(1 / I.b) * m₂ I h x := by
      have a1 := he I ⟨1, fun _ => {q.2}, le_rfl, by have := I.two_le_b; omega, fun _ => card_singleton _⟩ p q x
        (mem_singleton_self _)
      have a2 := (le_abs_self _).trans (hm₂ I h q x)
      simp only [Nat.cast_one] at a1
      exact a1.trans (mul_le_mul_of_nonneg_left a2 hs)
    refine (abs_sub_le _ (tabB I x {q.2} p q) _).trans ((add_le_add b1 b2).trans ?_)
    nlinarith [mul_nonneg hr n2, mul_nonneg hs n1]

end Reading
end CVNet
