import CVNet.Reading.Increment
/-! # Foldwise reading: mean square of the increment for one source -/

open MeasureTheory Finset

namespace CVNet
universe u v
variable {κ : Const}

namespace Reading
open ScoreAux Pooled

/-- Index: `A ⊂ I_k` with `h` points and `C ⊂ I_l` with `h - 1` points, `2h ≤ b`. -/
structure VIx (I : Inst.{u} κ) where
  h : ℕ
  k : Fin κ.K
  l : Fin κ.K
  A : Finset (Fin I.b)
  C : Finset (Fin I.b)
  two_le : 2 * h ≤ I.b
  kl : k ≠ l
  cA : A.card = h
  cC : C.card + 1 = h

theorem binv_dom {ι : Inst.{u} κ → Type v} : Dom (ι := ι) (fun I _ _ => ((I.b : ℝ))⁻¹) (-1) := by
  refine ((Dom.npow (ι := ι) (-1)).grp_const_mul (κ.K : ℝ)).mono fun I i x => ?_
  have hb0 : (0 : ℝ) < I.b := lt_of_lt_of_le one_pos (one_le_b_real I)
  have hK : (0 : ℝ) < κ.K := by exact_mod_cast lt_of_lt_of_le two_pos κ.two_le_K
  have hn : 0 < I.n := I.n_pos
  rw [Real.rpow_neg_one, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  unfold Inst.n
  refine le_of_eq ?_
  field_simp

/-- The design obtained by adding to `C` a point `s ∉ C` of fold `l`. -/
def VIx.ins {I : Inst.{u} κ} (q : VIx I) (s : Fin I.b) (hs : s ∉ q.C) : FIx I where
  h := q.h
  a := fun _ => insert s q.C
  one_le := by have := q.cC; omega
  h_le := by have := q.two_le; omega
  card_a := fun _ => by rw [card_insert_of_notMem hs]; exact q.cC

/-- Design of the row fold. -/
def VIx.row {I : Inst.{u} κ} (q : VIx I) : FIx I where
  h := q.h
  a := fun _ => q.A
  one_le := by have := q.cC; omega
  h_le := by have := q.two_le; omega
  card_a := fun _ => q.cA

theorem inc_dom : Dom (ι := fun I : Inst.{u} κ => VIx I) (fun I q x =>
    dsg_avg (univ \ q.C) (fun s => (Yp I x q.k q.l q.A (insert s q.C) - Yp I x q.k q.l q.A q.C) ^ 2) / (q.h : ℝ) ^ 2) (-2) := by
  classical
  obtain ⟨m, dm, m0, hm⟩ := dfold_max.{u} (κ := κ)
  obtain ⟨R, dR, R0, hR⟩ := row_dom.{u} (κ := κ)
  obtain ⟨Qm, dQm, Qm0, hQm⟩ := Qm_dom.{u} (κ := κ)
  obtain ⟨P, dP, hP⟩ := adj_stable.{u} (κ := κ)
  have d1 : Dom (ι := fun I : Inst.{u} κ => VIx I × Pt κ.K I.b)
      (fun I i x => if hs : i.2.2 ∉ i.1.C then m I (i.1.ins i.2.2 hs) x else 0) (-1 / 2) := by
    refine CondsAux.dom_of_cases dm fun I i => ?_
    by_cases hs : i.2.2 ∉ i.1.C
    · exact Or.inr ⟨i.1.ins i.2.2 hs, fun x => by rw [dite_eq_left hs]⟩
    · exact Or.inl fun x => dite_eq_right hs
  obtain ⟨α, dα, α0, hα⟩ := Dom.exists_max (ι := fun I : Inst.{u} κ => VIx I) (F := fun I : Inst.{u} κ => Pt κ.K I.b) 1 1
    (fun I => CondsAux.card_le_one I) (X := fun I (q : VIx I) (p : Pt κ.K I.b) x =>
      if hs : p.2 ∉ q.C then m I (q.ins p.2 hs) x else 0) d1
  have hstep : ∀ u, ∃ (Q ν : (I : Inst.{u} κ) → VIx I → I.Ω → ℝ), (u < κ.T → Dom Q 0 ∧ Dom ν (-1 / 2)) ∧
      (∀ I q x, 0 ≤ Q I q x) ∧ (∀ I q x, 0 ≤ ν I q x) ∧ ∀ (I : Inst.{u} κ) (q : VIx I) (x : I.Ω), u < κ.T →
        (∀ s, ‖I.hes x q.k u (q.l, s)‖ ≤ Q I q x) ∧
          ∀ s, s ∉ q.C → ∀ j ∈ q.C, ‖vv I x q.k q.l q.C u s j‖ ≤ ν I q x := by
    intro u
    by_cases hu : u < κ.T
    swap
    · exact ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun h => absurd h hu, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl,
        fun _ _ _ h => absurd h hu⟩
    obtain ⟨ρ, Q, dQ, hLoc⟩ := loc_dom.{u} (κ := κ) u hu
    have d2 : Dom (ι := fun I : Inst.{u} κ => VIx I × (Pt κ.K I.b × Pt κ.K I.b))
        (fun I i x => if i.2.1.2 ∉ i.1.C ∧ i.2.2.2 ∈ i.1.C then
          ‖vv I x i.1.k i.1.l i.1.C u i.2.1.2 i.2.2.2‖ else 0) (-1 / 2) := by
      refine CondsAux.dom_of_cases (read_tan_dom.{u} (κ := κ) u hu.le) fun I i => ?_
      by_cases hi : i.2.1.2 ∉ i.1.C ∧ i.2.2.2 ∈ i.1.C
      · refine Or.inr ⟨⟨i.1.k, (i.1.l, i.2.2.2), GB i.1.l (insert i.2.1.2 i.1.C), (i.1.l, i.2.1.2), Ne.symm i.1.kl,
          mem_GB.2 ⟨rfl, mem_insert_of_mem hi.2⟩, fun h => hi.1 ?_⟩, fun x => by rw [ite_eq_left hi]; exact le_rfl⟩
        have h1 : i.2.1.2 = i.2.2.2 := (Prod.ext_iff.1 h).2
        rw [h1]; exact hi.2
      · exact Or.inl fun x => ite_eq_right hi
    obtain ⟨ν, dν, ν0, hν⟩ := Dom.exists_max (ι := fun I : Inst.{u} κ => VIx I)
      (F := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b) 2 1 (fun I => CondsAux.card_le_two I)
      (X := fun I (q : VIx I) (p : Pt κ.K I.b × Pt κ.K I.b) x => if p.1.2 ∉ q.C ∧ p.2.2 ∈ q.C then
          ‖vv I x q.k q.l q.C u p.1.2 p.2.2‖ else 0) d2
    refine ⟨fun I q x => Q I (q.k, ∅) x, ν, fun _ => ⟨dQ.reindex _, dν⟩,
      fun I q x => zero_le_one.trans (hLoc I q.k ∅ x).1, ν0, fun I q x _ => ⟨fun s => ?_, fun s hs j hj => ?_⟩⟩
    · exact (StepD.tang_loc_norms (hLoc I q.k ∅ x).2 (q.l, s)).2
    · have h1 := (le_abs_self _).trans (hν I q ((q.l, s), (q.l, j)) x)
      rw [ite_eq_left (show s ∉ q.C ∧ j ∈ q.C from ⟨hs, hj⟩)] at h1
      exact h1
  choose Q ν hd Q0 ν0 hb using hstep
  have dβ := dm.reindex (ι' := fun I : Inst.{u} κ => VIx I) fun I q => q.row
  have dR' := dR.reindex (ι' := fun I : Inst.{u} κ => VIx I) fun I q => (q.k, q.l, q.A)
  have dQm' := dQm.reindex (ι' := fun I : Inst.{u} κ => VIx I) fun I q => q.k
  have dP' := dP.reindex (ι' := fun I : Inst.{u} κ => VIx I) fun I q => q.k
  have dX := X_dom'.{u} (κ := κ) (ι := fun I => VIx I)
  have dδ : Dom (ι := fun I : Inst.{u} κ => VIx I) (fun I q x => P I q.k x * (2 * (I.X x * Qm I q.k x))) (1 / 2) :=
    (dP'.mul ((dX.mul dQm').grp_const_mul 2)).cast (by norm_num)
  have dS : Dom (ι := fun I : Inst.{u} κ => VIx I) (fun I q x => ∑ u ∈ range κ.T, |(Q u I q x * ν u I q x) ^ 2|) (-1) :=
    Dom.sum_range κ.T fun u hu => (((hd u hu).1.mul (hd u hu).2).pow 2).cast (by norm_num)
  have dW : Dom (ι := fun I : Inst.{u} κ => VIx I) (fun I q x =>
      2 * ((2 * α I q x) * (2 * m I q.row x)) ^ 2 + 4 * κ.T * ((I.b : ℝ)⁻¹ * ((I.L)⁻¹ ^ 2
        * ((I.X x * (P I q.k x * (2 * (I.X x * Qm I q.k x)))) ^ 2 * (R I (q.k, q.l, q.A) x ^ 2
          * ∑ u ∈ range κ.T, |(Q u I q x * ν u I q x) ^ 2|))))) (-2) := by
    have a1 := ((((dα.grp_const_mul 2).mul (dβ.grp_const_mul 2)).pow 2).grp_const_mul 2).cast
      (show ((2 : ℕ) : ℝ) * (-1 / 2 + -1 / 2) = -2 by norm_num)
    have a2 := ((binv_dom.mul ((Dom.grp_Linv.pow 2).mul (((dX.mul dδ).pow 2).mul ((dR'.pow 2).mul dS)))).grp_const_mul
      (4 * κ.T)).cast (show (-1 : ℝ) + (((2 : ℕ) : ℝ) * -1 + (((2 : ℕ) : ℝ) * (1 / 2 + 1 / 2)
        + (((2 : ℕ) : ℝ) * 0 + -1))) = -2 by norm_num)
    exact a1.add a2
  refine dW.of_le (fun I q x => by
    have : 0 ≤ dsg_avg (univ \ q.C) (fun s => (Yp I x q.k q.l q.A (insert s q.C) - Yp I x q.k q.l q.A q.C) ^ 2) :=
      dsg_avg_nonneg fun _ _ => sq_nonneg _
    positivity) fun I q x => ?_
  have hh0 : (0 : ℝ) < q.h := by exact_mod_cast q.row.one_le
  have n1 := α0 I q x
  have n2 := m0 I q.row x
  have n3 := (hP I q.k x).1
  have n4 := I.X_nonneg x
  have n5 := Qm0 I q.k x
  rw [div_le_iff₀ (by positivity), mul_comm]
  refine (inc_le I x q.kl q.cA q.cC q.two_le (α := 2 * α I q x) (β := 2 * m I q.row x) (R := R I (q.k, q.l, q.A) x)
    (δ := P I q.k x * (2 * (I.X x * Qm I q.k x))) (Qu := fun u => Q u I q x) (ν := fun u => ν u I q x)
    (by positivity) (by positivity) (fun u => Q0 u I q x) (fun u => ν0 u I q x) ?_ ?_ ?_ ?_ ?_ ?_).trans (le_of_eq ?_)
  · intro s hs i
    refine center_abs_le I.two_le_b (fun u => tabB I x (insert s q.C) (q.k, u) (q.l, s)) (fun u => ?_) i
    refine (hm I (q.ins s hs) (q.k, u) (q.l, s) x (mem_insert_self _ _)).trans ?_
    have h1 := (le_abs_self _).trans (hα I q (q.l, s) x)
    rw [dite_eq_left hs] at h1
    exact h1
  · intro i hi j
    exact center_abs_le I.two_le_b (fun u => tabB I x q.A (q.l, u) (q.k, i))
      (fun u => hm I q.row (q.l, u) (q.k, i) x hi) j
  · exact fun v => hR I q.k q.l q.A x q.kl q.C v
  · exact fun u hu s hs j hj => (hb u I q x hu).2 s hs j hj
  · exact fun u hu s => (hb u I q x hu).1 s
  · intro u hu i
    refine ((hP I q.k x).2.2 (GB q.l q.C) (cdir I x q.k i) u hu).trans (mul_le_mul_of_nonneg_left ?_ n3)
    exact cdir_le I x q.k (fun i => hQm I q.k i x) i
  · simp only [abs_sq]
    ring

end Reading
end CVNet
