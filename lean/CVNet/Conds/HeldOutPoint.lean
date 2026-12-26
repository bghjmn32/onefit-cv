import CVNet.Conds.Basic
/-! # Pointwise bounds at the test point, maximised over deletions -/

open MeasureTheory Finset

namespace CVNet
namespace CondsAux
universe u v w
variable {κ : Const}

theorem Qs_pt_dom : Dom (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Finset (Pt κ.K I.b))
    (fun I q x => I.Qs x q.1.1 q.2 (x q.1)) 0 :=
  (Qs_dom (κ := κ)).reindex (fun I (q : Pt κ.K I.b × Finset (Pt κ.K I.b)) => (q.1.1, q.2, q.1.2))

theorem q1_pt_dom : Dom
    (ι := fun I : Inst.{u} κ => (Pt κ.K I.b × Finset (Pt κ.K I.b)) × Pt κ.K I.b)
    (fun I q x => ‖I.q1 x q.1.1.1 q.1.2 (x q.1.1) q.2‖) (-1 / 2) := by
  refine dom_of_cases (p1_dom (κ := κ) κ.T le_rfl) ?_
  rintro I ⟨⟨p, B⟩, r⟩
  by_cases h : r = p
  · left
    intro x
    subst h
    have h1 : del r (I.θ x r.1 κ.T) B = 0 := by
      simp only [del, θ_insert_same I x r.1 κ.T B r rfl, sub_self]
    simp only [Inst.q1, h1, map_zero, norm_zero]
  · right
    exact ⟨(p.1, B, ⟨(r, p), h⟩), fun x => le_rfl⟩

theorem q2_pt_dom : Dom
    (ι := fun I : Inst.{u} κ => (Pt κ.K I.b × Finset (Pt κ.K I.b)) × (Pt κ.K I.b × Pt κ.K I.b))
    (fun I q x => if q.2.1 = q.2.2 then 0 else ‖I.q2 x q.1.1.1 q.1.2 (x q.1.1) q.2.1 q.2.2‖) (-1) := by
  refine dom_of_cases (p2_test_dom (κ := κ) κ.T le_rfl) ?_
  rintro I ⟨⟨p, B⟩, r, j⟩
  by_cases h : r = j
  · left
    intro x
    simp only [h, ite_true]
  · right
    refine ⟨(p.1, B, ⟨(r, j), h⟩, p.2), fun x => ?_⟩
    simp only [ite_eq_right h]
    exact le_rfl

theorem card_le_one (I : Inst.{u} κ) : (Nat.card (Pt κ.K I.b) : ℝ) ≤ 1 * I.n ^ 1 := by
  rw [Nat.card_eq_fintype_card, card_pt I]; simp

theorem card_le_two (I : Inst.{u} κ) :
    (Nat.card (Pt κ.K I.b × Pt κ.K I.b) : ℝ) ≤ 1 * I.n ^ 2 := by
  rw [Nat.card_prod, Nat.cast_mul, Nat.card_eq_fintype_card, card_pt I]
  exact le_of_eq (by ring)

theorem q1_max : ∃ m : (I : Inst.{u} κ) → Pt κ.K I.b × Finset (Pt κ.K I.b) → I.Ω → ℝ,
    Dom m (-1 / 2) ∧ (∀ I q x, 0 ≤ m I q x) ∧
      ∀ (I : Inst.{u} κ) (p : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) (r : Pt κ.K I.b) (x : I.Ω),
        ‖I.q1 x p.1 B (x p) r‖ ≤ m I (p, B) x := by
  obtain ⟨m, hm, h0, h⟩ := Dom.exists_max (F := fun I : Inst.{u} κ => Pt κ.K I.b) 1 1
    (fun I => card_le_one I)
    (X := fun I (q : Pt κ.K I.b × Finset (Pt κ.K I.b)) r x => ‖I.q1 x q.1.1 q.2 (x q.1) r‖)
    (q1_pt_dom (κ := κ))
  exact ⟨m, hm, h0, fun I p B r x => le_trans (le_abs_self _) (h I (p, B) r x)⟩

theorem q2_max : ∃ m : (I : Inst.{u} κ) → Pt κ.K I.b × Finset (Pt κ.K I.b) → I.Ω → ℝ,
    Dom m (-1) ∧ (∀ I q x, 0 ≤ m I q x) ∧
      ∀ (I : Inst.{u} κ) (p : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) (r j : Pt κ.K I.b) (x : I.Ω),
        r ≠ j → ‖I.q2 x p.1 B (x p) r j‖ ≤ m I (p, B) x := by
  obtain ⟨m, hm, h0, h⟩ := Dom.exists_max (F := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b) 2 1
    (fun I => card_le_two I)
    (X := fun I (q : Pt κ.K I.b × Finset (Pt κ.K I.b)) (r : Pt κ.K I.b × Pt κ.K I.b) x =>
      if r.1 = r.2 then 0 else ‖I.q2 x q.1.1 q.2 (x q.1) r.1 r.2‖)
    (q2_pt_dom (κ := κ))
  refine ⟨m, hm, h0, fun I p B r j x hrj => ?_⟩
  have h1 := h I (p, B) (r, j) x
  simp only [ite_eq_right hrj] at h1
  exact le_trans (le_abs_self _) h1

theorem del_ls_dom : Dom
    (ι := fun I : Inst.{u} κ => (Pt κ.K I.b × Finset (Pt κ.K I.b)) × Pt κ.K I.b)
    (fun I q x => del q.2 (I.ls x q.1.1.1 (x q.1.1)) q.1.2) (-1 / 2) := by
  have h := ((Qs_pt_dom (κ := κ)).reindex
    (fun I (q : (Pt κ.K I.b × Finset (Pt κ.K I.b)) × Pt κ.K I.b) => q.1)).mul (q1_pt_dom (κ := κ))
  refine (h.mono_exp (a' := -1 / 2) (by norm_num)).mono ?_
  rintro I ⟨⟨p, B⟩, r⟩ x
  exact le_trans (I.ls_one x p.1 B (x p) r) (le_abs_self _)

theorem del_del_ls_dom : Dom
    (ι := fun I : Inst.{u} κ => (Pt κ.K I.b × Finset (Pt κ.K I.b)) × (Pt κ.K I.b × Pt κ.K I.b))
    (fun I q x => if q.2.1 = q.2.2 then 0
      else del q.2.1 (del q.2.2 (I.ls x q.1.1.1 (x q.1.1))) q.1.2) (-1) := by
  have hQ := (Qs_pt_dom (κ := κ)).reindex
    (fun I (q : (Pt κ.K I.b × Finset (Pt κ.K I.b)) × (Pt κ.K I.b × Pt κ.K I.b)) => q.1)
  have hr := (q1_pt_dom (κ := κ)).reindex
    (fun I (q : (Pt κ.K I.b × Finset (Pt κ.K I.b)) × (Pt κ.K I.b × Pt κ.K I.b)) => (q.1, q.2.1))
  have hj := (q1_pt_dom (κ := κ)).reindex
    (fun I (q : (Pt κ.K I.b × Finset (Pt κ.K I.b)) × (Pt κ.K I.b × Pt κ.K I.b)) => (q.1, q.2.2))
  have h := hQ.mul (((hr.mul hj).mono_exp (a' := -1) (by norm_num)).add (q2_pt_dom (κ := κ)))
  refine (h.mono_exp (a' := -1) (by norm_num)).mono ?_
  rintro I ⟨⟨p, B⟩, r, j⟩ x
  by_cases hrj : r = j
  · simp only [ite_eq_left hrj, abs_zero]
    exact abs_nonneg _
  · simp only [ite_eq_right hrj]
    exact le_trans (I.ls_two x p.1 B (x p) r j) (le_abs_self _)

theorem del_risk_dom : Dom
    (ι := fun I : Inst.{u} κ => (Fin κ.K × Finset (Pt κ.K I.b)) × Pt κ.K I.b)
    (fun I q x => del q.2 (I.cv.risk I.P x q.1.1) q.1.2) (-1 / 2) := by
  obtain ⟨Kr, hKr, h⟩ := risk_grp1_dom (κ := κ)
  refine (hKr.reindex
    (fun I (q : (Fin κ.K × Finset (Pt κ.K I.b)) × Pt κ.K I.b) => q.1)).mono ?_
  rintro I ⟨⟨k, B⟩, r⟩ x
  have h1 := (h I k B x).2 (Pi.single r 1)
  have h2 : ∑ s, (Pi.single r (1 : ℝ) : Pt κ.K I.b → ℝ) s * del s (I.cv.risk I.P x k) B
      = del r (I.cv.risk I.P x k) B := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · simp
  have h3 : ∑ s, (Pi.single r (1 : ℝ) : Pt κ.K I.b → ℝ) s ^ 2 = 1 := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · simp
  rw [h2, h3, Real.sqrt_one, mul_one] at h1
  exact le_trans h1 (le_abs_self _)

theorem del_del_risk_dom : Dom
    (ι := fun I : Inst.{u} κ => (Pt κ.K I.b × Finset (Pt κ.K I.b)) × (Pt κ.K I.b × Pt κ.K I.b))
    (fun I q x => if q.2.1 = q.2.2 then 0
      else del q.2.1 (del q.2.2 (I.cv.risk I.P x q.1.1.1)) q.1.2) (-1) := by
  have h := Dom.newpoint (κ := κ)
    (ι := fun I : Inst.{u} κ => (Pt κ.K I.b × Finset (Pt κ.K I.b)) × (Pt κ.K I.b × Pt κ.K I.b))
    (fun I q => q.1.1)
    (fun I q x ζ => if q.2.1 = q.2.2 then 0 else del q.2.1 (del q.2.2 (I.ls x q.1.1.1 ζ)) q.1.2)
    ?_ ?_ (del_del_ls_dom (κ := κ)) 1 le_rfl
  · refine (h.mono_exp (a' := -1) (by norm_num)).mono ?_
    rintro I ⟨⟨p, B⟩, r, j⟩ x
    by_cases hrj : r = j
    · simp only [ite_eq_left hrj, abs_zero]
      exact abs_nonneg _
    · simp only [ite_eq_right hrj, pow_one]
      rw [del_del_risk]
      exact le_trans abs_integral_le_integral_abs (le_abs_self _)
  · rintro I ⟨⟨p, B⟩, r, j⟩
    by_cases hrj : r = j
    · simp only [ite_eq_left hrj]
      exact measurable_const
    · simp only [ite_eq_right hrj]
      exact ((meas_ls I p.1 B).sub (meas_ls I p.1 (insert j B))).sub
        ((meas_ls I p.1 (insert r B)).sub (meas_ls I p.1 (insert j (insert r B))))
  · rintro I ⟨⟨p, B⟩, r, j⟩ x z ζ
    simp only [del, ls_update I x p.1 ζ _ p (Or.inl rfl) z]

theorem dJ_dom : Dom
    (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b × Finset (Pt κ.K I.b))
    (fun I q x => I.cv.dJ I.P x q.1 q.2.1 q.2.2) (-1 / 2) := by
  have h1 := (del_ls_dom (κ := κ)).reindex
    (fun I (q : Pt κ.K I.b × Pt κ.K I.b × Finset (Pt κ.K I.b)) => ((q.1, q.2.2), q.2.1))
  have h2 := (del_risk_dom (κ := κ)).reindex
    (fun I (q : Pt κ.K I.b × Pt κ.K I.b × Finset (Pt κ.K I.b)) => ((q.1.1, q.2.2), q.2.1))
  have h2' := (Dom.const (κ := κ)
    (ι := fun I : Inst.{u} κ => Pt κ.K I.b × Pt κ.K I.b × Finset (Pt κ.K I.b)) (-1)).mul h2
  refine (h1.add (h2'.mono_exp (a' := -1 / 2) (by norm_num))).mono ?_
  rintro I ⟨p, j, B⟩ x
  refine le_of_eq (congrArg abs ?_)
  change I.cv.dJ I.P x p j B
    = del j (I.ls x p.1 (x p)) B + -1 * del j (I.cv.risk I.P x p.1) B
  rw [dJ_eq_del, del_J]
  ring

theorem ddJ_dom : Dom
    (ι := fun I : Inst.{u} κ => (Pt κ.K I.b × Finset (Pt κ.K I.b)) × (Pt κ.K I.b × Pt κ.K I.b))
    (fun I q x => if q.2.1 = q.2.2 then 0 else I.cv.ddJ I.P x q.1.1 q.2.1 q.2.2 q.1.2) (-1) := by
  have h2 := (Dom.const (κ := κ)
    (ι := fun I : Inst.{u} κ => (Pt κ.K I.b × Finset (Pt κ.K I.b)) × (Pt κ.K I.b × Pt κ.K I.b))
    (-1)).mul (del_del_risk_dom (κ := κ))
  refine ((del_del_ls_dom (κ := κ)).add (h2.mono_exp (a' := -1) (by norm_num))).mono ?_
  rintro I ⟨⟨p, B⟩, r, j⟩ x
  by_cases hrj : r = j
  · simp only [ite_eq_left hrj, abs_zero]
    exact abs_nonneg _
  · simp only [ite_eq_right hrj]
    refine le_of_eq (congrArg abs ?_)
    rw [ddJ_eq_del, del_del_J]
    ring

theorem Qs_nonneg (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    0 ≤ I.Qs x k B ζ := by
  have h : 0 ≤ I.rad x k B ζ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun o => ‖I.S.read ζ (I.θ x k κ.T (insO o B))‖) (mem_univ none))
  have hC : 0 ≤ κ.C := le_trans zero_le_one κ.one_le_C
  unfold Inst.Qs
  positivity

theorem sum_const_pt (I : Inst.{u} κ) (a : ℝ) : ∑ _r : Pt κ.K I.b, a = I.n * a := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_pt I]

theorem sqrt_sum_sq_le (I : Inst.{u} κ) (c : Pt κ.K I.b → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ r, |c r| ≤ m) : √(∑ r, c r ^ 2) ≤ I.n ^ (1 / 2 : ℝ) * m := by
  have h1 : ∑ r, c r ^ 2 ≤ I.n * m ^ 2 := by
    rw [← sum_const_pt I]
    exact Finset.sum_le_sum fun r _ => sq_le_sq' (neg_le_of_abs_le (h r)) (le_of_abs_le (h r))
  calc √(∑ r, c r ^ 2) ≤ √(I.n * m ^ 2) := Real.sqrt_le_sqrt h1
    _ = I.n ^ (1 / 2 : ℝ) * m := by
      rw [Real.sqrt_mul (n_pos I).le, Real.sqrt_sq hm, sqrt_n]

theorem meas_θ (I : Inst.{u} κ) (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b)) :
    Measurable fun x : I.Ω => I.θ x k t B := (I.measurable_run k t B).fst

theorem norm_sum_θ_le (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b))
    (s : Finset (Pt κ.K I.b)) (c : Pt κ.K I.b → ℝ) :
    ‖∑ r ∈ s, c r • del r (I.θ x k t) B‖ ≤ ‖∑ r ∈ s, c r • del r (I.run x k t) B‖ := by
  have h : ∑ r ∈ s, c r • del r (I.θ x k t) B = (∑ r ∈ s, c r • del r (I.run x k t) B).1 := by
    rw [Prod.fst_sum]; rfl
  rw [h]
  exact norm_fst_le _

theorem norm_sum_θ2_le (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b))
    (s : Finset (Pt κ.K I.b)) (j : Pt κ.K I.b) (c : Pt κ.K I.b → ℝ) :
    ‖∑ r ∈ s, c r • del r (del j (I.θ x k t)) B‖
      ≤ ‖∑ r ∈ s, c r • del r (del j (I.run x k t)) B‖ := by
  have h : ∑ r ∈ s, c r • del r (del j (I.θ x k t)) B
      = (∑ r ∈ s, c r • del r (del j (I.run x k t)) B).1 := by
    rw [Prod.fst_sum]; rfl
  rw [h]
  exact norm_fst_le _

end CondsAux
end CVNet
