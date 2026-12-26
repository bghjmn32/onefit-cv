import CVNet.Score.NewPoint
/-! # Maxima over the end of the trajectory -/

open MeasureTheory Finset
open CVNet.ScoreAux

namespace CVNet
universe u v w
variable {κ : Const}

theorem card_pair (I : Inst.{u} κ) :
    (Nat.card {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} : ℝ) ≤ 1 * I.n ^ 2 := by
  have h : Nat.card {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} ≤ Nat.card (Pt κ.K I.b × Pt κ.K I.b) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_prod] at h
  have h' : (Nat.card {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2} : ℝ)
      ≤ (Nat.card (Pt κ.K I.b) : ℝ) * Nat.card (Pt κ.K I.b) := by exact_mod_cast h
  rw [natcard_pt] at h'
  linarith [h', sq I.n]

theorem card_opt (I : Inst.{u} κ) :
    (Nat.card (Option (Pt κ.K I.b × Pt κ.K I.b)) : ℝ) ≤ 2 * I.n ^ 2 := by
  rw [Finite.card_option, Nat.card_prod]
  push_cast
  rw [natcard_pt]
  nlinarith [one_le_n I]

theorem Qs_dom' : Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Fin I.b)
    (fun I q x => I.Qs x q.1 q.2.1 (x (q.1, q.2.2))) 0 := by
  have h := (p_dom (κ := κ) κ.T le_rfl).reindex
    (ι' := fun I : Inst.{u} κ =>
      (Fin κ.K × Finset (Pt κ.K I.b) × Fin I.b) × Option (Pt κ.K I.b × Pt κ.K I.b))
    (fun I q => (q.1.1, insO q.2 q.1.2.1, (q.1.1, q.1.2.2)))
  obtain ⟨Y, hY, hY0, hle⟩ := Dom.exists_max
    (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b) × Fin I.b)
    (F := fun I : Inst.{u} κ => Option (Pt κ.K I.b × Pt κ.K I.b)) 2 2 card_opt
    (X := fun (I : Inst.{u} κ) (i : Fin κ.K × Finset (Pt κ.K I.b) × Fin I.b)
      (o : Option (Pt κ.K I.b × Pt κ.K I.b)) (x : I.Ω) =>
      ‖I.S.read (x (i.1, i.2.2)) (I.θ x i.1 κ.T (insO o i.2.1))‖) h
  have h3 : Dom (fun (I : Inst.{u} κ) (i : Fin κ.K × Finset (Pt κ.K I.b) × Fin I.b) x => 3 * Y I i x) 0 :=
    ((Dom.const 3).mul hY).cexp (by norm_num)
  have h4 := ((Dom.const κ.C).mul (((Dom.const 1).add h3).pow κ.c)).cexp
    (show (0 : ℝ) + (κ.c : ℝ) * 0 = 0 by ring)
  refine h4.mono fun I i x => ?_
  have hrad : I.rad x i.1 i.2.1 (x (i.1, i.2.2)) ≤ Y I i x := by
    rw [Inst.rad_eq]
    refine Finset.sup'_le _ _ fun o _ => ?_
    have := hle I i o x
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have hr0 := I.rad_nonneg x i.1 i.2.1 (x (i.1, i.2.2))
  have hC := κ.one_le_C
  have hY' := hY0 I i x
  rw [abs_of_nonneg (I.Qs_nonneg _ _ _ _), abs_of_nonneg (by positivity)]
  unfold Inst.Qs
  gcongr

theorem intQs_dom (q : ℕ) (hq : 1 ≤ q) :
    Dom (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
      (fun I p x => ∫ ζ, |I.Qs x p.1 p.2 ζ| ^ q ∂I.P) 0 := by
  have h := (Qs_dom' (κ := κ)).reindex (ι' := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
    (fun I p => (p.1, p.2, I.i0))
  exact (Dom.newpoint (fun (I : Inst.{u} κ) (p : Fin κ.K × Finset (Pt κ.K I.b)) => (p.1, I.i0))
    (fun I p x ζ => I.Qs x p.1 p.2 ζ) (fun I p => I.measurable_Qs p.1 p.2)
    (fun I p x z ζ => I.Qs_update x p.1 p.2 _ rfl z ζ) h q hq).cexp (by ring)

theorem nu1_ex : ∃ ν : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom ν (-1 / 2) ∧
    (∀ I i x, 0 ≤ ν I i x) ∧ ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω)
      (r : Pt κ.K I.b), ‖del r (I.θ x k κ.T) B‖ ≤ ν I (k, B) x := by
  have h := (run1_dom (κ := κ) κ.T le_rfl).reindex
    (ι' := fun I : Inst.{u} κ => (Fin κ.K × Finset (Pt κ.K I.b)) × Pt κ.K I.b)
    (fun I q => (q.1.1, q.1.2, q.2))
  obtain ⟨Y, hY, hY0, hle⟩ := Dom.exists_max
    (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
    (F := fun I : Inst.{u} κ => Pt κ.K I.b) 1 1
    (fun I => by rw [natcard_pt, pow_one, one_mul])
    (X := fun (I : Inst.{u} κ) (i : Fin κ.K × Finset (Pt κ.K I.b)) (r : Pt κ.K I.b) (x : I.Ω) =>
      ‖del r (I.run x i.1 κ.T) i.2‖) h
  refine ⟨Y, hY, hY0, fun I k B x r => ?_⟩
  have := hle I (k, B) r x
  rw [abs_of_nonneg (norm_nonneg _)] at this
  exact (norm_fst_le (del r (I.run x k κ.T) B)).trans this

theorem nu2_ex : ∃ ν : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom ν (-1) ∧
    (∀ I i x, 0 ≤ ν I i x) ∧ ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω)
      (r j : Pt κ.K I.b), r ≠ j → ‖del r (del j (I.θ x k κ.T)) B‖ ≤ ν I (k, B) x := by
  have h := (run2_dom (κ := κ) κ.T le_rfl).reindex
    (ι' := fun I : Inst.{u} κ =>
      (Fin κ.K × Finset (Pt κ.K I.b)) × {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2})
    (fun I q => (q.1.1, q.1.2, q.2))
  obtain ⟨Y, hY, hY0, hle⟩ := Dom.exists_max
    (ι := fun I : Inst.{u} κ => Fin κ.K × Finset (Pt κ.K I.b))
    (F := fun I : Inst.{u} κ => {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2}) 2 1 card_pair
    (X := fun (I : Inst.{u} κ) (i : Fin κ.K × Finset (Pt κ.K I.b))
      (q : {q : Pt κ.K I.b × Pt κ.K I.b // q.1 ≠ q.2}) (x : I.Ω) =>
      ‖del q.1.1 (del q.1.2 (I.run x i.1 κ.T)) i.2‖) h
  refine ⟨Y, hY, hY0, fun I k B x r j hrj => ?_⟩
  have := hle I (k, B) ⟨(r, j), hrj⟩ x
  rw [abs_of_nonneg (norm_nonneg _)] at this
  exact (norm_fst_le (del r (del j (I.run x k κ.T)) B)).trans this

theorem grp1θ_ex : ∃ Dg : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Dg (-1 / 2) ∧
    ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
      0 ≤ Dg I (k, B) x ∧ ∀ c : Pt κ.K I.b → ℝ,
        ‖∑ r, c r • del r (I.θ x k κ.T) B‖ ≤ Dg I (k, B) x * √(∑ r, c r ^ 2) := by
  obtain ⟨Dg, hD, h⟩ := grp1_dom (κ := κ) κ.T le_rfl
  refine ⟨Dg, hD, fun I k B x => ⟨(h I k B x).1, fun c => ?_⟩⟩
  refine le_trans ?_ ((h I k B x).2 c)
  have e : ∑ r, c r • del r (I.θ x k κ.T) B = (∑ r, c r • del r (I.run x k κ.T) B).1 := by
    rw [Prod.fst_sum]; rfl
  rw [e]; exact norm_fst_le _

theorem grp2θ_ex : ∃ Mg : (I : Inst.{u} κ) → Fin κ.K × Finset (Pt κ.K I.b) → I.Ω → ℝ, Dom Mg (-1 / 2) ∧
    ∀ (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (x : I.Ω),
      0 ≤ Mg I (k, B) x ∧ ∀ c : Pt κ.K I.b → ℝ,
        √(∑ j, ‖∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B‖ ^ 2)
          ≤ Mg I (k, B) x * √(∑ r, c r ^ 2) := by
  obtain ⟨Mg, hM, h⟩ := grp2_dom (κ := κ) κ.T le_rfl
  refine ⟨Mg, hM, fun I k B x => ⟨(h I k B x).1, fun c => ?_⟩⟩
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)) ((h I k B x).2 c)
  have e : ∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B
      = (∑ r ∈ univ.erase j, c r • del r (del j (I.run x k κ.T)) B).1 := by
    rw [Prod.fst_sum]; rfl
  rw [e]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2

theorem erase_grp {α V : Type*} [Fintype α] [DecidableEq α] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : α → V} {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ c : α → ℝ, ‖∑ r, c r • v r‖ ≤ D * √(∑ r, c r ^ 2))
    (c : α → ℝ) (j : α) : ‖∑ r ∈ univ.erase j, c r • v r‖ ≤ D * √(∑ r, c r ^ 2) := by
  have h := hD (Function.update c j 0)
  have e : ∑ r, Function.update c j 0 r • v r = ∑ r ∈ univ.erase j, c r • v r := by
    rw [← Finset.sum_erase univ (a := j) (f := fun r => Function.update c j 0 r • v r) (by simp)]
    exact Finset.sum_congr rfl fun r hr => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ => ?_)) hD0)
  rcases eq_or_ne r j with rfl | hr
  · simp [sq_nonneg]
  · rw [Function.update_of_ne hr]

end CVNet
