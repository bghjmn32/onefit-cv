import CVNet.Reading.Baseline
/-! # Foldwise reading: setting the weight of one sample to zero -/

open MeasureTheory Finset

namespace CVNet
universe u v w

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}
namespace GDSpec
variable (S : GDSpec Z Θ E K b) (s : Pt K b)

/-- Sets the weight of the sample `s` to zero. -/
def dropWt : GDSpec Z Θ E K b := { S with wt := fun k t r => if r = s then 0 else S.wt k t r }

theorem dropWt_wt (k : Fin K) (t : ℕ) (r : Pt K b) : (S.dropWt s).wt k t r = if r = s then 0 else S.wt k t r := rfl

theorem dropWt_run (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (S.dropWt s).run x k B t = S.run x k (insert s B) t := by
  have hg : ∀ (t : ℕ) (θ : Θ), (S.dropWt s).gsum x k B t θ = S.gsum x k (insert s B) t θ := by
    intro t θ
    unfold gsum trainPts
    congr 1
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : r = s
    · subst hr
      have h2 : ¬(r.1 ≠ k ∧ r ∉ insert r B) := fun h => h.2 (mem_insert_self _ _)
      rw [ite_eq_right h2, dropWt_wt, ite_eq_left rfl, zero_smul, ite_self]
    · have h2 : (r.1 ≠ k ∧ r ∉ insert s B) ↔ (r.1 ≠ k ∧ r ∉ B) := by simp [mem_insert, hr]
      simp only [h2, dropWt_wt, ite_eq_right hr]
      rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, run, ih]
    simp only [hg]
    rfl

theorem dropWt_par (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (S.dropWt s).par x k B t = S.par x k (insert s B) t := by unfold par; rw [dropWt_run]

variable {s} {x x' : Pt K b → Z} (h : ∀ r, r ≠ s → x r = x' r)
include h

theorem dropWt_run_congr (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    (S.dropWt s).run x k B t = (S.dropWt s).run x' k B t := by
  have hg : ∀ (t : ℕ) (θ : Θ), (S.dropWt s).gsum x k B t θ = (S.dropWt s).gsum x' k B t θ := by
    intro t θ
    unfold gsum
    congr 1
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : r = s
    · subst hr; simp only [dropWt_wt, ite_true, zero_smul]
    · rw [h r hr]
  induction t with
  | zero => rfl
  | succ t ih => rw [run, run, ih]; simp only [hg]

theorem dropWt_curv_congr (k : Fin K) (G : Finset (Pt K b)) (t : ℕ) (ϑ : Θ) :
    (S.dropWt s).curv x k G t ϑ = (S.dropWt s).curv x' k G t ϑ := by
  have hp : (S.dropWt s).par x k ∅ t = (S.dropWt s).par x' k ∅ t := by unfold par; rw [S.dropWt_run_congr h]
  unfold curv
  congr 1
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r = s
  · subst hr; simp only [dropWt_wt, ite_true, zero_smul]
  · rw [h r hr, hp]

theorem dropWt_tan_congr (w : ℝ) (k : Fin K) (G : Finset (Pt K b)) {j : Pt K b} (hj : j ≠ s) (t : ℕ) :
    (S.dropWt s).tan w x k G j t = (S.dropWt s).tan w x' k G j t := by
  have hf : ∀ t, (S.dropWt s).force x k t j = (S.dropWt s).force x' k t j := by
    intro t
    have hp : (S.dropWt s).par x k ∅ t = (S.dropWt s).par x' k ∅ t := by unfold par; rw [S.dropWt_run_congr h]
    unfold force
    rw [h j hj, hp]
  unfold tan
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [tanF, tanF, ih]
    simp only [S.dropWt_curv_congr h, hf]

end GDSpec
end

variable {κ : Const}

/-- The instance in which the sample `s` has weight zero. -/
noncomputable def Inst.drop (I : Inst.{u} κ) (s : Pt κ.K I.b) : Inst.{u} κ where
  b := I.b
  two_le_b := I.two_le_b
  Z := I.Z
  Θ := I.Θ
  E := I.E
  P := I.P
  S := I.S.dropWt s
  hyp :=
    { init_le := I.hyp.init_le
      keep_le := I.hyp.keep_le
      mom_le := I.hyp.mom_le
      lr_le := I.hyp.lr_le
      ext_le := I.hyp.ext_le
      wt_le := fun k t ht r => by
        rw [GDSpec.dropWt_wt]
        split_ifs
        · rw [abs_zero]; linarith [κ.one_le_A]
        · exact I.hyp.wt_le k t ht r
      grad_smooth := I.hyp.grad_smooth
      grad_le := I.hyp.grad_le
      score_smooth := I.hyp.score_smooth
      score_le := I.hyp.score_le
      score_bdd := I.hyp.score_bdd
      dir_int := I.hyp.dir_int
      dir_mom := I.hyp.dir_mom
      op_int := I.hyp.op_int
      op_mom := I.hyp.op_mom }

theorem Dom.drop {ι : Inst.{u} κ → Type v} {ι' : Inst.{u} κ → Type w}
    {X : (I : Inst.{u} κ) → ι I → I.Ω → ℝ} {a : ℝ} (h : Dom X a)
    (s : (I : Inst.{u} κ) → ι' I → Pt κ.K I.b) (f : (I : Inst.{u} κ) → (i : ι' I) → ι (I.drop (s I i))) :
    Dom (fun (I : Inst.{u} κ) (i : ι' I) (x : I.Ω) => X (I.drop (s I i)) (f I i) x) a := by
  intro p ε hε
  obtain ⟨C, hC⟩ := h p ε hε
  exact ⟨C, fun I i => hC (I.drop (s I i)) (f I i)⟩

/-- Tangent trajectory of the instance without `s`, written with the readouts and spaces of the
original instance. -/
noncomputable def Inst.tanD (I : Inst.{u} κ) (s : Pt κ.K I.b) (x : I.Ω) (k : Fin κ.K) (G : Finset (Pt κ.K I.b))
    (j : Pt κ.K I.b) (t : ℕ) : I.Θ × I.Θ := (I.S.dropWt s).tan 1 x k G j t

theorem Inst.tanD_update (I : Inst.{u} κ) (s : Pt κ.K I.b) (x : I.Ω) (k : Fin κ.K) (G : Finset (Pt κ.K I.b))
    {j : Pt κ.K I.b} (hj : j ≠ s) (t : ℕ) (z : I.Z) :
    I.tanD s (Function.update x s z) k G j t = I.tanD s x k G j t :=
  I.S.dropWt_tan_congr (fun _r hr => Function.update_of_ne hr z x) 1 k G hj t

theorem Inst.measurable_tanD (I : Inst.{u} κ) (s : Pt κ.K I.b) (k : Fin κ.K) (G : Finset (Pt κ.K I.b))
    (j : Pt κ.K I.b) (t : ℕ) : Measurable fun x : I.Ω => I.tanD s x k G j t :=
  measurable_tan (I.drop s) 1 k G j t

end CVNet
