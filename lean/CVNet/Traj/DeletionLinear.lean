import CVNet.Dom
/-! # Linear recursions for deletion differences -/

open MeasureTheory Finset

namespace CVNet
universe u v w
variable {κ : Const}

section Lin
variable {α V U : Type*} [DecidableEq α] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem del_lin (𝓐 : V →L[ℝ] V) (𝓑 : U →L[ℝ] V) (c : ℝ) {Y Y' : Finset α → V} {G : Finset α → U}
    (h : ∀ B, Y' B = 𝓐 (Y B) + c • 𝓑 (G B)) (r : α) (B : Finset α) :
    del r Y' B = 𝓐 (del r Y B) + c • 𝓑 (del r G B) := by
  simp only [del, h, map_sub, smul_sub]
  abel

theorem norm_lin_le (𝓐 : V →L[ℝ] V) (𝓑 : U →L[ℝ] V) {a b c : ℝ} (hA : ‖𝓐‖ ≤ a) (hB : ‖𝓑‖ ≤ b)
    (hc : 0 ≤ c) (v : V) (g : U) : ‖𝓐 v + c • 𝓑 g‖ ≤ a * ‖v‖ + c * (b * ‖g‖) := by
  refine (norm_add_le _ _).trans (add_le_add (𝓐.le_of_opNorm_le hA v) ?_)
  rw [norm_smul, Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (𝓑.le_of_opNorm_le hB g) hc

end Lin

namespace Dom
variable {ι : Inst.{u} κ → Type v} {X Y : (I : Inst.{u} κ) → ι I → I.Ω → ℝ} {a a' : ℝ}

theorem of_le (h : Dom X a) (h0 : ∀ I i x, 0 ≤ Y I i x) (hle : ∀ I i x, Y I i x ≤ X I i x) :
    Dom Y a :=
  h.mono fun I i x => by
    rw [abs_of_nonneg (h0 I i x)]
    exact (hle I i x).trans (le_abs_self _)

theorem cast (h : Dom X a) (e : a = a') : Dom X a' := e ▸ h

end Dom

theorem X_dom' {ι : Inst.{u} κ → Type v} : Dom (ι := ι) (fun I _ x => I.X x) (1 / 2) :=
  X_dom.reindex fun _ _ => ()

namespace Inst
variable (I : Inst.{u} κ)

theorem del_theta (x : I.Ω) (k : Fin κ.K) (t : ℕ) (r : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    del r (I.θ x k t) B = (del r (I.run x k t) B).1 := rfl

theorem del_del_theta (x : I.Ω) (k : Fin κ.K) (t : ℕ) (r j : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    del r (del j (I.θ x k t)) B = (del r (del j (I.run x k t)) B).1 := rfl

theorem measurable_theta (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b)) :
    Measurable fun x : I.Ω => I.θ x k t B := (I.measurable_run k t B).fst

theorem theta_update (x : I.Ω) (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b)) (s : Pt κ.K I.b)
    (hs : s.1 = k ∨ s ∈ B) (z : I.Z) : I.θ (Function.update x s z) k t B = I.θ x k t B :=
  congrArg Prod.fst (I.run_update x k t B s hs z)

theorem read_split (x : I.Ω) (s : Pt κ.K I.b) (Y : Finset (Pt κ.K I.b) → I.Θ)
    (B : Finset (Pt κ.K I.b)) :
    ‖I.S.read (x s) (Y B)‖ ≤ ‖I.S.read (x s) (Y (insert s B))‖ + I.X x * ‖del s Y B‖ := by
  have h : Y B = Y (insert s B) + del s Y B := by simp [del]
  calc ‖I.S.read (x s) (Y B)‖ = ‖I.S.read (x s) (Y (insert s B)) + I.S.read (x s) (del s Y B)‖ := by
        rw [← map_add, ← h]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (I.read_le x s _))

end Inst

end CVNet
