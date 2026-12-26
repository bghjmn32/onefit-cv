import CVNet.Score.Defs
/-! # Pointwise and grouped expansions of the loss after the last step -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

namespace Inst
variable (I : Inst.{u} κ)

theorem ls_eq (x : I.Ω) (k : Fin κ.K) (ζ : I.Z) (B : Finset (Pt κ.K I.b)) :
    I.ls x k ζ B = I.S.score ζ (I.S.read ζ (I.θ x k κ.T B)) := rfl

theorem rad_ge (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z)
    (o : Option (Pt κ.K I.b × Pt κ.K I.b)) :
    ‖I.S.read ζ (I.θ x k κ.T (insO o B))‖ ≤ I.rad x k B ζ :=
  Finset.le_sup' (fun o => ‖I.S.read ζ (I.θ x k κ.T (insO o B))‖) (mem_univ o)

theorem rad_nonneg (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    0 ≤ I.rad x k B ζ := (norm_nonneg _).trans (I.rad_ge x k B ζ none)

theorem rad_ge_none (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    ‖I.S.read ζ (I.θ x k κ.T B)‖ ≤ I.rad x k B ζ := I.rad_ge x k B ζ none

theorem rad_ge_two (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r j : Pt κ.K I.b) :
    ‖I.S.read ζ (I.θ x k κ.T (insert r (insert j B)))‖ ≤ I.rad x k B ζ :=
  I.rad_ge x k B ζ (some (r, j))

theorem rad_ge_one (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r : Pt κ.K I.b) :
    ‖I.S.read ζ (I.θ x k κ.T (insert r B))‖ ≤ I.rad x k B ζ := by
  have h := I.rad_ge_two x k B ζ r r
  rwa [Finset.insert_idem] at h

theorem Qs_nonneg (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    0 ≤ I.Qs x k B ζ := by
  have := I.rad_nonneg x k B ζ
  have := κ.one_le_C
  unfold Qs
  positivity

theorem score_der (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (e : I.E)
    (he : ‖e‖ ≤ 3 * I.rad x k B ζ) (i : ℕ) (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (I.S.score ζ) e‖ ≤ I.Qs x k B ζ := by
  refine (I.hyp.score_le ζ e i hi).trans ?_
  have hC := κ.one_le_C
  unfold Qs
  have : (1 + ‖e‖) ^ κ.c ≤ (1 + 3 * I.rad x k B ζ) ^ κ.c :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  exact mul_le_mul_of_nonneg_left this (by linarith)

theorem q1_eq (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r : Pt κ.K I.b) :
    I.q1 x k B ζ r = I.S.read ζ (I.θ x k κ.T B) - I.S.read ζ (I.θ x k κ.T (insert r B)) := by
  simp only [q1, del, map_sub]

theorem q2_eq (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r j : Pt κ.K I.b) :
    I.q2 x k B ζ r j = I.S.read ζ (I.θ x k κ.T B) - I.S.read ζ (I.θ x k κ.T (insert r B))
      - I.S.read ζ (I.θ x k κ.T (insert j B)) + I.S.read ζ (I.θ x k κ.T (insert r (insert j B))) := by
  simp only [q2, del, map_sub, Finset.insert_comm j r B]
  abel

theorem ls_del2 (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r j : Pt κ.K I.b) :
    del r (del j (I.ls x k ζ)) B = I.S.score ζ (I.S.read ζ (I.θ x k κ.T B))
      - I.S.score ζ (I.S.read ζ (I.θ x k κ.T (insert r B)))
      - I.S.score ζ (I.S.read ζ (I.θ x k κ.T (insert j B)))
      + I.S.score ζ (I.S.read ζ (I.θ x k κ.T (insert r (insert j B)))) := by
  simp only [del, ls_eq, Finset.insert_comm j r B]
  ring

theorem ls_one' (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r : Pt κ.K I.b) :
    |del r (I.ls x k ζ) B| ≤ I.Qs x k B ζ * ‖I.q1 x k B ζ r‖ := by
  have h := (taylor_one (I.S.score ζ) (I.hyp.score_smooth ζ) (I.score_der x k B ζ)
    (I.rad_ge_none x k B ζ) (I.rad_ge_one x k B ζ r)).1
  rw [q1_eq]
  simpa only [del, ls_eq, Real.norm_eq_abs] using h

theorem ls_one_rem (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r : Pt κ.K I.b) :
    |del r (I.ls x k ζ) B - fderiv ℝ (I.S.score ζ) (I.S.read ζ (I.θ x k κ.T B)) (I.q1 x k B ζ r)|
      ≤ I.Qs x k B ζ * ‖I.q1 x k B ζ r‖ ^ 2 := by
  have h := (taylor_one (I.S.score ζ) (I.hyp.score_smooth ζ) (I.score_der x k B ζ)
    (I.rad_ge_none x k B ζ) (I.rad_ge_one x k B ζ r)).2
  rw [q1_eq]
  simpa only [del, ls_eq, Real.norm_eq_abs] using h

theorem ls_two' (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r j : Pt κ.K I.b) :
    |del r (del j (I.ls x k ζ)) B| ≤
      I.Qs x k B ζ * (‖I.q1 x k B ζ r‖ * ‖I.q1 x k B ζ j‖ + ‖I.q2 x k B ζ r j‖) := by
  have h := (taylor_two (I.S.score ζ) (I.hyp.score_smooth ζ) (I.score_der x k B ζ)
    (I.rad_ge_none x k B ζ) (I.rad_ge_one x k B ζ r) (I.rad_ge_one x k B ζ j)
    (I.rad_ge_two x k B ζ r j)).1
  rw [q1_eq, q1_eq, q2_eq, ls_del2]
  simpa only [Real.norm_eq_abs] using h

theorem ls_two_rem (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (r j : Pt κ.K I.b) :
    |del r (del j (I.ls x k ζ)) B
        - fderiv ℝ (I.S.score ζ) (I.S.read ζ (I.θ x k κ.T B)) (I.q2 x k B ζ r j)
        - fderiv ℝ (fderiv ℝ (I.S.score ζ)) (I.S.read ζ (I.θ x k κ.T B)) (I.q1 x k B ζ r)
            (I.q1 x k B ζ j)|
      ≤ I.Qs x k B ζ * (‖I.q1 x k B ζ r‖ + ‖I.q1 x k B ζ j‖ + ‖I.q2 x k B ζ r j‖)
          * (‖I.q2 x k B ζ r j‖ + ‖I.q1 x k B ζ r‖ * ‖I.q1 x k B ζ j‖) := by
  have h := (taylor_two (I.S.score ζ) (I.hyp.score_smooth ζ) (I.score_der x k B ζ)
    (I.rad_ge_none x k B ζ) (I.rad_ge_one x k B ζ r) (I.rad_ge_one x k B ζ j)
    (I.rad_ge_two x k B ζ r j)).2
  rw [q1_eq, q1_eq, q2_eq, ls_del2]
  simpa only [Real.norm_eq_abs] using h

theorem score_norms (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) :
    ‖fderiv ℝ (I.S.score ζ) (I.S.read ζ (I.θ x k κ.T B))‖ ≤ I.Qs x k B ζ ∧
      ‖fderiv ℝ (fderiv ℝ (I.S.score ζ)) (I.S.read ζ (I.θ x k κ.T B))‖ ≤ I.Qs x k B ζ :=
  (taylor_norms (I.S.score ζ) (I.hyp.score_smooth ζ) (I.score_der x k B ζ)
    (I.rad_ge_none x k B ζ)).2

theorem ls_grp1' (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (c : Pt κ.K I.b → ℝ) :
    |∑ r, c r * del r (I.ls x k ζ) B| ≤
      I.Qs x k B ζ * (‖I.S.read ζ (∑ r, c r • del r (I.θ x k κ.T) B)‖
        + ∑ r, |c r| * ‖I.q1 x k B ζ r‖ ^ 2) := by
  set L := fderiv ℝ (I.S.score ζ) (I.S.read ζ (I.θ x k κ.T B)) with hL
  have hlin : L (I.S.read ζ (∑ r, c r • del r (I.θ x k κ.T) B)) = ∑ r, c r * L (I.q1 x k B ζ r) := by
    simp only [map_sum, map_smul, smul_eq_mul, q1]
  have hsplit : ∑ r, c r * del r (I.ls x k ζ) B =
      L (I.S.read ζ (∑ r, c r • del r (I.θ x k κ.T) B))
        + ∑ r, c r * (del r (I.ls x k ζ) B - L (I.q1 x k B ζ r)) := by
    rw [hlin, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (I.score_norms x k B ζ).1 (norm_nonneg _))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [abs_mul]
    calc |c r| * |del r (I.ls x k ζ) B - L (I.q1 x k B ζ r)|
        ≤ |c r| * (I.Qs x k B ζ * ‖I.q1 x k B ζ r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (I.ls_one_rem x k B ζ r) (abs_nonneg _)
      _ = I.Qs x k B ζ * (|c r| * ‖I.q1 x k B ζ r‖ ^ 2) := by ring

theorem ls_grp2' (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (ζ : I.Z) (c : Pt κ.K I.b → ℝ)
    (j : Pt κ.K I.b) :
    |∑ r ∈ univ.erase j, c r * del r (del j (I.ls x k ζ)) B| ≤
      I.Qs x k B ζ * (‖I.S.read ζ (∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B)‖
        + ‖I.q1 x k B ζ j‖ * ‖I.S.read ζ (∑ r ∈ univ.erase j, c r • del r (I.θ x k κ.T) B)‖
        + ∑ r ∈ univ.erase j, |c r| *
            ((‖I.q1 x k B ζ r‖ + ‖I.q1 x k B ζ j‖ + ‖I.q2 x k B ζ r j‖)
              * (‖I.q2 x k B ζ r j‖ + ‖I.q1 x k B ζ r‖ * ‖I.q1 x k B ζ j‖))) := by
  set L := fderiv ℝ (I.S.score ζ) (I.S.read ζ (I.θ x k κ.T B)) with hL
  set H := fderiv ℝ (fderiv ℝ (I.S.score ζ)) (I.S.read ζ (I.θ x k κ.T B)) with hH
  have hlin : L (I.S.read ζ (∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B))
      = ∑ r ∈ univ.erase j, c r * L (I.q2 x k B ζ r j) := by
    simp only [map_sum, map_smul, smul_eq_mul, q2]
  have hquad : H (I.S.read ζ (∑ r ∈ univ.erase j, c r • del r (I.θ x k κ.T) B)) (I.q1 x k B ζ j)
      = ∑ r ∈ univ.erase j, c r * H (I.q1 x k B ζ r) (I.q1 x k B ζ j) := by
    have h := map_sum ((H.flip (I.q1 x k B ζ j)).comp (I.S.read ζ))
      (fun r => c r • del r (I.θ x k κ.T) B) (univ.erase j)
    simp only [map_smul, smul_eq_mul] at h
    exact h
  have hsplit : ∑ r ∈ univ.erase j, c r * del r (del j (I.ls x k ζ)) B =
      L (I.S.read ζ (∑ r ∈ univ.erase j, c r • del r (del j (I.θ x k κ.T)) B))
        + H (I.S.read ζ (∑ r ∈ univ.erase j, c r • del r (I.θ x k κ.T) B)) (I.q1 x k B ζ j)
        + ∑ r ∈ univ.erase j, c r * (del r (del j (I.ls x k ζ)) B - L (I.q2 x k B ζ r j)
            - H (I.q1 x k B ζ r) (I.q1 x k B ζ j)) := by
    rw [hlin, hquad, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit, mul_add, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (I.score_norms x k B ζ).1 (norm_nonneg _))
  · rw [← Real.norm_eq_abs]
    refine (H.le_opNorm₂ _ _).trans ?_
    calc ‖H‖ * ‖I.S.read ζ (∑ r ∈ univ.erase j, c r • del r (I.θ x k κ.T) B)‖ * ‖I.q1 x k B ζ j‖
        ≤ I.Qs x k B ζ * ‖I.S.read ζ (∑ r ∈ univ.erase j, c r • del r (I.θ x k κ.T) B)‖
            * ‖I.q1 x k B ζ j‖ := by
          gcongr
          exact (I.score_norms x k B ζ).2
      _ = _ := by ring
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (I.ls_two_rem x k B ζ r j) (abs_nonneg _)).trans (le_of_eq ?_)
    ring

end Inst

end CVNet
