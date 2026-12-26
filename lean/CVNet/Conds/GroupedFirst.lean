import CVNet.Conds.HeldOutPoint
/-! # Grouped first-order bound for the centred loss at the test point -/

open MeasureTheory Finset

namespace CVNet
namespace CondsAux
universe u v w
variable {κ : Const}

theorem grp1_J_dom {ι : Inst.{u} κ → Type v} (j : ∀ I : Inst.{u} κ, ι I → Pt κ.K I.b)
    (B : ∀ I : Inst.{u} κ, ι I → Finset (Pt κ.K I.b))
    (c : (I : Inst.{u} κ) → ι I → I.Ω → Pt κ.K I.b → ℝ)
    (hcm : ∀ I i r, Measurable fun x => c I i x r)
    (hcs : ∀ I i x z r, c I i (Function.update x (j I i) z) r = c I i x r)
    {m : (I : Inst.{u} κ) → ι I → I.Ω → ℝ} {a : ℝ} (hm : Dom m a)
    (hcle : ∀ I i x r, |c I i x r| ≤ m I i x) :
    Dom (fun I (i : ι I) x => ∑ r, c I i x r * del r (I.cv.J I.P x (j I i)) (B I i)) a := by
  obtain ⟨Dg, hDg, hDg'⟩ := grp1_dom (κ := κ) κ.T le_rfl
  obtain ⟨Kr, hKr, hKr'⟩ := risk_grp1_dom (κ := κ)
  obtain ⟨m1, hm1, hm10, hm1'⟩ := q1_max (κ := κ)
  have hm0 : ∀ I i x, 0 ≤ m I i x := fun I i x =>
    le_trans (abs_nonneg _) (hcle I i x (j I i))
  have hnorm : ∀ I i x, √(∑ r, c I i x r ^ 2) ≤ I.n ^ (1 / 2 : ℝ) * m I i x := fun I i x =>
    sqrt_sum_sq_le I _ (hm0 I i x) (hcle I i x)
  have hs : Dom (fun I (i : ι I) x => I.n ^ (1 / 2 : ℝ) * m I i x) (1 / 2 + a) :=
    (Dom.npow (1 / 2)).mul hm
  have h1 : Dom (fun I (i : ι I) x =>
      ‖∑ r, c I i x r • del r (I.θ x (j I i).1 κ.T) (B I i)‖) a := by
    refine (((hDg.reindex fun I (i : ι I) => ((j I i).1, B I i)).mul hs).mono_exp
      (a' := a) (by linarith)).mono ?_
    intro I i x
    rw [abs_of_nonneg (norm_nonneg _)]
    refine le_trans ?_ (le_abs_self _)
    refine le_trans (norm_sum_θ_le I x _ _ _ _ _) ?_
    refine le_trans ((hDg' I (j I i).1 (B I i) x).2 (c I i x)) ?_
    exact mul_le_mul_of_nonneg_left (hnorm I i x) (hDg' I _ _ x).1
  have h2 : Dom (fun I (i : ι I) x =>
      ‖I.S.read (x (j I i)) (∑ r, c I i x r • del r (I.θ x (j I i).1 κ.T) (B I i))‖) a := by
    refine Dom.indep_one j
      (fun I i x => ∑ r, c I i x r • del r (I.θ x (j I i).1 κ.T) (B I i)) ?_ ?_ h1
    · intro I i
      exact Finset.measurable_fun_sum _ fun r _ =>
        (hcm I i r).smul ((meas_θ I _ _ _).sub (meas_θ I _ _ _))
    · intro I i x z
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hcs]
      simp only [del, θ_update I x (j I i).1 κ.T _ (j I i) (Or.inl rfl) z]
  have h3 : Dom (fun I (i : ι I) x =>
      I.n ^ (1 : ℝ) * m I i x * m1 I (j I i, B I i) x ^ 2) a := by
    refine (((Dom.npow 1).mul hm).mul
      ((hm1.reindex fun I (i : ι I) => (j I i, B I i)).pow 2)).mono_exp (a' := a) ?_
    push_cast
    linarith
  have hQ := (Qs_pt_dom (κ := κ)).reindex fun I (i : ι I) => (j I i, B I i)
  have hK : Dom (fun I (i : ι I) x =>
      Kr I ((j I i).1, B I i) x * (I.n ^ (1 / 2 : ℝ) * m I i x)) a :=
    ((hKr.reindex fun I (i : ι I) => ((j I i).1, B I i)).mul hs).mono_exp (by linarith)
  refine (((hQ.mul (h2.add h3)).mono_exp (a' := a) (by linarith)).add hK).mono ?_
  intro I i x
  refine le_trans ?_ (le_abs_self _)
  have e1 : ∑ r, c I i x r * del r (I.cv.J I.P x (j I i)) (B I i)
      = ∑ r, c I i x r * del r (I.ls x (j I i).1 (x (j I i))) (B I i)
        - ∑ r, c I i x r * del r (I.cv.risk I.P x (j I i).1) (B I i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [del_J]; ring
  rw [e1]
  refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
  · refine le_trans (I.ls_grp1 x (j I i).1 (B I i) (x (j I i)) (c I i x)) ?_
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Qs_nonneg I _ _ _ _)
    have e2 : I.n ^ (1 : ℝ) * m I i x * m1 I (j I i, B I i) x ^ 2
        = ∑ _r : Pt κ.K I.b, m I i x * m1 I (j I i, B I i) x ^ 2 := by
      rw [sum_const_pt, Real.rpow_one, mul_assoc]
    rw [e2]
    refine Finset.sum_le_sum fun r _ => ?_
    exact mul_le_mul (hcle I i x r)
      (pow_le_pow_left₀ (norm_nonneg _) (hm1' I (j I i) (B I i) r x) 2) (by positivity) (hm0 I i x)
  · refine le_trans ((hKr' I (j I i).1 (B I i) x).2 (c I i x)) ?_
    exact mul_le_mul_of_nonneg_left (hnorm I i x) (hKr' I _ _ x).1

end CondsAux
end CVNet
