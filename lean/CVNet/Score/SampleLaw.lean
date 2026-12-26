import CVNet.Score.NewPoint
/-! # Measurability and integrability under the law of the sample -/

open MeasureTheory Finset
open CVNet.ScoreAux

namespace CVNet
universe u v w
variable {κ : Const}

namespace Inst
variable (I : Inst.{u} κ)

theorem measurable_risk (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    Measurable fun x : I.Ω => I.cv.risk I.P x k B :=
  ((I.cv.meas k B).stronglyMeasurable.integral_prod_right' (ν := I.P)).measurable

theorem measurable_condVar (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    Measurable fun x : I.Ω => I.cv.condVar I.P x k B := by
  have h : Measurable fun q : I.Ω × I.Z => (I.cv.φ q.1 k B q.2 - I.cv.risk I.P q.1 k B) ^ 2 :=
    ((I.cv.meas k B).sub ((I.measurable_risk k B).comp measurable_fst)).pow_const 2
  exact (h.stronglyMeasurable.integral_prod_right' (ν := I.P)).measurable

theorem am_law_of_bdd {f : I.Ω → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    AM I.law f :=
  (AM.const C).of_le hf fun x => (h x).trans (le_abs_self C)

theorem risk_abs_le' (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    |I.cv.risk I.P x k B| ≤ κ.M := by
  rw [I.risk_eq]
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono (I.am_ls x k B).abs.integrable (integrable_const κ.M)
    (fun ζ => I.ls_abs_le x k ζ B)
  simpa using h

theorem am_risk (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) : AM I.law fun x => I.cv.risk I.P x k B :=
  I.am_law_of_bdd (I.measurable_risk k B) fun x => I.risk_abs_le' x k B

theorem am_condVar (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    AM I.law fun x => I.cv.condVar I.P x k B := by
  refine I.am_law_of_bdd (C := (2 * κ.M) ^ 2) (I.measurable_condVar k B) fun x => ?_
  have hm : AM I.P fun ζ => (I.cv.φ x k B ζ - I.cv.risk I.P x k B) ^ 2 := by
    have h := ((I.am_ls x k B).add (AM.const (-(I.cv.risk I.P x k B)))).pow 2
    have e : (fun ζ => (I.cv.φ x k B ζ - I.cv.risk I.P x k B) ^ 2)
        = fun ζ => (I.ls x k ζ B + -(I.cv.risk I.P x k B)) ^ 2 := by
      funext ζ; rw [← sub_eq_add_neg]; rfl
    rw [e]; exact h
  unfold CVArray.condVar
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono hm.abs.integrable (integrable_const ((2 * κ.M) ^ 2)) (fun ζ => ?_)
  · simpa using h
  · show |(I.cv.φ x k B ζ - I.cv.risk I.P x k B) ^ 2| ≤ (2 * κ.M) ^ 2
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h1 := I.ls_abs_le x k ζ B
    have h2 := I.risk_abs_le' x k B
    have h3 : |I.cv.φ x k B ζ| ≤ κ.M := h1
    exact (abs_sub _ _).trans (by linarith)

theorem am_J (p : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) : AM I.law fun x => I.cv.J I.P x p B := by
  have hm : Measurable fun x : I.Ω => I.cv.loss x p B :=
    (I.cv.meas p.1 B).comp (measurable_id.prodMk (measurable_pi_apply p))
  have h1 : AM I.law fun x => I.cv.loss x p B :=
    I.am_law_of_bdd hm fun x => I.ls_abs_le x p.1 (x p) B
  have h := h1.add ((I.am_risk p.1 B).const_mul (-1))
  have e : (fun x => I.cv.J I.P x p B)
      = fun x => I.cv.loss x p B + (-1) * I.cv.risk I.P x p.1 B := by
    funext x; unfold CVArray.J; ring
  rw [e]; exact h

theorem am_dJ (p j : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) : AM I.law fun x => I.cv.dJ I.P x p j B := by
  have h := (I.am_J p B).add ((I.am_J p (insert j B)).const_mul (-1))
  have e : (fun x => I.cv.dJ I.P x p j B)
      = fun x => I.cv.J I.P x p B + (-1) * I.cv.J I.P x p (insert j B) := by
    funext x; unfold CVArray.dJ; ring
  rw [e]; exact h

theorem am_ddJ (p r j : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    AM I.law fun x => I.cv.ddJ I.P x p r j B := by
  have h := (I.am_dJ p j B).add ((I.am_dJ p j (insert r B)).const_mul (-1))
  have e : (fun x => I.cv.ddJ I.P x p r j B)
      = fun x => I.cv.dJ I.P x p j B + (-1) * I.cv.dJ I.P x p j (insert r B) := by
    funext x; unfold CVArray.ddJ CVArray.dJ; rw [Finset.insert_comm j r B]; ring
  rw [e]; exact h

theorem ddJ_eq (x : I.Ω) (p r j : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    I.cv.ddJ I.P x p r j B
      = del r (del j (I.ls x p.1 (x p))) B - del r (del j (I.cv.risk I.P x p.1)) B := by
  simp only [del, CVArray.ddJ, CVArray.J, CVArray.loss, ls, Finset.insert_comm j r B]
  ring

theorem dJ_eq (x : I.Ω) (p j : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    I.cv.dJ I.P x p j B = del j (I.ls x p.1 (x p)) B - del j (I.cv.risk I.P x p.1) B := by
  simp only [del, CVArray.dJ, CVArray.J, CVArray.loss, ls]
  ring

end Inst

theorem moment_sum {ι : Inst.{u} κ → Type v} {F : Inst.{u} κ → Type w} [∀ I, Fintype (F I)]
    (G : (I : Inst.{u} κ) → ι I → F I → I.Ω → ℝ) (hG : ∀ I i f, AM I.law (G I i f)) {a : ℝ}
    (h : Dom (ι := ι) (fun I i x => √(∑ f, G I i f x ^ 2)) a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ I i, ∑ f, ∫ x, G I i f x ^ 2 ∂I.law ≤ C * I.n ^ (ε + 2 * a) := by
  obtain ⟨C, hC, hle⟩ := h.moment 2 hε
  refine ⟨C, hC, fun I i => ?_⟩
  have h1 := hle I i
  have e : ∀ x, |√(∑ f, G I i f x ^ 2)| ^ 2 = ∑ f, G I i f x ^ 2 := fun x => by
    rw [sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun f _ => sq_nonneg _)]
  simp only [e] at h1
  rw [integral_finsetSum _ fun f _ => ((hG I i f).pow 2).integrable] at h1
  exact_mod_cast h1

end CVNet
