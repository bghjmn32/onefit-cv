import CVNet.Score
/-! # `K`-fold procedures: boundedness, measurability, invariance under replacing a point -/

open MeasureTheory Finset

namespace CVNet
namespace CondsAux
universe u v w
variable {κ : Const}

theorem n_pos (I : Inst.{u} κ) : 0 < I.n := lt_of_lt_of_le (by norm_num) I.four_le_n

theorem one_le_n (I : Inst.{u} κ) : 1 ≤ I.n := le_trans (by norm_num) I.four_le_n

theorem card_pt (I : Inst.{u} κ) : (Fintype.card (Pt κ.K I.b) : ℝ) = I.n := by
  simp [Pt, Inst.n]

theorem sqrt_n (I : Inst.{u} κ) : √I.n = I.n ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _

theorem abs_ls_le (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (ζ : I.Z) (B : Finset (Pt κ.K I.b)) :
    |I.ls x k ζ B| ≤ κ.M := I.hyp.score_bdd _ _

theorem meas_ls (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    Measurable fun q : I.Ω × I.Z => I.ls q.1 k q.2 B := I.cv.meas k B

theorem meas_ls_pt (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) (p : Pt κ.K I.b) :
    Measurable fun x : I.Ω => I.ls x k (x p) B :=
  (meas_ls I k B).comp (measurable_id.prodMk (measurable_pi_apply p))

theorem meas_ls_new (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    Measurable fun ζ : I.Z => I.ls x k ζ B :=
  (meas_ls I k B).comp (measurable_const.prodMk measurable_id)

theorem int_ls (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    Integrable (fun ζ : I.Z => I.ls x k ζ B) I.P :=
  Integrable.of_bound (meas_ls_new I x k B).aestronglyMeasurable κ.M
    (Filter.Eventually.of_forall fun ζ => abs_ls_le I x k ζ B)

theorem meas_risk (I : Inst.{u} κ) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    Measurable fun x : I.Ω => I.cv.risk I.P x k B := by
  have h : StronglyMeasurable (Function.uncurry fun (x : I.Ω) (ζ : I.Z) => I.cv.φ x k B ζ) :=
    (I.cv.meas k B).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem abs_risk_le (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b)) :
    |I.cv.risk I.P x k B| ≤ κ.M := by
  have h := norm_integral_le_of_norm_le_const (μ := I.P) (f := fun ζ => I.ls x k ζ B) (C := κ.M)
    (Filter.Eventually.of_forall fun ζ => abs_ls_le I x k ζ B)
  have h' : |∫ ζ, I.ls x k ζ B ∂I.P| ≤ κ.M := by simpa using h
  exact h'

theorem J_eq (I : Inst.{u} κ) (x : I.Ω) (p : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    I.cv.J I.P x p B = I.ls x p.1 (x p) B - I.cv.risk I.P x p.1 B := rfl

theorem meas_J (I : Inst.{u} κ) (p : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    Measurable fun x : I.Ω => I.cv.J I.P x p B :=
  (meas_ls_pt I p.1 B p).sub (meas_risk I p.1 B)

theorem abs_J_le (I : Inst.{u} κ) (x : I.Ω) (p : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    |I.cv.J I.P x p B| ≤ 2 * κ.M := by
  rw [J_eq]
  have h1 := abs_ls_le I x p.1 (x p) B
  have h2 := abs_risk_le I x p.1 B
  have h3 := abs_sub (I.ls x p.1 (x p) B) (I.cv.risk I.P x p.1 B)
  linarith

theorem θ_update (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b))
    (s : Pt κ.K I.b) (hs : s.1 = k ∨ s ∈ B) (z : I.Z) :
    I.θ (Function.update x s z) k t B = I.θ x k t B :=
  congrArg Prod.fst (I.run_update x k t B s hs z)

theorem ls_update (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (ζ : I.Z) (B : Finset (Pt κ.K I.b))
    (s : Pt κ.K I.b) (hs : s.1 = k ∨ s ∈ B) (z : I.Z) :
    I.ls (Function.update x s z) k ζ B = I.ls x k ζ B := by
  change I.S.score ζ (I.S.read ζ (I.θ (Function.update x s z) k κ.T B))
    = I.S.score ζ (I.S.read ζ (I.θ x k κ.T B))
  rw [θ_update I x k κ.T B s hs z]

theorem risk_update (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b))
    (s : Pt κ.K I.b) (hs : s.1 = k ∨ s ∈ B) (z : I.Z) :
    I.cv.risk I.P (Function.update x s z) k B = I.cv.risk I.P x k B :=
  congrArg (fun f : I.Z → ℝ => ∫ ζ, f ζ ∂I.P) (funext fun ζ => ls_update I x k ζ B s hs z)

theorem J_update (I : Inst.{u} κ) (x : I.Ω) (p : Pt κ.K I.b) (B : Finset (Pt κ.K I.b))
    (s : Pt κ.K I.b) (hsp : s ≠ p) (hs : s.1 = p.1 ∨ s ∈ B) (z : I.Z) :
    I.cv.J I.P (Function.update x s z) p B = I.cv.J I.P x p B := by
  rw [J_eq, J_eq, risk_update I x p.1 B s hs z, Function.update_of_ne hsp.symm,
    ls_update I x p.1 (x p) B s hs z]

theorem ls_insert_same (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (ζ : I.Z) (B : Finset (Pt κ.K I.b))
    (r : Pt κ.K I.b) (hr : r.1 = k) : I.ls x k ζ (insert r B) = I.ls x k ζ B := by
  change I.S.score ζ (I.S.read ζ (I.run x k κ.T (insert r B)).1)
    = I.S.score ζ (I.S.read ζ (I.run x k κ.T B).1)
  rw [I.run_insert_same x k κ.T B r hr]

theorem risk_insert_same (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (B : Finset (Pt κ.K I.b))
    (r : Pt κ.K I.b) (hr : r.1 = k) : I.cv.risk I.P x k (insert r B) = I.cv.risk I.P x k B :=
  congrArg (fun f : I.Z → ℝ => ∫ ζ, f ζ ∂I.P) (funext fun ζ => ls_insert_same I x k ζ B r hr)

theorem J_insert_same (I : Inst.{u} κ) (x : I.Ω) (p : Pt κ.K I.b) (B : Finset (Pt κ.K I.b))
    (r : Pt κ.K I.b) (hr : r.1 = p.1) : I.cv.J I.P x p (insert r B) = I.cv.J I.P x p B := by
  rw [J_eq, J_eq, risk_insert_same I x p.1 B r hr, ls_insert_same I x p.1 (x p) B r hr]

theorem θ_insert_same (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (t : ℕ) (B : Finset (Pt κ.K I.b))
    (r : Pt κ.K I.b) (hr : r.1 = k) : I.θ x k t (insert r B) = I.θ x k t B :=
  congrArg Prod.fst (I.run_insert_same x k t B r hr)

theorem dJ_eq_del (I : Inst.{u} κ) (x : I.Ω) (p j : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    I.cv.dJ I.P x p j B = del j (I.cv.J I.P x p) B := rfl

theorem ddJ_eq_del (I : Inst.{u} κ) (x : I.Ω) (p r j : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    I.cv.ddJ I.P x p r j B = del r (del j (I.cv.J I.P x p)) B := by
  simp only [CVArray.ddJ, del, Finset.insert_comm r j B]
  ring

theorem del_J (I : Inst.{u} κ) (x : I.Ω) (p r : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    del r (I.cv.J I.P x p) B
      = del r (I.ls x p.1 (x p)) B - del r (I.cv.risk I.P x p.1) B := by
  simp only [del, J_eq]
  ring

theorem del_del_J (I : Inst.{u} κ) (x : I.Ω) (p r j : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    del r (del j (I.cv.J I.P x p)) B
      = del r (del j (I.ls x p.1 (x p))) B - del r (del j (I.cv.risk I.P x p.1)) B := by
  simp only [del, J_eq]
  ring

theorem del_risk (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (r : Pt κ.K I.b) (B : Finset (Pt κ.K I.b)) :
    del r (I.cv.risk I.P x k) B = ∫ ζ, del r (I.ls x k ζ) B ∂I.P :=
  (integral_sub (int_ls I x k B) (int_ls I x k (insert r B))).symm

theorem int_del_ls (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (r : Pt κ.K I.b)
    (B : Finset (Pt κ.K I.b)) : Integrable (fun ζ : I.Z => del r (I.ls x k ζ) B) I.P :=
  (int_ls I x k B).sub (int_ls I x k (insert r B))

theorem del_del_risk (I : Inst.{u} κ) (x : I.Ω) (k : Fin κ.K) (r j : Pt κ.K I.b)
    (B : Finset (Pt κ.K I.b)) :
    del r (del j (I.cv.risk I.P x k)) B = ∫ ζ, del r (del j (I.ls x k ζ)) B ∂I.P := by
  have h : del r (del j (I.cv.risk I.P x k)) B
      = del j (I.cv.risk I.P x k) B - del j (I.cv.risk I.P x k) (insert r B) := rfl
  rw [h, del_risk, del_risk]
  exact (integral_sub (int_del_ls I x k j B) (int_del_ls I x k j (insert r B))).symm

theorem dom_of_cases {ι : Inst.{u} κ → Type v} {ι' : Inst.{u} κ → Type w}
    {X : (I : Inst.{u} κ) → ι I → I.Ω → ℝ} {Y : (I : Inst.{u} κ) → ι' I → I.Ω → ℝ} {a : ℝ}
    (h : Dom X a)
    (hc : ∀ I i, (∀ x, Y I i x = 0) ∨ ∃ i' : ι I, ∀ x, |Y I i x| ≤ |X I i' x|) : Dom Y a := by
  intro p ε hε
  obtain ⟨C, hC⟩ := h p ε hε
  refine ⟨C + 1, fun I i => ?_⟩
  rcases hc I i with h0 | ⟨i', hi'⟩
  · refine ⟨fun _ => 0, measurable_const, fun x => by simp [h0 x], ?_⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have h1 : (1 : ℝ) ≤ I.n ^ (ε + ((0 : ℕ) : ℝ) * a) :=
        Real.one_le_rpow (one_le_n I) (by simpa using hε.le)
      have h2 : (1 : ENNReal) ≤ ENNReal.ofReal (I.n ^ (ε + ((0 : ℕ) : ℝ) * a)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h1
      calc ∫⁻ _, (0 : ENNReal) ^ 0 ∂I.law = 1 * 1 := by simp
        _ ≤ ((C + 1 : NNReal) : ENNReal) * ENNReal.ofReal (I.n ^ (ε + ((0 : ℕ) : ℝ) * a)) :=
          mul_le_mul' (by simp) h2
    · simp [hp.ne']
  · obtain ⟨Z, hZ, hXZ, hint⟩ := hC I i'
    refine ⟨Z, hZ, fun x => le_trans (ENNReal.ofReal_le_ofReal (hi' x)) (hXZ x), le_trans hint ?_⟩
    exact mul_le_mul_left (by simp) _

end CondsAux
end CVNet
