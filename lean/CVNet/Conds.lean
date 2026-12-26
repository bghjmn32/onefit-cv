import CVNet.Score
import CVNet.Conds.PartA
import CVNet.Conds.PartB
/-! # All conditions of the stability interface -/

open MeasureTheory Finset

namespace CVNet
universe u
variable {κ : Const}

section Conds
variable (κ)

theorem cond_bdd (I : Inst.{u} κ) : ∀ x k B ζ, |I.cv.φ x k B ζ| ≤ κ.M :=
  fun x k B ζ => CondsAux.abs_ls_le I x k ζ B

theorem cond_one {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (p j : Pt κ.K I.b)
    (B : Finset (Pt κ.K I.b)), p.1 ≠ j.1 → B.card ≤ 1 →
      ∫ x, (I.cv.dJ I.P x p j B) ^ 4 ∂I.law ≤ C * I.n ^ ε / I.n ^ 2 := by
  obtain ⟨C, hC⟩ := CondsAux.one_aux (κ := κ) hε
  exact ⟨C, fun I p j B _ _ => hC I p j B⟩

theorem cond_two {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (p r j : Pt κ.K I.b),
    p.1 ≠ r.1 → p.1 ≠ j.1 → r ≠ j →
      ∫ x, (I.cv.ddJ I.P x p r j ∅) ^ 4 ∂I.law ≤ C * I.n ^ ε / I.n ^ 4 := by
  obtain ⟨C, hC⟩ := CondsAux.two_aux (κ := κ) hε
  exact ⟨C, fun I p r j _ _ hrj => hC I p r j hrj⟩

theorem cond_grp5 {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (j : Pt κ.K I.b),
    ∑ j' ∈ univ.filter (fun j' : Pt κ.K I.b => j'.1 ≠ j.1),
      ∫ x, (∑ i ∈ univ.filter (fun i : Pt κ.K I.b => i.1 ≠ j.1 ∧ i ≠ j'),
        I.cv.J I.P x i {j} * I.cv.ddJ I.P x j i j' ∅) ^ 2 ∂I.law ≤ C * I.n ^ ε :=
  CondsAux.grp5_aux hε

theorem cond_grp6 {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (j j' : Pt κ.K I.b), j ≠ j' →
      ∫ x, (∑ i ∈ univ.filter (fun i : Pt κ.K I.b => i.1 ≠ j.1 ∧ i ≠ j'),
        (I.cv.J I.P x i {j} - I.cv.J I.P x i {j, j'}) * I.cv.dJ I.P x j i {j'}) ^ 2 ∂I.law
        ≤ C * I.n ^ ε / I.n := by
  obtain ⟨C, hC⟩ := CondsAux.grp6_aux (κ := κ) hε
  exact ⟨C, fun I j j' _ => hC I j j'⟩

theorem cond_grp7 {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (I : Inst.{u} κ) (j : Pt κ.K I.b),
      ∫ x, (∑ i ∈ univ.filter (fun i : Pt κ.K I.b => i.1 ≠ j.1),
        I.cv.J I.P x i {j} * I.cv.dJ I.P x j i ∅) ^ 2 ∂I.law ≤ C * I.n ^ ε :=
  CondsAux.grp7_aux hε

theorem stab_of_training {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Inst.{u} κ,
    I.cv.Stab I.P κ.M (C * I.n ^ ε) := by
  obtain ⟨C1, h1⟩ := cond_one.{u} κ hε
  obtain ⟨C2, h2⟩ := cond_two.{u} κ hε
  obtain ⟨C3, h3⟩ := cond_var.{u} κ hε
  obtain ⟨C4, h4⟩ := cond_grpQ.{u} κ hε
  obtain ⟨C5, h5⟩ := cond_grp5.{u} κ hε
  obtain ⟨C6, h6⟩ := cond_grp6.{u} κ hε
  obtain ⟨C7, h7⟩ := cond_grp7.{u} κ hε
  obtain ⟨C, hC, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ : ∃ C : ℝ, 1 ≤ C ∧ C1 ≤ C ∧ C2 ≤ C ∧ C3 ≤ C ∧
      C4 ≤ C ∧ C5 ≤ C ∧ C6 ≤ C ∧ C7 ≤ C := by
    refine ⟨1 + |C1| + |C2| + |C3| + |C4| + |C5| + |C6| + |C7|, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg C1, abs_nonneg C2, abs_nonneg C3, abs_nonneg C4, abs_nonneg C5,
        abs_nonneg C6, abs_nonneg C7, le_abs_self C1, le_abs_self C2, le_abs_self C3,
        le_abs_self C4, le_abs_self C5, le_abs_self C6, le_abs_self C7]
  refine ⟨C, hC, fun I => ?_⟩
  have hn0 : 0 < I.n := CondsAux.n_pos I
  have hn : 1 ≤ I.n ^ ε := Real.one_le_rpow (CondsAux.one_le_n I) hε.le
  have key : ∀ c : ℝ, c ≤ C → c * I.n ^ ε ≤ C * I.n ^ ε := fun c hc =>
    mul_le_mul_of_nonneg_right hc (le_trans zero_le_one hn)
  exact {
    one_le := one_le_mul_of_one_le_of_one_le hC hn
    bdd := cond_bdd κ I
    one := fun p j B h hB => le_trans (h1 I p j B h hB)
      (div_le_div_of_nonneg_right (key C1 hb1) (pow_nonneg hn0.le 2))
    two := fun p r j hr hj hrj => le_trans (h2 I p r j hr hj hrj)
      (div_le_div_of_nonneg_right (key C2 hb2) (pow_nonneg hn0.le 4))
    var := fun k => le_trans (h3 I k) (div_le_div_of_nonneg_right (key C3 hb3) hn0.le)
    grpQ := fun k => le_trans (h4 I k) (mul_le_mul_of_nonneg_right (key C4 hb4) hn0.le)
    grp5 := fun j => le_trans (h5 I j) (key C5 hb5)
    grp6 := fun j j' h => le_trans (h6 I j j' h) (div_le_div_of_nonneg_right (key C6 hb6) hn0.le)
    grp7 := fun j => le_trans (h7 I j) (key C7 hb7) }
end Conds

end CVNet
