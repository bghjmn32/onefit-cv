import CVNet.Dom
/-! # Rules for orders used in the grouped bounds -/

open MeasureTheory Finset

namespace CVNet
universe u v w
variable {κ : Const} {ι : Inst.{u} κ → Type v}

theorem Inst.grp_n_pos (I : Inst.{u} κ) : 0 < I.n := by linarith [I.four_le_n]

theorem Inst.grp_half_n_le_L (I : Inst.{u} κ) : I.n / 2 ≤ I.L := by
  have hK : (2 : ℝ) ≤ κ.K := by exact_mod_cast κ.two_le_K
  have hb : (0 : ℝ) ≤ I.b := Nat.cast_nonneg _
  unfold Inst.n Inst.L
  nlinarith

theorem Inst.grp_L_pos (I : Inst.{u} κ) : 0 < I.L := by linarith [I.grp_n_pos, I.grp_half_n_le_L]

theorem Inst.grp_card_pt (I : Inst.{u} κ) : (Fintype.card (Pt κ.K I.b) : ℝ) = I.n := by
  simp [Inst.n, Pt]

namespace Dom
variable {X Y Z : (I : Inst.{u} κ) → ι I → I.Ω → ℝ} {a a' : ℝ}

theorem grp_Linv : Dom (ι := ι) (fun I _ _ => (I.L)⁻¹) (-1) := by
  have h : Dom (ι := ι) (fun I _ _ => 2 * I.n ^ (-1 : ℝ)) (0 + -1) := (const 2).mul (npow (-1))
  rw [zero_add] at h
  refine h.mono fun I i x => ?_
  have hn := I.grp_n_pos
  have hL := I.grp_L_pos
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), Real.rpow_neg_one]
  have := inv_anti₀ (by positivity) I.grp_half_n_le_L
  rwa [inv_div, div_eq_mul_inv] at this

theorem grp_const_mul (h : Dom X a) (c : ℝ) : Dom (fun I i x => c * X I i x) a := by
  have := (const (ι := ι) c).mul h
  rwa [zero_add] at this

theorem grp_n_dom : Dom (ι := ι) (fun I _ _ => I.n) 1 := by
  have h := npow (ι := ι) (κ := κ) 1
  simpa only [Real.rpow_one] using h

theorem grp_sqrtn_dom : Dom (ι := ι) (fun I _ _ => √(I.n)) (1 / 2) := by
  have h := npow (ι := ι) (κ := κ) (1 / 2)
  simpa only [Real.sqrt_eq_rpow] using h

end Dom
end CVNet
