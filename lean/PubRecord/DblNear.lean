import PubRecord.DblPair
/-! # The hard pair with two learners: its numbers -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

lemma mix_sub {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (c c' d : ℝ) :
    (mix A c d).sub (mix A c' d) = mix A (c - c') 0 :=
  CVArray.ext_phi fun x k B ζ => by
    show (c * A.φ (fs x) k B ζ.1 + d * A.φ (sn x) k B ζ.2) - (c' * A.φ (fs x) k B ζ.1 + d * A.φ (sn x) k B ζ.2)
      = (c - c') * A.φ (fs x) k B ζ.1 + 0 * A.φ (sn x) k B ζ.2
    ring

section
variable {κ : Const} {b : ℕ} (D : Duo κ b)

lemma base_bdd : ∀ x k B ζ, |(D.S.toCV κ.T).φ x k B ζ| ≤ κ.M := fun _ _ _ ζ => D.hypH.score_bdd ζ _

lemma cvA_eq : (dbl D.S rt rt).toCV κ.dbl.T = mix (D.S.toCV κ.T) rt rt := dbl_toCV D.S rt rt κ.T
lemma cvB_eq : (dbl D.S (-rt) rt).toCV κ.dbl.T = mix (D.S.toCV κ.T) (-rt) rt := dbl_toCV D.S (-rt) rt κ.T
lemma diff_eq : ((dbl D.S rt rt).toCV κ.dbl.T).sub ((dbl D.S (-rt) rt).toCV κ.dbl.T) = mix (D.S.toCV κ.T) √2 0 := by
  rw [cvA_eq, cvB_eq, mix_sub, sub_neg_eq_add, rt_add]

private lemma sq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

variable (P₁ P₂ : Measure D.Z) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]

lemma s2_A : ((dbl D.S rt rt).toCV κ.dbl.T).s2 (P₁.prod P₂) = ((D.S.toCV κ.T).s2 P₁ + (D.S.toCV κ.T).s2 P₂) / 2 := by
  rw [cvA_eq, mix_s2 _ _ _ (base_bdd D) P₁ P₂ κ.two_le_K D.two_le_b, rt_sq]; ring
lemma s2_B : ((dbl D.S (-rt) rt).toCV κ.dbl.T).s2 (P₁.prod P₂) = ((D.S.toCV κ.T).s2 P₁ + (D.S.toCV κ.T).s2 P₂) / 2 := by
  rw [cvB_eq, mix_s2 _ _ _ (base_bdd D) P₁ P₂ κ.two_le_K D.two_le_b, neg_sq, rt_sq]; ring
lemma Dn_A : ((dbl D.S rt rt).toCV κ.dbl.T).Dn (P₁.prod P₂) = ((D.S.toCV κ.T).Dn P₁ + (D.S.toCV κ.T).Dn P₂) / 2 := by
  rw [cvA_eq, mix_Dn _ _ _ (base_bdd D) P₁ P₂, rt_sq]; ring
lemma Dn_B : ((dbl D.S (-rt) rt).toCV κ.dbl.T).Dn (P₁.prod P₂) = ((D.S.toCV κ.T).Dn P₁ + (D.S.toCV κ.T).Dn P₂) / 2 := by
  rw [cvB_eq, mix_Dn _ _ _ (base_bdd D) P₁ P₂, neg_sq, rt_sq]; ring
lemma s2_diff : (((dbl D.S rt rt).toCV κ.dbl.T).sub ((dbl D.S (-rt) rt).toCV κ.dbl.T)).s2 (P₁.prod P₂)
    = 2 * (D.S.toCV κ.T).s2 P₁ := by
  rw [diff_eq, mix_s2 _ _ _ (base_bdd D) P₁ P₂ κ.two_le_K D.two_le_b, sq2]; ring
lemma Dn_diff : (((dbl D.S rt rt).toCV κ.dbl.T).sub ((dbl D.S (-rt) rt).toCV κ.dbl.T)).Dn (P₁.prod P₂)
    = 2 * (D.S.toCV κ.T).Dn P₁ := by
  rw [diff_eq, mix_Dn _ _ _ (base_bdd D) P₁ P₂, sq2]; ring

end

/-- `C = s² - D`. -/
lemma Cn_eq {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂) : J.diff.Cn J.P = J.diff.s2 J.P - J.diff.Dn J.P := by
  have h := ((compare_two_procedures.{u} κ₁ κ₂).1 J).1
  linarith

lemma ratio_near {d s c x : ℝ} (hc : 0 ≤ c) (hd : 1 / 2 ≤ d) (h1 : |d - 1| ≤ x) (h2 : |s - (1 + c)| ≤ x) :
    |(2 * s - 2 * d) / (2 * d) - c| ≤ 2 * x * (2 + c) := by
  have hd0 : 0 < d := by linarith
  have hx : 0 ≤ x := (abs_nonneg _).trans h1
  have e : (2 * s - 2 * d) / (2 * d) - c = ((s - (1 + c)) - (d - 1) * (1 + c)) / d := by field_simp; ring
  rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  have h3 : |(d - 1) * (1 + c)| ≤ x * (1 + c) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + c)]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 := (abs_sub (s - (1 + c)) ((d - 1) * (1 + c))).trans (add_le_add h2 h3)
  have h5 : x * (2 + c) ≤ 2 * x * (2 + c) * d := by nlinarith [mul_nonneg hx (by linarith : (0 : ℝ) ≤ 2 + c)]
  linarith

theorem dblPair_near {κ : Const} {b : ℕ} (D : Duo κ b) {c x : ℝ} (hc : 0 ≤ c) (h : D.Near c x) (hdH : 1 / 2 ≤ D.dH) :
    (dblPair D).Near c (2 * x * (2 + c)) := by
  have hx : 0 ≤ x := (abs_nonneg _).trans h.dH
  have hx1 : x ≤ 2 * x * (2 + c) := by nlinarith [mul_nonneg hx hc]
  have hx2 : 2 * x ≤ 2 * x * (2 + c) := by nlinarith [mul_nonneg hx hc]
  have a1 := s2_A D D.PH D.PE
  have a2 := s2_B D D.PH D.PE
  have a3 := s2_A D D.PE D.PH
  have a4 := s2_B D D.PE D.PH
  have b1 := Dn_A D D.PH D.PE
  have b2 := Dn_B D D.PH D.PE
  have b3 := Dn_A D D.PE D.PH
  have b4 := Dn_B D D.PE D.PH
  have c1 := s2_diff D D.PH D.PE
  have c2 := s2_diff D D.PE D.PH
  have d1 := Dn_diff D D.PH D.PE
  have d2 := Dn_diff D D.PE D.PH
  have mH := abs_le.1 h.dH
  have mE := abs_le.1 h.dE
  have hm : ∀ u w : ℝ, |u - 1| ≤ x → |w - 1| ≤ x → |(u + w) / 2 - 1| ≤ 2 * x * (2 + c) := fun u w hu hw => by
    have hu := abs_le.1 hu
    have hw := abs_le.1 hw
    exact (abs_le.2 ⟨by linarith [hu.1, hw.1], by linarith [hu.2, hw.2]⟩ : |(u + w) / 2 - 1| ≤ x).trans hx1
  have ht : ∀ u : ℝ, |u - 1| ≤ x → |2 * u - 2| ≤ 2 * x * (2 + c) := fun u hu => by
    have hu := abs_le.1 hu
    exact (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩ : |2 * u - 2| ≤ 2 * x).trans hx2
  exact
    { s2_AB := a1.trans a2.symm
      s2_HE := a1.trans ((congrArg (· / 2) (add_comm _ _)).trans a3.symm)
      s2_HE' := a1.trans ((congrArg (· / 2) (add_comm _ _)).trans a4.symm)
      d₁H := (congrArg (fun s => |s - 1|) b1).trans_le (hm _ _ h.dH h.dE)
      d₂H := (congrArg (fun s => |s - 1|) b2).trans_le (hm _ _ h.dH h.dE)
      d₁E := (congrArg (fun s => |s - 1|) b3).trans_le (hm _ _ h.dE h.dH)
      d₂E := (congrArg (fun s => |s - 1|) b4).trans_le (hm _ _ h.dE h.dH)
      dH := (congrArg (fun s => |s - 2|) d1).trans_le (ht _ h.dH)
      dE := (congrArg (fun s => |s - 2|) d2).trans_le (ht _ h.dE)
      cH := by
        rw [Cn_eq (dblPair D).hard]
        show |(((((dbl D.S rt rt).toCV κ.dbl.T).sub ((dbl D.S (-rt) rt).toCV κ.dbl.T)).s2 (D.PH.prod D.PE))
          - (((dbl D.S rt rt).toCV κ.dbl.T).sub ((dbl D.S (-rt) rt).toCV κ.dbl.T)).Dn (D.PH.prod D.PE))
          / (((dbl D.S rt rt).toCV κ.dbl.T).sub ((dbl D.S (-rt) rt).toCV κ.dbl.T)).Dn (D.PH.prod D.PE) - c| ≤ _
        rw [c1, d1]
        exact ratio_near hc hdH h.dH h.s2H
      cE := by
        rw [Cn_eq (dblPair D).easy]
        show |(((((dbl D.S rt rt).toCV κ.dbl.T).sub ((dbl D.S (-rt) rt).toCV κ.dbl.T)).s2 (D.PE.prod D.PH))
          - (((dbl D.S rt rt).toCV κ.dbl.T).sub ((dbl D.S (-rt) rt).toCV κ.dbl.T)).Dn (D.PE.prod D.PH))
          / (((dbl D.S rt rt).toCV κ.dbl.T).sub ((dbl D.S (-rt) rt).toCV κ.dbl.T)).Dn (D.PE.prod D.PH)| ≤ _
        rw [c2, d2]
        have h5 := ratio_near le_rfl (by linarith [h.dE_ge]) h.dE (s := D.s2E) (c := 0) (by rw [add_zero]; exact h.s2E)
        rw [sub_zero] at h5
        refine le_trans h5 ?_
        nlinarith [mul_nonneg hx hc] }

end PubRecord
