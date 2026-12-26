import Stein.Fixed

/-! # The constants for ridge regression in proportional dimension -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace CVBasics.Statements.Section02
open TwoPoint Linear
variable {K b d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
variable {γ l x y : ℝ}

lemma root_u (hγ : 0 < γ) (hl : 0 < l) (hx : IsQRoot γ l x) :
    0 < uConst γ x ∧ uConst γ x < 1 := by
  obtain ⟨hx,he⟩ := hx
  have hp : 0 < 1 + γ*x := by positivity
  have ha : x / (1 + γ*x) < 1 := by nlinarith
  have hb : γ*x / (1 + γ*x) < 1 := (div_lt_one hp).mpr (by linarith)
  unfold uConst
  refine ⟨by positivity, ?_⟩
  rw [show γ*x^2 / (1+γ*x)^2 = x/(1+γ*x) * (γ*x/(1+γ*x)) by field_simp]
  exact (mul_lt_of_lt_one_right (by positivity) hb).trans ha

lemma alpha_lt (hK : 2 ≤ K) : alphaK K < 1 := by
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  exact (div_lt_one (by linarith : 0 < (K:ℝ)-1)).mpr (by linarith)
lemma den_pos (hK : 2 ≤ K) (hγ : 0 < γ) (hl : 0 < l) (hx : IsQRoot γ l x) :
    0 < 1 - alphaK K * uConst γ x := by
  obtain ⟨ha,hb⟩ := root_u hγ hl hx
  exact sub_pos.mpr ((mul_lt_of_lt_one_left ha (alpha_lt hK)).trans hb)

lemma ratio_lt (hγ : 0 < γ) (hx : 0 < x) (hxy : x < y) :
    x/(1+γ*x) < y/(1+γ*y) := by
  have hy := hx.trans hxy
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem H_strict {m : ℝ} (hK : 2 ≤ K) (hγ : 0 < γ) (hl : 0 < l)
    (hx : IsQRoot γ l x) (hy : IsQRoot γ m y) (hlm : l < m) :
    Hlam K γ x < Hlam K γ y := by
  have ha := hx.1
  have hb := hy.1
  have hyx : y < x := by
    by_contra! h
    have hr : x/(1+γ*x) ≤ y/(1+γ*y) := by
      rcases h.eq_or_lt with he|ht
      · rw [he]
      exact (ratio_lt hγ ha ht).le
    linarith [hx.2,hy.2, mul_le_mul_of_nonneg_left h hl.le, mul_lt_mul_of_pos_right hlm hb]
  have hu : uConst γ y < uConst γ x := by
    unfold uConst
    have hh := pow_lt_pow_left₀ (ratio_lt hγ hb hyx) (by positivity) (by decide : 2 ≠ 0)
    simp only [div_pow] at hh
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hh hγ
  rw [Hlam, Hlam, div_lt_div_iff₀ (den_pos hK hγ hl hx) (den_pos hK hγ (hl.trans hlm) hy)]
  linarith only [mul_pos (sub_pos.mpr (alpha_lt hK)) (sub_pos.mpr hu)]

theorem item2_W (K : ℕ) (hK : 2 ≤ K) (γ : ℝ) (hγ : 0 < γ) (q : ℝ → ℝ)
    (hq : ∀ lam > 0, IsQRoot γ lam (q lam)) :
    (∀ b, 0 < b → ∀ d (hd : 0 < d) (u : Row d) (hu : ‖u‖ = 1), (Rule.fixed.cv K b hd u hu).sSq = 1 / 4) ∧
    (∀ lam > 0, 1 / 4 < 1 / 4 + Hlam K γ (q lam) / (2 * Real.pi) ∧
      1 / 4 + Hlam K γ (q lam) / (2 * Real.pi) < 1 / 4 + 1 / (2 * Real.pi)) ∧
    StrictMonoOn (fun lam => 1 / 4 + Hlam K γ (q lam) / (2 * Real.pi)) (Set.Ioi 0) ∧
    (K = 2 → ∀ lam > 0, Hlam K γ (q lam) = q lam ^ 2 / q2Const γ (q lam)) := by
  refine ⟨fun _ hb _ hd u hu => fixed_sSq hK hb hd u hu, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨ha,hb⟩ := root_u hγ hl (hq l hl)
    have hd := den_pos hK hγ hl (hq l hl)
    have hp : 0 < Hlam K γ (q l) := div_pos (by linarith) hd
    have hu : Hlam K γ (q l) < 1 :=
      (div_lt_one hd).mpr (by nlinarith [alpha_lt hK])
    exact ⟨lt_add_of_pos_right _ (by positivity), add_lt_add_right
      (div_lt_div_of_pos_right hu (by positivity)) _⟩
  · intro l hl m hm h
    exact add_lt_add_right (div_lt_div_of_pos_right
      (H_strict hK hγ hl (hq l hl) (hq m hm) h) (by positivity)) _
  · rintro rfl l hl
    have hp := (hq l hl).1
    have hn := sub_pos.mpr (root_u hγ hl (hq l hl)).2
    norm_num [Hlam, alphaK, q2Const]
    field_simp
end CVBasics.Statements.Section02
