import PubRecord.Own
import PubRecord.OwnCover
import PubRecord.Main
/-! # Both individual error bars are correct, and the difference still costs the factor -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

namespace Pair
variable {κ : Const} {b : ℕ} (D : Pair κ b)

/-- The first learner on the hard population, as an instance of the class of networks. -/
abbrev i₁H : Inst.{0} κ :=
  { b := b, two_le_b := D.two_le_b, Z := D.Z, Θ := D.Θ, E := D.E, P := D.PH, S := D.S₁, hyp := D.hyp₁H }
/-- The second learner on the hard population. -/
abbrev i₂H : Inst.{0} κ :=
  { b := b, two_le_b := D.two_le_b, Z := D.Z, Θ := D.Θ, E := D.E, P := D.PH, S := D.S₂, hyp := D.hyp₂H }
/-- The first learner on the easy population. -/
abbrev i₁E : Inst.{0} κ :=
  { b := b, two_le_b := D.two_le_b, Z := D.Z, Θ := D.Θ, E := D.E, P := D.PE, S := D.S₁, hyp := D.hyp₁E }
/-- The second learner on the easy population. -/
abbrev i₂E : Inst.{0} κ :=
  { b := b, two_le_b := D.two_le_b, Z := D.Z, Θ := D.Θ, E := D.E, P := D.PE, S := D.S₂, hyp := D.hyp₂E }
end Pair

section
variable {κ₁ κ₂ : Const} (J : Duel.{u} κ₁ κ₂)

/-- Probability that the textbook interval `(R̂¹ - R̂²) ± z√(D̂_diff/n)` covers `R̄¹ - R̄²`;
`D̂_diff` is the average within-fold sample variance of the difference of the two loss columns. -/
noncomputable def diffCover (z : ℝ) : ℝ :=
  J.law.real {x | J.cvA.Rhat x - J.cvB.Rhat x - z * √(J.diff.Dhat x / J.n) ≤ gap J x ∧
    gap J x ≤ J.cvA.Rhat x - J.cvB.Rhat x + z * √(J.diff.Dhat x / J.n)}

lemma diffCover_eq (z : ℝ) : diffCover J z = ownCover J.toInstDiff z := by
  unfold diffCover ownCover
  refine congrArg J.law.real (Set.ext fun x => ?_)
  have e1 : J.toInstDiff.cv.Rhat x = J.cvA.Rhat x - J.cvB.Rhat x := by rw [J.toInstDiff_cv]; exact J.diff_Rhat x
  have e2 : J.toInstDiff.cv.Dhat x = J.diff.Dhat x := by rw [J.toInstDiff_cv]; rfl
  have e3 : J.toInstDiff.cv.Rbar J.toInstDiff.P x = gap J x := rbar_diff J x
  show _ ↔ (J.toInstDiff.cv.Rhat x - z * √(J.toInstDiff.cv.Dhat x / J.n) ≤ J.toInstDiff.cv.Rbar J.toInstDiff.P x ∧
    J.toInstDiff.cv.Rbar J.toInstDiff.P x ≤ J.toInstDiff.cv.Rhat x + z * √(J.toInstDiff.cv.Dhat x / J.n))
  rw [e1, e2, e3]
  rfl

lemma dn_diffInst : J.toInstDiff.cv.Dn J.toInstDiff.P = J.diff.Dn J.P := by rw [J.toInstDiff_cv]; rfl
end

lemma diff_nums {d s g r y : ℝ} (hg : 0 < g) (hg4 : g ≤ 4) (hy : y ≤ g / 4) (hd : |d - g| ≤ y) (hr : |(s - d) / d - r| ≤ y) :
    0 < d ∧ d ≤ 5 ∧ |s - (1 + r) * d| ≤ y * d := by
  have h2 := abs_le.1 hd
  have hd0 : 0 < d := by linarith [h2.1]
  refine ⟨hd0, by linarith [h2.2], ?_⟩
  have e : s - (1 + r) * d = ((s - d) / d - r) * d := by field_simp; ring
  rw [e, abs_mul, abs_of_pos hd0]
  exact mul_le_mul_of_nonneg_right hr hd0.le

section
variable {κ : Const} {b : ℕ} {D : Pair κ b} {c ϖ y : ℝ}

lemma Pair.Own.hardNums (h : D.Own c ϖ y) (hc : 0 ≤ c) (hg : 0 < 2 * (1 - ϖ)) (hg4 : 2 * (1 - ϖ) ≤ 4) (hy : y ≤ 2 * (1 - ϖ) / 4) :
    0 < D.hard.diff.Dn D.PH ∧ |D.hard.diff.s2 D.PH - (1 + c) * D.hard.diff.Dn D.PH| ≤ 5 * y ∧
      |D.hard.diff.s2 D.PH - (1 + c) * (2 * (1 - ϖ))| ≤ (6 + c) * y := by
  have hy0 : 0 ≤ y := (abs_nonneg _).trans h.dH
  have e : D.hard.diff.Cn D.PH = D.hard.diff.s2 D.PH - D.hard.diff.Dn D.PH := Cn_eq D.hard
  have hr := h.cH
  rw [e] at hr
  obtain ⟨a1, a2, a3⟩ := diff_nums hg hg4 hy h.dH hr
  have a4 : |D.hard.diff.s2 D.PH - (1 + c) * D.hard.diff.Dn D.PH| ≤ 5 * y := a3.trans (by nlinarith)
  refine ⟨a1, a4, ?_⟩
  have h1 : 0 < 1 + c := by linarith
  have e2 : D.hard.diff.s2 D.PH - (1 + c) * (2 * (1 - ϖ)) = (D.hard.diff.s2 D.PH - (1 + c) * D.hard.diff.Dn D.PH)
      + (1 + c) * (D.hard.diff.Dn D.PH - 2 * (1 - ϖ)) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos h1]
  have h2 := mul_le_mul_of_nonneg_left h.dH h1.le
  linarith

lemma Pair.Own.easyNums (h : D.Own c ϖ y) (hg : 0 < 2 * (1 - ϖ)) (hg4 : 2 * (1 - ϖ) ≤ 4) (hy : y ≤ 2 * (1 - ϖ) / 4) :
    0 < D.easy.diff.Dn D.PE ∧ |D.easy.diff.s2 D.PE - D.easy.diff.Dn D.PE| ≤ y * D.easy.diff.Dn D.PE ∧
      |D.easy.diff.s2 D.PE - D.easy.diff.Dn D.PE| ≤ 5 * y := by
  have hy0 : 0 ≤ y := (abs_nonneg _).trans h.dH
  have e : D.easy.diff.Cn D.PE = D.easy.diff.s2 D.PE - D.easy.diff.Dn D.PE := Cn_eq D.easy
  have hr := h.cE
  rw [e] at hr
  obtain ⟨a1, a2, a3⟩ := diff_nums (r := 0) hg hg4 hy h.dE (by rw [sub_zero]; exact hr)
  rw [add_zero, one_mul] at a3
  exact ⟨a1, a3, a3.trans (by nlinarith)⟩

lemma Pair.Own.own_gap (h : D.Own c ϖ y) :
    |D.i₁H.cv.s2 D.PH - D.i₁H.cv.Dn D.PH| ≤ 2 * y ∧ |D.i₂H.cv.s2 D.PH - D.i₂H.cv.Dn D.PH| ≤ 2 * y ∧
    |D.i₁E.cv.s2 D.PE - D.i₁E.cv.Dn D.PE| ≤ 2 * y ∧ |D.i₂E.cv.s2 D.PE - D.i₂E.cv.Dn D.PE| ≤ 2 * y ∧
    1 - y ≤ D.i₁H.cv.s2 D.PH ∧ 1 - y ≤ D.i₂H.cv.s2 D.PH ∧ 1 - y ≤ D.i₁E.cv.s2 D.PE ∧ 1 - y ≤ D.i₂E.cv.s2 D.PE := by
  have s1 : |D.i₁H.cv.s2 D.PH - 1| ≤ y := h.s2_one
  have e2 : D.i₂H.cv.s2 D.PH = D.i₁H.cv.s2 D.PH := h.s2_AB.symm
  have e3 : D.i₁E.cv.s2 D.PE = D.i₁H.cv.s2 D.PH := h.s2_HE.symm
  have e4 : D.i₂E.cv.s2 D.PE = D.i₁H.cv.s2 D.PH := h.s2_HE'.symm
  have d1 : |D.i₁H.cv.Dn D.PH - 1| ≤ y := h.d₁H
  have d2 : |D.i₂H.cv.Dn D.PH - 1| ≤ y := h.d₂H
  have d3 : |D.i₁E.cv.Dn D.PE - 1| ≤ y := h.d₁E
  have d4 : |D.i₂E.cv.Dn D.PE - 1| ≤ y := h.d₂E
  rw [e2, e3, e4]
  have t : ∀ s d : ℝ, |s - 1| ≤ y → |d - 1| ≤ y → |s - d| ≤ 2 * y := fun s d hs hd => by
    have := abs_le.1 hs
    have := abs_le.1 hd
    rw [abs_le]; constructor <;> linarith
  have l := (abs_le.1 s1).1
  exact ⟨t _ _ s1 d1, t _ _ s1 d2, t _ _ s1 d3, t _ _ s1 d4, by linarith, by linarith, by linarith, by linarith⟩
end

theorem public_record_own (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε ϖ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hϖ : (cKT K T - 1) / (cKT K T + 1) ≤ ϖ) (hϖ1 : ϖ < 1) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (J : Duel.{u} κ κ) (h : ℕ) (w : ℝ) (all : Bool),
        N ≤ J.b → ReadOK ρ J.b h w → σ ^ 2 ≤ J.diff.s2 J.P →
          |recCover J h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          recWidth J h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(J.diff.s2 J.P / J.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Pair κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S₁.lr t = 1) ∧ (D b hb).Own (cKT K T) ϖ ε ∧
          PubPays.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b →
          |ownCover (D b hb).i₁H (zq (α / 2)) - (1 - α)| ≤ ε ∧ |ownCover (D b hb).i₂H (zq (α / 2)) - (1 - α)| ≤ ε ∧
          |ownCover (D b hb).i₁E (zq (α / 2)) - (1 - α)| ≤ ε ∧ |ownCover (D b hb).i₂E (zq (α / 2)) - (1 - α)| ≤ ε ∧
          |diffCover (D b hb).easy (zq (α / 2)) - (1 - α)| ≤ ε ∧
          |diffCover (D b hb).hard (zq (α / 2)) - nrm (zq (α / 2) / √(1 + cKT K T))| ≤ ε) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          1 - α - ε ≤ recCover (D b hb).hard h w all (zq (α / 2)) ∧
          1 - α - ε ≤ recCover (D b hb).easy h w all (zq (α / 2)) ∧
          recErr (D b hb).hard h w all ((1 + cKT K T) * (2 * (1 - ϖ))) ≤ ENNReal.ofReal ε ∧
          recErr (D b hb).easy h w all (2 * (1 - ϖ)) ≤ ENNReal.ofReal ε ∧
          recWidth (D b hb).easy h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + ε) * (D b hb).ref α)) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : PubIn κ.K b κ.T κ.T × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ pubCover (D b hb).hard (Measure.dirac ()) A B ∧
          1 - α ≤ pubCover (D b hb).easy (Measure.dirac ()) A B ∧
          pubWidth (D b hb).easy (Measure.dirac ()) A B ≤ ENNReal.ofReal ((√(1 + cKT K T) + ε) * (D b hb).ref α)) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hc0 := cKT_gt hK T
  have hc := hc0.le
  obtain ⟨g, hgd⟩ : ∃ g, g = 2 * (1 - ϖ) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hgd]; linarith
  have hg4 : g ≤ 4 := by
    have h1 : -1 ≤ (cKT K T - 1) / (cKT K T + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [hgd]; linarith
  obtain ⟨c, hcd⟩ : ∃ c, c = cKT K T := ⟨_, rfl⟩
  rw [← hcd] at hc hc0 ⊢
  have h1c : 0 < 1 + c := by linarith
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = √(g / 4) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσd]; positivity
  have hσ2 : σ ^ 2 = g / 4 := by rw [hσd]; exact Real.sq_sqrt (by positivity)
  obtain ⟨x, hx, h2x, hx1, hx2⟩ := exists_small hc (lt_min hε one_pos)
  have h2xε : 2 * x ≤ ε := h2x.trans (min_le_left _ _)
  have h2x1 : 2 * x ≤ 1 := h2x.trans (min_le_right _ _)
  obtain ⟨t₁, ht₁, T₁⟩ := own_cover.{0} hα hα1 (σ := 1 / 2) (by norm_num) hε
  obtain ⟨t₂, ht₂, T₂⟩ := own_cover.{0} hα hα1 hσ hε
  obtain ⟨t₃, ht₃, T₃⟩ := own_cover_ratio.{0} hz h1c hσ hε
  obtain ⟨y, hy⟩ : ∃ y, y = min (x * (g / 4) / ((1 + c) * (6 + c))) (min (t₁ / 5) (min (t₂ / 5) (t₃ / 5))) := ⟨_, rfl⟩
  have hp6 : 0 < (1 + c) * (6 + c) := by positivity
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyx : y * ((1 + c) * (6 + c)) ≤ x * (g / 4) := by
    have h := hy ▸ min_le_left (x * (g / 4) / ((1 + c) * (6 + c))) _
    rwa [le_div_iff₀ hp6] at h
  have hy1 : 5 * y ≤ t₁ := by
    have h : y ≤ t₁ / 5 := hy ▸ (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hy2 : 5 * y ≤ t₂ := by
    have h : y ≤ t₂ / 5 := hy ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hy3 : 5 * y ≤ t₃ := by
    have h : y ≤ t₃ / 5 := hy ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hyc := mul_nonneg hy0.le hc
  have hycc := mul_nonneg hyc hc
  have hxg : x * (g / 4) ≤ x := by nlinarith
  have hxg2 : x * (g / 4) ≤ g / 8 := by nlinarith
  have hy6 : (6 + c) * y ≤ x * (g / 4) := by nlinarith
  have hy7 : 6 * y ≤ x * (g / 4) := by nlinarith
  have hy10 : y ≤ g / 4 := by linarith
  have hyg : y ≤ 2 * (1 - ϖ) / 4 := by rw [← hgd]; exact hy10
  have hgp : 0 < 2 * (1 - ϖ) := by rw [← hgd]; exact hg0
  have hgp4 : 2 * (1 - ϖ) ≤ 4 := by rw [← hgd]; exact hg4
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := public_record_lower_own.{v} K T hK hT hα hα1 hy0 hϖ hϖ1
  rw [← hcd] at h
  choose D hD using h
  have own : ∀ b hb, (D b hb).Own c ϖ y := fun b hb => (hD b hb).2.1
  have sH : ∀ b hb, |(D b hb).hard.diff.s2 (D b hb).PH - (1 + c) * g| ≤ (6 + c) * y := fun b hb => by
    rw [hgd]; exact ((own b hb).hardNums hc hgp hgp4 hyg).2.2
  have sE : ∀ b hb, |(D b hb).easy.diff.s2 (D b hb).PE - (D b hb).easy.diff.Dn (D b hb).PE| ≤ 5 * y := fun b hb =>
    ((own b hb).easyNums hgp hgp4 hyg).2.2
  have dE : ∀ b hb, |(D b hb).easy.diff.Dn (D b hb).PE - g| ≤ y := fun b hb => by rw [hgd]; exact (own b hb).dE
  have sE2 : ∀ b hb, |(D b hb).easy.diff.s2 (D b hb).PE - g| ≤ x := fun b hb => by
    have h1 := abs_le.1 (sE b hb)
    have h2 := abs_le.1 (dE b hb)
    rw [abs_le]; constructor <;> linarith
  have oneH : ∀ b hb, σ ^ 2 ≤ (D b hb).hard.diff.s2 (D b hb).hard.P := fun b hb => by
    have h1 := (abs_le.1 (sH b hb)).1
    show σ ^ 2 ≤ (D b hb).hard.diff.s2 (D b hb).PH
    have h2 := mul_nonneg hc hg0.le
    rw [hσ2]; linarith
  have oneE : ∀ b hb, σ ^ 2 ≤ (D b hb).easy.diff.s2 (D b hb).easy.P := fun b hb => by
    have h1 := (abs_le.1 (sE b hb)).1
    have h2 := (abs_le.1 (dE b hb)).1
    show σ ^ 2 ≤ (D b hb).easy.diff.s2 (D b hb).PE
    rw [hσ2]; linarith
  refine ⟨κ, hκK, hκT, (record_reading.{u} κ κ).2 α hα hα1, δ, D, hδ, fun b hb => ?_, ?_, fun ρ hρ => ?_, ?_⟩
  · refine ⟨(hD b hb).1, (own b hb).mono (by linarith), (hD b hb).2.2.mono hz.le (by linarith)⟩
  · obtain ⟨N₁, n1⟩ := T₁ κ
    obtain ⟨N₂, n2⟩ := T₂ (κ.duel κ)
    obtain ⟨N₃, n3⟩ := T₃ (κ.duel κ)
    refine ⟨max N₁ (max N₂ N₃), fun b hb hN => ?_⟩
    have hN₁ : N₁ ≤ b := (le_max_left _ _).trans hN
    have hN₂ : N₂ ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN₃ : N₃ ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    obtain ⟨a1, a2, a3, a4, l1, l2, l3, l4⟩ := (own b hb).own_gap
    have hq : ∀ s : ℝ, 1 - y ≤ s → (1 / 2 : ℝ) ^ 2 ≤ s := fun s hs => by norm_num; linarith
    refine ⟨n1 (D b hb).i₁H hN₁ (hq _ l1) (a1.trans (by linarith)), n1 (D b hb).i₂H hN₁ (hq _ l2) (a2.trans (by linarith)),
      n1 (D b hb).i₁E hN₁ (hq _ l3) (a3.trans (by linarith)), n1 (D b hb).i₂E hN₁ (hq _ l4) (a4.trans (by linarith)), ?_, ?_⟩
    · rw [diffCover_eq]
      refine n2 (D b hb).easy.toInstDiff hN₂ (by rw [s2_toInstDiff]; exact oneE b hb) ?_
      rw [s2_toInstDiff, dn_diffInst]
      exact (sE b hb).trans hy2
    · rw [diffCover_eq]
      refine n3 (D b hb).hard.toInstDiff hN₃ (by rw [s2_toInstDiff]; exact oneH b hb) ?_
      rw [s2_toInstDiff, dn_diffInst]
      exact ((own b hb).hardNums hc hgp hgp4 hyg).2.1.trans hy3
  · obtain ⟨N₁, h1⟩ := (record_reading.{0} κ κ).2 α hα hα1 σ hσ ρ hρ x hx
    obtain ⟨N₂, h2⟩ := record_err.{0} κ κ hρ hx
    refine ⟨max N₁ N₂, fun b hb h w all hN hr => ?_⟩
    have hN₁ : N₁ ≤ b := (le_max_left _ _).trans hN
    have hN₂ : N₂ ≤ b := (le_max_right _ _).trans hN
    obtain ⟨a1, -⟩ := h1 (D b hb).hard h w all hN₁ hr (oneH b hb)
    obtain ⟨a2, a3⟩ := h1 (D b hb).easy h w all hN₁ hr (oneE b hb)
    rw [← hgd]
    refine ⟨by linarith [(abs_le.1 a1).1], by linarith [(abs_le.1 a2).1],
      (h2 (D b hb).hard h w all hN₂ hr _ ((sH b hb).trans (hy6.trans hxg))).trans (ENNReal.ofReal_le_ofReal h2xε),
      (h2 (D b hb).easy h w all hN₂ hr _ (sE2 b hb)).trans (ENNReal.ofReal_le_ofReal h2xε),
      a3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hn : 0 < (D b hb).easy.n := (D b hb).easy.n_pos
    obtain ⟨d, hdd⟩ : ∃ d, d = (D b hb).easy.diff.Dn (D b hb).PE := ⟨_, rfl⟩
    obtain ⟨s, hsd⟩ : ∃ s, s = (D b hb).easy.diff.s2 (D b hb).PE := ⟨_, rfl⟩
    obtain ⟨hd, e1, -⟩ := (own b hb).easyNums hgp hgp4 hyg
    rw [← hdd] at hd e1; rw [← hsd] at e1
    have h3 : √s ≤ √d * (1 + x) := by
      refine (sqrt_near hd s).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      have h4 : |s - d| / (2 * d) ≤ x := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have h5 : √(s / (D b hb).easy.n) ≤ (1 + x) * √(d / (D b hb).easy.n) := by
      rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le, ← mul_div_assoc, mul_comm (1 + x)]
      exact div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _)
    show (1 + x) * (2 * zq (α / 2) * √((D b hb).easy.diff.s2 (D b hb).PE / (D b hb).easy.n))
      ≤ (1 + ε) * (2 * zq (α / 2) * √((D b hb).easy.diff.Dn (D b hb).PE / (D b hb).easy.n))
    rw [← hdd, ← hsd]
    calc (1 + x) * (2 * zq (α / 2) * √(s / (D b hb).easy.n))
        ≤ (1 + x) * (2 * zq (α / 2) * ((1 + x) * √(d / (D b hb).easy.n))) := by gcongr
      _ = ((1 + x) * (1 + x)) * (2 * zq (α / 2) * √(d / (D b hb).easy.n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hx1.trans (by linarith [min_le_left ε 1])) (by positivity)
  · obtain ⟨N, h1⟩ := pub_fixed.{0, 0} κ κ hα hα1 hσ hx
    refine ⟨N, fun b hb hN => ?_⟩
    obtain ⟨V, hV⟩ : ∃ V, V = max ((D b hb).hard.diff.s2 (D b hb).PH) ((D b hb).easy.diff.s2 (D b hb).PE) := ⟨_, rfl⟩
    have v1 : (D b hb).hard.diff.s2 (D b hb).PH ≤ V := hV ▸ le_max_left _ _
    have v2 : (D b hb).easy.diff.s2 (D b hb).PE ≤ V := hV ▸ le_max_right _ _
    have v3 : V ≤ (1 + c) * g + (6 + c) * y := by
      rw [hV]
      refine max_le ?_ ?_
      · linarith [(abs_le.1 (sH b hb)).2]
      · have a1 := (abs_le.1 (sE b hb)).2
        have a2 := (abs_le.1 (dE b hb)).2
        have a3 := mul_nonneg hc hg0.le
        nlinarith
    have hn : 0 < (D b hb).easy.n := (D b hb).easy.n_pos
    refine ⟨_, _, measurable_pubLo _, measurable_pubHi _, h1 (D b hb).hard hN (oneH b hb) V v1 Unit (Measure.dirac ()),
      h1 (D b hb).easy hN (oneE b hb) V v2 Unit (Measure.dirac ()), ?_⟩
    refine (pubWidth_fix (D b hb).easy (Measure.dirac ()) _).le.trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨d, hdd⟩ : ∃ d, d = (D b hb).easy.diff.Dn (D b hb).PE := ⟨_, rfl⟩
    have e2 := abs_le.1 (dE b hb)
    rw [← hdd] at e2
    have hxg3 : x * (g / 4) ≤ x * g := mul_le_mul_of_nonneg_left (by linarith) hx.le
    have q1 : V / g ≤ 1 + c + x := by
      rw [div_le_iff₀ hg0]
      have : (1 + c + x) * g = (1 + c) * g + x * g := by ring
      rw [this]; linarith
    have q2 : 1 - x ≤ d / g := by
      rw [le_div_iff₀ hg0]
      linarith [e2.1]
    have h2 := hx2 (V / g) (d / g) q1 q2
    have en : (D b hb).hard.n = (D b hb).easy.n := rfl
    have h4 : (1 + x) * √V ≤ (√(1 + c) + min ε 1) * √d := by
      have h5 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg g)
      have e5 : √(V / g) * √g = √V := by rw [← Real.sqrt_mul' _ hg0.le]; congr 1; field_simp
      have e6 : √(d / g) * √g = √d := by rw [← Real.sqrt_mul' _ hg0.le]; congr 1; field_simp
      rw [mul_assoc, e5, mul_assoc, e6] at h5
      exact h5
    have h6 : (√(1 + c) + min ε 1) * √d ≤ (√(1 + c) + ε) * √d :=
      mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) (Real.sqrt_nonneg _)
    show 2 * ((1 + x) * (zq (α / 2) * √(V / (D b hb).hard.n)))
      ≤ (√(1 + c) + ε) * (2 * zq (α / 2) * √((D b hb).easy.diff.Dn (D b hb).PE / (D b hb).easy.n))
    rw [en, ← hdd, Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
    have h3 : 0 ≤ 2 * zq (α / 2) / √((D b hb).easy.n) := by positivity
    calc 2 * ((1 + x) * (zq (α / 2) * (√V / √((D b hb).easy.n)))) = 2 * zq (α / 2) / √((D b hb).easy.n) * ((1 + x) * √V) := by ring
      _ ≤ 2 * zq (α / 2) / √((D b hb).easy.n) * ((√(1 + c) + ε) * √d) := mul_le_mul_of_nonneg_left (h4.trans h6) h3
      _ = _ := by ring

end PubRecord
