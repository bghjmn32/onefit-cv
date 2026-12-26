import PubRecord.Flat
import PubRecord.Corr
/-! # Balancing, and the numbers of the stronger hard pair -/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace PubRecord
open PriceOfTable CVNet PolyPrice

/-- The numbers of the strengthened hard example. `s2_*`: the four true variances are exactly
equal and close to 1 (`s2_one`). `d₁H … d₂E`: the four within-fold variances are close to 1, so
the textbook standard error of each learner is right on both populations. `rH`, `rE`: the
correlation of the two losses (centred at the true fold risks) is close to `ϖ` on both
populations. `dH`, `dE`: the within-fold variance of the difference is close to `2(1-ϖ)`. `cH`,
`cE`: the ratio `C/D` of the difference is close to `c` on the hard side and to 0 on the easy
side. -/
structure Pair.Own {κ : Const} {b : ℕ} (D : Pair κ b) (c ϖ ε : ℝ) : Prop where
  s2_AB : D.hard.cvA.s2 D.PH = D.hard.cvB.s2 D.PH
  s2_HE : D.hard.cvA.s2 D.PH = D.easy.cvA.s2 D.PE
  s2_HE' : D.hard.cvA.s2 D.PH = D.easy.cvB.s2 D.PE
  s2_one : |D.hard.cvA.s2 D.PH - 1| ≤ ε
  d₁H : |D.hard.cvA.Dn D.PH - 1| ≤ ε
  d₂H : |D.hard.cvB.Dn D.PH - 1| ≤ ε
  d₁E : |D.easy.cvA.Dn D.PE - 1| ≤ ε
  d₂E : |D.easy.cvB.Dn D.PE - 1| ≤ ε
  rH : |lossCorr D.hard.cvA D.hard.cvB D.PH - ϖ| ≤ ε
  rE : |lossCorr D.easy.cvA D.easy.cvB D.PE - ϖ| ≤ ε
  dH : |D.hard.diff.Dn D.PH - 2 * (1 - ϖ)| ≤ ε
  dE : |D.easy.diff.Dn D.PE - 2 * (1 - ϖ)| ≤ ε
  cH : |D.hard.diff.Cn D.PH / D.hard.diff.Dn D.PH - c| ≤ ε
  cE : |D.easy.diff.Cn D.PE / D.easy.diff.Dn D.PE| ≤ ε

lemma Pair.Own.mono {κ : Const} {b : ℕ} {D : Pair κ b} {c ϖ ε ε' : ℝ} (h : D.Own c ϖ ε) (hε : ε ≤ ε') : D.Own c ϖ ε' :=
  ⟨h.s2_AB, h.s2_HE, h.s2_HE', h.s2_one.trans hε, h.d₁H.trans hε, h.d₂H.trans hε, h.d₁E.trans hε, h.d₂E.trans hε, h.rH.trans hε,
    h.rE.trans hε, h.dH.trans hε, h.dE.trans hε, h.cH.trans hε, h.cE.trans hε⟩

lemma balance {A B c β e : ℝ} (hc : 0 < c) (hβ : 0 < β) (he0 : 0 ≤ e) (he : 8 * e ≤ c) (he1 : 8 * e ≤ β) (hA : |A - c| ≤ 2 * e)
    (hB : |B - β| ≤ 2 * e) :
    ∃ x y : ℝ, 0 < x ∧ |x| ≤ 1 ∧ |y| ≤ 1 ∧ x ^ 2 + y ^ 2 = 1 ∧ x ^ 2 * A = y ^ 2 * B ∧ |x ^ 2 - β / (c + β)| ≤ 3 * e / c := by
  have a := abs_le.1 hA
  have b := abs_le.1 hB
  have hA0 : 0 < A := by linarith [a.1]
  have hB0 : 0 < B := by linarith [b.1]
  have hS : 0 < A + B := by linarith
  have h1 : 0 < B / (A + B) := by positivity
  have h2 : 0 < A / (A + B) := by positivity
  have e1 : √(B / (A + B)) ^ 2 = B / (A + B) := Real.sq_sqrt h1.le
  have e2 : √(A / (A + B)) ^ 2 = A / (A + B) := Real.sq_sqrt h2.le
  have l1 : B / (A + B) ≤ 1 := (div_le_one hS).2 (by linarith)
  have l2 : A / (A + B) ≤ 1 := (div_le_one hS).2 (by linarith)
  refine ⟨√(B / (A + B)), √(A / (A + B)), Real.sqrt_pos.2 h1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 l1
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.2 l2
  · rw [e1, e2]; field_simp; ring
  · rw [e1, e2]; ring
  · rw [e1]
    have hs : 0 < c + β := by linarith
    have e3 : B / (A + B) - β / (c + β) = ((B - β) * c - β * (A - c)) / ((A + B) * (c + β)) := by field_simp; ring
    rw [e3, abs_div, abs_of_pos (mul_pos hS hs), div_le_div_iff₀ (mul_pos hS hs) hc]
    have h3 : |(B - β) * c - β * (A - c)| ≤ 2 * e * (c + β) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hβ]
      have h4 := mul_le_mul_of_nonneg_right hB hc.le
      have h5 := mul_le_mul_of_nonneg_left hA hβ.le
      linarith
    have h4 : 2 * c ≤ 3 * (A + B) := by linarith [a.1]
    have h5 : e * (c + β) * (2 * c) ≤ e * (c + β) * (3 * (A + B)) := mul_le_mul_of_nonneg_left h4 (mul_nonneg he0 hs.le)
    calc |(B - β) * c - β * (A - c)| * c ≤ 2 * e * (c + β) * c := mul_le_mul_of_nonneg_right h3 hc.le
      _ = e * (c + β) * (2 * c) := by ring
      _ ≤ e * (c + β) * (3 * (A + B)) := h5
      _ = 3 * e * ((A + B) * (c + β)) := by ring

lemma cvx_near {x y u w e : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hu : |u - 1| ≤ e) (hw : |w - 1| ≤ e) : |x ^ 2 * u + y ^ 2 * w - 1| ≤ e := by
  have hu := abs_le.1 hu
  have hw := abs_le.1 hw
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have e1 : x ^ 2 * u + y ^ 2 * w - 1 = x ^ 2 * (u - 1) + y ^ 2 * (w - 1) := by linear_combination h
  have e2 : e = x ^ 2 * e + y ^ 2 * e := by rw [← add_mul, h, one_mul]
  rw [e1, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hu.1 hx, mul_le_mul_of_nonneg_left hw.1 hy]
  · nlinarith [mul_le_mul_of_nonneg_left hu.2 hx, mul_le_mul_of_nonneg_left hw.2 hy]

lemma four_near {X X₀ d e r : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hX : |X - X₀| ≤ r) (hd : |d - 1| ≤ e) :
    |4 * X * d - 4 * X₀| ≤ 4 * e + 4 * r := by
  have e1 : 4 * X * d - 4 * X₀ = 4 * (X * (d - 1)) + 4 * (X - X₀) := by ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hX0, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h1 : X * |d - 1| ≤ 1 * e := mul_le_mul hX1 hd (abs_nonneg _) zero_le_one
  linarith

lemma corr_near {u v X₀ e r : ℝ} (hX0 : 0 ≤ X₀) (hX1 : X₀ ≤ 1) (he : e ≤ 1 / 2) (hu : |u - 1| ≤ e) (hv : |v - 4 * X₀| ≤ 4 * e + 4 * r) :
    |(u + u - v) / 2 / √(u * u) - (1 - 2 * X₀)| ≤ 8 * e + 4 * r := by
  have a := abs_le.1 hu
  have hu0 : 0 < u := by linarith [a.1]
  have hu2 : 1 / 2 ≤ u := by linarith [a.1]
  rw [Real.sqrt_mul_self hu0.le]
  have e1 : (u + u - v) / 2 / u - (1 - 2 * X₀) = (4 * X₀ * (u - 1) - (v - 4 * X₀)) / (2 * u) := by field_simp; ring
  rw [e1, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * u), div_le_iff₀ (by linarith)]
  have h1 : |4 * X₀ * (u - 1)| ≤ 4 * e := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * X₀)]
    have := mul_le_mul (by linarith : 4 * X₀ ≤ 4) hu (abs_nonneg _) (by norm_num)
    linarith
  have h2 := (abs_sub (4 * X₀ * (u - 1)) (v - 4 * X₀)).trans (add_le_add h1 hv)
  have h3 : 0 ≤ 8 * e + 4 * r := (abs_nonneg _).trans (h2.trans (by linarith))
  nlinarith

section
variable {κ : Const} {b : ℕ} {D D' : Duo κ b} {c β e r X₀ x y ε : ℝ}

theorem biPair_own (hlr : D'.S.lr = D.S.lr) (hc : 0 ≤ c) (h : D.Near c e) (hdH : 1 / 2 ≤ D.dH)
    (hs2 : |D'.s2E - 1| ≤ e) (hd1 : |D'.dH - 1| ≤ e) (hd2 : |D'.dE - 1| ≤ e) (hx0 : 0 < x) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hxy : x ^ 2 + y ^ 2 = 1) (hbal : x ^ 2 * D.s2H + y ^ 2 * D'.s2H = x ^ 2 * D.s2E + y ^ 2 * D'.s2E)
    (hX0 : 0 ≤ X₀) (hX1 : X₀ ≤ 1) (hX : |x ^ 2 - X₀| ≤ r) (he2 : e ≤ 1 / 2) (hε : 8 * e + 4 * r + 2 * e * (2 + c) ≤ ε) :
    (biPair D D' hx hy).Own c (1 - 2 * X₀) ε := by
  have hO := sameOpt D D' hlr
  have he : 0 ≤ e := (abs_nonneg _).trans h.dH
  have hr : 0 ≤ r := (abs_nonneg _).trans hX
  have hec := mul_nonneg he hc
  have k1 : e ≤ ε := by nlinarith
  have k2 : 4 * e + 4 * r ≤ ε := by nlinarith
  have k3 : 8 * e + 4 * r ≤ ε := by nlinarith
  have k4 : 2 * e * (2 + c) ≤ ε := by nlinarith
  have hx20 : 0 < x ^ 2 := by positivity
  have hx21 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have a1 : (biPair D D' hx hy).hard.cvA.s2 (biPair D D' hx hy).PH = x ^ 2 * D.s2H + y ^ 2 * D'.s2H := s2_bi hO x y D.PH D'.PH
  have a2 : (biPair D D' hx hy).hard.cvB.s2 (biPair D D' hx hy).PH = x ^ 2 * D.s2H + y ^ 2 * D'.s2H :=
    (s2_bi hO (-x) y D.PH D'.PH).trans (by rw [neg_sq]; rfl)
  have a3 : (biPair D D' hx hy).easy.cvA.s2 (biPair D D' hx hy).PE = x ^ 2 * D.s2E + y ^ 2 * D'.s2E := s2_bi hO x y D.PE D'.PE
  have a4 : (biPair D D' hx hy).easy.cvB.s2 (biPair D D' hx hy).PE = x ^ 2 * D.s2E + y ^ 2 * D'.s2E :=
    (s2_bi hO (-x) y D.PE D'.PE).trans (by rw [neg_sq]; rfl)
  have b1 : (biPair D D' hx hy).hard.cvA.Dn (biPair D D' hx hy).PH = x ^ 2 * D.dH + y ^ 2 * D'.dH := Dn_bi hO x y D.PH D'.PH
  have b2 : (biPair D D' hx hy).hard.cvB.Dn (biPair D D' hx hy).PH = x ^ 2 * D.dH + y ^ 2 * D'.dH :=
    (Dn_bi hO (-x) y D.PH D'.PH).trans (by rw [neg_sq]; rfl)
  have b3 : (biPair D D' hx hy).easy.cvA.Dn (biPair D D' hx hy).PE = x ^ 2 * D.dE + y ^ 2 * D'.dE := Dn_bi hO x y D.PE D'.PE
  have b4 : (biPair D D' hx hy).easy.cvB.Dn (biPair D D' hx hy).PE = x ^ 2 * D.dE + y ^ 2 * D'.dE :=
    (Dn_bi hO (-x) y D.PE D'.PE).trans (by rw [neg_sq]; rfl)
  have c1 : (biPair D D' hx hy).hard.diff.s2 (biPair D D' hx hy).PH = 4 * x ^ 2 * D.s2H := s2_bidiff hO x y D.PH D'.PH
  have c2 : (biPair D D' hx hy).easy.diff.s2 (biPair D D' hx hy).PE = 4 * x ^ 2 * D.s2E := s2_bidiff hO x y D.PE D'.PE
  have d1 : (biPair D D' hx hy).hard.diff.Dn (biPair D D' hx hy).PH = 4 * x ^ 2 * D.dH := Dn_bidiff hO x y D.PH D'.PH
  have d2 : (biPair D D' hx hy).easy.diff.Dn (biPair D D' hx hy).PE = 4 * x ^ 2 * D.dE := Dn_bidiff hO x y D.PE D'.PE
  have scale : ∀ s d : ℝ, 1 / 2 ≤ d → (4 * x ^ 2 * s - 4 * x ^ 2 * d) / (4 * x ^ 2 * d) = (2 * s - 2 * d) / (2 * d) := fun s d hd => by
    have hd0 : 0 < d := by linarith
    field_simp
  have g : 2 * (1 - (1 - 2 * X₀)) = 4 * X₀ := by ring
  have p1 : (biPair D D' hx hy).hard.diff.Dn (biPair D D' hx hy).PH = (biPair D D' hx hy).hard.cvA.Dn (biPair D D' hx hy).PH
      + (biPair D D' hx hy).hard.cvB.Dn (biPair D D' hx hy).PH
      - 2 * Dxy (biPair D D' hx hy).hard.cvA (biPair D D' hx hy).hard.cvB (biPair D D' hx hy).PH :=
    Dn_sub _ _ (biPair D D' hx hy).hard.bdd_A (biPair D D' hx hy).hard.bdd_B (biPair D D' hx hy).PH
  have p2 : (biPair D D' hx hy).easy.diff.Dn (biPair D D' hx hy).PE = (biPair D D' hx hy).easy.cvA.Dn (biPair D D' hx hy).PE
      + (biPair D D' hx hy).easy.cvB.Dn (biPair D D' hx hy).PE
      - 2 * Dxy (biPair D D' hx hy).easy.cvA (biPair D D' hx hy).easy.cvB (biPair D D' hx hy).PE :=
    Dn_sub _ _ (biPair D D' hx hy).easy.bdd_A (biPair D D' hx hy).easy.bdd_B (biPair D D' hx hy).PE
  refine ⟨a1.trans a2.symm, a1.trans (hbal.trans a3.symm), a1.trans (hbal.trans a4.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a1, hbal]; exact (cvx_near hxy h.s2E hs2).trans k1
  · rw [b1]; exact (cvx_near hxy h.dH hd1).trans k1
  · rw [b2]; exact (cvx_near hxy h.dH hd1).trans k1
  · rw [b3]; exact (cvx_near hxy h.dE hd2).trans k1
  · rw [b4]; exact (cvx_near hxy h.dE hd2).trans k1
  · rw [b1, b2, d1] at p1
    have p3 : Dxy (biPair D D' hx hy).hard.cvA (biPair D D' hx hy).hard.cvB (biPair D D' hx hy).PH
        = ((x ^ 2 * D.dH + y ^ 2 * D'.dH) + (x ^ 2 * D.dH + y ^ 2 * D'.dH) - 4 * x ^ 2 * D.dH) / 2 := by linarith
    unfold lossCorr
    rw [p3, b1, b2]
    exact (corr_near hX0 hX1 he2 (cvx_near hxy h.dH hd1) (four_near hx20.le hx21 hX h.dH)).trans k3
  · rw [b3, b4, d2] at p2
    have p3 : Dxy (biPair D D' hx hy).easy.cvA (biPair D D' hx hy).easy.cvB (biPair D D' hx hy).PE
        = ((x ^ 2 * D.dE + y ^ 2 * D'.dE) + (x ^ 2 * D.dE + y ^ 2 * D'.dE) - 4 * x ^ 2 * D.dE) / 2 := by linarith
    unfold lossCorr
    rw [p3, b3, b4]
    exact (corr_near hX0 hX1 he2 (cvx_near hxy h.dE hd2) (four_near hx20.le hx21 hX h.dE)).trans k3
  · rw [d1, g]; exact (four_near hx20.le hx21 hX h.dH).trans k2
  · rw [d2, g]; exact (four_near hx20.le hx21 hX h.dE).trans k2
  · have e1 : (biPair D D' hx hy).hard.diff.Cn (biPair D D' hx hy).PH
        = (biPair D D' hx hy).hard.diff.s2 (biPair D D' hx hy).PH - (biPair D D' hx hy).hard.diff.Dn (biPair D D' hx hy).PH :=
      Cn_eq (biPair D D' hx hy).hard
    rw [e1, c1, d1, scale _ _ hdH]
    exact (ratio_near hc hdH h.dH h.s2H).trans k4
  · have e1 : (biPair D D' hx hy).easy.diff.Cn (biPair D D' hx hy).PE
        = (biPair D D' hx hy).easy.diff.s2 (biPair D D' hx hy).PE - (biPair D D' hx hy).easy.diff.Dn (biPair D D' hx hy).PE :=
      Cn_eq (biPair D D' hx hy).easy
    rw [e1, c2, d2, scale _ _ (by linarith [h.dE_ge])]
    have h5 := ratio_near le_rfl (by linarith [h.dE_ge]) h.dE (s := D.s2E) (c := 0) (by rw [add_zero]; exact h.s2E)
    rw [sub_zero] at h5
    exact h5.trans (by nlinarith)

end
end PubRecord
