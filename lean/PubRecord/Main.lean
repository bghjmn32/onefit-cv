import PubRecord.Part1
import PubRecord.Wit
import PubRecord.Read
/-! # The theorem on public records -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

/-- Textbook width `2 z_{α/2} √(D_diff/n)` of the difference of the two runs on the easy
population. -/
noncomputable def Pair.ref {κ : Const} {b : ℕ} (D : Pair κ b) (α : ℝ) : ℝ := 2 * zq (α / 2) * √(D.easy.diff.Dn D.PE / D.easy.n)

section
variable {κ : Const} {b : ℕ} {D : Pair κ b} {c x : ℝ}

lemma Pair.Near.s2H (h : D.Near c x) (hx0 : 0 ≤ x) (hx : x ≤ 1) (hc : 0 ≤ c) :
    |D.hard.diff.s2 D.PH - 2 * (1 + c)| ≤ x * (4 + c) := by
  have e : D.hard.diff.Cn D.PH = D.hard.diff.s2 D.PH - D.hard.diff.Dn D.PH := Cn_eq D.hard
  have hd := abs_le.1 h.dH
  have hd0 : 0 < D.hard.diff.Dn D.PH := by linarith
  have hr := abs_le.1 h.cH
  have e2 : D.hard.diff.s2 D.PH = D.hard.diff.Dn D.PH * (1 + D.hard.diff.Cn D.PH / D.hard.diff.Dn D.PH) := by
    rw [e]; field_simp; ring
  rw [e2, abs_le]
  constructor <;> nlinarith [mul_nonneg hx0 hc, mul_nonneg hx0 hx0]

lemma Pair.Near.s2E (h : D.Near c x) (hx0 : 0 ≤ x) (hx : x ≤ 1) : |D.easy.diff.s2 D.PE - D.easy.diff.Dn D.PE| ≤ 3 * x := by
  have e : D.easy.diff.Cn D.PE = D.easy.diff.s2 D.PE - D.easy.diff.Dn D.PE := Cn_eq D.easy
  have hd := abs_le.1 h.dE
  have hd0 : 0 < D.easy.diff.Dn D.PE := by linarith
  have hr := h.cE
  rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0] at hr
  nlinarith
end

/-- The theorem on public records. For every number of folds `K ≥ 2`, number of steps `T ≥ 1`,
level `α ∈ (0,1)` and accuracy `ε > 0`, with `c = cKT K T` (`c = 1` for one step, `c = μ_K =
(K-1)((K-2)/(K-1))^{K-2}` for two or more), there is a table of constants `κ` depending on these
only such that the following holds. (1) With `2Kh` additional numbers per run the factor is 1:
for any two runs in the class (same data and same folds; network, schedule, momentum, decay,
batches, initial values and scores may differ) whose difference has true variance at least `σ²`,
the interval that reads only the two public records covers `R̄¹ - R̄²` with probability tending
to `1-α` uniformly, and its expected width is at most `1+η` times the width given by the true
standard error of the difference. (2) With only the loss columns and the exact standard error of
each run the factor is `√(1+c)`: for every `b ≥ 2` there are two learners (which differ in the
score only; full-batch gradient descent with step size 1) and two populations such that all four
true variances are equal, `C/D` of the difference is about `c` on the hard and about 0 on the
easy side, and every measurable confidence set that reads the loss columns of every step of both
runs, both exact standard errors and an independent seed, and has coverage at least `1-α-δ` on
the hard population, has expected length at least `√(1+c)-ε` times the textbook width `D.ref α =
2z_{α/2}√(D_diff/n)` of the difference on the easy population. (3) On the same hard pair the
public record removes the price: coverage at least `1-α-ε` on both sides, variance estimates
close to `2(1+c)` and `2`, and expected width at most `1+ε` times the textbook width on the easy
side. (4) The premise of (2) is not empty, and `√(1+c)` is attained on this pair by an interval
that reads only the loss columns. -/
theorem public_record (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (J : Duel.{u} κ κ) (h : ℕ) (w : ℝ) (all : Bool),
        N ≤ J.b → ReadOK ρ J.b h w → σ ^ 2 ≤ J.diff.s2 J.P →
          |recCover J h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          recWidth J h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(J.diff.s2 J.P / J.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Pair κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S₁.lr t = 1) ∧ (D b hb).Near (cKT K T) ε ∧
          PubPays.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          1 - α - ε ≤ recCover (D b hb).hard h w all (zq (α / 2)) ∧
          1 - α - ε ≤ recCover (D b hb).easy h w all (zq (α / 2)) ∧
          recErr (D b hb).hard h w all (2 * (1 + cKT K T)) ≤ ENNReal.ofReal ε ∧
          recErr (D b hb).easy h w all 2 ≤ ENNReal.ofReal ε ∧
          recWidth (D b hb).easy h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + ε) * (D b hb).ref α)) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : PubIn κ.K b κ.T κ.T × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ pubCover (D b hb).hard (Measure.dirac ()) A B ∧
          1 - α ≤ pubCover (D b hb).easy (Measure.dirac ()) A B ∧
          pubWidth (D b hb).easy (Measure.dirac ()) A B ≤ ENNReal.ofReal ((√(1 + cKT K T) + ε) * (D b hb).ref α)) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hc := cKT_nonneg hK T
  obtain ⟨c, hcd⟩ : ∃ c, c = cKT K T := ⟨_, rfl⟩
  rw [← hcd] at hc ⊢
  obtain ⟨x, hx, h2x, hx1, hx2⟩ := exists_small hc (lt_min hε one_pos)
  have h2xε : 2 * x ≤ ε := h2x.trans (min_le_left _ _)
  have h2x1 : 2 * x ≤ 1 := h2x.trans (min_le_right _ _)
  obtain ⟨y, hy⟩ : ∃ y, y = x / (4 + c) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyx : y * (4 + c) = x := by rw [hy]; field_simp
  have hy4 : 4 * y ≤ x := by nlinarith [mul_nonneg hy0.le hc]
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := public_record_lower.{v} K T hK hT hα hα1 hy0
  rw [← hcd] at h
  choose D hD using h
  have sH : ∀ b hb, |(D b hb).hard.diff.s2 (D b hb).PH - 2 * (1 + c)| ≤ x := fun b hb => by
    rw [← hyx]; exact (hD b hb).2.1.s2H hy0.le (by linarith) hc
  have sE : ∀ b hb, |(D b hb).easy.diff.s2 (D b hb).PE - (D b hb).easy.diff.Dn (D b hb).PE| ≤ 3 * y := fun b hb =>
    (hD b hb).2.1.s2E hy0.le (by linarith)
  have dE : ∀ b hb, |(D b hb).easy.diff.Dn (D b hb).PE - 2| ≤ y := fun b hb => (hD b hb).2.1.dE
  have sE2 : ∀ b hb, |(D b hb).easy.diff.s2 (D b hb).PE - 2| ≤ x := fun b hb => by
    have h1 := abs_le.1 (sE b hb)
    have h2 := abs_le.1 (dE b hb)
    rw [abs_le]; constructor <;> linarith
  have oneH : ∀ b hb, (1 : ℝ) ^ 2 ≤ (D b hb).hard.diff.s2 (D b hb).hard.P := fun b hb => by
    have h1 := (abs_le.1 (sH b hb)).1
    show (1 : ℝ) ^ 2 ≤ (D b hb).hard.diff.s2 (D b hb).PH
    linarith
  have oneE : ∀ b hb, (1 : ℝ) ^ 2 ≤ (D b hb).easy.diff.s2 (D b hb).easy.P := fun b hb => by
    have h1 := (abs_le.1 (sE2 b hb)).1
    show (1 : ℝ) ^ 2 ≤ (D b hb).easy.diff.s2 (D b hb).PE
    linarith
  refine ⟨κ, hκK, hκT, (record_reading.{u} κ κ).2 α hα hα1, δ, D, hδ, fun b hb => ?_, fun ρ hρ => ?_, ?_⟩
  · refine ⟨(hD b hb).1, (hD b hb).2.1.mono (by linarith), (hD b hb).2.2.mono hz.le (by linarith)⟩
  · obtain ⟨N₁, h1⟩ := (record_reading.{0} κ κ).2 α hα hα1 1 one_pos ρ hρ x hx
    obtain ⟨N₂, h2⟩ := record_err.{0} κ κ hρ hx
    refine ⟨max N₁ N₂, fun b hb h w all hN hr => ?_⟩
    have hN₁ : N₁ ≤ b := (le_max_left _ _).trans hN
    have hN₂ : N₂ ≤ b := (le_max_right _ _).trans hN
    obtain ⟨a1, -⟩ := h1 (D b hb).hard h w all hN₁ hr (oneH b hb)
    obtain ⟨a2, a3⟩ := h1 (D b hb).easy h w all hN₁ hr (oneE b hb)
    refine ⟨by linarith [(abs_le.1 a1).1], by linarith [(abs_le.1 a2).1],
      (h2 (D b hb).hard h w all hN₂ hr _ (sH b hb)).trans (ENNReal.ofReal_le_ofReal h2xε),
      (h2 (D b hb).easy h w all hN₂ hr _ (sE2 b hb)).trans (ENNReal.ofReal_le_ofReal h2xε),
      a3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hn : 0 < (D b hb).easy.n := (D b hb).easy.n_pos
    obtain ⟨d, hdd⟩ : ∃ d, d = (D b hb).easy.diff.Dn (D b hb).PE := ⟨_, rfl⟩
    obtain ⟨s, hsd⟩ : ∃ s, s = (D b hb).easy.diff.s2 (D b hb).PE := ⟨_, rfl⟩
    have e1 := sE b hb
    have e2 := abs_le.1 (dE b hb)
    rw [← hdd] at e1 e2; rw [← hsd] at e1
    have hd : 0 < d := by linarith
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
  · obtain ⟨N, h1⟩ := pub_fixed.{0, 0} κ κ hα hα1 one_pos hx
    refine ⟨N, fun b hb hN => ?_⟩
    obtain ⟨V, hV⟩ : ∃ V, V = max ((D b hb).hard.diff.s2 (D b hb).PH) ((D b hb).easy.diff.s2 (D b hb).PE) := ⟨_, rfl⟩
    have v1 : (D b hb).hard.diff.s2 (D b hb).PH ≤ V := hV ▸ le_max_left _ _
    have v2 : (D b hb).easy.diff.s2 (D b hb).PE ≤ V := hV ▸ le_max_right _ _
    have v3 : V ≤ 2 * (1 + c + x) := by
      rw [hV]
      exact max_le (by linarith [(abs_le.1 (sH b hb)).2]) (by linarith [(abs_le.1 (sE2 b hb)).2])
    have hn : 0 < (D b hb).easy.n := (D b hb).easy.n_pos
    refine ⟨_, _, measurable_pubLo _, measurable_pubHi _, h1 (D b hb).hard hN (oneH b hb) V v1 Unit (Measure.dirac ()),
      h1 (D b hb).easy hN (oneE b hb) V v2 Unit (Measure.dirac ()), ?_⟩
    refine (pubWidth_fix (D b hb).easy (Measure.dirac ()) _).le.trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨d, hdd⟩ : ∃ d, d = (D b hb).easy.diff.Dn (D b hb).PE := ⟨_, rfl⟩
    have e2 := abs_le.1 (dE b hb)
    rw [← hdd] at e2
    have h2 := hx2 (V / 2) (d / 2) (by linarith) (by linarith)
    have en : (D b hb).hard.n = (D b hb).easy.n := rfl
    have h4 : (1 + x) * √V ≤ (√(1 + c) + min ε 1) * √d := by
      have h5 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg 2)
      have e5 : √(V / 2) * √2 = √V := by rw [← Real.sqrt_mul' _ (by norm_num)]; congr 1; ring
      have e6 : √(d / 2) * √2 = √d := by rw [← Real.sqrt_mul' _ (by norm_num)]; congr 1; ring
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
