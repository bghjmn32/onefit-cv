import PubRecord.OwnAll
import PubRecord.MainOwn
/-! # One theorem for all correlations -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PubRecord
open PriceOfTable CVNet PolyPrice
universe u v

/-- The theorem on public records, for an arbitrary correlation of the losses. The number of
folds `K ≥ 2`, the number of steps `T ≥ 1`, the level `α ∈ (0,1)`, the accuracy `ε > 0` and the
correlation `ϖ < 1` of the losses of the two runs are arbitrary; `c > 0` is any number with `c ≤
cKT K T` and `1 + c ≤ 2/(1-ϖ)`. There is a table of constants `κ` depending on these only such
that the following holds. (1) With `2Kh` additional numbers per run the factor is 1, as in part
(1) of `public_record`, uniformly over any two runs in the class. Moreover, for every `b ≥ 2`
there are two learners (identical training, different scores; full-batch gradient descent with
step size 1) and two populations, all four pairs satisfying `GDHyp κ`, such that: (2) with only
the loss columns and the exact standard error of each run the factor is `√(1+c)`: the four true
variances are equal and agree with the respective within-fold variances (all in `1 ± ε`), the
correlation of the losses is `ϖ ± ε` on both populations, `C/D` of the difference is about `c` on
the hard and about 0 on the easy side, and every measurable confidence set that reads the loss
columns of every step of both runs, both exact standard errors and an independent seed, and
covers `R̄¹ - R̄²` with probability at least `1-α-δ` on the hard population, has expected length
at least `√(1+c)-ε` times the textbook width `D.ref α = 2z_{α/2}√(D_diff/n)` of the difference on
the easy population; (3) each individual error bar is correct and that of the difference is not:
for large sample sizes the textbook interval of each run has coverage within `ε` of `1-α` on both
populations, and so does that of the difference on the easy population, while on the hard one its
coverage is only `P(|N| ≤ z_{α/2}/√(1+c))` up to `ε`; (4) on the same pair the public record
removes the price: coverage at least `1-α-ε` on both sides, variance estimates close to
`(1+c)·2(1-ϖ)` and `2(1-ϖ)`, and expected width at most `1+ε` times the textbook width on the
easy side; (5) the premise of (2) is not empty, and `√(1+c)` is attained on this pair by an
interval that reads only the loss columns. -/
theorem public_record_all (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε ϖ c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε)
    (hc0 : 0 < c) (hcc : c ≤ cKT K T) (hcϖ : 1 + c ≤ 2 / (1 - ϖ)) (hϖ1 : ϖ < 1) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (J : Duel.{u} κ κ) (h : ℕ) (w : ℝ) (all : Bool),
        N ≤ J.b → ReadOK ρ J.b h w → σ ^ 2 ≤ J.diff.s2 J.P →
          |recCover J h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          recWidth J h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(J.diff.s2 J.P / J.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Pair κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S₁.lr t = 1) ∧ (D b hb).Own c ϖ ε ∧
          PubPays.{v} (D b hb) α δ (√(1 + c) - ε)) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b →
          |ownCover (D b hb).i₁H (zq (α / 2)) - (1 - α)| ≤ ε ∧ |ownCover (D b hb).i₂H (zq (α / 2)) - (1 - α)| ≤ ε ∧
          |ownCover (D b hb).i₁E (zq (α / 2)) - (1 - α)| ≤ ε ∧ |ownCover (D b hb).i₂E (zq (α / 2)) - (1 - α)| ≤ ε ∧
          |diffCover (D b hb).easy (zq (α / 2)) - (1 - α)| ≤ ε ∧
          |diffCover (D b hb).hard (zq (α / 2)) - nrm (zq (α / 2) / √(1 + c))| ≤ ε) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          1 - α - ε ≤ recCover (D b hb).hard h w all (zq (α / 2)) ∧
          1 - α - ε ≤ recCover (D b hb).easy h w all (zq (α / 2)) ∧
          recErr (D b hb).hard h w all ((1 + c) * (2 * (1 - ϖ))) ≤ ENNReal.ofReal ε ∧
          recErr (D b hb).easy h w all (2 * (1 - ϖ)) ≤ ENNReal.ofReal ε ∧
          recWidth (D b hb).easy h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + ε) * (D b hb).ref α)) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : PubIn κ.K b κ.T κ.T × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ pubCover (D b hb).hard (Measure.dirac ()) A B ∧
          1 - α ≤ pubCover (D b hb).easy (Measure.dirac ()) A B ∧
          pubWidth (D b hb).easy (Measure.dirac ()) A B ≤ ENNReal.ofReal ((√(1 + c) + ε) * (D b hb).ref α)) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hc := hc0.le
  have hϖ : (c - 1) / (c + 1) ≤ ϖ := by
    rw [le_div_iff₀ (by linarith)] at hcϖ
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨g, hgd⟩ : ∃ g, g = 2 * (1 - ϖ) := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hgd]; linarith
  have hg4 : g ≤ 4 := by
    have h1 : -1 ≤ (c - 1) / (c + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [hgd]; linarith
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
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := public_record_lower_all.{v} K T hK hT hα hα1 hy0 hc0 hcc hϖ hϖ1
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
