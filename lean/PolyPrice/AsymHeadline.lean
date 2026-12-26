import PolyPrice.AsymPrice
/-! # One table of constants: factor 1 with the training run, `√K` with the loss table only -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice
open CVNet
open PriceOfTable (zq zq_pos_iff)
universe u v

/-- The main theorem for training whose order is fixed by index. The number of folds `K ≥ 3`, the
number of steps `T ≥ K-1`, the level `α ∈ (0,1)`, the accuracy `ε > 0` and the slack `γ > 0` of
the sample weights are arbitrary. There is a table of constants `κ` depending on these only such
that the following four statements hold for one and the same class (gradient training that
satisfies `GDHyp κ`, for all sample sizes, dimensions, laws and orders of training). (1) Keeping
the training run, without retraining, uniformly on the class: for all instances with true
variance at least `σ²` and all large enough sample sizes, the coverage of `R̂ ± z_{α/2}√(V̂/n)`
is within `η` of `1-α`, and its expected width lies between `1-η` and `1+η` times the true width
`2z_{α/2}√(s²/n)`. (2) Keeping only the loss tables costs the factor `√K`: for every `b ≥ 2`
there are two instances `D b` in the class (one training rule whose batches are fixed by index,
with step size 1, and two populations) such that every measurable confidence set that reads all
loss tables along the training path, possibly with an independent seed, and has coverage at least
`1-α-δ` on the hard population has expected length at least `√K - ε` times the textbook width on
the easy population. (3) On these two instances, reading the training run costs the factor 1:
coverage at least `1-α-ε` on both populations, `V̂` close to `K` on the hard and to the
within-fold variance `D` on the easy population with mean absolute error at most `ε`, and
expected width at most `1+ε` times the textbook width on the easy population. (4) Statement (2)
is not vacuous and its factor cannot be larger: there is an interval that reads only the loss
table, has coverage at least `1-α` on both populations and expected width at most `√K + ε` times
the textbook width on the easy population. -/
theorem asym_headline (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {α ε γ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool),
        N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
          |readCover I h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          ENNReal.ofReal ((1 - η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n))) ≤ readWidth I h w all (zq (α / 2)) ∧
          readWidth I h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → BatchDuo γ κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near ((K : ℝ) - 1) ε ∧
          BatchDuo.PathPays.{v} (D b hb) α δ (√(K : ℝ) - ε)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          1 - α - ε ≤ readCover (D b hb).hard h w all (zq (α / 2)) ∧
          1 - α - ε ≤ readCover (D b hb).easy h w all (zq (α / 2)) ∧
          readErr (D b hb).hard h w all K ≤ ENNReal.ofReal ε ∧
          readErr (D b hb).easy h w all (D b hb).dE ≤ ENNReal.ofReal ε ∧
          readWidth (D b hb).easy h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : (Pt κ.K b → ℝ) × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ tableCover (D b hb).hard (Measure.dirac ()) A B ∧
          1 - α ≤ tableCover (D b hb).easy (Measure.dirac ()) A B ∧
          tableWidth (D b hb).easy (Measure.dirac ()) A B
            ≤ ENNReal.ofReal ((√(K : ℝ) + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hc : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
  have h1c : 1 + ((K : ℝ) - 1) = K := by ring
  obtain ⟨x, hx, h2x, hx1, hx2⟩ := exists_small hc hε
  rw [h1c] at hx2
  have hxε : x ≤ ε := by linarith
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := asym_lower.{v} K T hK hT hα hα1 hx hγ
  choose D hD using h
  refine ⟨κ, hκK, hκT, fun σ hσ ρ hρ η hη => ?_, δ, D, hδ, fun b hb => ?_, fun ρ hρ => ?_, ?_⟩
  · exact read_ratio.{u} κ hα hα1 hσ hρ hη
  · exact ⟨(hD b hb).1, (hD b hb).2.1.mono hxε, (hD b hb).2.2.mono hz.le (by linarith)⟩
  · obtain ⟨N₁, h1⟩ := read_cover.{0} κ hα hα1 one_pos hρ hε
    obtain ⟨N₂, h2⟩ := read_width.{0} κ hz one_pos hρ hx
    obtain ⟨N₃, h3⟩ := read_err.{0} κ hρ hx
    refine ⟨max N₁ (max N₂ N₃), fun b hb h w all hN hr => ?_⟩
    have near := (hD b hb).2.1
    have hN₂ : N₂ ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN₃ : N₃ ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have sH : (1 : ℝ) ^ 2 ≤ (D b hb).hard.cv.s2 (D b hb).hard.P := by rw [one_pow]; exact near.s2H_ge
    have sE : (1 : ℝ) ^ 2 ≤ (D b hb).easy.cv.s2 (D b hb).easy.P := by rw [one_pow]; exact near.s2E_ge
    have c1 := (abs_le.1 (h1 (D b hb).hard h w all ((le_max_left _ _).trans hN) hr sH)).1
    have c2 := (abs_le.1 (h1 (D b hb).easy h w all ((le_max_left _ _).trans hN) hr sE)).1
    have nH : |(D b hb).s2H - K| ≤ x := by have := near.s2H; rwa [h1c] at this
    refine ⟨by linarith, by linarith, (h3 (D b hb).hard h w all hN₃ hr _ nH).trans (ENNReal.ofReal_le_ofReal h2x),
      (h3 (D b hb).easy h w all hN₃ hr _ near.s2E_dE).trans (ENNReal.ofReal_le_ofReal h2x),
      (h2 (D b hb).easy h w all hN₂ hr sE).trans ?_⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hn := (D b hb).easy.n_pos
    have hd : 0 < (D b hb).dE := lt_of_lt_of_le one_pos near.dE_ge
    have h3 : √((D b hb).s2E) ≤ √((D b hb).dE) * (1 + x) := by
      refine (sqrt_near hd (D b hb).s2E).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      have h4 : |(D b hb).s2E - (D b hb).dE| / (2 * (D b hb).dE) ≤ x := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [near.s2E_dE, near.dE_ge]
      linarith
    have h5 : √((D b hb).s2E / (D b hb).easy.n) ≤ (1 + x) * √((D b hb).dE / (D b hb).easy.n) := by
      rw [Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le, ← mul_div_assoc, mul_comm (1 + x)]
      exact div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _)
    show (1 + x) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n)) ≤ _
    calc (1 + x) * (2 * zq (α / 2) * √((D b hb).s2E / (D b hb).easy.n))
        ≤ (1 + x) * (2 * zq (α / 2) * ((1 + x) * √((D b hb).dE / (D b hb).easy.n))) := by gcongr
      _ = ((1 + x) * (1 + x)) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hx1 (by positivity)
  · obtain ⟨N, h1⟩ := fixed_cover.{0, 0} κ hα hα1 one_pos hx
    refine ⟨N, fun b hb hN => ?_⟩
    have near := (hD b hb).2.1
    have sH : (1 : ℝ) ^ 2 ≤ (D b hb).hard.cv.s2 (D b hb).hard.P := by rw [one_pow]; exact near.s2H_ge
    have sE : (1 : ℝ) ^ 2 ≤ (D b hb).easy.cv.s2 (D b hb).easy.P := by rw [one_pow]; exact near.s2E_ge
    have nH : |(D b hb).s2H - K| ≤ x := by have := near.s2H; rwa [h1c] at this
    obtain ⟨V, hV⟩ : ∃ V, V = max (D b hb).s2H (D b hb).s2E := ⟨_, rfl⟩
    have v1 : (D b hb).s2H ≤ V := hV ▸ le_max_left _ _
    have v2 : (D b hb).s2E ≤ V := hV ▸ le_max_right _ _
    have v3 : V ≤ (K : ℝ) + x := by
      rw [hV]; exact max_le (by linarith [(abs_le.1 nH).2]) (by linarith [(abs_le.1 near.s2E).2])
    have hn := (D b hb).easy.n_pos
    refine ⟨_, _, measurable_fixLo _, measurable_fixHi _, h1 (D b hb).hard hN sH V v1 Unit (Measure.dirac ()),
      h1 (D b hb).easy hN sE V v2 Unit (Measure.dirac ()), ?_⟩
    refine (tableWidth_fix (D b hb).easy (Measure.dirac ()) _).le.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := hx2 V (D b hb).dE v3 (by linarith [(abs_le.1 near.dE).1])
    have en : (D b hb).hard.n = (D b hb).easy.n := rfl
    rw [en, Real.sqrt_div' _ hn.le, Real.sqrt_div' _ hn.le]
    have h3 : 0 ≤ 2 * zq (α / 2) / √((D b hb).easy.n) := by positivity
    calc 2 * ((1 + x) * (zq (α / 2) * (√V / √((D b hb).easy.n)))) = 2 * zq (α / 2) / √((D b hb).easy.n) * ((1 + x) * √V) := by ring
      _ ≤ 2 * zq (α / 2) / √((D b hb).easy.n) * ((√(K : ℝ) + ε) * √((D b hb).dE)) := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring

theorem asym_liminf (K T : ℕ) (hK : 3 ≤ K) (hT : K - 1 ≤ T) {α ε γ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ D : ∀ i : ℕ, BatchDuo γ κ (i + 2),
      (∀ i, (∀ t, (D i).S.lr t = 1) ∧ (D i).Near ((K : ℝ) - 1) ε) ∧
      ∀ (𝒰 : ℕ → Type v) [∀ i, MeasurableSpace (𝒰 i)] (ν : ∀ i, Measure (𝒰 i)) [∀ i, IsProbabilityMeasure (ν i)]
        (C : ∀ i, Set (((Fin (κ.T + 1) → Pt κ.K (i + 2) → ℝ) × 𝒰 i) × ℝ)), (∀ i, MeasurableSet (C i)) →
        1 - α ≤ liminf (fun i => setCover (D i).hard (ν i) (C i)) atTop →
          ENNReal.ofReal (√(K : ℝ) - ε) ≤ liminf (fun i => setSize (D i).easy (ν i) (C i)
            / ENNReal.ofReal (2 * zq (α / 2) * √((D i).dE / (D i).easy.n))) atTop := by
  have hz : 0 < zq (α / 2) := zq_pos_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := asym_lower.{v} K T hK hT hα hα1 hε hγ
  choose D hD using fun i : ℕ => h (i + 2) (by omega)
  refine ⟨κ, hκK, hκT, D, fun i => ⟨(hD i).1, (hD i).2.1⟩, fun 𝒰 _ ν _ C hC hc => ?_⟩
  have hbd : IsBoundedUnder (· ≥ ·) atTop fun i => setCover (D i).hard (ν i) (C i) :=
    isBoundedUnder_of ⟨0, fun i => measureReal_nonneg⟩
  have h1 : ∀ᶠ i in atTop, 1 - α - δ < setCover (D i).hard (ν i) (C i) :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le (by linarith) hc) hbd
  refine le_liminf_of_le (by isBoundedDefault) (h1.mono fun i hi => ?_)
  have hd : 0 < (D i).dE := lt_of_lt_of_le one_pos (hD i).2.1.dE_ge
  have hn := (D i).easy.n_pos
  have hw : 0 < 2 * zq (α / 2) * √((D i).dE / (D i).easy.n) := by positivity
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hw).ne') (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul' hw.le]
  exact (hD i).2.2 (𝒰 i) (ν i) (C i) (hC i) hi.le

end PolyPrice
