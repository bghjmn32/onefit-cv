import PolyPrice.Combine
import PolyPrice.Core
/-! # The main theorem: the price of discarding the training run -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace PolyPrice
open PriceOfTable CVNet
universe u v

lemma cKT_one (K : ℕ) : cKT K 1 = 1 := ite_eq_left rfl

lemma cKT_multi (K : ℕ) {T : ℕ} (hT : 2 ≤ T) : cKT K T = muLim K := ite_eq_right (by omega)

lemma cKT_pos {K : ℕ} (hK : 2 ≤ K) (T : ℕ) : 0 < cKT K T := by
  unfold cKT
  split_ifs with h
  · exact one_pos
  · unfold muLim
    have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
    rcases Nat.lt_or_ge 2 K with h2 | h2
    · have h3 : (2 : ℝ) < K := by exact_mod_cast h2
      have a : 0 < (K : ℝ) - 1 := by linarith
      have c : 0 < (K : ℝ) - 2 := by linarith
      positivity
    · have e : K = 2 := by omega
      subst e; norm_num

theorem one_lt_price {K : ℕ} (hK : 2 ≤ K) (T : ℕ) : 1 < √(1 + cKT K T) := by
  rw [Real.lt_sqrt zero_le_one]; linarith [cKT_pos hK T]

theorem price_five {T : ℕ} (hT : 2 ≤ T) : (1.639 : ℝ) < √(1 + cKT 5 T) := by rw [cKT_multi 5 hT]; exact sqrt_muLim_five

/-- The lower bound of the main theorem, strong form. For every number of folds `K ≥ 2`, number
of steps `T ≥ 1`, level `α ∈ (0,1)` and accuracy `ε > 0` there are a table of constants `κ` and a
margin `δ > 0`, depending on these only, such that for every `b ≥ 2` there are one training rule
(full-batch gradient descent with step size 1 at every step, the same initial value for all
folds, no momentum and no decay, whose gradient is the gradient of the training loss) and two
populations, all inside the class given by `κ`, with the following property. Every measurable
confidence set (not necessarily an interval) that reads all `T+1` loss tables along the training
path, possibly with an independent seed, and covers `R̄` with probability at least `1-α-δ` on the
hard population has expected length at least `√(1+c) - ε` times the textbook width
`2z_{α/2}√(D/n)` on the easy population. -/
theorem headline_path (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b, 2 ≤ b → ∃ D : Duo κ b,
      (∀ t, D.S.lr t = 1) ∧ D.Near (cKT K T) ε ∧ PathPays.{v} D α δ (√(1 + cKT K T) - ε) := by
  obtain ⟨κ, h1, h2, δ, hδ, h⟩ := lower_of.{v} core var_id K T hK hT hα hα1 hε
  refine ⟨κ, h1, h2, δ, hδ, fun b hb => ?_⟩
  obtain ⟨D, d1, d2, d3, -⟩ := h b hb
  exact ⟨D, d1, d2, d3⟩

/-- The loss tables do not separate the two populations, although the correct error bars differ
by the factor `√(1+c)`. As `headline_path`, with one more statement: every measurable event that
reads only the `T+1` loss tables along the training path and an independent seed has
probabilities that differ by at most `ε` between the two populations, while the within-fold
variances are the same number and the true variances are about `1+c` and about 1 (`Duo.Near`). -/
theorem headline_alike (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ b, 2 ≤ b → ∃ D : Duo κ b,
      (∀ t, D.S.lr t = 1) ∧ D.Near (cKT K T) ε ∧ PathPays.{v} D α δ (√(1 + cKT K T) - ε) ∧ PathAlike.{v} D ε :=
  lower_of core var_id K T hK hT hα hα1 hε

theorem headline_lower (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ N : ℕ, ∀ b, N ≤ b → ∃ D : Duo κ b,
      1 / 2 ≤ D.s2H ∧ 1 / 2 ≤ D.s2E ∧ |D.s2E - D.dE| ≤ ε ∧
      ∀ (𝒰 : Type v) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (A B : (Pt κ.K b → ℝ) × 𝒰 → ℝ),
        Measurable A → Measurable B →
        1 - α ≤ (D.hard.law.prod ν).real {q | A (tbl D.hard q.1, q.2) ≤ D.hard.cv.Rbar D.PH q.1 ∧
            D.hard.cv.Rbar D.PH q.1 ≤ B (tbl D.hard q.1, q.2)} →
        ENNReal.ofReal ((√(1 + (if T = 1 then 1 else muLim K)) - ε) * (2 * zq (α / 2) * √(D.dE / ((K : ℝ) * b))))
          ≤ ∫⁻ q, ENNReal.ofReal (B (tbl D.easy q.1, q.2) - A (tbl D.easy q.1, q.2)) ∂D.easy.law.prod ν := by
  obtain ⟨κ, hκK, hκT, δ, hδ, h⟩ := headline_path.{v} K T hK hT hα hα1 hε
  refine ⟨κ, hκK, hκT, 2, fun b hb => ?_⟩
  obtain ⟨D, -, near, hD⟩ := h b hb
  refine ⟨D, le_trans (by norm_num) near.s2H_ge, le_trans (by norm_num) near.s2E_ge, near.s2E_dE, fun 𝒰 _ ν _ A B hA hB hc => ?_⟩
  have e : D.easy.n = (K : ℝ) * b := by unfold Inst.n; rw [hκK]
  have key := hD.table.interval 𝒰 ν hA hB (le_trans (by linarith) hc)
  rw [e] at key
  exact key

/-- The lower bound of the main theorem in terms of lower limits. For a sequence of hard pairs `D
i` (fold size `b = i + 2`, one table of constants, step size 1) and an arbitrary sequence of
measurable confidence sets that read all loss tables: if the lower limit of the coverage on the
hard side is at least `1-α`, then the lower limit of the ratio of expected length to textbook
width on the easy side is at least `√(1+c) - ε`. -/
theorem headline_liminf (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧ ∃ D : ∀ i : ℕ, Duo κ (i + 2),
      (∀ i, (∀ t, (D i).S.lr t = 1) ∧ (D i).Near (cKT K T) ε) ∧
      ∀ (𝒰 : ℕ → Type v) [∀ i, MeasurableSpace (𝒰 i)] (ν : ∀ i, Measure (𝒰 i)) [∀ i, IsProbabilityMeasure (ν i)]
        (C : ∀ i, Set (((Fin (κ.T + 1) → Pt κ.K (i + 2) → ℝ) × 𝒰 i) × ℝ)), (∀ i, MeasurableSet (C i)) →
        1 - α ≤ liminf (fun i => setCover (D i).hard (ν i) (C i)) atTop →
          ENNReal.ofReal (√(1 + cKT K T) - ε) ≤ liminf (fun i => setSize (D i).easy (ν i) (C i)
            / ENNReal.ofReal (2 * zq (α / 2) * √((D i).dE / (D i).easy.n))) atTop :=
  lower_liminf_of core var_id K T hK hT hα hα1 hε

/-- The main theorem. For every number of folds `K ≥ 2`, number of steps `T ≥ 1`, level `α ∈
(0,1)` and accuracy `ε > 0`, with `c = cKT K T`, there is a table of constants `κ` depending on
these only such that the following four statements hold for one and the same class (gradient
training that satisfies `GDHyp κ`, for all sample sizes, dimensions and laws). (1) Keeping the
training run, without retraining, uniformly on the class: for all instances with true variance at
least `σ²` and all large enough sample sizes (depending on `κ, σ, ρ, η` only), the coverage of
the interval `R̂ ± z_{α/2}√(V̂/n)` is within `η` of `1-α`, and its expected width is at most
`(1+η)·2z_{α/2}√(s²/n)`. (2) Keeping only the loss tables costs the factor `√(1+c)`: for every `b
≥ 2` there are two instances `D b` in the class (one training rule with step size 1, two
populations) such that every measurable confidence set that reads all loss tables along the
training path, possibly with an independent seed, and has coverage at least `1-α-δ` on the hard
population has expected length at least `√(1+c) - ε` times the textbook width on the easy
population. (3) On these two instances, reading the training run costs the factor 1: for large
sample sizes the interval has coverage at least `1-α-ε` on both populations; `V̂` is close to
`1+c` on the hard and to the within-fold variance `D` on the easy population, with mean absolute
error at most `ε`; and the expected width on the easy population is at most `1+ε` times the
textbook width. (4) Statement (2) is not vacuous and its factor cannot be larger: for large
sample sizes there is an interval that reads only the loss table, has coverage at least `1-α` on
both populations and expected width at most `√(1+c) + ε` times the textbook width on the easy
population. -/
theorem headline (K T : ℕ) (hK : 2 ≤ K) (hT : 1 ≤ T) {α ε : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ κ : Const, κ.K = K ∧ κ.T = T ∧
      (∀ σ : ℝ, 0 < σ → ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (I : Inst.{u} κ) (h : ℕ) (w : ℝ) (all : Bool),
        N ≤ I.b → ReadOK ρ I.b h w → σ ^ 2 ≤ I.cv.s2 I.P →
          |readCover I h w all (zq (α / 2)) - (1 - α)| ≤ η ∧
          readWidth I h w all (zq (α / 2)) ≤ ENNReal.ofReal ((1 + η) * (2 * zq (α / 2) * √(I.cv.s2 I.P / I.n)))) ∧
      ∃ (δ : ℝ) (D : ∀ b, 2 ≤ b → Duo κ b), 0 < δ ∧
        (∀ b (hb : 2 ≤ b), (∀ t, (D b hb).S.lr t = 1) ∧ (D b hb).Near (cKT K T) ε ∧
          PathPays.{v} (D b hb) α δ (√(1 + cKT K T) - ε)) ∧
        (∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ b (hb : 2 ≤ b) (h : ℕ) (w : ℝ) (all : Bool), N ≤ b → ReadOK ρ b h w →
          1 - α - ε ≤ readCover (D b hb).hard h w all (zq (α / 2)) ∧
          1 - α - ε ≤ readCover (D b hb).easy h w all (zq (α / 2)) ∧
          readErr (D b hb).hard h w all (1 + cKT K T) ≤ ENNReal.ofReal ε ∧
          readErr (D b hb).easy h w all (D b hb).dE ≤ ENNReal.ofReal ε ∧
          readWidth (D b hb).easy h w all (zq (α / 2))
            ≤ ENNReal.ofReal ((1 + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) ∧
        (∃ N : ℕ, ∀ b (hb : 2 ≤ b), N ≤ b → ∃ A B : (Pt κ.K b → ℝ) × Unit → ℝ, Measurable A ∧ Measurable B ∧
          1 - α ≤ tableCover (D b hb).hard (Measure.dirac ()) A B ∧
          1 - α ≤ tableCover (D b hb).easy (Measure.dirac ()) A B ∧
          tableWidth (D b hb).easy (Measure.dirac ()) A B
            ≤ ENNReal.ofReal ((√(1 + cKT K T) + ε) * (2 * zq (α / 2) * √((D b hb).dE / (D b hb).easy.n)))) :=
  headline_of core var_id K T hK hT hα hα1 hε

end PolyPrice
