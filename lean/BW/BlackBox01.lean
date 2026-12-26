import BW.LiftLow
import BW.MeasClf
import ZO.Price01
/-! # The black-box setting for the misclassification loss: statement -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace PriceOfTable.BW
open PriceOfTable.ZO PriceOfTable.BB

set_option linter.unusedSectionVars false

/-- A black-box classification problem: a deterministic rule that is insensitive to the order of
the training points, together with a labelled population. -/
structure BProb (X : Type) [MeasurableSpace X] where
  rule : Clf X
  law : Measure (X × Bool)

section defs
variable {X : Type} [MeasurableSpace X]

noncomputable def BProb.D (K b : ℕ) (q : BProb X) : ℝ := Dn K b (err01 q.rule) q.law
noncomputable def BProb.C (K b : ℕ) (q : BProb X) : ℝ := Cn K b (err01 q.rule) q.law

/-- Coverage on the problem `q` of the interval centred at the cross-validation estimate with
half-width `w`. -/
noncomputable def BProb.cov (K b : ℕ) (q : BProb X) (w : ℝ) : ℝ :=
  (sampleLaw K b q.law).real {d | |Rhat (lossTable (err01 q.rule) d) - Rbar (err01 q.rule) q.law d| ≤ w}

/-- The conclusions in one place: input space `X`, easy family `E`, hard family `H`; `K` folds of
`b` points, level `1-α`, error `η`. -/
structure BlackBoxPrice (K b : ℕ) (α η : ℝ) (X : Type) [MeasurableSpace X] (E H : Set (BProb X)) : Prop where
  /-- both families are nonempty, and the populations of the members are probability laws -/
  easy_ne : E.Nonempty
  hard_ne : H.Nonempty
  prob : ∀ q ∈ E ∪ H, IsProbabilityMeasure q.law
  /-- `D` is positive for every member, and any two values differ by a relative error of at most
  `η` -/
  D_pos : ∀ q ∈ E ∪ H, 0 < q.D K b
  D_near : ∀ q ∈ E ∪ H, ∀ q' ∈ E ∪ H, |q.D K b - q'.D K b| ≤ η * q'.D K b
  /-- `C ≈ 0` for easy members and `C ≈ μ_{K,b}·D` for hard ones -/
  C_easy : ∀ q ∈ E, |q.C K b| ≤ η * q.D K b
  C_hard : ∀ q ∈ H, |q.C K b - mu K b * q.D K b| ≤ η * q.D K b
  /-- the lower bound: every measurable interval computed from all public material (the data, the
  values of the `K` fold models and of the final model on the whole input space, an independent
  seed) that has coverage at least `1-α` on every hard member has, on some easy member, expected
  width at least `(√(1+μ_{K,b})-η)·2z_{α/2}√(D/n)` -/
  lower : ∀ (𝒰 : Type) [MeasurableSpace 𝒰] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (lo hi : ObsSpace K b X Bool Bool × 𝒰 → ℝ), Measurable lo → Measurable hi →
    (∀ q ∈ H, ENNReal.ofReal (1 - α) ≤ bbCover q.rule ev01 q.law ν {x | lo x.1 ≤ x.2 ∧ x.2 ≤ hi x.1}) →
    ∃ q ∈ E, ENNReal.ofReal ((√(1 + mu K b) - η) * (2 * zq (α / 2) * √(q.D K b / (K * b))))
      ≤ bbWidth q.rule q.law ν {x | lo x.1 ≤ x.2 ∧ x.2 ≤ hi x.1}
  /-- the textbook width suffices on every easy member -/
  easy_ok : ∀ q ∈ E, 1 - α ≤ q.cov K b ((1 + η) * (zq (α / 2) * √(q.D K b / (K * b))))
  /-- widening by the factor `√(1+μ_{K,b})+η` suffices on every hard member, so the premise of
  the lower bound is not empty -/
  hard_ok : ∀ q ∈ H, 1 - α ≤ q.cov K b ((√(1 + mu K b) + η) * (zq (α / 2) * √(q.D K b / (K * b))))

end defs

section num
variable {s S η ζ : ℝ}

lemma num_ok (z0 : 0 < ζ) (h4 : ζ ≤ 1 / 4) (hs : s ≤ S) (H1 : ζ * (3 * S + 2 * η + 2) ≤ η / 2) :
    (s + ζ) * (1 + ζ) + η / 2 ≤ (s + η) * (1 - 2 * ζ) := by
  have a : ζ * (3 * s + 2 * η + 1 + ζ) ≤ ζ * (3 * S + 2 * η + 2) := mul_le_mul_of_nonneg_left (by linarith) z0.le
  nlinarith

lemma num_low (z0 : 0 < ζ) (h4 : ζ ≤ 1 / 4) (hs1 : 1 ≤ s) (hs : s ≤ S) (hη : 0 < η) (H1 : ζ * (3 * S + 2 * η + 2) ≤ η / 2) :
    max 0 (2 * (s - η) * (1 + ζ)) + min η 1 ≤ 2 * ((s - ζ) * (1 - ζ)) := by
  rcases le_total (2 * (s - η) * (1 + ζ)) 0 with h | h
  · rw [max_eq_left h]
    have : min η 1 ≤ 1 := min_le_right _ _
    nlinarith
  · rw [max_eq_right h]
    have : min η 1 ≤ η := min_le_left _ _
    have a : ζ * (2 * s + 1) ≤ ζ * (3 * S + 2 * η + 2) := mul_le_mul_of_nonneg_left (by linarith) z0.le
    nlinarith [mul_pos z0 hη, sq_nonneg ζ]

lemma num_sqrt {D D0 n g : ℝ} (z0 : 0 < ζ) (h4 : ζ ≤ 1 / 4) (D00 : 0 < D0) (n0 : 0 < n) (hg : g = √(D0 / n))
    (h1 : (1 - 2 * ζ) * D0 ≤ D) (h2 : D ≤ (1 + 2 * ζ) * D0) : (1 - 2 * ζ) * g ≤ √(D / n) ∧ √(D / n) ≤ (1 + ζ) * g := by
  have q0 : 0 < D0 / n := by positivity
  have gg : g ^ 2 = D0 / n := by rw [hg]; exact Real.sq_sqrt q0.le
  have g0 : 0 < g := by rw [hg]; exact Real.sqrt_pos.2 q0
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, gg]
    have a1 : (1 - 2 * ζ) ^ 2 ≤ 1 - 2 * ζ := by nlinarith
    calc (1 - 2 * ζ) ^ 2 * (D0 / n) ≤ (1 - 2 * ζ) * (D0 / n) := mul_le_mul_of_nonneg_right a1 q0.le
      _ = (1 - 2 * ζ) * D0 / n := by ring
      _ ≤ D / n := div_le_div_of_nonneg_right h1 n0.le
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, gg]
    calc D / n ≤ (1 + 2 * ζ) * D0 / n := div_le_div_of_nonneg_right h2 n0.le
      _ = (1 + 2 * ζ) * (D0 / n) := by ring
      _ ≤ (1 + ζ) ^ 2 * (D0 / n) := mul_le_mul_of_nonneg_right (by nlinarith) q0.le

end num

lemma exists_MH (K b : ℕ) {t κ ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ (M H : ℕ) (_ : NeZero M) (_ : NeZero H), badB K b M κ ≤ ρ ∧ 4 * K ^ 3 * b / M / t ^ 2 ≤ ρ ∧
      ((K * b : ℕ) : ℝ) ^ 2 / M ≤ ρ ∧ epsH K M H ≤ ρ := by
  have i : ∀ c : ℝ, Tendsto (fun M : ℕ => c / (M : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have e1 := (badB_tendsto K b κ).eventually (ge_mem_nhds ρ0)
  have e2 : ∀ᶠ M : ℕ in atTop, 4 * (K : ℝ) ^ 3 * b / M / t ^ 2 ≤ ρ := by
    have := (i (4 * (K : ℝ) ^ 3 * b)).div_const (t ^ 2)
    rw [zero_div] at this
    exact this.eventually (ge_mem_nhds ρ0)
  have e3 := (i (((K * b : ℕ) : ℝ) ^ 2)).eventually (ge_mem_nhds ρ0)
  obtain ⟨M, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and (eventually_gt_atTop 0)))).exists
  have e4 : Tendsto (fun H : ℕ => epsH K M H) atTop (𝓝 0) := by
    have a := (Real.continuous_sqrt.tendsto 0).comp (i (2 ^ (K + 1)))
    rw [Real.sqrt_zero] at a
    have := a.const_mul (M : ℝ)
    rw [mul_zero] at this
    exact this
  obtain ⟨H, h5, h6⟩ := ((e4.eventually (ge_mem_nhds ρ0)).and (eventually_gt_atTop 0)).exists
  exact ⟨M, H, ⟨h4.ne'⟩, ⟨h6.ne'⟩, h1, h2, h3, h5⟩

lemma exists_good {K b M H : ℕ} [NeZero M] [NeZero H] {𝒵 : Type} [MeasurableSpace 𝒵] {β : Multiset 𝒵 → 𝒵 → Bool}
    (P : Measure 𝒵) [IsProbabilityMeasure P] (hb : 0 < b) (hK : 0 < K) (hβ : MeasB K b β)
    (mr : Measurable (foldRisk (ellB β) P : (Pt K b → 𝒵) → Fin K → ℝ)) (w : ℝ) {κ : ℝ} (k0 : 0 < κ)
    (h : badB K b M κ < 1) : ∃ ω : Om M H 𝒵, ω.1 ∉ Bad K b β P w κ := by
  by_contra hno
  push Not at hno
  have all : (Bad K b β P w κ : Set (Fin M → 𝒵)) = univ :=
    eq_univ_of_forall fun Z => hno (Z, fun _ => false, fun _ => (0, fun _ _ => false))
  have := prob_Bad (M := M) P hb hK hβ mr w k0
  rw [all, probReal_univ] at this
  linarith

end PriceOfTable.BW
