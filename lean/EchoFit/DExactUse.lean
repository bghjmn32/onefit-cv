import EchoFit.DSoftmax
import EchoFit.DExact
/-! # A few extra fits for exact ridge-penalised logistic regression

`exact_convex_fit_few_fits`: exact fits of convex losses with a ridge penalty. `exact_ridge_logistic_few_fits`: the minimiser of the
penalised logistic loss, whichever solver computes it. `exact_ridge_logistic_few_fits_brier`: the same without an assumption on the
variance. -/

open MeasureTheory ProbabilityTheory Finset Module CVNet

namespace EchoFit
universe u v w

/-- **Exact fits of convex losses with a ridge penalty: a few extra fits are enough.** `fit x k B` solves the first-order condition of
the penalised training problem of fold `k` without the points of `B`; `S` only supplies the losses, the sample weights and the
evaluation. -/
theorem exact_convex_fit_few_fits {K : ℕ} (hK : 2 ≤ K) (a κ₀ A ϱ ρ lam Cω : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C₀ κ C₁ C₂ : ℝ, 1 ≤ κ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (b h : ℕ) (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (S : GDSpec Z Θ E K b) (η : ℝ) (L : CVArray Z K b)
      (fit : (Pt K b → Z) → Fin K → Finset (Pt K b) → Θ), 2 ≤ b → C₀ ≤ √((K : ℝ) * b) →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      S.PlainGD A → (∀ T, S.ConvexDecay T A ϱ lam) → 0 < η → (∀ t, S.lr t = η) → (∀ k t s, S.wt k t s = S.wt k 0 s) →
      (∀ x k B, lam • fit x k B + S.gsum x k B 0 (fit x k B) = 0) →
      (∀ x k B ζ, L.φ x k B ζ = S.score ζ (S.read ζ (fit x k B))) → (sampleLaw K b P).real
        {x | ¬ (S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))} ≤ Cω / ((K : ℝ) * b) ^ 8 →
      c₀ ≤ L.s2 P → FewFits L P h κ₀ C₁ C₂ (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨C₀, κ, hκ, H⟩ := tablesUpTo_of_exact_fit.{u, v, w} A ϱ ρ lam
  obtain ⟨C₁, C₂, e1, e2, H'⟩ := fewFits_of_tables.{u} hK a A c₀ Cω κ₀ hc₀
  refine ⟨C₀, κ, C₁, C₂, hκ, e1, e2, ?_⟩
  intro b h Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ S η L fit hb h1 hbig hsmall hS hT hη hlr hwt hfit hL hbad hs2
  obtain ⟨Tb⟩ := H Z Θ E P K b S η Cω c₀ L fit hK hb hS hT hη hlr hwt hfit hL hbad hs2 h1 (2 * h)
  exact H' Z P b h L _ hb Tb hbig hsmall

/-- The training problem of ridge-penalised logistic regression for fold `k` without the points of `B`, with sample weights `w`. -/
noncomputable def logisticObjective {d K b : ℕ} (w : Fin K → Pt K b → ℝ) (lam : ℝ) (x : Pt K b → Smp d) (k : Fin K)
    (B : Finset (Pt K b)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (((K : ℝ) - 1) * b)⁻¹ * (∑ s ∈ GDSpec.trainPts k B, w k s * logis (x s).2 (inner ℝ (x s).1 θ)) + lam / 2 * ‖θ‖ ^ 2

namespace BlkD

/-- A minimiser of the training problem solves the first-order condition. -/
theorem stationary_of_minimiser {d K b : ℕ} {w : Fin K → Pt K b → ℝ} {lam cost : ℝ} (q : HeadSchedule d K b)
    (hq : ∀ k s, q.wt k 0 s = w k s) {x : Pt K b → Smp d} {k : Fin K} {B : Finset (Pt K b)} {θ : EuclideanSpace ℝ (Fin d)}
    (h : ∀ θ', logisticObjective w lam x k B θ ≤ logisticObjective w lam x k B θ') :
    lam • θ + (logisticHead q lam cost).gsum x k B 0 θ = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, v = lam • θ + (logisticHead q lam cost).gsum x k B 0 θ := ⟨_, rfl⟩
  have hvu : ∀ u, (inner ℝ v u : ℝ) = lam * inner ℝ θ u + (((K : ℝ) - 1) * b)⁻¹ * ∑ s ∈ GDSpec.trainPts k B,
      w k s * (logisGrad (x s).2 (inner ℝ (x s).1 θ) * inner ℝ (x s).1 u) := fun u => by
    rw [hv, inner_add_left, real_inner_smul_left]
    unfold GDSpec.gsum
    rw [real_inner_smul_left, sum_inner]
    congr 2
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    show q.wt k 0 s * (inner ℝ (logisGrad (x s).2 (inner ℝ (x s).1 θ)) (inner ℝ (x s).1 u : ℝ) : ℝ) = _
    rw [hq]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have h1 : ∀ s, HasFDerivAt (fun θ => logis (x s).2 (inner ℝ (x s).1 θ))
      (logisGrad (x s).2 (inner ℝ (x s).1 θ) • innerSL ℝ (x s).1) θ := fun s =>
    (hasDerivAt_logisHead (x s).2 _).comp_hasFDerivAt θ (innerSL ℝ (x s).1).hasFDerivAt
  have h2 : HasFDerivAt (logisticObjective w lam x k B) (innerSL ℝ v) θ := by
    have h3 := ((HasFDerivAt.fun_sum fun s (_ : s ∈ GDSpec.trainPts k B) => (h1 s).const_mul (w k s)).const_mul
      (((K : ℝ) - 1) * b)⁻¹).add ((hasStrictFDerivAt_norm_sq θ).hasFDerivAt.const_mul (lam / 2))
    refine h3.congr_fderiv ?_
    ext1 u
    rw [innerSL_apply_apply, hvu]
    simp only [add_apply, smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have h4 : innerSL ℝ v = 0 := IsLocalMin.hasFDerivAt_eq_zero (Filter.Eventually.of_forall h) h2
  have h5 : (inner ℝ v v : ℝ) = 0 := by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => f v) h4
    simpa only [innerSL_apply_apply, zero_apply] using this
  rw [← hv]
  exact inner_self_eq_zero.1 h5

end BlkD

/-- **Exact ridge-penalised logistic regression: a few extra fits are enough**, whichever solver computes the minimiser. `L` is the
learner that reports the cost-weighted Brier score of the minimiser `fit x k B` of the training problem of fold `k` without the
points of `B`. The features are sub-Gaussian in dimension at most `C₀ √n`, the sample weights lie in `[0, W]`, and `c₀ > 0` is a lower
bound for the variance `s²`. -/
theorem exact_ridge_logistic_few_fits {K : ℕ} (hK : 2 ≤ K) (a κ₀ C₀ C₁ cost lam W : ℝ) {c₀ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hlam : 0 < lam) (hc₀ : 0 < c₀) : ∃ B₀ κ B₁ B₂ : ℝ, 1 ≤ κ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
    ∀ (b h d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (w : Fin K → Pt K b → ℝ) (L : CVArray (Smp d) K b)
      (fit : (Pt K b → Smp d) → Fin K → Finset (Pt K b) → EuclideanSpace ℝ (Fin d)), 2 ≤ b →
      B₀ ≤ √((K : ℝ) * b) → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → SubG C₁ P → (∀ k s, 0 ≤ w k s ∧ w k s ≤ W) →
      (∀ x k B θ, logisticObjective w lam x k B (fit x k B) ≤ logisticObjective w lam x k B θ) →
      (∀ x k B ζ, L.φ x k B ζ = costBrier cost ζ.2 (inner ℝ ζ.1 (fit x k B))) → c₀ ≤ L.s2 P →
        FewFits L P h κ₀ B₁ B₂ (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨A₀, hA0, hA₀⟩ := exists_logistic_bound cost
  set A := max A₀ W with hA
  set ϱ := stackConst C₀ C₁ with hϱ
  have hstep : 0 < lam + 2 * A ^ 2 * ϱ ^ 2 := by positivity
  obtain ⟨D₀, κ, D₁, D₂, hκ, e1, e2, H'⟩ := exact_convex_fit_few_fits.{0, 0, 0} hK a κ₀ A ϱ (max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1)))
    lam ((Nat.factorial 8 : ℝ) + 2 * (Nat.factorial 18 : ℝ)) hc₀
  refine ⟨D₀, κ, D₁, D₂, hκ, e1, e2, ?_⟩
  intro b h d P _ w L fit hb h1 hbig hsmall hd hS hw hfit hL hs2
  have hn1 : 1 ≤ (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hd' : (d : ℝ) ≤ C₀ * ((K : ℝ) * b) := hd.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩) hC₀)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (lam + 2 * A ^ 2 * ϱ ^ 2)⁻¹ := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact inv_pos.2 hstep
  obtain ⟨q, hq⟩ : ∃ q : HeadSchedule d K b, q = ⟨fun _ => 0, fun _ => η, fun k _ s => w k s⟩ := ⟨_, rfl⟩
  have hplain : (logisticHead q lam cost).PlainGD A := logisticHead_plainGD (lam := lam) hA₀
    (fun t => by rw [hq]; exact hη0.le) (fun k t s => by rw [hq]; exact hw k s)
  have hcd : ∀ T, (logisticHead q lam cost).ConvexDecay T A ϱ lam := fun T => logisticHead_convexDecay hlam
    (fun t => by rw [hq]; show η * _ ≤ 1; rw [hη, inv_mul_cancel₀ hstep.ne']) fun k t s => by rw [hq]; exact (hw k s).1
  refine H' b h (Smp d) (EuclideanSpace ℝ (Fin d)) ℝ P (logisticHead q lam cost) η L fit hb h1 hbig hsmall hplain hcd hη0
    (fun t => by rw [hq]; rfl) (fun k t s => by rw [hq]; rfl)
    (fun x k B => BlkD.stationary_of_minimiser (cost := cost) q (fun k s => by rw [hq]) (hfit x k B)) hL ?_ hs2
  have h3 : (sampleLaw K b P).real {x | ¬ (logisticHead q lam cost).BoundedStack ϱ x} ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 :=
    hS.prob_stack_gt_le hC₀ hC₁ (by linarith) hd'
  have h2 := BlkD.prob_feat_gt_le (K := K) (b := b) hC₁ hS hn1 hd
  rw [add_div]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add h3 h2))
  intro x hx
  by_cases h : (logisticHead q lam cost).BoundedStack ϱ x
  · exact Or.inr fun h' => hx ⟨h, h'⟩
  · exact Or.inl h

/-- **Exact ridge-penalised logistic regression scored by the Brier score: a few extra fits are enough**, without an assumption on the
variance: the labels are noisy, and the expected cross-validated score is below the chance level `1 / 4` by at least `μ`. -/
theorem exact_ridge_logistic_few_fits_brier {K : ℕ} (hK : 2 ≤ K) (a κ₀ C₀ C₁ γ μ lam W : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hγ : 0 < γ) (hμ : 0 < μ) (hlam : 0 < lam) : ∃ B₀ κ B₁ B₂ : ℝ, 1 ≤ κ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
    ∀ (b h d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (w : Fin K → Pt K b → ℝ) (L : CVArray (Smp d) K b)
      (fit : (Pt K b → Smp d) → Fin K → Finset (Pt K b) → EuclideanSpace ℝ (Fin d)), 2 ≤ b →
      B₀ ≤ √((K : ℝ) * b) → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → SubG C₁ P → NoisyLabel γ P → (∀ k s, 0 ≤ w k s ∧ w k s ≤ W) →
      (∀ x k B θ, logisticObjective w lam x k B (fit x k B) ≤ logisticObjective w lam x k B θ) →
      (∀ x k B ζ, L.φ x k B ζ = brier ζ.2 (inner ℝ ζ.1 (fit x k B))) → ∫ x, L.Rhat x ∂sampleLaw K b P ≤ 1 / 4 - μ →
        FewFits L P h κ₀ B₁ B₂ (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨B₀, κ, B₁, B₂, h1, h2, h3, H⟩ := exact_ridge_logistic_few_fits hK a κ₀ C₀ C₁ 1 lam W (c₀ := 4 * γ * μ ^ 2) hC₀ hC₁ hlam
    (by positivity)
  refine ⟨B₀, κ, B₁, B₂, h1, h2, h3, ?_⟩
  intro b h d P _ w L fit hb hB hbig hsmall hd hS hN hw hfit hL hbeat
  refine H b h d P w L fit hb hB hbig hsmall hd hS hw hfit (fun x k B ζ => by rw [hL, costBrier_one]) ?_
  obtain ⟨π, hπ, hγπ⟩ := hN
  have hM : ∀ x k B ζ, |L.φ x k B ζ| ≤ max 1 1 := fun x k B ζ => by
    rw [hL, ← costBrier_one]; exact costBrier_abs_le zero_le_one _ _
  have hr : ∀ x k ξ, 2 * (1 / 4 : ℝ) ≤ L.φ x k ∅ (ξ, true) + L.φ x k ∅ (ξ, false) := fun x k ξ => by
    rw [hL, hL]
    show _ ≤ ((1 + Real.exp (-inner ℝ ξ (fit x k ∅)))⁻¹ - 1) ^ 2 + ((1 + Real.exp (-inner ℝ ξ (fit x k ∅)))⁻¹ - 0) ^ 2
    generalize (1 + Real.exp (-inner ℝ ξ (fit x k ∅)))⁻¹ = t
    nlinarith [sq_nonneg (2 * t - 1)]
  exact L.s2_ge_of_beats_chance hM (by omega) (by omega) hπ hγ.le hγπ hr hμ.le hbeat

end EchoFit
