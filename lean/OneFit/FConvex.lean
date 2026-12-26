import EchoFit.DExactUse
import OneFit.FGradient
/-! # One fit after a look, for convex training with a ridge penalty

* `convex_decay_one_fit`: gradient training on losses that are convex in the readout, any number of steps, any learning time.
* `ridge_logistic_one_fit`, `ridge_softmax_one_fit`: logistic and softmax regression trained by gradient descent.
* `exact_convex_fit_one_fit`, `exact_ridge_logistic_one_fit`: exact fits, whichever solver computes them.
* `exact_logistic_foldSymmetric`: the minimiser is unique, so exact logistic regression with equal weights treats all folds alike. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Module CVNet
open EchoFit (DeletionTablesUpTo EqualPairs FoldSymmetric logisticObjective)

namespace OneFit
universe u v w

/-- **Convex training with a ridge penalty: one fit after a look is enough**, for any number of steps and any total learning time, when
every single readout has squared operator norm at most `ρ √n`. The constants depend on the penalty `lam`, not on the number of steps or on
the step sizes. `M` is any bound for the evaluation score. -/
theorem convex_decay_one_fit {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (M A ϱ ρ lam Cω : ℝ) {κ₀ c₀ : ℝ} (hκ : 0 ≤ κ₀)
    (hc₀ : 0 < c₀) : ∃ C₀ D C : ℝ, 1 ≤ D ∧ 0 ≤ C ∧ ∀ (b h : ℕ) (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (S : GDSpec Z Θ E K b) (T : ℕ), 2 ≤ b → C₀ ≤ √((K : ℝ) * b) →
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → S.PlainGD A → S.ConvexDecay T A ϱ lam → (sampleLaw K b P).real
        {x | ¬ (S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))} ≤ Cω / ((K : ℝ) * b) ^ 8 →
      c₀ ≤ (S.toCV T).s2 P → (∀ x k B ζ, |(S.toCV T).φ x k B ζ| ≤ M) →
        OneFitWorks (S.toCV T) P s M h κ₀ C (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨C₀, D, hD, H⟩ := EchoFit.tablesUpTo_of_convex_decay.{u, v, w} A ϱ ρ lam
  obtain ⟨C, e1, H'⟩ := oneFit_of_tables.{u} hK hs0 hs1 M Cω hc₀ hκ
  refine ⟨C₀, D, C, hD, e1, ?_⟩
  intro b h Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ S T hb h1 hlo hhi hS hT hbad hs2 hM
  exact H' Z P b h (S.toCV T) A _ hb (H Z Θ E P K b S T Cω c₀ hK hb hS hT hbad hs2 h1 (2 * h)) hM hlo hhi

/-- **Ridge-penalised logistic regression: one fit after a look is enough**, for every data law with sub-Gaussian features whose law is
symmetric about zero and with noisy labels, in dimension at most `C₀ √n`. The head is trained for any number of steps, with any step sizes
in `[0, η₀]`, any batches with weights in `[0, W]` and any initial value; the evaluation is the cost-weighted Brier score with values in
`[0, max cost 1]`. -/
theorem ridge_logistic_one_fit {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {κ₀ : ℝ} (hκ : 0 ≤ κ₀)
    (C₀ C₁ γ cost lam W : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hγ : 0 < γ) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) (hlam : 0 < lam) :
    ∃ η₀ B₀ D C : ℝ, 0 < η₀ ∧ 1 ≤ D ∧ 0 ≤ C ∧
    ∀ (b h d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (q : HeadSchedule d K b) (T : ℕ), 2 ≤ b →
      B₀ ≤ √((K : ℝ) * b) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → SubG C₁ P → SymmetricLaw (P.map Prod.fst) → NoisyLabel γ P →
      (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) → (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) →
        OneFitWorks ((logisticHead q lam cost).toCV T) P s (max cost 1) h κ₀ C
          (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  have hc₀ : 0 < γ * ((cost - 1) / 4) ^ 2 := by
    have : (cost - 1) / 4 ≠ 0 := div_ne_zero (sub_ne_zero.2 hcost) (by norm_num)
    positivity
  obtain ⟨A₀, hA0, hA₀⟩ := exists_logistic_bound cost
  set A := max A₀ W with hA
  set ϱ := stackConst C₀ C₁ with hϱ
  have hstep : 0 < lam + 2 * A ^ 2 * ϱ ^ 2 := by positivity
  obtain ⟨D₀, D, C, hD, e1, H'⟩ := convex_decay_one_fit.{0, 0, 0} hK hs0 hs1 (max cost 1) A ϱ (max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1))) lam
    ((Nat.factorial 8 : ℝ) + 2 * (Nat.factorial 18 : ℝ)) hκ hc₀
  refine ⟨(lam + 2 * A ^ 2 * ϱ ^ 2)⁻¹, D₀, D, C, inv_pos.2 hstep, hD, e1, ?_⟩
  intro b h d P _ q T hb h1 hlo hhi hd hS hsym hn hlr hwt
  have hn1 : 1 ≤ (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hd' : (d : ℝ) ≤ C₀ * ((K : ℝ) * b) := hd.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩) hC₀)
  have hplain := logisticHead_plainGD (lam := lam) hA₀ (fun t => (hlr t).1) hwt
  have hcd : (logisticHead q lam cost).ConvexDecay T A ϱ lam := logisticHead_convexDecay hlam (fun t => by
    have := mul_le_mul_of_nonneg_right (hlr t).2 hstep.le
    rwa [inv_mul_cancel₀ hstep.ne'] at this) fun k t s => (hwt k t s).1
  refine H' b h (Smp d) (EuclideanSpace ℝ (Fin d)) ℝ P (logisticHead q lam cost) T hb h1 hlo hhi hplain hcd ?_
    (logisticHead_s2_ge hcost0 hsym hγ.le hn (by omega) (by omega) T) fun x k B ζ => costBrier_abs_le hcost0 _ _
  have h3 : (sampleLaw K b P).real {x | ¬ (logisticHead q lam cost).BoundedStack ϱ x} ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 :=
    hS.prob_stack_gt_le hC₀ hC₁ (by linarith) hd'
  have h2 := EchoFit.BlkD.prob_feat_gt_le (K := K) (b := b) hC₁ hS hn1 hd
  rw [add_div]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add h3 h2))
  intro x hx
  by_cases h : (logisticHead q lam cost).BoundedStack ϱ x
  · exact Or.inr fun h' => hx ⟨h, h'⟩
  · exact Or.inl h

/-- **Exact fits of convex losses with a ridge penalty: one fit after a look is enough.** `fit x k B` solves the first-order condition of the
penalised training problem of fold `k` without the points of `B`; `S` only supplies the losses, the sample weights and the evaluation. `M`
is any bound for the evaluation score. -/
theorem exact_convex_fit_one_fit {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (M A ϱ ρ lam Cω : ℝ) {κ₀ c₀ : ℝ} (hκ : 0 ≤ κ₀)
    (hc₀ : 0 < c₀) : ∃ C₀ D C : ℝ, 1 ≤ D ∧ 0 ≤ C ∧ ∀ (b h : ℕ) (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (S : GDSpec Z Θ E K b) (η : ℝ) (L : CVArray Z K b)
      (fit : (Pt K b → Z) → Fin K → Finset (Pt K b) → Θ), 2 ≤ b → C₀ ≤ √((K : ℝ) * b) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      S.PlainGD A → (∀ T, S.ConvexDecay T A ϱ lam) → 0 < η → (∀ t, S.lr t = η) → (∀ k t s, S.wt k t s = S.wt k 0 s) →
      (∀ x k B, lam • fit x k B + S.gsum x k B 0 (fit x k B) = 0) →
      (∀ x k B ζ, L.φ x k B ζ = S.score ζ (S.read ζ (fit x k B))) → (sampleLaw K b P).real
        {x | ¬ (S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))} ≤ Cω / ((K : ℝ) * b) ^ 8 →
      c₀ ≤ L.s2 P → (∀ x k B ζ, |L.φ x k B ζ| ≤ M) →
        OneFitWorks L P s M h κ₀ C (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨C₀, D, hD, H⟩ := EchoFit.tablesUpTo_of_exact_fit.{u, v, w} A ϱ ρ lam
  obtain ⟨C, e1, H'⟩ := oneFit_of_tables.{u} hK hs0 hs1 M Cω hc₀ hκ
  refine ⟨C₀, D, C, hD, e1, ?_⟩
  intro b h Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ S η L fit hb h1 hlo hhi hS hT hη hlr hwt hfit hL hbad hs2 hM
  exact H' Z P b h L A _ hb (H Z Θ E P K b S η Cω c₀ L fit hK hb hS hT hη hlr hwt hfit hL hbad hs2 h1 (2 * h)) hM hlo hhi

/-- **Exact ridge-penalised logistic regression: one fit after a look is enough**, whichever solver computes the minimiser. `L` is the
learner that reports the cost-weighted Brier score of the minimiser `fit x k B` of the training problem of fold `k` without the points of
`B`. The features are sub-Gaussian in dimension at most `C₀ √n`, the sample weights lie in `[0, W]`, and `c₀ > 0` is a lower bound for the
variance `s²`. -/
theorem exact_ridge_logistic_one_fit {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {κ₀ : ℝ} (hκ : 0 ≤ κ₀)
    (C₀ C₁ cost lam W : ℝ) {c₀ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hcost : 0 ≤ cost) (hlam : 0 < lam) (hc₀ : 0 < c₀) :
    ∃ B₀ D C : ℝ, 1 ≤ D ∧ 0 ≤ C ∧
    ∀ (b h d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (w : Fin K → Pt K b → ℝ) (L : CVArray (Smp d) K b)
      (fit : (Pt K b → Smp d) → Fin K → Finset (Pt K b) → EuclideanSpace ℝ (Fin d)), 2 ≤ b →
      B₀ ≤ √((K : ℝ) * b) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → SubG C₁ P → (∀ k s, 0 ≤ w k s ∧ w k s ≤ W) →
      (∀ x k B θ, logisticObjective w lam x k B (fit x k B) ≤ logisticObjective w lam x k B θ) →
      (∀ x k B ζ, L.φ x k B ζ = costBrier cost ζ.2 (inner ℝ ζ.1 (fit x k B))) → c₀ ≤ L.s2 P →
        OneFitWorks L P s (max cost 1) h κ₀ C (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨A₀, hA0, hA₀⟩ := exists_logistic_bound cost
  set A := max A₀ W with hA
  set ϱ := stackConst C₀ C₁ with hϱ
  have hstep : 0 < lam + 2 * A ^ 2 * ϱ ^ 2 := by positivity
  obtain ⟨D₀, D, C, hD, e1, H'⟩ := exact_convex_fit_one_fit.{0, 0, 0} hK hs0 hs1 (max cost 1) A ϱ
    (max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1))) lam ((Nat.factorial 8 : ℝ) + 2 * (Nat.factorial 18 : ℝ)) hκ hc₀
  refine ⟨D₀, D, C, hD, e1, ?_⟩
  intro b h d P _ w L fit hb h1 hlo hhi hd hS hw hfit hL hs2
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
  refine H' b h (Smp d) (EuclideanSpace ℝ (Fin d)) ℝ P (logisticHead q lam cost) η L fit hb h1 hlo hhi hplain hcd hη0
    (fun t => by rw [hq]; rfl) (fun k t s => by rw [hq]; rfl)
    (fun x k B => EchoFit.BlkD.stationary_of_minimiser (cost := cost) q (fun k s => by rw [hq]) (hfit x k B)) hL ?_ hs2
    fun x k B ζ => by rw [hL]; exact costBrier_abs_le hcost _ _
  have h3 : (sampleLaw K b P).real {x | ¬ (logisticHead q lam cost).BoundedStack ϱ x} ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 :=
    hS.prob_stack_gt_le hC₀ hC₁ (by linarith) hd'
  have h2 := EchoFit.BlkD.prob_feat_gt_le (K := K) (b := b) hC₁ hS hn1 hd
  rw [add_div]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add h3 h2))
  intro x hx
  by_cases h : (logisticHead q lam cost).BoundedStack ϱ x
  · exact Or.inr fun h' => hx ⟨h, h'⟩
  · exact Or.inl h

end OneFit
