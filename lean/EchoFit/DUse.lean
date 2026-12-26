import EchoFit.Final
import EchoFit.DSmooth
import EchoFit.DOneStep
import EchoFit.DStepTables
import EchoFit.DTwoRead
/-! # A few extra fits for gradient training

The theorems on extra fits are applied to learners whose deletion tables are bounded after any number of deletions.
* `smooth_training_few_fits`: any fixed number of steps with bounded smooth updates.
* `one_step_few_fits`, `two_layer_few_fits`: one gradient step with a number of parameters of the order of the sample size.
* `bounded_time_few_fits`, `two_layer_steps_few_fits`: any number of steps over a bounded learning time.

`FewFits` collects the conclusions: two extra fits when the pairs of folds contribute equally, two extra fits for each pair of
folds without any condition. The sizes of the groups range over `30 log (e n) ≤ h ≤ a √n`. -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace EchoFit
universe u v w

/-- **What a few extra fits deliver** for the learner `A`, group size `h` and tables bounded by `ℓ`. `Reads` is the guarantee for
the intervals with variance `D̂ + Ĉ` and with its version with floor and cap.
* `two`: one pair of folds is read with two extra fits, when all pairs contribute equally;
* `all`: each of the `K (K - 1) / 2` pairs is read with two extra fits, for every learner. -/
structure FewFits {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) (P : Measure Z) (h : ℕ) (κ₀ C₁ C₂ ℓ : ℝ) :
    Prop where
  two : EqualPairs A P → ∀ k q : Fin K, k ≠ q → Reads A P (diceLaw b) (fun s => Chat A h k q s.1 s.2) κ₀ C₁
    (ℓ ^ 5 * (1 / √(h : ℝ))) (ℓ ^ 4 / √((K : ℝ) * b))
  all : Reads A P (diceLawRounds (foldPairs K) b) (fun s => ChatAvg A h (fun r : foldPairs K => r.1) s.1 s.2) κ₀ C₂
    (ℓ ^ 5 * (1 / √(h : ℝ))) (ℓ ^ 4 / √((K : ℝ) * b))

/-- Bounded deletion tables give the guarantees. -/
theorem fewFits_of_tables {K : ℕ} (hK : 2 ≤ K) (a A₀ c₀ Cω κ₀ : ℝ) (hc : 0 < c₀) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVArray Z K b) (ℓ : ℝ), 2 ≤ b →
      DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h →
      (h : ℝ) ≤ a * √((K : ℝ) * b) → FewFits A P h κ₀ C₁ C₂ ℓ := by
  obtain ⟨C₁, h1, H₁⟩ := two_more_fits.{u} hK a A₀ c₀ Cω κ₀ hc
  obtain ⟨C₂, h2, H₂⟩ := all_pairs.{u} hK a A₀ c₀ Cω κ₀ hc
  exact ⟨C₁, C₂, h1, h2, fun Z _ P _ b h A ℓ hb T hbig hsmall =>
    ⟨fun hE k q hkq => H₁ Z P b h A ℓ hb T hE hbig hsmall k q hkq, H₂ Z P b h A ℓ hb T hbig hsmall⟩⟩

/-- **Smooth training: a few extra fits are enough**, for any fixed number of steps with bounded smooth updates. The condition
`EqualPairs` holds by `smooth_equalPairs` when the weight of a sample does not depend on its fold or position. -/
theorem smooth_training_few_fits {K : ℕ} (hK : 2 ≤ K) (T : ℕ) (a κ₀ : ℝ) {w g β γ A₀ L₁ L₂ c₀ : ℝ} (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : 0 ≤ L₁) (h2 : 0 ≤ L₂) (hc₀ : 0 < c₀) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (b h : ℕ) (E : Type v) (Z : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
        [SecondCountableTopology E] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
        (S : SmoothTraining E Z K b T w g β γ A₀ L₁ L₂), 2 ≤ b → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h →
        (h : ℝ) ≤ a * √((K : ℝ) * b) → c₀ ≤ S.learner.s2 P →
          FewFits S.learner P h κ₀ C₁ C₂ (SmoothTraining.diffConst T w g β γ L₁ L₂ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨C₁, C₂, e1, e2, H⟩ := fewFits_of_tables.{u} hK a A₀ c₀ 0 κ₀ hc₀
  exact ⟨C₁, C₂, e1, e2, fun b h E Z _ _ _ _ _ _ P _ S hb hbig hsmall hs2 => H Z P b h S.learner _ hb
    (smoothTablesUpTo S _ hK hb hw hg hβ hγ h1 h2 hs2) hbig hsmall⟩

/-- **One gradient step in the proportional regime: a few extra fits are enough.** The number of parameters may be of the order of
the sample size. `EqualPairs` holds by `gd_equalPairs` for a common initial point and equal weights. -/
theorem one_step_few_fits {K : ℕ} (hK : 2 ≤ K) (a κ₀ A ϱ Cx Cω Λ : ℝ) {c₀ : ℝ} (m : ℕ) (hc₀ : 0 < c₀) :
    ∃ C₀ C C₁ C₂ : ℝ, 1 ≤ C ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (b h : ℕ) (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (S : GDSpec Z Θ E K b), 2 ≤ b →
      C₀ * Λ ^ 6 * Real.log (Real.exp 1 * ((K : ℝ) * b * ((1 : ℕ) + 1))) ≤ √((K : ℝ) * b) →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      S.StableTraining P 1 A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV 1).s2 P →
        FewFits (S.toCV 1) P h κ₀ C₁ C₂ (C * Λ ^ 11 * Real.log (Real.exp 1 * ((K : ℝ) * b * ((1 : ℕ) + 1))) ^ 3) := by
  obtain ⟨C₀, C, -, hC, H⟩ := tablesUpTo_of_one_step.{u, v, w} A ϱ Cx m
  obtain ⟨C₁, C₂, e1, e2, H'⟩ := fewFits_of_tables.{u} hK a A c₀ ((2 * m + 2) * Cx + Cω) κ₀ hc₀
  refine ⟨C₀, C, C₁, C₂, hC, e1, e2, ?_⟩
  intro b h Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ S hb h1 hbig hsmall hS hs2
  obtain ⟨T⟩ := H Z Θ E P K b S Cω c₀ Λ hK hb hS hs2 h1 (2 * h)
  exact H' Z P b h (S.toCV 1) _ hb T hbig hsmall

/-- **Any number of steps over a bounded learning time: a few extra fits are enough**, when every single readout has squared
operator norm at most `ρ √n`. -/
theorem bounded_time_few_fits {K : ℕ} (hK : 2 ≤ K) (a κ₀ A ϱ ρ H₀ Cω : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C₀ κ C₁ C₂ : ℝ, 1 ≤ κ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (b h : ℕ) (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (S : GDSpec Z Θ E K b) (T : ℕ), 2 ≤ b → C₀ ≤ √((K : ℝ) * b) →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      S.PlainGD A → S.BoundedTime T H₀ → (sampleLaw K b P).real
        {x | ¬ (S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))} ≤ Cω / ((K : ℝ) * b) ^ 8 →
      c₀ ≤ (S.toCV T).s2 P → FewFits (S.toCV T) P h κ₀ C₁ C₂ (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨C₀, κ, hκ, H⟩ := tablesUpTo_of_bounded_time.{u, v, w} A ϱ ρ H₀
  obtain ⟨C₁, C₂, e1, e2, H'⟩ := fewFits_of_tables.{u} hK a A c₀ Cω κ₀ hc₀
  refine ⟨C₀, κ, C₁, C₂, hκ, e1, e2, ?_⟩
  intro b h Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ S T hb h1 hbig hsmall hS hT hbad hs2
  obtain ⟨Tb⟩ := H Z Θ E P K b S T Cω c₀ hK hb hS hT hbad hs2 h1 (2 * h)
  exact H' Z P b h (S.toCV T) _ hb Tb hbig hsmall

/-- **Two-layer networks after one gradient step: a few extra fits are enough**, for every data law with sub-Gaussian features whose
law is symmetric about zero and with noisy labels. The network `∑ i, v_i tanh ⟨w_i, x⟩` has `m` hidden units, the inputs have
dimension at most `C₀ n`, both layers are trained on the logistic loss, and the evaluation is the cost-weighted Brier score. -/
theorem two_layer_few_fits {K : ℕ} (hK : 2 ≤ K) (a κ₀ : ℝ) (m : ℕ) (C₀ C₁ γ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hγ : 0 < γ) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) : ∃ B₀ B B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
    ∀ (b h d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (s : TwoSchedule d m K b), 2 ≤ b →
      B₀ * Real.log (Real.exp 1 * ((K : ℝ) * b * ((1 : ℕ) + 1))) ≤ √((K : ℝ) * b) →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      SubG C₁ P → SymmetricLaw (P.map Prod.fst) → NoisyLabel γ P → s.Bounded 1 V₀ W H₀ →
        FewFits ((twoLayerNet s cost).toCV 1) P h κ₀ B₁ B₂ (B * Real.log (Real.exp 1 * ((K : ℝ) * b * ((1 : ℕ) + 1))) ^ 3) := by
  have hc₀ : 0 < γ * ((cost - 1) / 4) ^ 2 := by
    have : (cost - 1) / 4 ≠ 0 := div_ne_zero (sub_ne_zero.2 hcost) (by norm_num)
    positivity
  obtain ⟨c, hc, A, ϱ, Λ, -, H⟩ := twoLayer_hypotheses m C₀ C₁ γ cost V₀ W H₀ hC₀ hC₁ hγ.le hcost0
  obtain ⟨D₀, D, D₁, D₂, -, e1, e2, H'⟩ := one_step_few_fits.{0, 0, 0} hK a κ₀ A ϱ (((m : ℝ) + 1) * max 2 (C₁ ^ 2))
    (Nat.factorial 8 : ℝ) Λ (2 * m) hc₀
  refine ⟨D₀ * Λ ^ 6, D * Λ ^ 11, D₁, D₂, e1, e2, ?_⟩
  intro b h d P _ s hb h1 hbig hsmall hd hS hsym hn hs
  obtain ⟨hst, hs2, e, -, -, -⟩ := H K b d P s 1 hK hb hd hS hsym hn hs
  rw [e]
  exact H' b h (Smp d) (TwoPar d m) (TwoRd m) P (twoLayer c hc s cost) hb h1 hbig hsmall hst hs2

/-- **Two-layer networks trained with any number of steps: a few extra fits are enough**, for every data law with sub-Gaussian
features whose law is symmetric about zero and with noisy labels, in dimension at most `C₀ √n`. The training loss is not convex
in the weights; the step sizes sum to at most `H₀`, the number of steps is arbitrary. -/
theorem two_layer_steps_few_fits {K : ℕ} (hK : 2 ≤ K) (a κ₀ : ℝ) (m : ℕ) (C₀ C₁ γ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 < C₁) (hγ : 0 < γ) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) : ∃ B₀ κ B₁ B₂ : ℝ, 1 ≤ κ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
    ∀ (b h d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (s : TwoSchedule d m K b) (T : ℕ), 2 ≤ b →
      B₀ ≤ √((K : ℝ) * b) → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → SubG C₁ P → SymmetricLaw (P.map Prod.fst) → NoisyLabel γ P → s.Bounded T V₀ W H₀ →
        FewFits ((twoLayerNet s cost).toCV T) P h κ₀ B₁ B₂ (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  have hc₀ : 0 < γ * ((cost - 1) / 4) ^ 2 := by
    have : (cost - 1) / 4 ≠ 0 := div_ne_zero (sub_ne_zero.2 hcost) (by norm_num)
    positivity
  obtain ⟨c, hc, A, ϱ, Λ, -, H⟩ := twoLayer_hypotheses m C₀ C₁ γ cost V₀ W H₀ hC₀ hC₁ hγ.le hcost0
  obtain ⟨D₀, κ, D₁, D₂, hκ, e1, e2, H'⟩ := bounded_time_few_fits.{0, 0, 0} hK a κ₀ A ϱ (max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1))) H₀
    ((Nat.factorial 8 : ℝ) + 2 * (Nat.factorial 18 : ℝ)) hc₀
  refine ⟨D₀, κ, D₁, D₂, hκ, e1, e2, ?_⟩
  intro b h d P _ s T hb h1 hbig hsmall hd hS hsym hn hs
  have hn1 : 1 ≤ (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hd' : (d : ℝ) ≤ C₀ * ((K : ℝ) * b) := hd.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩) hC₀)
  obtain ⟨hst, hs2, e, -, -, -⟩ := H K b d P s T hK hb hd' hS hsym hn hs
  rw [e]
  refine H' b h (Smp d) (TwoPar d m) (TwoRd m) P (twoLayer c hc s cost) T hb h1 hbig hsmall hst.plain
    ⟨hs.keep_le, hs.sum_lr⟩ ?_ hs2
  have h0 : {x | ¬ (twoLayer c hc s cost).BoundedStack ϱ x} ⊆ {x | ¬ ((twoLayer c hc s cost).BoundedStack ϱ x
      ∧ ∀ k, (twoLayer c hc s cost).BoundedAmplification T Λ x k)} := fun x hx h => hx h.1
  have h1 := (measureReal_mono (μ := sampleLaw K b P) h0 (measure_ne_top _ _)).trans hst.event
  have h2 := BlkD.prob_twoRead_gt_le (K := K) (b := b) hC₁ hS hn1 hd m
  rw [add_div]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add h1 h2))
  intro x hx
  by_cases h : (twoLayer c hc s cost).BoundedStack ϱ x
  · exact Or.inr fun h' => hx ⟨h, h'⟩
  · exact Or.inl h

end EchoFit
