import EchoFit.DUse
import OneFit.FUse
/-! # One fit after a look, for gradient training

* `smooth_training_one_fit`: any fixed number of steps with bounded smooth updates.
* `one_step_one_fit`, `two_layer_one_fit`: one gradient step with a number of parameters of the order of the sample size.
* `bounded_time_one_fit`, `two_layer_steps_one_fit`: any number of steps over a bounded learning time.
* `smooth_foldSymmetric`, `gd_foldSymmetric`: when all folds start from the same point and all samples have the same weight, all folds are
  treated alike, so the fields `one` and `last` of `OneFitWorks` apply. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset CVNet
open EchoFit (DeletionTablesUpTo EqualPairs FoldSymmetric)

namespace OneFit
universe u v w

section Symmetric

/-- Training weights that do not depend on the fold or on the position of a point treat all folds alike. -/
theorem smooth_foldSymmetric {E : Type v} {Z : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace Z] {K b T : ℕ} {w g β γ A₀ L₁ L₂ : ℝ}
    (S : SmoothTraining E Z K b T w g β γ A₀ L₁ L₂) {a : ℕ → ℝ} (ha : ∀ t k p, S.weight t k p = a t) : FoldSymmetric S.learner := by
  intro σ x k ζ
  have h : ∀ t, S.traj (fun p => x (σ p.1, p.2)) k ∅ t = S.traj x (σ k) ∅ t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [SmoothTraining.traj, ha]
      rw [ih]
      congr 1
      have e : SmoothTraining.trainSet (σ k) (∅ : Finset (Pt K b))
          = (SmoothTraining.trainSet k ∅).map (EchoFit.BlkD.relabel b σ).toEmbedding := by
        ext p
        simp only [SmoothTraining.trainSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
          Finset.notMem_empty, not_false_eq_true, and_true]
        exact not_congr (Equiv.symm_apply_eq σ).symm
      rw [e, Finset.sum_map]
      rfl
  show S.score (S.traj (fun p => x (σ p.1, p.2)) k ∅ T) ζ = S.score (S.traj x (σ k) ∅ T) ζ
  rw [h]

/-- Gradient training treats all folds alike when all folds start from the same point and all samples have the same weight at a step. -/
theorem gd_foldSymmetric {Z : Type u} {Θ : Type v} {E : Type w} [MeasurableSpace Z]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}
    (S : GDSpec Z Θ E K b) (T : ℕ) {θ₀ : Θ} {a : ℕ → ℝ} (hi : ∀ k, S.init k = θ₀) (hw : ∀ k t s, S.wt k t s = a t) :
    FoldSymmetric (S.toCV T) := by
  intro σ x k ζ
  show S.score ζ (S.read ζ (S.run (fun p => x (σ p.1, p.2)) k ∅ T).1) = S.score ζ (S.read ζ (S.run x (σ k) ∅ T).1)
  rw [EchoFit.BlkD.run_relabel hi hw]

end Symmetric

/-- **Smooth training: one fit after a look is enough**, for any fixed number of steps with bounded smooth updates. The number `A₀` is the
bound for the evaluation score and is known to the algorithm. When the weight of a sample does not depend on its fold or position,
`smooth_foldSymmetric` gives the condition of the fields `one` and `last`. -/
theorem smooth_training_one_fit {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (T : ℕ) {κ₀ w g β γ A₀ L₁ L₂ c₀ : ℝ} (hκ : 0 ≤ κ₀)
    (hw : 0 ≤ w) (hg : 0 ≤ g) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : 0 ≤ L₁) (h2 : 0 ≤ L₂) (hc₀ : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b h : ℕ) (E : Type v) (Z : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
        [SecondCountableTopology E] [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
        (S : SmoothTraining E Z K b T w g β γ A₀ L₁ L₂), 2 ≤ b → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → c₀ ≤ S.learner.s2 P →
          OneFitWorks S.learner P s A₀ h κ₀ C
            (SmoothTraining.diffConst T w g β γ L₁ L₂ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨C, e1, H⟩ := oneFit_of_tables.{u} hK hs0 hs1 A₀ 0 hc₀ hκ
  refine ⟨C, e1, fun b h E Z _ _ _ _ _ _ P _ S hb hlo hhi hs2 => ?_⟩
  have Tb := EchoFit.smoothTablesUpTo S (2 * h) hK hb hw hg hβ hγ h1 h2 hs2
  exact H Z P b h S.learner A₀ _ hb ⟨Tb⟩ Tb.bdd hlo hhi

/-- **One gradient step in the proportional regime: one fit after a look is enough.** The number of parameters may be of the order of the
sample size. `M` is any bound for the evaluation score. `gd_foldSymmetric` gives the condition of the fields `one` and `last` for a common
initial point and equal weights. -/
theorem one_step_one_fit {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (M A ϱ Cx Cω Λ : ℝ) {κ₀ c₀ : ℝ} (m : ℕ) (hκ : 0 ≤ κ₀)
    (hc₀ : 0 < c₀) : ∃ C₀ D C : ℝ, 1 ≤ D ∧ 0 ≤ C ∧ ∀ (b h : ℕ) (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (S : GDSpec Z Θ E K b), 2 ≤ b →
      C₀ * Λ ^ 6 * Real.log (Real.exp 1 * ((K : ℝ) * b * ((1 : ℕ) + 1))) ≤ √((K : ℝ) * b) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      S.StableTraining P 1 A ϱ Cx Cω Λ m → c₀ ≤ (S.toCV 1).s2 P → (∀ x k B ζ, |(S.toCV 1).φ x k B ζ| ≤ M) →
        OneFitWorks (S.toCV 1) P s M h κ₀ C (D * Λ ^ 11 * Real.log (Real.exp 1 * ((K : ℝ) * b * ((1 : ℕ) + 1))) ^ 3) := by
  obtain ⟨C₀, D, -, hD, H⟩ := EchoFit.tablesUpTo_of_one_step.{u, v, w} A ϱ Cx m
  obtain ⟨C, e1, H'⟩ := oneFit_of_tables.{u} hK hs0 hs1 M ((2 * m + 2) * Cx + Cω) hc₀ hκ
  refine ⟨C₀, D, C, hD, e1, ?_⟩
  intro b h Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ S hb h1 hlo hhi hS hs2 hM
  exact H' Z P b h (S.toCV 1) A _ hb (H Z Θ E P K b S Cω c₀ Λ hK hb hS hs2 h1 (2 * h)) hM hlo hhi

/-- **Any number of steps over a bounded learning time: one fit after a look is enough**, when every single readout has squared operator
norm at most `ρ √n`. `M` is any bound for the evaluation score. -/
theorem bounded_time_one_fit {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (M A ϱ ρ H₀ Cω : ℝ) {κ₀ c₀ : ℝ} (hκ : 0 ≤ κ₀)
    (hc₀ : 0 < c₀) : ∃ C₀ D C : ℝ, 1 ≤ D ∧ 0 ≤ C ∧ ∀ (b h : ℕ) (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (S : GDSpec Z Θ E K b) (T : ℕ), 2 ≤ b → C₀ ≤ √((K : ℝ) * b) →
      √((K : ℝ) * b) ≤ h → 4 * h ≤ b → S.PlainGD A → S.BoundedTime T H₀ → (sampleLaw K b P).real
        {x | ¬ (S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))} ≤ Cω / ((K : ℝ) * b) ^ 8 →
      c₀ ≤ (S.toCV T).s2 P → (∀ x k B ζ, |(S.toCV T).φ x k B ζ| ≤ M) →
        OneFitWorks (S.toCV T) P s M h κ₀ C (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨C₀, D, hD, H⟩ := EchoFit.tablesUpTo_of_bounded_time.{u, v, w} A ϱ ρ H₀
  obtain ⟨C, e1, H'⟩ := oneFit_of_tables.{u} hK hs0 hs1 M Cω hc₀ hκ
  refine ⟨C₀, D, C, hD, e1, ?_⟩
  intro b h Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ S T hb h1 hlo hhi hS hT hbad hs2 hM
  exact H' Z P b h (S.toCV T) A _ hb (H Z Θ E P K b S T Cω c₀ hK hb hS hT hbad hs2 h1 (2 * h)) hM hlo hhi

/-- The cost-weighted Brier score of a two-layer network is at most `max cost 1`. -/
theorem twoLayerNet_abs_le {d m K b : ℕ} (q : TwoSchedule d m K b) {cost : ℝ} (hcost : 0 ≤ cost) (T : ℕ) (x : Pt K b → Smp d) (k : Fin K)
    (B : Finset (Pt K b)) (ζ : Smp d) : |((twoLayerNet q cost).toCV T).φ x k B ζ| ≤ max cost 1 := costBrier_abs_le hcost _ _

/-- **Two-layer networks after one gradient step: one fit after a look is enough**, for every data law with sub-Gaussian features whose law is
symmetric about zero and with noisy labels. The network `∑ i, v_i tanh ⟨w_i, x⟩` has `m` hidden units, the inputs have dimension at most
`C₀ n`, both layers are trained on the logistic loss, and the evaluation is the cost-weighted Brier score with values in
`[0, max cost 1]`. -/
theorem two_layer_one_fit {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {κ₀ : ℝ} (hκ : 0 ≤ κ₀) (m : ℕ)
    (C₀ C₁ γ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hγ : 0 < γ) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) :
    ∃ B₀ D C : ℝ, 0 ≤ C ∧ ∀ (b h d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (q : TwoSchedule d m K b), 2 ≤ b →
      B₀ * Real.log (Real.exp 1 * ((K : ℝ) * b * ((1 : ℕ) + 1))) ≤ √((K : ℝ) * b) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → SubG C₁ P → SymmetricLaw (P.map Prod.fst) → NoisyLabel γ P → q.Bounded 1 V₀ W H₀ →
        OneFitWorks ((twoLayerNet q cost).toCV 1) P s (max cost 1) h κ₀ C
          (D * Real.log (Real.exp 1 * ((K : ℝ) * b * ((1 : ℕ) + 1))) ^ 3) := by
  have hc₀ : 0 < γ * ((cost - 1) / 4) ^ 2 := by
    have : (cost - 1) / 4 ≠ 0 := div_ne_zero (sub_ne_zero.2 hcost) (by norm_num)
    positivity
  obtain ⟨c, hc, A, ϱ, Λ, -, H⟩ := twoLayer_hypotheses m C₀ C₁ γ cost V₀ W H₀ hC₀ hC₁ hγ.le hcost0
  obtain ⟨D₀, D, C, -, e1, H'⟩ := one_step_one_fit.{0, 0, 0} hK hs0 hs1 (max cost 1) A ϱ (((m : ℝ) + 1) * max 2 (C₁ ^ 2))
    (Nat.factorial 8 : ℝ) Λ (2 * m) hκ hc₀
  refine ⟨D₀ * Λ ^ 6, D * Λ ^ 11, C, e1, ?_⟩
  intro b h d P _ q hb h1 hlo hhi hd hS hsym hn hs
  obtain ⟨hst, hs2, e, -, -, -⟩ := H K b d P q 1 hK hb hd hS hsym hn hs
  have hM := twoLayerNet_abs_le q hcost0 1
  rw [e] at hM ⊢
  exact H' b h (Smp d) (TwoPar d m) (TwoRd m) P (twoLayer c hc q cost) hb h1 hlo hhi hst hs2 hM

/-- **Two-layer networks trained with any number of steps: one fit after a look is enough**, for every data law with sub-Gaussian features
whose law is symmetric about zero and with noisy labels, in dimension at most `C₀ √n`. The training loss is not convex in the weights; the
step sizes sum to at most `H₀`, the number of steps is arbitrary. The evaluation score has values in `[0, max cost 1]`. -/
theorem two_layer_steps_one_fit {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {κ₀ : ℝ} (hκ : 0 ≤ κ₀) (m : ℕ)
    (C₀ C₁ γ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hγ : 0 < γ) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) :
    ∃ B₀ D C : ℝ, 1 ≤ D ∧ 0 ≤ C ∧ ∀ (b h d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (q : TwoSchedule d m K b) (T : ℕ), 2 ≤ b →
      B₀ ≤ √((K : ℝ) * b) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b → (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → SubG C₁ P →
      SymmetricLaw (P.map Prod.fst) → NoisyLabel γ P → q.Bounded T V₀ W H₀ →
        OneFitWorks ((twoLayerNet q cost).toCV T) P s (max cost 1) h κ₀ C (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  have hc₀ : 0 < γ * ((cost - 1) / 4) ^ 2 := by
    have : (cost - 1) / 4 ≠ 0 := div_ne_zero (sub_ne_zero.2 hcost) (by norm_num)
    positivity
  obtain ⟨c, hc, A, ϱ, Λ, -, H⟩ := twoLayer_hypotheses m C₀ C₁ γ cost V₀ W H₀ hC₀ hC₁ hγ.le hcost0
  obtain ⟨D₀, D, C, hD, e1, H'⟩ := bounded_time_one_fit.{0, 0, 0} hK hs0 hs1 (max cost 1) A ϱ (max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1))) H₀
    ((Nat.factorial 8 : ℝ) + 2 * (Nat.factorial 18 : ℝ)) hκ hc₀
  refine ⟨D₀, D, C, hD, e1, ?_⟩
  intro b h d P _ q T hb h1 hlo hhi hd hS hsym hn hs
  have hn1 : 1 ≤ (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hd' : (d : ℝ) ≤ C₀ * ((K : ℝ) * b) := hd.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩) hC₀)
  obtain ⟨hst, hs2, e, -, -, -⟩ := H K b d P q T hK hb hd' hS hsym hn hs
  have hM := twoLayerNet_abs_le q hcost0 T
  rw [e] at hM ⊢
  refine H' b h (Smp d) (TwoPar d m) (TwoRd m) P (twoLayer c hc q cost) T hb h1 hlo hhi hst.plain ⟨hs.keep_le, hs.sum_lr⟩ ?_ hs2 hM
  have h0 : {x | ¬ (twoLayer c hc q cost).BoundedStack ϱ x} ⊆ {x | ¬ ((twoLayer c hc q cost).BoundedStack ϱ x
      ∧ ∀ k, (twoLayer c hc q cost).BoundedAmplification T Λ x k)} := fun x hx h => hx h.1
  have h2 := (measureReal_mono (μ := sampleLaw K b P) h0 (measure_ne_top _ _)).trans hst.event
  have h3 := EchoFit.BlkD.prob_twoRead_gt_le (K := K) (b := b) hC₁ hS hn1 hd m
  rw [add_div]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add h2 h3))
  intro x hx
  by_cases h : (twoLayer c hc q cost).BoundedStack ϱ x
  · exact Or.inr fun h' => hx ⟨h, h'⟩
  · exact Or.inl h

end OneFit
