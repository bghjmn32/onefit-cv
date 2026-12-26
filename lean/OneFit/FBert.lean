import OneFit.FTransformer
/-! # BERT-Mini with AdamW: an instance without any hypothesis left -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Function CVNet
open EchoFit (FoldSymmetric Reads)

namespace OneFit

/-- **An instance without any hypothesis left.** BERT-Mini with two classes, all parameters trained by full-batch AdamW for `T` steps with a
positive constant learning rate, weight decay `0.01`, `β₁ = 0.9`, `β₂ = 0.999`, scored by the Brier score: there are a law of (input, label),
a checkpoint, a learning rate `r > 0` and constants such that for all fold sizes `b ≥ 2`, all group sizes `√n ≤ h ≤ b / 4` and every pair of
folds: one more fit gives the guarantee `Reads` for the average risk of the `K` models, and `K` fits in total give the guarantee `ReadsOff`
for the average risk of the models of the folds other than `q`. -/
theorem bert_mini_one_fit_instance (N : ℕ) (hN : 0 < N) (cls : Fin 30522) (K T : ℕ) (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {ε : ℝ} (hε : 0 < ε) {κ₀ : ℝ} (hκ : 0 ≤ κ₀) : ∃ (P : Measure (TfSide (bertMini N 2) × Fin 2)) (_ : IsProbabilityMeasure P)
      (θ₀ : EuclideanSpace ℝ (bertMiniPlan N 2).Ix) (r D C : ℝ), 0 < r ∧ 1 ≤ D ∧ 0 ≤ C ∧ ∀ (b h : ℕ), 2 ≤ b →
        √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
        let U := tfAdamW (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) false (bertMiniBase N 2) ε (standardAdamW _ r)
          (fun _ => θ₀) (fun (k : Fin K) _ => GDSpec.trainPts (b := b) k ∅)
        let ℓ := D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))
        ∃ hU : U.Regular T, ∀ k q : Fin K, k ≠ q →
          Reads (U.cv T hU) P (dice b) (fun y => Cone (U.cv T hU) s 2 h k q y.1 y.2) κ₀ C (rate K b h ℓ) (ℓ ^ 4 / √((K : ℝ) * b)) ∧
          ReadsOff (U.cv T hU) P q (dice b) (fun y => ConeOff (U.cv T hU) s 2 h k q y.1 y.2) κ₀ C (rate K b h ℓ)
            (ℓ ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨P, init₀, r, iP, hn, hcls, hi, hr, h⟩ := bert_mini_adamw_nonvacuous N hN cls false hε T (A := 1) zero_le_one
  have hr0 : 0 < min r 1 := lt_min hr one_pos
  have hq : (standardAdamW (bertMiniPlan N 2).Ix (min r 1)).Bdd T 1 := standardAdamW_bdd _ hr0 (min_le_right _ _) T
  obtain ⟨D, C, hD, e1, H⟩ := bert_mini_one_fit N 2 cls K T hK hs0 hs1 hε 1 1 2 (κ₀ := κ₀) (γ := 1 / 4) (μ := 1 / 20) hκ (by norm_num)
    (by norm_num)
  refine ⟨P, iP, init₀, min r 1, D, C, hr0, hD, e1, fun b g hb hlo hhi => ?_⟩
  have hU := tfAdamW_regular (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) false (bertMiniBase N 2) hε hq
    (fun _ : Fin K => init₀) (fun (k : Fin K) _ => GDSpec.trainPts (b := b) k ∅)
  have h1 := H b g hb hlo hhi P hn hcls (standardAdamW _ (min r 1)) hq (fun _ => init₀) (fun k _ => GDSpec.trainPts k ∅)
    (fun _ => hi) (trainBatches_full hK (by omega) T)
  have hF := optimizer_foldSymmetric _ hU (fun _ _ => rfl) EchoFit.sameBatches_full
  have hbeat := h K b (by omega) (by omega) (standardAdamW _ (min r 1)) hq (fun t _ => by
    show |min r 1| ≤ r
    rw [abs_of_pos hr0]
    exact min_le_left _ _) fun (k : Fin K) _ => GDSpec.trainPts (b := b) k ∅
  have W := h1.2.2 hbeat
  exact ⟨hU, fun k q hkq => ⟨W.one (EchoFit.equalPairs_of_foldSymmetric _ P hF) k q hkq, W.last hF k q hkq⟩⟩

end OneFit
