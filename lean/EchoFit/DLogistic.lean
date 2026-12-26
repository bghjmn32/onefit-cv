import CVNet.StableTraining.LogisticHeadInterval
import EchoFit.DUse
import EchoFit.DConvex
/-! # A few extra fits for ridge-penalised convex training

* `convex_decay_few_fits`: gradient training on losses that are convex in the readout, with a ridge penalty, for any number of
  steps and any total learning time.
* `ridge_logistic_few_fits`: ridge-penalised logistic regression on sub-Gaussian features in dimension at most `C₀ √n`.
* `ridge_logistic_two_more_fits_gauss`: Gaussian features and noisy labels from any teacher; no hypothesis is left. -/

open MeasureTheory ProbabilityTheory Finset Module CVNet

namespace EchoFit
universe u v w

/-- **Convex training with a ridge penalty: a few extra fits are enough**, for any number of steps and any total learning time, when
every single readout has squared operator norm at most `ρ √n`. The constants depend on the penalty `lam`, not on the number of
steps or on the step sizes. -/
theorem convex_decay_few_fits {K : ℕ} (hK : 2 ≤ K) (a κ₀ A ϱ ρ lam Cω : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C₀ κ C₁ C₂ : ℝ, 1 ≤ κ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (b h : ℕ) (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (S : GDSpec Z Θ E K b) (T : ℕ), 2 ≤ b → C₀ ≤ √((K : ℝ) * b) →
      30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      S.PlainGD A → S.ConvexDecay T A ϱ lam → (sampleLaw K b P).real
        {x | ¬ (S.BoundedStack ϱ x ∧ ∀ p, ‖S.read (x p)‖ ^ 2 ≤ ρ * √((K : ℝ) * b))} ≤ Cω / ((K : ℝ) * b) ^ 8 →
      c₀ ≤ (S.toCV T).s2 P → FewFits (S.toCV T) P h κ₀ C₁ C₂ (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨C₀, κ, hκ, H⟩ := tablesUpTo_of_convex_decay.{u, v, w} A ϱ ρ lam
  obtain ⟨C₁, C₂, e1, e2, H'⟩ := fewFits_of_tables.{u} hK a A c₀ Cω κ₀ hc₀
  refine ⟨C₀, κ, C₁, C₂, hκ, e1, e2, ?_⟩
  intro b h Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ S T hb h1 hbig hsmall hS hT hbad hs2
  obtain ⟨Tb⟩ := H Z Θ E P K b S T Cω c₀ hK hb hS hT hbad hs2 h1 (2 * h)
  exact H' Z P b h (S.toCV T) _ hb Tb hbig hsmall

namespace BlkD

/-- In dimension at most `C₀ √n` all feature vectors have squared norm of order `√n`, outside an event of probability `O(n⁻⁸)`. -/
theorem prob_feat_gt_le {d K b : ℕ} {C₀ C₁ : ℝ} (hC₁ : 0 < C₁) {P : Measure (Smp d)} [IsProbabilityMeasure P]
    (hP : SubG C₁ P) (hn : 1 ≤ (K : ℝ) * b) (hd : (d : ℝ) ≤ C₀ * √((K : ℝ) * b)) :
    (sampleLaw K b P).real {x | ¬ ∀ p, ‖feat_dot d (x p)‖ ^ 2 ≤ max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1)) * √((K : ℝ) * b)}
      ≤ 2 * (Nat.factorial 18 : ℝ) / ((K : ℝ) * b) ^ 8 := by
  refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans (prob_twoRead_gt_le hC₁ hP hn hd 1)
  intro h
  refine hx fun p => le_trans ?_ (h p)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun θ => ?_
  -- the features are the first hidden inputs of a network with one hidden unit
  obtain ⟨y, hy⟩ : ∃ y : TwoPar d 1, y = WithLp.toLp 2 (Sum.elim (fun ij => θ ij.2) fun _ => 0) := ⟨_, rfl⟩
  have e0 : ∀ i, hiddenRow y i = θ := fun i => by rw [hy]; ext j; rfl
  have e1 : ∀ i : Fin 1, y (.inr i) = 0 := fun i => by rw [hy]; rfl
  have e2 : ‖y‖ = ‖θ‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
    rw [norm_sq_twoPar]; simp [e0, e1])
  have e3 : ‖twoRead d 1 (x p).1 y‖ = ‖feat_dot d (x p) θ‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
      rw [norm_sq_twoRead, feat_dot_apply]; simp [e0, e1])
  rw [← e2, ← e3]
  exact (twoRead d 1 (x p).1).le_opNorm y

end BlkD

/-- **Ridge-penalised logistic regression: a few extra fits are enough**, for every data law with sub-Gaussian features whose law is
symmetric about zero and with noisy labels, in dimension at most `C₀ √n`. The head is trained for any number of steps, with any
step sizes in `[0, η₀]`, any batches with weights in `[0, W]` and any initial value; the evaluation is the cost-weighted Brier
score. -/
theorem ridge_logistic_few_fits {K : ℕ} (hK : 2 ≤ K) (a κ₀ C₀ C₁ γ cost lam W : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hγ : 0 < γ)
    (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) (hlam : 0 < lam) : ∃ η₀ B₀ κ B₁ B₂ : ℝ, 0 < η₀ ∧ 1 ≤ κ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
    ∀ (b h d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (q : HeadSchedule d K b) (T : ℕ), 2 ≤ b →
      B₀ ≤ √((K : ℝ) * b) → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → SubG C₁ P → SymmetricLaw (P.map Prod.fst) → NoisyLabel γ P →
      (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) → (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) →
        FewFits ((logisticHead q lam cost).toCV T) P h κ₀ B₁ B₂ (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  have hc₀ : 0 < γ * ((cost - 1) / 4) ^ 2 := by
    have : (cost - 1) / 4 ≠ 0 := div_ne_zero (sub_ne_zero.2 hcost) (by norm_num)
    positivity
  obtain ⟨A₀, hA0, hA₀⟩ := exists_logistic_bound cost
  set A := max A₀ W with hA
  set ϱ := stackConst C₀ C₁ with hϱ
  have hstep : 0 < lam + 2 * A ^ 2 * ϱ ^ 2 := by positivity
  obtain ⟨D₀, κ, D₁, D₂, hκ, e1, e2, H'⟩ := convex_decay_few_fits.{0, 0, 0} hK a κ₀ A ϱ (max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1))) lam
    ((Nat.factorial 8 : ℝ) + 2 * (Nat.factorial 18 : ℝ)) hc₀
  refine ⟨(lam + 2 * A ^ 2 * ϱ ^ 2)⁻¹, D₀, κ, D₁, D₂, inv_pos.2 hstep, hκ, e1, e2, ?_⟩
  intro b h d P _ q T hb h1 hbig hsmall hd hS hsym hn hlr hwt
  have hn1 : 1 ≤ (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hd' : (d : ℝ) ≤ C₀ * ((K : ℝ) * b) := hd.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩) hC₀)
  have hplain := logisticHead_plainGD (lam := lam) hA₀ (fun t => (hlr t).1) hwt
  have hcd : (logisticHead q lam cost).ConvexDecay T A ϱ lam := logisticHead_convexDecay hlam (fun t => by
    have := mul_le_mul_of_nonneg_right (hlr t).2 hstep.le
    rwa [inv_mul_cancel₀ hstep.ne'] at this) fun k t s => (hwt k t s).1
  refine H' b h (Smp d) (EuclideanSpace ℝ (Fin d)) ℝ P (logisticHead q lam cost) T hb h1 hbig hsmall hplain hcd ?_
    (logisticHead_s2_ge hcost0 hsym hγ.le hn (by omega) (by omega) T)
  have h3 : (sampleLaw K b P).real {x | ¬ (logisticHead q lam cost).BoundedStack ϱ x} ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 :=
    hS.prob_stack_gt_le hC₀ hC₁ (by linarith) hd'
  have h2 := BlkD.prob_feat_gt_le (K := K) (b := b) hC₁ hS hn1 hd
  rw [add_div]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add h3 h2))
  intro x hx
  by_cases h : (logisticHead q lam cost).BoundedStack ϱ x
  · exact Or.inr fun h' => hx ⟨h, h'⟩
  · exact Or.inl h

/-- **Logistic regression with a ridge penalty, trained on Gaussian features: two extra fits are enough, with nothing left to
assume.** The labels come from any measurable teacher `y₀` and are flipped with probability `ρ ∈ (0, 1)`. All folds start from the
same point and all samples have the same weight at a step; the number of steps is arbitrary. -/
theorem ridge_logistic_two_more_fits_gauss {K : ℕ} (hK : 2 ≤ K) (a κ₀ C₀ C₁ ρ cost lam W : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) (hlam : 0 < lam) :
    ∃ η₀ B₀ κ B₁ : ℝ, 0 < η₀ ∧ 1 ≤ κ ∧ 0 ≤ B₁ ∧
    ∀ (b h d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : HeadSchedule d K b) (θ₀ : EuclideanSpace ℝ (Fin d)) (w : ℕ → ℝ)
      (T : ℕ), 2 ≤ b → B₀ ≤ √((K : ℝ) * b) → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → Measurable y₀ → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) → (∀ t, 0 ≤ w t ∧ w t ≤ W) →
      (∀ k, q.init k = θ₀) → (∀ k t s, q.wt k t s = w t) → ∀ k k' : Fin K, k ≠ k' →
        Reads ((logisticHead q lam cost).toCV T) (gaussTeacher d C₁ y₀ ρ) (diceLaw b)
          (fun s => Chat ((logisticHead q lam cost).toCV T) h k k' s.1 s.2) κ₀ B₁
          ((κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ 5 * (1 / √(h : ℝ)))
          ((κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨η₀, B₀, κ, B₁, B₂, h1, h2, h3, -, H⟩ := ridge_logistic_few_fits hK a κ₀ C₀ C₁ (ρ * (1 - ρ)) cost lam W hC₀ hC₁
    (mul_pos hρ0 (by linarith)) hcost0 hcost hlam
  refine ⟨η₀, B₀, κ, B₁, h1, h2, h3, ?_⟩
  intro b h d y₀ q θ₀ w T hb hB hbig hsmall hd hy hlr hw hi hwt k k' hkk
  obtain ⟨hP, hS, hsym, hn⟩ := gaussTeacher_facts hC₁ hy hρ0.le hρ1.le
  exact (H b h d (gaussTeacher d C₁ y₀ ρ) q T hb hB hbig hsmall hd hS hsym hn hlr fun k t s => by rw [hwt]; exact hw t).two
    (gd_equalPairs (logisticHead q lam cost) (gaussTeacher d C₁ y₀ ρ) T (θ₀ := θ₀) (a := w) hi hwt) k k' hkk

end EchoFit
