import OneFit.FConvex
/-! # One fit after a look, for logistic regression

* `exact_logistic_foldSymmetric`: the minimiser of the penalised logistic loss is unique, so with equal sample weights all folds are treated
  alike and `K` fits in total are enough.
* `exact_ridge_logistic_one_fit_brier`: exact logistic regression scored by the Brier score, without an assumption on the variance.
* `ridge_logistic_one_fit_gauss`: gradient training on Gaussian features with noisy labels from any teacher; nothing is left to assume.
* `ridge_softmax_one_fit`: a linear classifier with any number of classes on frozen features. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Module CVNet
open EchoFit (EqualPairs FoldSymmetric Reads logisticObjective)

namespace OneFit

namespace BlkF
variable {d K b : ℕ} {w : Fin K → Pt K b → ℝ} {lam : ℝ} {x : Pt K b → Smp d} {k : Fin K} {B : Finset (Pt K b)}

/-- The logistic loss is convex along a segment. -/
theorem logis_midpoint (y : Bool) (a c : ℝ) : 2 * logis y ((a + c) / 2) ≤ logis y a + logis y c := by
  have e1 : Real.exp a = Real.exp (a / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have e2 : Real.exp c = Real.exp (c / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have e3 : Real.exp ((a + c) / 2) = Real.exp (a / 2) * Real.exp (c / 2) := by rw [← Real.exp_add]; ring_nf
  have h1 : (1 + Real.exp ((a + c) / 2)) ^ 2 ≤ (1 + Real.exp a) * (1 + Real.exp c) := by
    rw [e1, e2, e3]; nlinarith [sq_nonneg (Real.exp (a / 2) - Real.exp (c / 2))]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at h2
  push_cast at h2
  unfold logis
  have h3 : lab y * ((a + c) / 2) = (lab y * a + lab y * c) / 2 := by ring
  linarith

/-- The penalised training objective is strongly convex. -/
theorem objective_midpoint (hw : ∀ s, 0 ≤ w k s) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    2 * logisticObjective w lam x k B ((1 / 2 : ℝ) • (θ₁ + θ₂)) + lam / 4 * ‖θ₁ - θ₂‖ ^ 2
      ≤ logisticObjective w lam x k B θ₁ + logisticObjective w lam x k B θ₂ := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast Fin.pos k
  have hc : 0 ≤ (((K : ℝ) - 1) * b)⁻¹ := inv_nonneg.2 (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have h1 : ∑ s ∈ GDSpec.trainPts k B, 2 * (w k s * logis (x s).2 (inner ℝ (x s).1 ((1 / 2 : ℝ) • (θ₁ + θ₂))))
      ≤ ∑ s ∈ GDSpec.trainPts k B, (w k s * logis (x s).2 (inner ℝ (x s).1 θ₁) + w k s * logis (x s).2 (inner ℝ (x s).1 θ₂)) := by
    refine Finset.sum_le_sum fun s _ => ?_
    have e : (inner ℝ (x s).1 ((1 / 2 : ℝ) • (θ₁ + θ₂)) : ℝ) = (inner ℝ (x s).1 θ₁ + inner ℝ (x s).1 θ₂) / 2 := by
      rw [inner_smul_right, inner_add_right]; ring
    rw [e]
    calc _ = w k s * (2 * logis (x s).2 ((inner ℝ (x s).1 θ₁ + inner ℝ (x s).1 θ₂) / 2)) := by ring
      _ ≤ w k s * (logis (x s).2 (inner ℝ (x s).1 θ₁) + logis (x s).2 (inner ℝ (x s).1 θ₂)) :=
        mul_le_mul_of_nonneg_left (logis_midpoint _ _ _) (hw s)
      _ = _ := by ring
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hc
  have h3 := parallelogram_law_with_norm ℝ θ₁ θ₂
  have h4 : ‖(1 / 2 : ℝ) • (θ₁ + θ₂)‖ ^ 2 = (‖θ₁‖ ^ 2 + ‖θ₂‖ ^ 2) / 2 - ‖θ₁ - θ₂‖ ^ 2 / 4 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linarith
  unfold logisticObjective
  rw [h4]
  linarith

/-- **The minimiser of the penalised logistic loss is unique.** -/
theorem minimiser_unique (hlam : 0 < lam) (hw : ∀ s, 0 ≤ w k s) {θ₁ θ₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : ∀ θ, logisticObjective w lam x k B θ₁ ≤ logisticObjective w lam x k B θ)
    (h2 : ∀ θ, logisticObjective w lam x k B θ₂ ≤ logisticObjective w lam x k B θ) : θ₁ = θ₂ := by
  have h := objective_midpoint (lam := lam) (x := x) (B := B) hw θ₁ θ₂
  have h3 := h1 ((1 / 2 : ℝ) • (θ₁ + θ₂))
  have h4 := h2 ((1 / 2 : ℝ) • (θ₁ + θ₂))
  have h5 : lam / 4 * ‖θ₁ - θ₂‖ ^ 2 ≤ 0 := by linarith
  have h6 : ‖θ₁ - θ₂‖ ^ 2 ≤ 0 := by
    by_contra h7
    linarith [mul_pos (by linarith : 0 < lam / 4) (not_le.mp h7)]
  have h7 : ‖θ₁ - θ₂‖ = 0 := by nlinarith [norm_nonneg (θ₁ - θ₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h7)

/-- Relabelling the folds relabels the training problems, when all samples have the same weight. -/
theorem objective_relabel {a : ℝ} (hw : ∀ k s, w k s = a) (σ : Equiv.Perm (Fin K)) (θ : EuclideanSpace ℝ (Fin d)) :
    logisticObjective w lam (fun p => x (σ p.1, p.2)) k ∅ θ = logisticObjective w lam x (σ k) ∅ θ := by
  have e : GDSpec.trainPts (σ k) (∅ : Finset (Pt K b)) = (GDSpec.trainPts k ∅).map (EchoFit.BlkD.relabel b σ).toEmbedding := by
    ext p
    simp only [GDSpec.trainPts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, Finset.notMem_empty,
      not_false_eq_true, and_true]
    exact not_congr (Equiv.symm_apply_eq σ).symm
  unfold logisticObjective
  rw [e, Finset.sum_map]
  simp only [hw]
  rfl

end BlkF

open BlkF

/-- **Exact logistic regression with equal sample weights treats all folds alike.** So one pair of folds can be read with one more fit,
and also with the last of `K` fits in total. -/
theorem exact_logistic_foldSymmetric {d K b : ℕ} {w : Fin K → Pt K b → ℝ} {a lam cost : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam)
    (hw : ∀ k s, w k s = a) {L : CVArray (Smp d) K b} {fit : (Pt K b → Smp d) → Fin K → Finset (Pt K b) → EuclideanSpace ℝ (Fin d)}
    (hfit : ∀ x k B θ, logisticObjective w lam x k B (fit x k B) ≤ logisticObjective w lam x k B θ)
    (hL : ∀ x k B ζ, L.φ x k B ζ = costBrier cost ζ.2 (inner ℝ ζ.1 (fit x k B))) : FoldSymmetric L := by
  intro σ x k ζ
  rw [hL, hL]
  have h : fit (fun p => x (σ p.1, p.2)) k ∅ = fit x (σ k) ∅ := by
    refine minimiser_unique (w := w) (x := x) (k := σ k) (B := ∅) hlam (fun s => (hw _ s).symm ▸ ha) (fun θ => ?_) (hfit x (σ k) ∅)
    rw [← objective_relabel hw σ, ← objective_relabel hw σ]
    exact hfit _ k ∅ θ
  rw [h]

/-- **Exact ridge-penalised logistic regression scored by the Brier score: one fit after a look is enough**, without an assumption on the
variance: the labels are noisy, and the expected cross-validated score is below the chance level `1 / 4` by at least `μ`. The Brier score
lies between `0` and `1`, so the algorithm uses `M = 1`. -/
theorem exact_ridge_logistic_one_fit_brier {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {κ₀ : ℝ} (hκ : 0 ≤ κ₀)
    (C₀ C₁ γ μ lam W : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hγ : 0 < γ) (hμ : 0 < μ) (hlam : 0 < lam) :
    ∃ B₀ D C : ℝ, 1 ≤ D ∧ 0 ≤ C ∧
    ∀ (b h d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (w : Fin K → Pt K b → ℝ) (L : CVArray (Smp d) K b)
      (fit : (Pt K b → Smp d) → Fin K → Finset (Pt K b) → EuclideanSpace ℝ (Fin d)), 2 ≤ b →
      B₀ ≤ √((K : ℝ) * b) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → SubG C₁ P → NoisyLabel γ P → (∀ k s, 0 ≤ w k s ∧ w k s ≤ W) →
      (∀ x k B θ, logisticObjective w lam x k B (fit x k B) ≤ logisticObjective w lam x k B θ) →
      (∀ x k B ζ, L.φ x k B ζ = brier ζ.2 (inner ℝ ζ.1 (fit x k B))) → ∫ x, L.Rhat x ∂sampleLaw K b P ≤ 1 / 4 - μ →
        OneFitWorks L P s 1 h κ₀ C (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  obtain ⟨B₀, D, C, h2, h3, H⟩ := exact_ridge_logistic_one_fit hK hs0 hs1 hκ C₀ C₁ 1 lam W (c₀ := 4 * γ * μ ^ 2) hC₀ hC₁ zero_le_one
    hlam (by positivity)
  refine ⟨B₀, D, C, h2, h3, ?_⟩
  intro b h d P _ w L fit hb hB hlo hhi hd hS hN hw hfit hL hbeat
  have hM : ∀ x k B ζ, |L.φ x k B ζ| ≤ max 1 1 := fun x k B ζ => by
    rw [hL, ← costBrier_one]; exact costBrier_abs_le zero_le_one _ _
  have H' := H b h d P w L fit hb hB hlo hhi hd hS hw hfit (fun x k B ζ => by rw [hL, costBrier_one]) ?_
  · rwa [max_self] at H'
  obtain ⟨π, hπ, hγπ⟩ := hN
  have hr : ∀ x k ξ, 2 * (1 / 4 : ℝ) ≤ L.φ x k ∅ (ξ, true) + L.φ x k ∅ (ξ, false) := fun x k ξ => by
    rw [hL, hL]
    show _ ≤ ((1 + Real.exp (-inner ℝ ξ (fit x k ∅)))⁻¹ - 1) ^ 2 + ((1 + Real.exp (-inner ℝ ξ (fit x k ∅)))⁻¹ - 0) ^ 2
    generalize (1 + Real.exp (-inner ℝ ξ (fit x k ∅)))⁻¹ = t
    nlinarith [sq_nonneg (2 * t - 1)]
  exact L.s2_ge_of_beats_chance hM (by omega) (by omega) hπ hγ.le hγπ hr hμ.le hbeat

/-- **Logistic regression with a ridge penalty, trained on Gaussian features: one fit after a look is enough, with nothing left to
assume.** The labels come from any measurable teacher `y₀` and are flipped with probability `ρ ∈ (0, 1)`. All folds start from the same
point and all samples have the same weight at a step; the number of steps is arbitrary. First statement: `K + 1` fits in total, for the
average risk of the `K` models. Second statement: `K` fits in total, for the average risk of the models of the folds other than `k'`. -/
theorem ridge_logistic_one_fit_gauss {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {κ₀ : ℝ} (hκ : 0 ≤ κ₀)
    (C₀ C₁ ρ cost lam W : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1)
    (hlam : 0 < lam) : ∃ η₀ B₀ D C : ℝ, 0 < η₀ ∧ 1 ≤ D ∧ 0 ≤ C ∧
    ∀ (b h d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : HeadSchedule d K b) (θ₀ : EuclideanSpace ℝ (Fin d)) (w : ℕ → ℝ)
      (T : ℕ), 2 ≤ b → B₀ ≤ √((K : ℝ) * b) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → Measurable y₀ → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) → (∀ t, 0 ≤ w t ∧ w t ≤ W) →
      (∀ k, q.init k = θ₀) → (∀ k t s, q.wt k t s = w t) → ∀ k k' : Fin K, k ≠ k' →
        Reads ((logisticHead q lam cost).toCV T) (gaussTeacher d C₁ y₀ ρ) (dice b)
          (fun y => Cone ((logisticHead q lam cost).toCV T) s (max cost 1) h k k' y.1 y.2) κ₀ C
          (rate K b h (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b))))) ((D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ 4 / √((K : ℝ) * b)) ∧
        ReadsOff ((logisticHead q lam cost).toCV T) (gaussTeacher d C₁ y₀ ρ) k' (dice b)
          (fun y => ConeOff ((logisticHead q lam cost).toCV T) s (max cost 1) h k k' y.1 y.2) κ₀ C
          (rate K b h (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b))))) ((D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ 4 / √((K : ℝ) * b)) := by
  obtain ⟨η₀, B₀, D, C, h1, h2, h3, H⟩ := ridge_logistic_one_fit hK hs0 hs1 hκ C₀ C₁ (ρ * (1 - ρ)) cost lam W hC₀ hC₁
    (mul_pos hρ0 (by linarith)) hcost0 hcost hlam
  refine ⟨η₀, B₀, D, C, h1, h2, h3, ?_⟩
  intro b h d y₀ q θ₀ w T hb hB hlo hhi hd hy hlr hw hi hwt k k' hkk
  obtain ⟨hP, hS, hsym, hn⟩ := gaussTeacher_facts hC₁ hy hρ0.le hρ1.le
  have hF : FoldSymmetric ((logisticHead q lam cost).toCV T) := gd_foldSymmetric (logisticHead q lam cost) T (θ₀ := θ₀) (a := w) hi hwt
  have W' := H b h d (gaussTeacher d C₁ y₀ ρ) q T hb hB hlo hhi hd hS hsym hn hlr fun k t s => by rw [hwt]; exact hw t
  exact ⟨W'.one (EchoFit.equalPairs_of_foldSymmetric _ _ hF) k k' hkk, W'.last hF k k' hkk⟩

/-- **Softmax regression with a ridge penalty on frozen features: one fit after a look is enough**, for every law with sub-Gaussian
features and label noise at least `γ` in every class, in dimension at most `C₀ √n`. The classifier is trained for any number of steps, with
any step sizes in `[0, η₀]`, any batches with weights in `[0, W]` and any initial values, and evaluated by the multiclass Brier score, which
is at most `2`; its expected cross-validated score is below the chance level `1 - 1 / C` by at least `μ`. -/
theorem ridge_softmax_one_fit {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {κ₀ : ℝ} (hκ : 0 ≤ κ₀) (C : ℕ)
    (C₀ C₁ γ μ lam W : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hγ : 0 < γ) (hμ : 0 < μ) (hlam : 0 < lam) :
    ∃ η₀ B₀ D C₂ : ℝ, 0 < η₀ ∧ 1 ≤ D ∧ 0 ≤ C₂ ∧
    ∀ (b h d : ℕ) (P : Measure (ClassSample d C)) [IsProbabilityMeasure P] (q : ClassSchedule d C K b) (T : ℕ), 2 ≤ b →
      B₀ ≤ √((K : ℝ) * b) → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → SubGFeatures C₁ P → NoisyClass γ P →
      (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) → (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) →
      ∫ x, ((softmaxHead q lam).toCV T).Rhat x ∂sampleLaw K b P ≤ (1 - 1 / C) - μ →
        OneFitWorks ((softmaxHead q lam).toCV T) P s 2 h κ₀ C₂ (D * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  have hc₀ : 0 < γ * μ ^ 2 := by positivity
  obtain ⟨A₀, hA0, hA₀⟩ := exists_softmax_bound C
  set A := max A₀ W with hA
  set ϱ := stackConst C₀ C₁ with hϱ
  have hstep : 0 < lam + 2 * A ^ 2 * ϱ ^ 2 := by positivity
  obtain ⟨D₀, D, C₂, hD, e1, H'⟩ := convex_decay_one_fit.{0, 0, 0} hK hs0 hs1 2 A ϱ (max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1))) lam
    ((Nat.factorial 8 : ℝ) + 2 * (Nat.factorial 18 : ℝ)) hκ hc₀
  refine ⟨(lam + 2 * A ^ 2 * ϱ ^ 2)⁻¹, D₀, D, C₂, inv_pos.2 hstep, hD, e1, ?_⟩
  intro b h d P _ q T hb h1 hlo hhi hd hS hN hlr hwt hbeat
  have hn1 : 1 ≤ (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hd' : (d : ℝ) ≤ C₀ * ((K : ℝ) * b) := hd.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩) hC₀)
  have hplain : (softmaxHead q lam).PlainGD A :=
    { mom_zero := fun _ => rfl
      ext_zero := fun _ => rfl
      lr_nonneg := fun t => (hlr t).1
      wt_le := fun k t s => by
        show |q.wt k t s| ≤ _
        rw [abs_of_nonneg (hwt k t s).1]; exact (hwt k t s).2.trans (le_max_right _ _)
      grad_smooth := fun z => (boundedC3_softGrad z.2).smooth
      grad_le := fun z e i hi => (hA₀ z.2 e i hi).1.trans (le_max_left _ _)
      score_smooth := fun z => (boundedC3_softScore z.2).smooth
      score_le := fun z e i hi => (hA₀ z.2 e i hi).2.trans (le_max_left _ _) }
  have hcd : (softmaxHead q lam).ConvexDecay T A ϱ lam :=
    { lam_pos := hlam
      keep_eq := fun _ _ => rfl
      wt_nonneg := fun k t s => (hwt k t s).1
      symm := fun z e u v => by
        show (inner ℝ (fderiv ℝ (softGrad z.2) e u) v : ℝ) = inner ℝ u (fderiv ℝ (softGrad z.2) e v)
        rw [fderiv_softGrad]; exact softDeriv_symm _ u v
      psd := fun z e u => by
        have : Nonempty (Fin C) := ⟨z.2⟩
        show 0 ≤ (inner ℝ (fderiv ℝ (softGrad z.2) e u) u : ℝ)
        rw [fderiv_softGrad]; exact softDeriv_psd (softProb_nonneg e) (sum_softProb e) u
      step := fun t _ => by
        have := mul_le_mul_of_nonneg_right (hlr t).2 hstep.le
        rwa [inv_mul_cancel₀ hstep.ne'] at this }
  have hs2 := EchoFit.BlkD.softmaxHead_s2_ge hplain hN hγ.le hμ.le (by omega) (by omega) T hbeat
  refine H' b h (ClassSample d C) (ClassPar d C) (Logits C) P (softmaxHead q lam) T hb h1 hlo hhi hplain hcd ?_ hs2
    fun x k B ζ => brierC_bdd _ _
  have h3 : (sampleLaw K b P).real {x | ¬ (softmaxHead q lam).BoundedStack ϱ x} ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 :=
    hS.prob_stack_gt_le hC₀ hC₁ (by linarith) hd'
  have h2 := EchoFit.BlkD.prob_classRead_gt_le (K := K) (b := b) hC₁ hS hn1 hd
  rw [add_div]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add h3 h2))
  intro x hx
  by_cases h : (softmaxHead q lam).BoundedStack ϱ x
  · exact Or.inr fun h' => hx ⟨h, h'⟩
  · exact Or.inl h

end OneFit
