import CVNet.StableTraining.SoftmaxHead
import CVNet.Transformer.MulticlassNoise
import EchoFit.DLogistic
/-! # A few extra fits for a linear classifier on frozen features

`ridge_softmax_few_fits`: softmax regression with a ridge penalty on frozen features, any number of classes, any number of steps and
any learning time. If the labels are noisy and the classifier beats the chance level, a few extra fits are enough. -/

open MeasureTheory ProbabilityTheory Finset Module CVNet

namespace EchoFit

namespace BlkD

/-- The readout of the linear classifier is at most as large as the feature vector. -/
theorem norm_classRead_le {d C : ℕ} (z : ClassSample d C) : ‖classRead d C z.1‖ ≤ ‖feat_dot d (forgetLabel z)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun θ => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_classRead, mul_pow, norm_sq_classPar, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := (feat_dot d (forgetLabel z)).le_opNorm (classRow θ a)
  rw [feat_dot_apply, Real.norm_eq_abs] at h
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- In dimension at most `C₀ √n` all readouts have squared norm of order `√n`, outside an event of probability `O(n⁻⁸)`. -/
theorem prob_classRead_gt_le {d C K b : ℕ} {C₀ C₁ : ℝ} (hC₁ : 0 < C₁) {P : Measure (ClassSample d C)} [IsProbabilityMeasure P]
    (hP : SubGFeatures C₁ P) (hn : 1 ≤ (K : ℝ) * b) (hd : (d : ℝ) ≤ C₀ * √((K : ℝ) * b)) :
    (sampleLaw K b P).real {x | ¬ ∀ p, ‖classRead d C (x p).1‖ ^ 2 ≤ max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1)) * √((K : ℝ) * b)}
      ≤ 2 * (Nat.factorial 18 : ℝ) / ((K : ℝ) * b) ^ 8 := by
  have : IsProbabilityMeasure (P.map (forgetLabel (d := d) (C := C))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_forgetLabel.aemeasurable).mpr inferInstance
  let g : (Pt K b → ClassSample d C) → (Pt K b → Smp d) := fun x p => forgetLabel (x p)
  have hg : Measurable g := measurable_pi_iff.2 fun p => measurable_forgetLabel.comp (measurable_pi_apply p)
  have hmap : (sampleLaw K b P).map g = sampleLaw K b (P.map forgetLabel) := by
    unfold sampleLaw
    exact Measure.pi_map_pi (μ := fun _ : Pt K b => P) (f := fun _ => forgetLabel) fun _ => measurable_forgetLabel.aemeasurable
  have h1 := prob_feat_gt_le (K := K) (b := b) hC₁ hP.subG hn hd
  rw [← hmap] at h1
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) ((measureReal_preimage_le (sampleLaw K b P) hg _).trans h1)
  intro x hx h
  exact hx fun p => (pow_le_pow_left₀ (norm_nonneg _) (norm_classRead_le (x p)) 2).trans (h p)

/-- **Lower bound for the true variance** of the linear classifier: the labels are noisy and it beats the chance level. -/
theorem softmaxHead_s2_ge {d C K b : ℕ} {q : ClassSchedule d C K b} {lam γ μ A : ℝ} {P : Measure (ClassSample d C)}
    [IsProbabilityMeasure P] (hS : (softmaxHead q lam).PlainGD A) (hN : NoisyClass γ P) (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hK : K ≠ 0)
    (hb : b ≠ 0) (T : ℕ) (hbeat : ∫ x, ((softmaxHead q lam).toCV T).Rhat x ∂sampleLaw K b P ≤ (1 - 1 / C) - μ) :
    γ * μ ^ 2 ≤ ((softmaxHead q lam).toCV T).s2 P := by
  obtain ⟨π, hπ, hγπ⟩ := hN
  have hC : 0 < C := Fin.pos_iff_nonempty.mpr (tok_nonempty_class (P := P))
  have hM : ∀ x k B ζ, |((softmaxHead q lam).toCV T).φ x k B ζ| ≤ A := fun x k B ζ => hS.abs_score_le ζ _
  have hr : ∀ x k ξ, (C : ℝ) * (1 - 1 / C) ≤ ∑ a, ((softmaxHead q lam).toCV T).φ x k ∅ (ξ, a) := fun x k ξ =>
    brierC_chance hC fun i => classRead d C ξ ((softmaxHead q lam).par x k ∅ T) i
  exact ((softmaxHead q lam).toCV T).s2_ge_of_beats_chance_class hM hK hb hπ hγ hγπ hr hμ hbeat

end BlkD

/-- **Softmax regression with a ridge penalty on frozen features: a few extra fits are enough**, for every law with sub-Gaussian
features and label noise at least `γ` in every class, in dimension at most `C₀ √n`. The classifier is trained for any number of
steps, with any step sizes in `[0, η₀]`, any batches with weights in `[0, W]` and any initial values, and evaluated by the multiclass
Brier score; its expected cross-validated score is below the chance level `1 - 1 / C` by at least `μ`. -/
theorem ridge_softmax_few_fits {K : ℕ} (hK : 2 ≤ K) (C : ℕ) (a κ₀ C₀ C₁ γ μ lam W : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hγ : 0 < γ)
    (hμ : 0 < μ) (hlam : 0 < lam) : ∃ η₀ B₀ κ B₁ B₂ : ℝ, 0 < η₀ ∧ 1 ≤ κ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
    ∀ (b h d : ℕ) (P : Measure (ClassSample d C)) [IsProbabilityMeasure P] (q : ClassSchedule d C K b) (T : ℕ), 2 ≤ b →
      B₀ ≤ √((K : ℝ) * b) → 30 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ h → (h : ℝ) ≤ a * √((K : ℝ) * b) →
      (d : ℝ) ≤ C₀ * √((K : ℝ) * b) → SubGFeatures C₁ P → NoisyClass γ P →
      (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) → (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) →
      ∫ x, ((softmaxHead q lam).toCV T).Rhat x ∂sampleLaw K b P ≤ (1 - 1 / C) - μ →
        FewFits ((softmaxHead q lam).toCV T) P h κ₀ B₁ B₂ (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) := by
  have hc₀ : 0 < γ * μ ^ 2 := by positivity
  obtain ⟨A₀, hA0, hA₀⟩ := exists_softmax_bound C
  set A := max A₀ W with hA
  set ϱ := stackConst C₀ C₁ with hϱ
  have hstep : 0 < lam + 2 * A ^ 2 * ϱ ^ 2 := by positivity
  obtain ⟨D₀, κ, D₁, D₂, hκ, e1, e2, H'⟩ := convex_decay_few_fits.{0, 0, 0} hK a κ₀ A ϱ (max 1 (4 * C₁ ^ 2 * (2 * C₀ + 1))) lam
    ((Nat.factorial 8 : ℝ) + 2 * (Nat.factorial 18 : ℝ)) hc₀
  refine ⟨(lam + 2 * A ^ 2 * ϱ ^ 2)⁻¹, D₀, κ, D₁, D₂, inv_pos.2 hstep, hκ, e1, e2, ?_⟩
  intro b h d P _ q T hb h1 hbig hsmall hd hS hN hlr hwt hbeat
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
  have hs2 := BlkD.softmaxHead_s2_ge hplain hN hγ.le hμ.le (by omega) (by omega) T hbeat
  refine H' b h (ClassSample d C) (ClassPar d C) (Logits C) P (softmaxHead q lam) T hb h1 hbig hsmall hplain hcd ?_ hs2
  have h3 : (sampleLaw K b P).real {x | ¬ (softmaxHead q lam).BoundedStack ϱ x} ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 :=
    hS.prob_stack_gt_le hC₀ hC₁ (by linarith) hd'
  have h2 := BlkD.prob_classRead_gt_le (K := K) (b := b) hC₁ hS hn1 hd
  rw [add_div]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans (add_le_add h3 h2))
  intro x hx
  by_cases h : (softmaxHead q lam).BoundedStack ϱ x
  · exact Or.inr fun h' => hx ⟨h, h'⟩
  · exact Or.inl h

end EchoFit
