import CVNet.AdamWBars
/-! # Small learning rates: the trained model stays near the initial one, uniformly in the data

* `adamW_drift`: for every `δ > 0` there is `r > 0` such that AdamW with learning rates at most `r` keeps the parameters within `δ` of their initial values over `T` steps, for every sequence of gradients that is bounded
  as long as the parameters are within `δ` of the initial values;
* `ParamModel.adamW_near_init`: hence the same for `K`-fold training, for all samples, all batches, all fold sizes;
* `ParamModel.adamW_keeps_score`: hence, if the initial model has expected score at most `c₀ - κ`, the expected cross-validated score of the trained models is at most `c₀ - κ/2`. This is used to show that the
  hypotheses of the interval theorems are satisfiable: fine-tuning, with a small learning rate, of a model that is better than chance. -/

open MeasureTheory Finset Function
open scoped ContDiff

namespace CVNet

section general

/-- A uniformly smooth family is bounded on balls, uniformly in the index. -/
theorem UTemp.bdd_on_ball {H E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : H → E → F} (hf : UTemp f) {r : ℝ} (hr : 0 ≤ r) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (h : H) (x : E), ‖x‖ ≤ r → ‖f h x‖ ≤ G := by
  obtain ⟨C, c, hC, h⟩ := hf.unif 0
  refine ⟨C * (1 + r) ^ c, by positivity, fun i x hx => ?_⟩
  have h1 := h i x 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) c) (by linarith))

/-- A uniformly smooth family of functions is Lipschitz on balls, uniformly in the index. -/
theorem UTemp.lipschitz_on_ball {H E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : H → E → ℝ} (hf : UTemp f) {r : ℝ} (hr : 0 ≤ r) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (h : H) (x x' : E), ‖x‖ ≤ r → ‖x'‖ ≤ r → |f h x' - f h x| ≤ S * ‖x' - x‖ := by
  obtain ⟨C, c, hC, h⟩ := hf.unif 1
  refine ⟨C * (1 + r) ^ c, by positivity, fun i x x' hx hx' => ?_⟩
  have h1 : ∀ y ∈ Metric.closedBall (0 : E) r, ‖fderiv ℝ (f i) y‖ ≤ C * (1 + r) ^ c := fun y hy => by
    have h2 := h i y 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [mem_closedBall_zero_iff.1 hy]) c) (by linarith))
  exact (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le (fun y _ => ((hf.1 i).differentiable (by simp)) y) h1
    (mem_closedBall_zero_iff.2 hx) (mem_closedBall_zero_iff.2 hx')

/-- If every trained model has, on the held-out points of its fold, scores at most `κ` above those of a fixed reference model `s k`, the expected cross-validated score exceeds a common bound of the expected scores of
the reference models by at most `κ`. -/
theorem CVArray.expected_Rhat_le {Z : Type*} [MeasurableSpace Z] [Finite Z] [MeasurableSingletonClass Z] {K b : ℕ} (cv : CVArray Z K b) (P : Measure Z) [IsProbabilityMeasure P] (hK : K ≠ 0) (hb : b ≠ 0)
    (s : Fin K → Z → ℝ) {κ c₀ : ℝ} (h1 : ∀ (x : Pt K b → Z) (p : Pt K b), cv.φ x p.1 ∅ (x p) ≤ s p.1 (x p) + κ) (h0 : ∀ k, ∫ ζ, s k ζ ∂P ≤ c₀) :
    ∫ x, cv.Rhat x ∂sampleLaw K b P ≤ c₀ + κ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hb' : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  have h2 : ∀ x : Pt K b → Z, cv.Rhat x ≤ (∑ p : Pt K b, (s p.1 (x p) + κ)) / ((K : ℝ) * b) := fun x => by
    unfold CVArray.Rhat CVArray.loss
    exact div_le_div_of_nonneg_right (sum_le_sum fun p _ => h1 x p) (by positivity)
  refine (integral_mono (Integrable.of_finite) (Integrable.of_finite) h2).trans ?_
  have e1 : ∀ p : Pt K b, ∫ x, s p.1 (x p) ∂sampleLaw K b P = ∫ ζ, s p.1 ζ ∂P := fun p =>
    integral_comp_eval (μ := fun _ : Pt K b => P) (i := p) (f := fun ζ => s p.1 ζ) (Integrable.of_finite).aestronglyMeasurable
  rw [integral_div, integral_finsetSum _ fun p _ => Integrable.of_finite]
  have e2 : ∀ p : Pt K b, ∫ x, (s p.1 (x p) + κ) ∂sampleLaw K b P ≤ c₀ + κ := fun p => by
    rw [integral_add Integrable.of_finite Integrable.of_finite, e1 p, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    linarith [h0 p.1]
  rw [div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun p _ => e2 p).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end general

section batch
variable {Z Θ V : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] [NormedAddCommGroup V] [NormedSpace ℝ V] {K b : ℕ}

/-- The gradient fed to the optimizer is bounded by the largest gradient of a single sample. -/
theorem TrainSetup.norm_batchGrad_le (U : TrainSetup Z Θ V K b) {G : ℝ} (hG : 0 ≤ G) {θ : Θ} (h : ∀ z, ‖gradient (U.loss z) θ‖ ≤ G) (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    ‖U.batchGrad x k D t θ‖ ≤ G := by
  unfold TrainSetup.batchGrad
  have h1 : ‖∑ p ∈ GDSpec.trainPts k D with p ∈ U.batch k t, gradient (U.loss (x p)) θ‖ ≤ (U.batch k t).card * G := by
    refine (norm_sum_le_of_le _ fun p _ => h (x p)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hG
    exact_mod_cast card_le_card fun p hp => (mem_filter.1 hp).2
  rw [norm_smul, norm_inv, Real.norm_natCast]
  rcases Nat.eq_zero_or_pos (U.batch k t).card with h0 | h0
  · rw [h0, Nat.cast_zero, inv_zero, zero_mul]
    exact hG
  · have h2 : (0 : ℝ) < (U.batch k t).card := by exact_mod_cast h0
    rw [inv_mul_le_iff₀ h2]
    exact h1

end batch

section adamw
variable {Z Λ ι : Type} [MeasurableSpace Z] [Fintype ι]

theorem euclidean_norm_le_of_coord {v : EuclideanSpace ℝ ι} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) : ‖v‖ ≤ √(Fintype.card ι) * c := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hc]

/-- **AdamW with a small learning rate moves little.** For every `δ > 0` there is `r > 0`, depending only on the bounds, such that every run `s` of AdamW over `T` steps with learning rates at most `r`, started at
`‖θ₀‖ ≤ C₀`, whose gradients have norm at most `G` as long as the parameters are within `δ` of `θ₀`, keeps the parameters within `δ` of `θ₀`. -/
theorem adamW_drift {ε : ℝ} (hε : 0 < ε) (T : ℕ) {A C₀ G δ : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hG : 0 ≤ G) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (q : AdamWHP ι), q.Bdd T A → (∀ t < T, |q.lr t| ≤ r) → ∀ (θ₀ : EuclideanSpace ℝ ι) (s : ℕ → AdamState ι) (g : ℕ → EuclideanSpace ℝ ι), ‖θ₀‖ ≤ C₀ →
      s 0 = (adamW ε q).start θ₀ → (∀ t < T, s (t + 1) = (adamW ε q).step t (s t) (g t)) → (∀ t < T, ‖(s t).1 - θ₀‖ ≤ δ → ‖g t‖ ≤ G) → ∀ t ≤ T, ‖(s t).1 - θ₀‖ ≤ δ := by
  set c₀ : ℝ := G / ε + A * (C₀ + δ) with hc₀
  have hc : 0 ≤ c₀ := by positivity
  set N : ℝ := √(Fintype.card ι) * c₀ with hN
  have hN0 : 0 ≤ N := by positivity
  set r : ℝ := δ / (T * N + 1) with hr
  have hden : 0 < (T : ℝ) * N + 1 := by positivity
  have hr0 : 0 < r := div_pos hδ hden
  have hTr : (T : ℝ) * (r * N) ≤ δ := by
    rw [hr, div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hden]
    nlinarith
  refine ⟨r, hr0, fun q hq hlr θ₀ s g hθ₀ h0 hs hg => ?_⟩
  have em : ∀ t < T, ∀ i, (s (t + 1)).2.1 i = q.β₁ * (s t).2.1 i + (1 - q.β₁) * g t i := fun t ht i => by rw [hs t ht]; rfl
  have ev : ∀ t < T, ∀ i, (s (t + 1)).2.2 i = q.β₂ * (s t).2.2 i + (1 - q.β₂) * g t i ^ 2 := fun t ht i => by rw [hs t ht]; rfl
  have eθ : ∀ t < T, ∀ i, (s (t + 1)).1 i = (s t).1 i - q.lr t * ((s (t + 1)).2.1 i / (1 - q.β₁ ^ (t + 1)) / √((s (t + 1)).2.2 i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2)
      + q.wd t * q.mask i * (s t).1 i) := fun t ht i => by rw [hs t ht]; rfl
  have claim : ∀ t ≤ T, ‖(s t).1 - θ₀‖ ≤ t * (r * N) ∧ (∀ i, |(s t).2.1 i| ≤ (1 - q.β₁ ^ t) * G) ∧ ∀ i, 0 ≤ (s t).2.2 i := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [h0]
      refine ⟨?_, fun i => ?_, fun i => ?_⟩
      · show ‖θ₀ - θ₀‖ ≤ _
        rw [sub_self, norm_zero, Nat.cast_zero, zero_mul]
      · show |(0 : ℝ)| ≤ _
        rw [pow_zero, sub_self, zero_mul, abs_zero]
      · show (0 : ℝ) ≤ 0
        exact le_rfl
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le ht)
      have hd : ‖(s t).1 - θ₀‖ ≤ δ := h1.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le ht) (by positivity)).trans hTr)
      have hθt : ‖(s t).1‖ ≤ C₀ + δ := by
        have h4 := norm_add_le θ₀ ((s t).1 - θ₀)
        rw [add_sub_cancel] at h4
        linarith
      have hgt : ∀ i, |g t i| ≤ G := fun i => (PiLp.norm_apply_le (p := 2) (g t) i).trans (hg t ht hd)
      have hv1 : ∀ i, 0 ≤ (s (t + 1)).2.2 i := fun i => by
        rw [ev t ht i]
        exact add_nonneg (mul_nonneg hq.β₂_nonneg (h3 i)) (mul_nonneg (by linarith [hq.β₂_lt]) (sq_nonneg _))
      have hm1 : ∀ i, |(s (t + 1)).2.1 i| ≤ (1 - q.β₁ ^ (t + 1)) * G := fun i => by
        rw [em t ht i]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hq.β₁_nonneg, abs_of_nonneg (by linarith [hq.β₁_lt] : (0 : ℝ) ≤ 1 - q.β₁)]
        have h5 := mul_le_mul_of_nonneg_left (h2 i) hq.β₁_nonneg
        have h6 := mul_le_mul_of_nonneg_left (hgt i) (by linarith [hq.β₁_lt] : (0 : ℝ) ≤ 1 - q.β₁)
        rw [pow_succ]
        linarith
      refine ⟨?_, hm1, hv1⟩
      have hb1 : 0 < 1 - q.β₁ ^ (t + 1) := sub_pos.2 (pow_lt_one₀ hq.β₁_nonneg hq.β₁_lt (Nat.succ_ne_zero t))
      have hstep : ∀ i, |((s (t + 1)).1 - (s t).1) i| ≤ r * c₀ := fun i => by
        have e : ((s (t + 1)).1 - (s t).1) i = -(q.lr t * ((s (t + 1)).2.1 i / (1 - q.β₁ ^ (t + 1)) / √((s (t + 1)).2.2 i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2) + q.wd t * q.mask i * (s t).1 i)) := by
          rw [PiLp.sub_apply, eθ t ht i]; ring
        have h5 : |(s (t + 1)).2.1 i / (1 - q.β₁ ^ (t + 1))| ≤ G := by
          rw [abs_div, abs_of_pos hb1, div_le_iff₀ hb1, mul_comm]
          exact hm1 i
        have h6 : ε ≤ √((s (t + 1)).2.2 i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          have h7 : q.β₂ ^ (t + 1) < 1 := pow_lt_one₀ hq.β₂_nonneg hq.β₂_lt (Nat.succ_ne_zero t)
          linarith [div_nonneg (hv1 i) (sub_nonneg.2 h7.le)]
        have h7 : |(s (t + 1)).2.1 i / (1 - q.β₁ ^ (t + 1)) / √((s (t + 1)).2.2 i / (1 - q.β₂ ^ (t + 1)) + ε ^ 2)| ≤ G / ε := by
          rw [abs_div, abs_of_pos (hε.trans_le h6)]
          exact div_le_div₀ hG h5 hε h6
        have h8 : |q.wd t * q.mask i * (s t).1 i| ≤ A * (C₀ + δ) := by
          rw [abs_mul, abs_mul]
          have h9 : |q.wd t| * |q.mask i| ≤ A := (mul_le_of_le_one_right (abs_nonneg _) (hq.mask_le i)).trans (hq.wd_le t ht)
          exact mul_le_mul h9 ((PiLp.norm_apply_le (p := 2) (s t).1 i).trans hθt) (abs_nonneg _) hA
        rw [e, abs_neg, abs_mul]
        exact mul_le_mul (hlr t ht) ((abs_add_le _ _).trans (add_le_add h7 h8)) (abs_nonneg _) hr0.le
      have h10 : ‖(s (t + 1)).1 - (s t).1‖ ≤ r * N := by
        refine (euclidean_norm_le_of_coord (by positivity) hstep).trans (le_of_eq ?_)
        rw [hN]; ring
      calc ‖(s (t + 1)).1 - θ₀‖ = ‖((s (t + 1)).1 - (s t).1) + ((s t).1 - θ₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ r * N + t * (r * N) := (norm_add_le _ _).trans (add_le_add h10 h1)
        _ = ((t + 1 : ℕ) : ℝ) * (r * N) := by push_cast; ring
  intro t ht
  exact (claim t ht).1.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)).trans hTr)

/-- **`K`-fold training by AdamW with a small learning rate stays near the initial parameters**, uniformly in the data, the batches, the fold size and the other hyperparameters. -/
theorem ParamModel.adamW_near_init (M : ParamModel Z (EuclideanSpace ℝ ι) Λ) {ε : ℝ} (hε : 0 < ε) (T : ℕ) {A C₀ δ : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (K b : ℕ) (l : Λ) (q : AdamWHP ι), q.Bdd T A → (∀ t < T, |q.lr t| ≤ r) → ∀ (init : Fin K → EuclideanSpace ℝ ι) (B : Fin K → ℕ → Finset (Pt K b)),
      (∀ k, ‖init k‖ ≤ C₀) → ∀ (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)), ∀ t ≤ T, ‖(M.adamW l ε q init B).theta x k D t - init k‖ ≤ δ := by
  obtain ⟨G, hG, hg⟩ := M.loss_temp.gradient.bdd_on_ball (r := C₀ + δ) (by linarith)
  obtain ⟨r, hr, h⟩ := adamW_drift (ι := ι) hε T hA hC₀ hG hδ
  refine ⟨r, hr, fun K b l q hq hlr init B hi x k D => ?_⟩
  refine h q hq hlr (init k) ((M.adamW l ε q init B).state x k D) (fun t => (M.adamW l ε q init B).batchGrad x k D t ((M.adamW l ε q init B).theta x k D t)) (hi k) rfl (fun t _ => rfl) fun t _ hd => ?_
  refine (M.adamW l ε q init B).norm_batchGrad_le hG (fun z => hg (l, z) _ ?_) x k D t
  have h4 := norm_add_le (init k) (((M.adamW l ε q init B).state x k D t).1 - init k)
  rw [add_sub_cancel] at h4
  exact h4.trans (add_le_add (hi k) hd)

/-- **A small learning rate keeps the quality of the initial model.** If the initial model has expected score at most `c₀ - κ` under the sample law, then for all learning rates at most `r` the
expected cross-validated score of the models trained with AdamW is at most `c₀ - κ/2`. The number `r` depends neither on the law nor on the data, the batches, the number of folds or the fold
size. -/
theorem ParamModel.adamW_keeps_score [Finite Z] [MeasurableSingletonClass Z] (M : ParamModel Z (EuclideanSpace ℝ ι) Λ) {ε : ℝ} (hε : 0 < ε) (T : ℕ) {A C₀ κ : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (hκ : 0 < κ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (K b : ℕ), K ≠ 0 → b ≠ 0 → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (q : AdamWHP ι) (hq : q.Bdd T A), (∀ t < T, |q.lr t| ≤ r) →
      ∀ (init : Fin K → EuclideanSpace ℝ ι) (B : Fin K → ℕ → Finset (Pt K b)), (∀ k, ‖init k‖ ≤ C₀) → ∀ c₀ : ℝ, (∀ k, ∫ ζ, M.score l ζ (init k) ∂P ≤ c₀ - κ) →
        ∫ x, ((M.adamW l ε q init B).cv T (M.adamW_regular l init B hε hq)).Rhat x ∂sampleLaw K b P ≤ c₀ - κ / 2 := by
  obtain ⟨S, hS, hs⟩ := M.score_temp.lipschitz_on_ball (r := C₀ + 1) (by linarith)
  set δ : ℝ := min 1 (κ / 2 / (S + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hSδ : S * δ ≤ κ / 2 := by
    have h1 : δ ≤ κ / 2 / (S + 1) := min_le_right _ _
    have h2 : S * (κ / 2 / (S + 1)) ≤ κ / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hS).trans h2
  obtain ⟨r, hr, hn⟩ := M.adamW_near_init hε T hA hC₀ hδ0
  refine ⟨r, hr, fun K b hK hb P _ l q hq hlr init B hi c₀ h0 => ?_⟩
  refine (((M.adamW l ε q init B).cv T (M.adamW_regular l init B hε hq)).expected_Rhat_le P hK hb (fun k ζ => M.score l ζ (init k)) (κ := κ / 2) (fun x p => ?_) h0).trans (by linarith)
  have h2 := hn K b l q hq hlr init B hi x p.1 ∅ T le_rfl
  have h3 : ‖(M.adamW l ε q init B).theta x p.1 ∅ T‖ ≤ C₀ + 1 := by
    have h4 := norm_add_le (init p.1) ((M.adamW l ε q init B).theta x p.1 ∅ T - init p.1)
    rw [add_sub_cancel] at h4
    linarith [hi p.1, min_le_left (1 : ℝ) (κ / 2 / (S + 1))]
  have h5 := hs (l, x p) (init p.1) _ ((hi p.1).trans (by linarith)) h3
  have h6 := (le_abs_self _).trans (h5.trans ((mul_le_mul_of_nonneg_left h2 hS).trans hSδ))
  show M.score l (x p) ((M.adamW l ε q init B).theta x p.1 ∅ T) ≤ _
  linarith

end adamw

end CVNet
