import CVNet.PooledDamping
import CVNet.FineTuningRecipeExample
/-! # An example for AdamW with the damping `a² · mean v̂ + ε²`, no hypothesis left

BERT-Mini with two classes, all parameters trained, with the usual settings: `β₁ = 0.9`, `β₂ = 0.999`, weight decay `0.01`, clipping at `1`, dropout with rate `0.1`, uniformly drawn batches.

* `pooledAdamW_drift`: with small learning rates the parameters stay near their initial values;
* `NoisyModel.clipped_tensorAdamW_keeps_score`: hence a small learning rate keeps the quality of the checkpoint;
* `bert_mini_tensor_adamw_example`: the conclusions of `bert_mini_tensor_adamw_recipe` with all seeds good. -/

open MeasureTheory Finset Function

namespace CVNet

section drift
variable {ι : Type} [Fintype ι]

/-- **AdamW with pooled second moments and a small learning rate moves little.** For every `δ > 0` there is `r > 0`, depending only on the bounds, such that for all nonnegative weights `W` every run over `T` steps with learning rates
at most `r`, started at `‖θ₀‖ ≤ C₀`, whose gradients have norm at most `G` as long as the parameters are within `δ` of `θ₀`, keeps the parameters within `δ` of `θ₀`. -/
theorem pooledAdamW_drift {ε : ℝ} (hε : 0 < ε) (T : ℕ) {A C₀ G δ : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hG : 0 ≤ G) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ W : ι → ι → ℝ, (∀ i j, 0 ≤ W i j) → ∀ (q : AdamWHP ι), q.Bdd T A → (∀ t < T, |q.lr t| ≤ r) → ∀ (θ₀ : EuclideanSpace ℝ ι) (s : ℕ → AdamState ι) (g : ℕ → EuclideanSpace ℝ ι), ‖θ₀‖ ≤ C₀ →
      s 0 = (pooledAdamW ε W q).start θ₀ → (∀ t < T, s (t + 1) = (pooledAdamW ε W q).step t (s t) (g t)) → (∀ t < T, ‖(s t).1 - θ₀‖ ≤ δ → ‖g t‖ ≤ G) → ∀ t ≤ T, ‖(s t).1 - θ₀‖ ≤ δ := by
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
  refine ⟨r, hr0, fun W hW q hq hlr θ₀ s g hθ₀ h0 hs hg => ?_⟩
  have em : ∀ t < T, ∀ i, (s (t + 1)).2.1 i = q.β₁ * (s t).2.1 i + (1 - q.β₁) * g t i := fun t ht i => by rw [hs t ht]; rfl
  have ev : ∀ t < T, ∀ i, (s (t + 1)).2.2 i = q.β₂ * (s t).2.2 i + (1 - q.β₂) * g t i ^ 2 := fun t ht i => by rw [hs t ht]; rfl
  have eθ : ∀ t < T, ∀ i, (s (t + 1)).1 i = (s t).1 i - q.lr t * ((s (t + 1)).2.1 i / (1 - q.β₁ ^ (t + 1)) / √(∑ j, W i j * ((s (t + 1)).2.2 j / (1 - q.β₂ ^ (t + 1))) + ε ^ 2)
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
        have e : ((s (t + 1)).1 - (s t).1) i = -(q.lr t * ((s (t + 1)).2.1 i / (1 - q.β₁ ^ (t + 1)) / √(∑ j, W i j * ((s (t + 1)).2.2 j / (1 - q.β₂ ^ (t + 1))) + ε ^ 2) + q.wd t * q.mask i * (s t).1 i)) := by
          rw [PiLp.sub_apply, eθ t ht i]; ring
        have h5 : |(s (t + 1)).2.1 i / (1 - q.β₁ ^ (t + 1))| ≤ G := by
          rw [abs_div, abs_of_pos hb1, div_le_iff₀ hb1, mul_comm]
          exact hm1 i
        have h6 : ε ≤ √(∑ j, W i j * ((s (t + 1)).2.2 j / (1 - q.β₂ ^ (t + 1))) + ε ^ 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          have h7 : q.β₂ ^ (t + 1) < 1 := pow_lt_one₀ hq.β₂_nonneg hq.β₂_lt (Nat.succ_ne_zero t)
          have h8 : 0 ≤ ∑ j, W i j * ((s (t + 1)).2.2 j / (1 - q.β₂ ^ (t + 1))) := sum_nonneg fun j _ => mul_nonneg (hW i j) (div_nonneg (hv1 j) (sub_nonneg.2 h7.le))
          linarith
        have h7 : |(s (t + 1)).2.1 i / (1 - q.β₁ ^ (t + 1)) / √(∑ j, W i j * ((s (t + 1)).2.2 j / (1 - q.β₂ ^ (t + 1))) + ε ^ 2)| ≤ G / ε := by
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

end drift

section near
variable {Z Λ ι : Type} [MeasurableSpace Z] [Fintype ι] {K T : ℕ} {β : Type*}

/-- Training with noise, clipping and `tensorAdamW` with a small learning rate stays near the initial parameters, uniformly in the data, the noise, the batches, the fold size, the clipping level and the other hyperparameters. -/
theorem NoisyModel.clipped_tensorAdamW_near_init (M : NoisyModel Z ι Λ K T) (tensor : ι → β) (a : ℝ) {ε : ℝ} (hε : 0 < ε) {A C₀ δ : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (b : ℕ) (l : Λ) (q : AdamWHP ι), q.Bdd T A → (∀ t < T, |q.lr t| ≤ r) → ∀ lvl : ℝ, 0 < lvl → ∀ (init : Fin K → EuclideanSpace ℝ ι) (B : Fin K → ℕ → Finset (Pt K b)),
      (∀ k, ‖init k‖ ≤ C₀) → ∀ (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)), ∀ t ≤ T, ‖(M.setup l ((tensorAdamW ε a tensor q).clip lvl) init B).theta x k D t - init k‖ ≤ δ := by
  have h1 : ∀ p : Fin K × Fin T, ∃ G : ℝ, 0 ≤ G ∧ ∀ (h : Λ × Z) (θ : EuclideanSpace ℝ ι), ‖θ‖ ≤ C₀ + δ → ‖gradient (M.loss h.1 p.1 p.2 h.2) θ‖ ≤ G := fun p =>
    (M.loss_temp p.1 p.2 p.2.isLt).gradient.bdd_on_ball (r := C₀ + δ) (by linarith)
  choose G hG hg using h1
  have hS : 0 ≤ ∑ p, G p := sum_nonneg fun p _ => hG p
  obtain ⟨r, hr, h⟩ := pooledAdamW_drift (ι := ι) hε T hA hC₀ hS hδ
  refine ⟨r, hr, fun b l q hq hlr lvl hlvl init B hi x k D => ?_⟩
  let U := M.setup l ((tensorAdamW ε a tensor q).clip lvl) init B
  refine h (tensorMean tensor a) (fun i j => (tensorMean_bdd tensor a i j).1) q hq hlr (init k) (U.state x k D) (fun t => clipVec lvl (U.batchGrad x k D t (U.theta x k D t))) (hi k) rfl (fun t _ => rfl) fun t ht hd => ?_
  have hθ : ‖U.theta x k D t‖ ≤ C₀ + δ := by
    have h4 := norm_add_le (init k) ((U.state x k D t).1 - init k)
    rw [add_sub_cancel] at h4
    exact h4.trans (add_le_add (hi k) hd)
  refine ((norm_clipVec_le hlvl _).trans (min_le_right _ _)).trans (U.norm_batchGrad_le hS x k D t fun z => ?_)
  exact (hg (k, ⟨t, ht⟩) (l, z) _ hθ).trans (single_le_sum (f := G) (fun p _ => hG p) (mem_univ (k, (⟨t, ht⟩ : Fin T))))

/-- **A small learning rate keeps the quality of the checkpoint**: if the checkpoint `θ₀` has expected score at most `s₀ - κ`, then for all learning rates at most `r` the expected cross-validated score of the models trained from `θ₀` with
noise, clipping and `tensorAdamW` is at most `s₀ - κ/2`. -/
theorem NoisyModel.clipped_tensorAdamW_keeps_score [Finite Z] [MeasurableSingletonClass Z] (M : NoisyModel Z ι Λ K T) (tensor : ι → β) (a : ℝ) {ε : ℝ} (hε : 0 < ε) {A C₀ κ c₀ : ℝ} (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) (hκ : 0 < κ)
    (hc₀ : 0 < c₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ b : ℕ, K ≠ 0 → b ≠ 0 → ∀ (P : Measure Z) [IsProbabilityMeasure P] (l : Λ) (q : AdamWHP ι) (hq : q.Bdd T A), (∀ t < T, |q.lr t| ≤ r) → ∀ (lvl : ℝ) (hl : c₀ ≤ lvl)
      (θ₀ : EuclideanSpace ℝ ι), ‖θ₀‖ ≤ C₀ → ∀ (B : Fin K → ℕ → Finset (Pt K b)) (s₀ : ℝ), ∫ ζ, M.score l ζ θ₀ ∂P ≤ s₀ - κ →
        ∫ x, (M.cv l ((tensorAdamW_smooth hε a tensor T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) (fun _ => θ₀) B).Rhat x ∂sampleLaw K b P ≤ s₀ - κ / 2 := by
  obtain ⟨S, hS, hs⟩ := M.score_temp.lipschitz_on_ball (r := C₀ + 1) (by linarith)
  set δ : ℝ := min 1 (κ / 2 / (S + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hSδ : S * δ ≤ κ / 2 := by
    have h1 : δ ≤ κ / 2 / (S + 1) := min_le_right _ _
    have h2 : S * (κ / 2 / (S + 1)) ≤ κ / 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hS).trans h2
  obtain ⟨r, hr, hn⟩ := M.clipped_tensorAdamW_near_init tensor a hε hA hC₀ hδ0
  refine ⟨r, hr, fun b hK hb P _ l q hq hlr lvl hl θ₀ hθ₀ B s₀ h0 => ?_⟩
  refine ((M.cv l ((tensorAdamW_smooth hε a tensor T A).clip hc₀) (⟨q, hq⟩, ⟨lvl, hl⟩) (fun _ => θ₀) B).expected_Rhat_le P hK hb (fun _ ζ => M.score l ζ θ₀) (κ := κ / 2) (fun x p => ?_) fun _ => h0).trans (by linarith)
  have h2 := hn b l q hq hlr lvl (hc₀.trans_le hl) (fun _ => θ₀) B (fun _ => hθ₀) x p.1 ∅ T le_rfl
  set θ : EuclideanSpace ℝ ι := (M.setup l ((tensorAdamW ε a tensor q).clip lvl) (fun _ => θ₀) B).theta x p.1 ∅ T with hθ
  have h5 : ‖θ‖ ≤ C₀ + 1 := by
    have h4 := norm_add_le θ₀ (θ - θ₀)
    rw [add_sub_cancel] at h4
    linarith
  have h6 := (le_abs_self _).trans ((hs (l, x p) θ₀ θ (by linarith) h5).trans ((mul_le_mul_of_nonneg_left h2 hS).trans hSδ))
  show M.score l (x p) θ ≤ _
  linarith

end near

/-- **The recipe with a damping of the size of the gradients and its usual settings, no hypothesis left.** BERT-Mini with two classes, all parameters trained for `T` steps from a checkpoint `θ₀`; one step divides the averaged gradient by
`√(v̂ + a² · mean v̂ + ε²)`, the mean over the tensor of the coordinate, for any grouping `tensor` of the parameters, any `a` and any `ε > 0`; constant learning rate `r > 0`, weight decay `0.01`, `β₁ = 0.9`, `β₂ = 0.999`; clipping at
the level `1`; dropout with rate `0.1`; at every step and in every fold a uniformly drawn batch of `m` training points, `(K-1) b / ρ ≤ m ≤ (K-1) b`. There are a law `P` of (input, label), `θ₀` and `r > 0` such that for all large `b` the
conclusions `SeedBars` hold, averaged over data, dropout and batches, with no bad seeds. -/
theorem bert_mini_tensor_adamw_example (N : ℕ) (hN : 0 < N) (cls : Fin 30522) (ce : Bool) (K T : ℕ) (hK : 2 ≤ K) {β : Type*} (tensor : (bertMiniPlan N 2).Ix → β) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (ρ : ℝ) {z α : ℝ} (hz : IsTwoSided z α)
    {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ (P : Measure (TfSide (bertMini N 2) × Fin 2)) (θ₀ : EuclideanSpace ℝ (bertMiniPlan N 2).Ix) (r : ℝ) (_ : IsProbabilityMeasure P) (hq : (standardAdamW (bertMiniPlan N 2).Ix r).Bdd T 1), 0 < r ∧
      ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b → ∀ m : ℕ, (m : ℝ) ≤ ((K : ℝ) - 1) * b → ((K : ℝ) - 1) * b ≤ ρ * m →
        let M := tfNoisyModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce K T (dropoutNoise (bertMini N 2) (bertMiniPlan N 2) bertDropRates)
        IsProbabilityMeasure (uniformDraw K b T m) ∧ IsProbabilityMeasure (dropoutLaw (bertMini N 2) (bertMiniPlan N 2) bertDropRates K T) ∧
        SeedBars (uniformDraw K b T m) (fun w => M.cv (bertMiniBase N 2) ((tensorAdamW_smooth hε a tensor T 1).clip one_pos) (⟨standardAdamW _ r, hq⟩, ⟨1, le_rfl⟩) (fun _ => θ₀) w.batch)
          (withNoise P (dropoutLaw (bertMini N 2) (bertMiniPlan N 2) bertDropRates K T))
          (fun w => (M.setup (bertMiniBase N 2) ((tensorAdamW ε a tensor (standardAdamW _ r)).clip 1) (fun _ => θ₀) w.batch).table T) Set.univ τ z α η := by
  let M := tfNoisyModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce K T (dropoutNoise (bertMini N 2) (bertMiniPlan N 2) bertDropRates)
  obtain ⟨r₁, hr₁, h⟩ := M.clipped_tensorAdamW_keeps_score tensor a hε (A := 1) zero_le_one (zero_le_two : (0 : ℝ) ≤ 2) (κ := 1 / 10) (by norm_num) one_pos
  let P : Measure (TfSide (bertMini N 2) × Fin 2) := coinLaw (coinInput N hN cls)
  have iP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (coinLaw (coinInput N hN cls)))
  have iμ := isProbabilityMeasure_dropoutLaw (bertMini N 2) (bertMiniPlan N 2) bertDropRates_valid K T
  obtain ⟨n₀, hn⟩ := bert_mini_tensor_adamw_recipe.{0} N 2 cls ce K T hK tensor a hε one_pos bertDropRates_valid 1 ρ 2 (γ := 1 / 4) (κ₀ := 1 / 20) (by norm_num) (by norm_num) hz hτ hτ2 hη
  have hr0 : 0 < min r₁ 1 := lt_min hr₁ one_pos
  have hq : (standardAdamW (bertMiniPlan N 2).Ix (min r₁ 1)).Bdd T 1 := standardAdamW_bdd _ hr0 (min_le_right _ _) T
  refine ⟨P, coinInit N, min r₁ 1, iP, hq, hr0, max n₀ 1, fun b hb m hm hρ => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (le_max_right _ _).trans hb
  have hK1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hρ
      nlinarith
    · exact h0
  have hne : Nonempty (BatchDraw K b T m) := batchDraw_nonempty hm
  have iν : IsProbabilityMeasure (uniformDraw K b T m) := inferInstance
  refine ⟨iν, iμ, ?_⟩
  have hI : SeedInit 2 fun (_ : BatchDraw K b T m) (_ : Fin K) => coinInit N := ⟨fun _ => measurable_const, fun _ _ => norm_coinInit_le N⟩
  obtain ⟨-, h1⟩ := hn b ((le_max_left _ _).trans hb)
  have h2 := (@h1 (BatchDraw K b T m) _ (uniformDraw K b T m) iν P iP (coinLaw_noisy _) (ae_coinLaw (coinInput_cls N hN cls)) (standardAdamW _ (min r₁ 1)) hq 1 le_rfl (fun _ _ => coinInit N) BatchDraw.batch hI
    (seedBatches_draw hm1 hρ)).2.2
  have iQ : IsProbabilityMeasure (withNoise P (dropoutLaw (bertMini N 2) (bertMiniPlan N 2) bertDropRates K T)) := inferInstance
  have h0 : ∫ ζ, M.score (bertMiniBase N 2) ζ (coinInit N) ∂withNoise P (dropoutLaw (bertMini N 2) (bertMiniPlan N 2) bertDropRates K T) ≤ chance 2 ce - 1 / 10 := by
    refine le_trans (le_of_eq ?_) (coinInit_beats_chance N hN cls ce)
    exact integral_withNoise P _ (g := fun z => (tfModel (bertMini N 2) (bertMiniPlan N 2) (R := 64) (by norm_num) ce).score (bertMiniBase N 2) z (coinInit N)) (bm_of_finite _)
  have e : {w : BatchDraw K b T m | ∫ x, (M.cv (bertMiniBase N 2) ((tensorAdamW_smooth hε a tensor T 1).clip one_pos) (⟨standardAdamW _ (min r₁ 1), hq⟩, ⟨1, le_rfl⟩) (fun _ => coinInit N) w.batch).Rhat x
      ∂sampleLaw K b (withNoise P (dropoutLaw (bertMini N 2) (bertMiniPlan N 2) bertDropRates K T)) ≤ chance 2 ce - 1 / 20} = Set.univ :=
    Set.eq_univ_of_forall fun w => by
      have h3 := @h b (by omega) (by omega) _ iQ (bertMiniBase N 2) (standardAdamW _ (min r₁ 1)) hq (fun t _ => by
        show |min r₁ 1| ≤ r₁
        rw [abs_of_pos hr0]
        exact min_le_left _ _) 1 le_rfl (coinInit N) (norm_coinInit_le N) w.batch (chance 2 ce) h0
      exact h3.trans (by norm_num)
  rw [← e]
  exact h2

end CVNet
