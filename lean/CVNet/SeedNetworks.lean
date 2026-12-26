import CVNet.SeedMeasurable
import CVNet.SeedTransformer
import CVNet.Unbounded.TanhCrossEntropyVariance
/-! # Tanh networks trained by mini-batch SGD with random initial values and random batches

Networks of any fixed depth and width with tanh activation, all layers trained on the logistic loss of `±1` labels and scored by the same loss (cross-entropy).

* `HistHP.sgd`: mini-batch SGD with momentum and weight decay for these networks; `NetSgdRun`, `netSgdRun`: the training steps and the score written out;
* `netCE_seedMeas`: training is jointly measurable in the seed and the data (proved, not assumed);
* `tanh_network_random_seed`: coverage and width of all three intervals, averaged over initial values, batches and data, any depth;
* `tanh_network_random_seed_any_init`: the same for initial values with any law, for example Gaussian; a seed whose initial value is larger than `r₀` counts as a bad seed;
* `two_layer_tanh_random_seed`: the two-layer network with Gaussian features;
* `tanh_network_random_seed_error`: the error bounds. -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe v

/-! ## Mini-batch SGD as a training procedure of the class -/

section sgd
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- With the history weights of mini-batch SGD, one step of the general recursion is one step of SGD with momentum and weight decay. -/
theorem LSpec.theta_sgd (S : LSpec Z Θ E K b) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b))
    (hα : ∀ t τ, S.α t τ = (if τ = t then 1 - lr t * wd t else 0) + ((if τ = t then mom t else 0) - if τ = t - 1 then mom t else 0))
    (hβ : ∀ t τ, S.β t τ = if τ = t then lr t else 0) (hγ : ∀ t τ, S.γ t τ = if τ = t then 1 else 0)
    (hw : ∀ k t s, S.wt k t s = if s ∈ B k t then ((K : ℝ) - 1) * b / (B k t).card else 0) (hL : ((K : ℝ) - 1) * b ≠ 0)
    (x : Pt K b → Z) (k : Fin K) (D : Finset (Pt K b)) (t : ℕ) :
    S.theta x k D (t + 1) = S.theta x k D t
      - lr t • (((B k t).card : ℝ)⁻¹ • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, S.pgrad t (x s) (S.theta x k D t) + wd t • S.theta x k D t)
      + mom t • (S.theta x k D t - S.theta x k D (t - 1)) := by
  set θ := S.theta x k D t with hθ
  have hq : S.query x k D t = θ := by
    have h4 : S.query x k D t = ∑ u ∈ range (t + 1), (if u = t then (1 : ℝ) else 0) • S.theta x k D u := by
      unfold LSpec.query
      exact sum_congr rfl fun u _ => by rw [hγ]
    rw [h4, sum_ite_last, one_smul]
  have hA : ∑ τ ∈ range (t + 1), S.α t τ • S.theta x k D τ = (1 - lr t * wd t) • θ + (mom t • θ - mom t • S.theta x k D (t - 1)) := by
    have h4 : ∀ τ ∈ range (t + 1), S.α t τ • S.theta x k D τ = (if τ = t then 1 - lr t * wd t else 0) • S.theta x k D τ
          + ((if τ = t then mom t else 0) • S.theta x k D τ - (if τ = t - 1 then mom t else 0) • S.theta x k D τ) := fun τ _ => by rw [hα, add_smul, sub_smul]
    rw [sum_congr rfl h4, sum_add_distrib, sum_sub_distrib, sum_ite_last, sum_ite_last, tok_sum_ite_prev]
  have hB : ∑ τ ∈ range (t + 1), (S.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D, S.wt k τ s • S.pgrad τ (x s) (S.query x k D τ)
      = lr t • (((B k t).card : ℝ)⁻¹ • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k t, S.pgrad t (x s) θ) := by
    have h5 : ∀ τ ∈ range (t + 1), (S.β t τ / (((K : ℝ) - 1) * b)) • ∑ s ∈ GDSpec.trainPts k D, S.wt k τ s • S.pgrad τ (x s) (S.query x k D τ)
        = (if τ = t then lr t else 0) • (((B k τ).card : ℝ)⁻¹ • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k τ, S.pgrad τ (x s) (S.query x k D τ)) := by
      intro τ _
      have h8 : ∑ s ∈ GDSpec.trainPts k D, S.wt k τ s • S.pgrad τ (x s) (S.query x k D τ)
          = (((K : ℝ) - 1) * b / (B k τ).card) • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k τ, S.pgrad τ (x s) (S.query x k D τ) := by
        rw [smul_sum, sum_filter]
        refine sum_congr rfl fun s _ => ?_
        rw [hw]
        split_ifs
        · rfl
        · rw [zero_smul]
      rw [h8, hβ, smul_smul, smul_smul]
      congr 1
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hL]
    have h8 := (sum_congr rfl h5).trans (sum_ite_last (lr t) (fun τ => ((B k τ).card : ℝ)⁻¹ • ∑ s ∈ GDSpec.trainPts k D with s ∈ B k τ, S.pgrad τ (x s) (S.query x k D τ)) t)
    rw [hq] at h8
    exact h8
  rw [LSpec.theta_succ, hA, hB]
  module

end sgd

section net
variable {d m H K b : ℕ}

/-- Mini-batch SGD with step sizes `lr t`, weight decay `wd t`, momentum `mom t` and batches `B k t`, for tanh networks. -/
noncomputable def HistHP.sgd (init : Fin K → Par d m H) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)) : HistHP d m H K b where
  init := init
  α t τ := (if τ = t then 1 - lr t * wd t else 0) + ((if τ = t then mom t else 0) - if τ = t - 1 then mom t else 0)
  β t τ := if τ = t then lr t else 0
  γ t τ := if τ = t then 1 else 0
  wt k t s := if s ∈ B k t then ((K : ℝ) - 1) * b / (B k t).card else 0

theorem HistHP.sgd_bdd (init : Fin K → Par d m H) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)) (T : ℕ) {A ρ C₀ : ℝ}
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (h : ∀ k, ‖init k‖ ≤ C₀) (hlr : ∀ t < T, |lr t| ≤ A) (hwd : ∀ t < T, |wd t| ≤ A)
    (hmom : ∀ t < T, |mom t| ≤ A) (hB : ∀ k, ∀ t < T, ((K : ℝ) - 1) * b ≤ ρ * (B k t).card) :
    (HistHP.sgd init lr wd mom B).Bdd T (1 + A ^ 2 + 2 * A + ρ) C₀ := by
  have h0 := THP.sgd_bdd (d := 0) (μ := Fin 0) (ι := Fin 0) (fun _ => 0) lr wd mom B T (C₀ := 0) hA hρ (fun _ => by rw [norm_zero]) hlr hwd hmom hB
  exact ⟨h, h0.α_le, h0.β_le, h0.γ_le, h0.wt_le⟩

/-- Training and scoring of the tanh network, written out. `θ_t` is the parameter of fold `k` after `t` steps, `f_θ(x) = netOut (rdL d m H x θ)` is the output of the network with parameter `θ` at the input `x`.
* `start`: `θ_0 = init k`;
* `step`: `θ_{t+1} = θ_t - lr_t (∇ [mean over the batch of log (1 + exp (-y f_θ(x)))] (θ_t) + wd_t θ_t) + mom_t (θ_t - θ_{t-1})`, all parameters of all layers are trained and decayed;
* `score`: the score at a new observation `(x, y)` is `log (1 + exp (-y f_{θ_T}(x)))`, with `y = ±1`. -/
structure NetSgdRun (init : Fin K → Par d m H) (lr wd mom : ℕ → ℝ) (B : Fin K → ℕ → Finset (Pt K b)) (T : ℕ) : Prop where
  start : ∀ (x : Pt K b → Smp d) (k : Fin K), (netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ 0 = init k
  step : ∀ (x : Pt K b → Smp d) (k : Fin K), ∀ t < T, (netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ (t + 1) = (netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ t
    - lr t • (gradient (fun θ : Par d m H => ((B k t).card : ℝ)⁻¹ * ∑ s ∈ B k t, Real.log (1 + Real.exp (-(pm (x s).2 * netOut (rdL d m H (x s).1 θ)))))
          ((netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ t)
        + wd t • (netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ t)
    + mom t • ((netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ t - (netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ (t - 1))
  score : ∀ (x : Pt K b → Smp d) (k : Fin K) (ζ : Smp d), ((netCE (HistHP.sgd init lr wd mom B)).toCV T).φ x k ∅ ζ
    = Real.log (1 + Real.exp (-(pm ζ.2 * netOut (rdL d m H ζ.1 ((netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ T)))))

theorem netSgdRun (init : Fin K → Par d m H) (lr wd mom : ℕ → ℝ) {B : Fin K → ℕ → Finset (Pt K b)} {T : ℕ} {ρ : ℝ} (hK : 2 ≤ K) (hb : 1 ≤ b) (hB : TrainBatches K b T ρ B) :
    NetSgdRun init lr wd mom B T where
  start x k := LSpec.theta_zero _ x k ∅
  step x k t ht := by
    have hL : ((K : ℝ) - 1) * b ≠ 0 := by
      have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
    have h1 := (netCE (HistHP.sgd init lr wd mom B)).theta_sgd lr wd mom B (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hL x k ∅ t
    rw [filter_trainPts_of_subset (hB.subset k t ht)] at h1
    have h2 := gradient_avg (B k t) ((B k t).card : ℝ)⁻¹ (f := fun s (θ : Par d m H) => Real.log (1 + Real.exp (-(pm (x s).2 * netOut (rdL d m H (x s).1 θ)))))
      (g := fun s => (netCE (HistHP.sgd init lr wd mom B)).pgrad t (x s) ((netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ t)) (θ := (netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ t) fun s _ => by
        have h3 : HasGradientAt (fun θ : Par d m H => logis (x s).2 (netOut (rdL d m H (x s).1 θ)))
            ((netCE (HistHP.sgd init lr wd mom B)).pgrad t (x s) ((netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ t)) ((netCE (HistHP.sgd init lr wd mom B)).theta x k ∅ t) :=
          tg_hasGradientAt_comp (rdL d m H (x s).1) _ ((tg_temperate_loss (m := m) (H := H) (x s).2).1.differentiable (by simp) _)
        have e : (fun θ : Par d m H => logis (x s).2 (netOut (rdL d m H (x s).1 θ))) = fun θ => Real.log (1 + Real.exp (-(pm (x s).2 * netOut (rdL d m H (x s).1 θ)))) :=
          funext fun θ => logis_eq_pm _ _
        rw [e] at h3
        exact h3
    rw [h2]
    exact h1
  score x k ζ := netCE_loss _ ζ _

end net

/-! ## Random seeds -/

section seed
variable {d m H K b : ℕ} {Ω : Type v} [MeasurableSpace Ω]

theorem netCE_seedTraining {init : Ω → Fin K → Par d m H} (lr wd mom : ℕ → ℝ) {B : Ω → Fin K → ℕ → Finset (Pt K b)} {ρ : ℝ} {T : ℕ} (hi : ∀ k, Measurable fun w => init w k) (hB : SeedBatches K b T ρ B) :
    SeedTraining (netCE (⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩ : HistHP d m H K b)) fun w => netCE (HistHP.sgd (init w) lr wd mom (B w)) where
  read _ := rfl
  grad _ := rfl
  score _ := rfl
  init := hi
  α _ _ := measurable_const
  β _ _ := measurable_const
  γ _ _ := measurable_const
  wt k t s := hB.measurable_comp k t fun S => if s ∈ S then ((K : ℝ) - 1) * b / S.card else 0

/-- **Training a tanh network is jointly measurable in the seed and the data.** -/
theorem netCE_seedMeas {init : Ω → Fin K → Par d m H} (lr wd mom : ℕ → ℝ) {B : Ω → Fin K → ℕ → Finset (Pt K b)} {ρ : ℝ} {T : ℕ} (hi : ∀ k, Measurable fun w => init w k) (hB : SeedBatches K b T ρ B) :
    SeedMeas (fun w => (netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV T) (fun w => (netCE (HistHP.sgd (init w) lr wd mom (B w))).dfold T) := by
  refine (netCE_seedTraining lr wd mom hi hB).meas (fun _ z => ?_) (fun z => ?_) T
  · exact (tg_temperate_netGrad (m := m) (H := H) z.2).1.differentiable (by simp)
  · exact (tg_temperate_loss (m := m) (H := H) z.2).1.differentiable (by simp)

end seed

/-- All statements about one seed that are needed below, for the constants of the class of tanh networks. -/
theorem netCE_sgd_hyp (K T m H : ℕ) (hK : 2 ≤ K) (A ρ C₀ r₀ C₁ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ κ : ConstP, ∃ _hKκ : κ.K = K, κ.T = T ∧ ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
      ∀ (init : Fin κ.K → Par d m H) (lr wd mom : ℕ → ℝ) (B : Fin κ.K → ℕ → Finset (Pt κ.K b)), (∀ k, ‖init k‖ ≤ r₀) → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
        TrainBatches κ.K b T ρ B → LHypP (netCE (HistHP.sgd init lr wd mom B)) P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := netCE_inst K T m H hK (1 + A ^ 2 + 2 * A + ρ) (max C₀ r₀) C₁ (lt_max_of_lt_left hC₀) hC₁
  refine ⟨κ, hKκ, hTκ, fun b d hb hd P _ hP init lr wd mom B hi h1 h2 h3 hB => hyp b d hb (hd.trans ?_) P hP _ ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact HistHP.sgd_bdd init lr wd mom B T hA hρ (fun k => (hi k).trans (le_max_right _ _)) h1 h2 h3 hB.size

/-- **Error bars for tanh networks, with initial values of any law and batches drawn at random.** Number of folds `K`, number of steps `T`, width `m`, number of hidden layers `H + 1`, and the bounds `A, ρ, C₀, r₀, C₁, γ, κ₀` are fixed,
`0 < τ < 1/2`. For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` of source counts contains an integer;
* let `d ≤ C₀ n`; let `P` be a law of (feature, label) whose features are sub-Gaussian in every direction with constant `C₁` and whose labels are noisy with constant `γ`; let the seed `w` have any law `ν` on any measurable space, independent of the
  data; let the initial values `init w` be a measurable function of the seed (any law, for example Gaussian) and the batches `B w` a random batch schedule; let `|lr t|, |wd t|, |mom t| ≤ A`. Then for every seed training is SGD on the batch-average
  logistic loss with weight decay and momentum (`NetSgdRun`), and `SeedBars` holds with the good seeds `G = {w | the initial values have norm ≤ r₀, and the expected cross-validated cross-entropy with seed w is ≤ log 2 - κ₀}`: over seed and data,
  the three intervals cover with probability within `η + P(w ∉ G)` of `1 - α`, and over the good seeds the mean of `|width / ideal width - 1|` is at most `η`. All events are measurable and all integrands are integrable. -/
theorem tanh_network_random_seed_any_init (K T m H : ℕ) (hK : 2 ≤ K) (A ρ C₀ r₀ C₁ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ d : ℕ, (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → NoisyLabel γ P →
        ∀ (init : Ω → Fin K → Par d m H) (B : Ω → Fin K → ℕ → Finset (Pt K b)) (lr wd mom : ℕ → ℝ),
          (∀ k, Measurable fun w => init w k) → SeedBatches K b T ρ B → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
            (∀ w, NetSgdRun (init w) lr wd mom (B w) T) ∧
            SeedBars ν (fun w => (netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV T) P (fun w => (netCE (HistHP.sgd (init w) lr wd mom (B w))).dfold T)
              {w | (∀ k, ‖init w k‖ ≤ r₀) ∧ ∫ x, ((netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV T).Rhat x ∂sampleLaw K b P ≤ Real.log 2 - κ₀} τ z α η := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := netCE_sgd_hyp K T m H hK A ρ C₀ r₀ C₁ hA hρ hC₀ hC₁
  subst hKκ
  subst hTκ
  obtain ⟨n₁, h₁⟩ := source_window_nonempty hτ hτ2
  obtain ⟨H1, H2⟩ := trace_reading_history_rad_response.{0} κ
  obtain ⟨C, hC0, hC⟩ := H1 1 one_pos
  have hσ : 0 < 4 * γ * κ₀ := by positivity
  obtain ⟨n₂, h₂⟩ := H2 (4 * γ * κ₀) hσ z α hz τ hτ η hη
  refine ⟨max 2 (max n₁ n₂), fun b hb => ⟨h₁ b (((le_max_left _ _).trans (le_max_right _ _)).trans hb), fun d hd {Ω} _ ν _ P _ hP hn init B lr wd mom hi hB e1 e2 e3 => ?_⟩⟩
  have hb2 : 2 ≤ b := (le_max_left _ _).trans hb
  have hm := netCE_seedMeas lr wd mom hi hB
  have hG : MeasurableSet {w | (∀ k, ‖init w k‖ ≤ r₀) ∧ ∫ x, ((netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV κ.T).Rhat x ∂sampleLaw κ.K b P ≤ Real.log 2 - κ₀} := by
    have h4 : MeasurableSet {w | ∀ k, ‖init w k‖ ≤ r₀} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k => measurableSet_le (hi k).norm measurable_const
    exact h4.inter (hm.measurableSet_score P _)
  have hy : ∀ w, (∀ k, ‖init w k‖ ≤ r₀) → LHypP (netCE (HistHP.sgd (init w) lr wd mom (B w))) P κ.T κ.A κ.C₀ κ.C κ.c κ.Cp := fun w hw =>
    hyp b d hb2 hd P hP (init w) lr wd mom (B w) hw e1 e2 e3 (hB.batches w)
  have hs : ∀ w, (∀ k, ‖init w k‖ ≤ r₀) → ∫ x, ((netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV κ.T).Rhat x ∂sampleLaw κ.K b P ≤ Real.log 2 - κ₀ →
      (4 * γ * κ₀) ^ 2 ≤ ((netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV κ.T).s2 P := fun w hw1 hw2 =>
    netCE_s2_ge (HistHP.sgd (init w) lr wd mom (B w)) κ.T hK hb2 hC₁ hP (HistHP.sgd_bdd (init w) lr wd mom (B w) κ.T hA hρ hw1 e1 e2 e3 (hB.batches w).size) hγ.le hn hκ.le hw2
  refine ⟨fun w => netSgdRun (init w) lr wd mom hK (by omega) (hB.batches w),
    SeedBars.of_seeds hm (by omega) (by omega) ν P hG hτ hz hη.le (fun w hw => lt_of_lt_of_le (by positivity) (hs w hw.1 hw.2)) (fun w hw => ?_) (fun w hw h hh1 hh2 a ha => ?_) fun w hw => ?_⟩
  · exact (hC (netCEInst κ hb2 P _ (hy w hw.1)).toR).1.1
  · have h3 := (hC (netCEInst κ hb2 P _ (hy w hw.1)).toR).2 h hh1 hh2
    exact ⟨h3.int a ha, h3.intSign a ha⟩
  · exact h₂ (netCEInst κ hb2 P _ (hy w hw.1)).toR (((le_max_right _ _).trans (le_max_right _ _)).trans hb) (hs w hw.1 hw.2)

/-- **Error bars for tanh networks, with initial values and batches drawn at random.** Number of folds `K`, number of steps `T`, width `m`, number of hidden layers `H + 1`, and the bounds `A, ρ, C₀, r₀, C₁, γ, κ₀` are fixed, `0 < τ < 1/2`.
For all large `b`:

* the window `b ^ τ ≤ h ≤ b ^ (1 - τ)` of source counts contains an integer;
* let `d ≤ C₀ n`; let `P` be a law of (feature, label) whose features are sub-Gaussian in every direction with constant `C₁` and whose labels are noisy with constant `γ`; let the seed `w` have any law `ν` on any measurable space, independent of the
  data; let the initial values `init w` be a measurable function of the seed bounded by `r₀` and the batches `B w` a random batch schedule; let `|lr t|, |wd t|, |mom t| ≤ A`. Then for every seed training is SGD on the batch-average logistic loss with
  weight decay and momentum (`NetSgdRun`), and `SeedBars` holds with the good seeds `G = {w | expected cross-validated cross-entropy with seed w ≤ log 2 - κ₀}`: over seed and data, the three intervals cover with probability within
  `η + P(w ∉ G)` of `1 - α`, and over the good seeds the mean of `|width / ideal width - 1|` is at most `η`. All events are measurable and all integrands are integrable. -/
theorem tanh_network_random_seed (K T m H : ℕ) (hK : 2 ≤ K) (A ρ C₀ r₀ C₁ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ d : ℕ, (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → NoisyLabel γ P →
        ∀ (init : Ω → Fin K → Par d m H) (B : Ω → Fin K → ℕ → Finset (Pt K b)) (lr wd mom : ℕ → ℝ),
          SeedInit r₀ init → SeedBatches K b T ρ B → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
            (∀ w, NetSgdRun (init w) lr wd mom (B w) T) ∧
            SeedBars ν (fun w => (netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV T) P (fun w => (netCE (HistHP.sgd (init w) lr wd mom (B w))).dfold T)
              {w | ∫ x, ((netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV T).Rhat x ∂sampleLaw K b P ≤ Real.log 2 - κ₀} τ z α η := by
  obtain ⟨n₀, hn⟩ := tanh_network_random_seed_any_init.{v} K T m H hK A ρ C₀ r₀ C₁ hA hρ hC₀ hC₁ hγ hκ hz hτ hτ2 hη
  refine ⟨n₀, fun b hb => ⟨(hn b hb).1, fun d hd {Ω} _ ν _ P _ hP hL init B lr wd mom hi hB h1 h2 h3 => ?_⟩⟩
  have h := (hn b hb).2 d hd ν P hP hL init B lr wd mom hi.meas hB h1 h2 h3
  simp only [hi.bound, implies_true, true_and] at h
  exact h

/-- **Error bounds with initial values and batches drawn at random, tanh networks.** For every `ε > 0` there is a constant `C`, depending only on `K, T, m, H, A, ρ, C₀, r₀, C₁, ε`, such that for every `b ≥ 2`, `d ≤ C₀ n`, every law `P` with sub-Gaussian
features (labels arbitrary), every law of the seed, and averaged over initial values, batches and data: `E |V̂ - s²| ≤ C n ^ (-1/2 + ε)`, and for `1 ≤ h ≤ b` both readings of a single training run have error at most
`C n ^ ε (h / n + h ^ (-1/2) + n ^ (-1/2))`. No lower bound on the variance is needed. -/
theorem tanh_network_random_seed_error (K T m H : ℕ) (hK : 2 ≤ K) (A ρ C₀ r₀ C₁ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b d : ℕ), 2 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P →
      ∀ (init : Ω → Fin K → Par d m H) (B : Ω → Fin K → ℕ → Finset (Pt K b)) (lr wd mom : ℕ → ℝ),
        SeedInit r₀ init → SeedBatches K b T ρ B → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
          SeedError ν P {()} (fun _ (q : Ω × (Pt K b → Smp d)) => ((netCE (HistHP.sgd (init q.1) lr wd mom (B q.1))).toCV T).Vhat q.2 - ((netCE (HistHP.sgd (init q.1) lr wd mom (B q.1))).toCV T).s2 P)
            (C * ((K : ℝ) * b) ^ (-(1 / 2 : ℝ) + ε)) ∧
          ∀ h : ℕ, 1 ≤ h → h ≤ b → SeedRead ν (fun w => (netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV T) P (fun w => (netCE (HistHP.sgd (init w) lr wd mom (B w))).dfold T) h
            (C * ((K : ℝ) * b) ^ ε * ((h : ℝ) / ((K : ℝ) * b) + 1 / √(h : ℝ) + 1 / √((K : ℝ) * b))) := by
  obtain ⟨κ, hKκ, hTκ, hyp⟩ := netCE_sgd_hyp K T m H hK A ρ C₀ r₀ C₁ hA hρ hC₀ hC₁
  subst hKκ
  subst hTκ
  obtain ⟨C, hC0, hC⟩ := (trace_reading_history_rad_response.{0} κ).1 ε hε
  refine ⟨C, hC0, fun b d hb hd {Ω} _ ν _ P _ hP init B lr wd mom hi hB e1 e2 e3 => ?_⟩
  have hy := fun w => hyp b d hb hd P hP (init w) lr wd mom (B w) (hi.bound w) e1 e2 e3 (hB.batches w)
  have hm := netCE_seedMeas lr wd mom hi.meas hB
  refine ⟨SeedError.of_seeds ν P (singleton_nonempty _) (fun _ _ => hm.measurable_Vhat.sub ((hm.measurable_s2 P).comp measurable_fst)) (fun w _ _ => ?_) fun w => ?_,
    fun h hh1 hh2 => SeedRead.of_seeds hm ν P hh2 fun w => (hC (netCEInst κ hb P _ (hy w)).toR).2 h hh1 hh2⟩
  · exact (hC (netCEInst κ hb P _ (hy w)).toR).1.1.sub (integrable_const (((netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV κ.T).s2 P))
  · rw [sum_singleton, card_singleton, Nat.cast_one, div_one]
    exact (hC (netCEInst κ hb P _ (hy w)).toR).1.2

/-- **The two-layer tanh network with Gaussian features, initial values and batches drawn at random.** The network is `f_θ(x) = ∑ i, v_i tanh (⟨w_i, x⟩ + β_i) + v₀` with `m` hidden units, all of `(w, β, v, v₀)` are trained on the logistic loss of `±1`
labels by `T` steps of mini-batch SGD with momentum and weight decay, the score is the same loss; the features are `N(0, I_d)` with `d ≤ C₀ n`, the labels are noisy with constant `γ`. Initial values and batches are drawn at random, independently of
the data. The conclusions are those of `tanh_network_random_seed`. -/
theorem two_layer_tanh_random_seed (K T m : ℕ) (hK : 2 ≤ K) (A ρ C₀ r₀ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hC₀ : 0 < C₀) {γ κ₀ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₀)
    {z α : ℝ} (hz : IsTwoSided z α) {τ : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) {η : ℝ} (hη : 0 < η) :
    (∀ (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (θ : Par d m 0), netOut (rdL d m 0 x θ)
      = (∑ i, θ.snd (.inr (.inr (.inl i))) * Real.tanh ((∑ j, θ.fst (i, j) * x j) + θ.snd (.inr (.inl (0, i))))) + θ.snd (.inr (.inr (.inr ())))) ∧
    ∃ n₀ : ℕ, ∀ b : ℕ, n₀ ≤ b →
      (∃ h : ℕ, 1 ≤ h ∧ h ≤ b ∧ (b : ℝ) ^ τ ≤ h ∧ (h : ℝ) ≤ (b : ℝ) ^ (1 - τ)) ∧
      ∀ d : ℕ, (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → ∀ {Ω : Type v} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure (Smp d)) [IsProbabilityMeasure P],
        P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d)) → NoisyLabel γ P →
        ∀ (init : Ω → Fin K → Par d m 0) (B : Ω → Fin K → ℕ → Finset (Pt K b)) (lr wd mom : ℕ → ℝ),
          SeedInit r₀ init → SeedBatches K b T ρ B → (∀ t < T, |lr t| ≤ A) → (∀ t < T, |wd t| ≤ A) → (∀ t < T, |mom t| ≤ A) →
            (∀ w, NetSgdRun (init w) lr wd mom (B w) T) ∧
            SeedBars ν (fun w => (netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV T) P (fun w => (netCE (HistHP.sgd (init w) lr wd mom (B w))).dfold T)
              {w | ∫ x, ((netCE (HistHP.sgd (init w) lr wd mom (B w))).toCV T).Rhat x ∂sampleLaw K b P ≤ Real.log 2 - κ₀} τ z α η := by
  refine ⟨fun d x θ => netOut_two_layer x θ, ?_⟩
  obtain ⟨n₀, hn⟩ := tanh_network_random_seed.{v} K T m 0 hK A ρ C₀ r₀ 2 hA hρ hC₀ two_pos hγ hκ hz hτ hτ2 hη
  exact ⟨n₀, fun b hb => ⟨(hn b hb).1, fun d hd {Ω} _ ν _ P _ hP => (hn b hb).2 d hd ν P (subG_of_gauss hP)⟩⟩

end CVNet
