import CVNet.StableTraining.TwoLayerNetworkInterval
import CVNet.StableTraining.TwoPassInterval
/-! # Two linear passes per fold: training rules that qualify, and one round of sampling

Convex losses with weight decay, training for a bounded learning time, ridge-penalised logistic regression on frozen Gaussian
features, and two-layer `tanh` networks with all weights trained. In all of them the variance estimate costs one forward and one reverse
linear pass through each stored run and round, for any number of training steps. With a single round and about `n^{1/3}` sources
per fold the coverage error is of order `n^{-1/3}` up to logarithms. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet
universe u v w

/-- **A convex head with weight decay: two linear passes per fold are enough, for any number of steps.** -/
theorem ridge_head_two_pass_interval (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (lam : ℝ), 2 ≤ b →
        S.PlainGD A → S.ConvexDecay T A ϱ lam → finrank ℝ E ≤ m → SubGaussianReading S.read P Cx →
        (sampleLaw K b P).real {x | ¬ S.BoundedStack ϱ x} ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P →
        ∀ (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → R ≤ K * b → ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b P).prod (Round.lawR K b h R)).real
              {q | |√((K : ℝ) * b) * ((S.toCV T).Rhat q.1 - (S.toCV T).Rbar P q.1)|
                ≤ z * √(S.twoPassVhat T h q.1 q.2)} - (1 - α)|
            ≤ C * (max 1 (1 / lam) ^ 44 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b)
              + max 1 (1 / lam) ^ 88 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((R : ℝ) * h)
              + max 1 (1 / lam) ^ 16 * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 6 * √((h : ℝ) / b)) := by
  obtain ⟨C, hC, H⟩ := stable_training_two_pass_interval.{u, v, w} K hK A ϱ Cx Cω c₀ m hc
  refine ⟨C, hC, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T lam hb hS hcd hm hr hst hs2 h R hh hhb hR hRn z α hz
  have hsub : {x : Pt K b → Z | ¬ ∀ k, S.StableSteps T (max 1 (1 / lam)) x k} ⊆ {x | ¬ S.BoundedStack ϱ x} :=
    fun x hx hx' => hx fun k => hcd.stableSteps hS hK hx' k
  exact H Z Θ E P b S T _ hb (hcd.stableTraining hS hK hm hr hst) ((measureReal_mono hsub).trans hst) hs2
    h R hh hhb hR hRn z α hz

/-- The amplification enters the three terms of the rate with a power at most 88. -/
theorem two_pass_rate_le_mul {Λ u v w lg : ℝ} (hΛ : 1 ≤ Λ) (_hlg : 0 ≤ lg) (hu : 0 ≤ u) (_hv : 0 ≤ v) (hw : 0 ≤ w) :
    Λ ^ 44 * lg ^ 12 / u + Λ ^ 88 * lg ^ 24 / v + Λ ^ 16 * lg ^ 6 * w ≤ Λ ^ 88 * (lg ^ 12 / u + lg ^ 24 / v + lg ^ 6 * w) := by
  have h1 : Λ ^ 44 ≤ Λ ^ 88 := pow_le_pow_right₀ hΛ (by norm_num)
  have h2 : Λ ^ 16 ≤ Λ ^ 88 := pow_le_pow_right₀ hΛ (by norm_num)
  have p1 : 0 ≤ lg ^ 12 / u := by positivity
  have p2 : 0 ≤ lg ^ 6 * w := by positivity
  have q1 := mul_le_mul_of_nonneg_right h1 p1
  have q2 := mul_le_mul_of_nonneg_right h2 p2
  calc Λ ^ 44 * lg ^ 12 / u + Λ ^ 88 * lg ^ 24 / v + Λ ^ 16 * lg ^ 6 * w
      = Λ ^ 44 * (lg ^ 12 / u) + Λ ^ 88 * (lg ^ 24 / v) + Λ ^ 16 * (lg ^ 6 * w) := by ring
    _ ≤ Λ ^ 88 * (lg ^ 12 / u) + Λ ^ 88 * (lg ^ 24 / v) + Λ ^ 88 * (lg ^ 6 * w) := by linarith
    _ = _ := by ring

/-- **Training for a bounded learning time, without convexity: two linear passes per fold are enough, for any number of steps.** The
step sizes sum to at most `H`; the constant depends on `H`, not on the number of steps `T`. -/
theorem bounded_time_two_pass_interval (K : ℕ) (hK : 2 ≤ K) (A ϱ Cx Cω c₀ H : ℝ) (m : ℕ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ), 2 ≤ b →
        S.PlainGD A → S.BoundedTime T H → finrank ℝ E ≤ m → SubGaussianReading S.read P Cx →
        (sampleLaw K b P).real {x | ¬ S.BoundedStack ϱ x} ≤ Cω / ((K : ℝ) * b) ^ 8 →
        c₀ ≤ (S.toCV T).s2 P →
        ∀ (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → R ≤ K * b → ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b P).prod (Round.lawR K b h R)).real
              {q | |√((K : ℝ) * b) * ((S.toCV T).Rhat q.1 - (S.toCV T).Rbar P q.1)|
                ≤ z * √(S.twoPassVhat T h q.1 q.2)} - (1 - α)|
            ≤ C * (Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b)
              + Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((R : ℝ) * h)
              + Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 6 * √((h : ℝ) / b)) := by
  obtain ⟨C, hC, H'⟩ := stable_training_two_pass_interval.{u, v, w} K hK A ϱ Cx Cω c₀ m hc
  refine ⟨C * max 1 (H * Real.exp (2 * A ^ 2 * ϱ ^ 2 * H)) ^ 88, by positivity, ?_⟩
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ P _ b S T hb hS hT hm hr hst hs2 h R hh hhb hR hRn z α hz
  have hlog := zero_le_one.trans (one_le_log_size hK hb T).1
  have hsub : {x : Pt K b → Z | ¬ ∀ k, S.StableSteps T (max 1 (H * Real.exp (2 * A ^ 2 * ϱ ^ 2 * H))) x k}
      ⊆ {x | ¬ S.BoundedStack ϱ x} := fun x hx hx' => hx fun k => hT.stableSteps hS hK hx' k
  refine (H' Z Θ E P b S T _ hb (hT.stableTraining hS hK hm hr hst) ((measureReal_mono hsub).trans hst) hs2
    h R hh hhb hR hRn z α hz).trans ?_
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (two_pass_rate_le_mul (le_max_left _ _) hlog (Real.sqrt_nonneg _) (by positivity) (by positivity)) hC

/-- **Ridge-penalised logistic regression on frozen Gaussian features, two linear passes per fold**, for any number of steps and with
nothing left to assume; the setting is that of `logistic_head_interval`. -/
theorem logistic_head_two_pass_interval (K : ℕ) (hK : 2 ≤ K) (C₀ C₁ ρ cost lam W : ℝ) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 < C₁) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) (hlam : 0 < lam) :
    ∃ C η₀ : ℝ, 0 ≤ C ∧ 0 < η₀ ∧
      ∀ (b d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : HeadSchedule d K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → Measurable y₀ → (∀ t, 0 ≤ q.lr t ∧ q.lr t ≤ η₀) →
        (∀ k t s, 0 ≤ q.wt k t s ∧ q.wt k t s ≤ W) →
        ∀ (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → R ≤ K * b → ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b (gaussTeacher d C₁ y₀ ρ)).prod (Round.lawR K b h R)).real
              {p | |√((K : ℝ) * b) * (((logisticHead q lam cost).toCV T).Rhat p.1
                  - ((logisticHead q lam cost).toCV T).Rbar (gaussTeacher d C₁ y₀ ρ) p.1)|
                ≤ z * √((logisticHead q lam cost).twoPassVhat T h p.1 p.2)} - (1 - α)|
            ≤ C * (Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b)
              + Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((R : ℝ) * h)
              + Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 6 * √((h : ℝ) / b)) := by
  obtain ⟨A, ϱ, η₀, hη, H₁⟩ := logisticHead_hypotheses C₀ C₁ cost lam W hC₀ hC₁ hcost0 hlam
  obtain ⟨C, hC, H⟩ := stable_training_two_pass_interval.{0, 0, 0} K hK A ϱ (max 2 (C₁ ^ 2))
    (Nat.factorial 8 : ℝ) _ 1 (noise_cost_pos hρ0 hρ1 hcost)
  refine ⟨C * max 1 (1 / lam) ^ 88, η₀, by positivity, hη, ?_⟩
  intro b d y₀ q T hb hd hy hlr hwt h R hh hhb hR hRn z α hz
  obtain ⟨hP, hS, hs2, hcd⟩ := H₁ K b d ρ y₀ q T hK hb hρ0.le hρ1.le hd hy hlr hwt
  have hsub : {x : Pt K b → Smp d | ¬ ∀ k, (logisticHead q lam cost).StableSteps T (max 1 (1 / lam)) x k}
      ⊆ {x | ¬ ((logisticHead q lam cost).BoundedStack ϱ x
          ∧ ∀ k, (logisticHead q lam cost).BoundedAmplification T (max 1 (1 / lam)) x k)} :=
    fun x hx hx' => hx fun k => hcd.stableSteps hS.plain hK hx'.1 k
  have hst := (measureReal_mono (μ := sampleLaw K b (gaussTeacher d C₁ y₀ ρ)) hsub).trans hS.event
  have hlog := zero_le_one.trans (one_le_log_size hK hb T).1
  refine (H (Smp d) (EuclideanSpace ℝ (Fin d)) ℝ (gaussTeacher d C₁ y₀ ρ) b (logisticHead q lam cost) T _ hb hS hst hs2
    h R hh hhb hR hRn z α hz).trans ?_
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (two_pass_rate_le_mul (le_max_left _ _) hlog (Real.sqrt_nonneg _) (by positivity) (by positivity)) hC

/-- **Two-layer networks with all weights trained, two linear passes per fold**, for any number of steps and for every data law with
sub-Gaussian features whose law is symmetric about zero and with noisy labels. -/
theorem two_layer_network_two_pass_interval_of_law (K : ℕ) (hK : 2 ≤ K) (m : ℕ) (C₀ C₁ γ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 < C₁) (hγ : 0 < γ) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (q : TwoSchedule d m K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → SubG C₁ P → SymmetricLaw (P.map Prod.fst) → NoisyLabel γ P → q.Bounded T V₀ W H₀ →
        ∀ (h R : ℕ), 1 ≤ h → h ≤ b → 1 ≤ R → R ≤ K * b → ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b P).prod (Round.lawR K b h R)).real
              {p | |√((K : ℝ) * b) * (((twoLayerNet q cost).toCV T).Rhat p.1 - ((twoLayerNet q cost).toCV T).Rbar P p.1)|
                ≤ z * √((twoLayerNet q cost).twoPassVhat T h p.1 p.2)} - (1 - α)|
            ≤ C * (Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b)
              + Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((R : ℝ) * h)
              + Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 6 * √((h : ℝ) / b)) := by
  have hc₀ : 0 < γ * ((cost - 1) / 4) ^ 2 := by
    have : (cost - 1) / 4 ≠ 0 := div_ne_zero (sub_ne_zero.2 hcost) (by norm_num)
    positivity
  obtain ⟨c, hc, A, ϱ, Λ, hΛ, H⟩ := twoLayer_hypotheses m C₀ C₁ γ cost V₀ W H₀ hC₀ hC₁ hγ.le hcost0
  obtain ⟨C, hC, H₂⟩ := stable_training_two_pass_interval.{0, 0, 0} K hK A ϱ (((m : ℝ) + 1) * max 2 (C₁ ^ 2)) (Nat.factorial 8 : ℝ)
    (γ * ((cost - 1) / 4) ^ 2) (2 * m) hc₀
  refine ⟨C * Λ ^ 88, by positivity, ?_⟩
  intro b d P _ q T hb hd hS hsym hn hq h R hh hhb hR hRn z α hz
  obtain ⟨hst, hs2, e1, -, e3, hsteps⟩ := H K b d P q T hK hb hd hS hsym hn hq
  have hlog := zero_le_one.trans (one_le_log_size hK hb T).1
  simp only [e3]
  rw [e1]
  refine (H₂ (Smp d) (TwoPar d m) (TwoRd m) P b (twoLayer c hc q cost) T Λ hb hst hsteps hs2 h R hh hhb hR hRn z α hz).trans ?_
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (two_pass_rate_le_mul hΛ hlog (Real.sqrt_nonneg _) (by positivity) (by positivity)) hC

/-- Arithmetic of a single round with about `n^{1/3}` sources per fold. -/
theorem one_round_rate_le {K b h : ℕ} {lg : ℝ} (hK : 2 ≤ K) (hb : 2 ≤ b) (hlg : 1 ≤ lg)
    (h1 : ((K : ℝ) * b) ^ ((1 : ℝ) / 3) ≤ h) (h2 : (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ ((1 : ℝ) / 3)) :
    lg ^ 12 / √((K : ℝ) * b) + lg ^ 24 / (((1 : ℕ) : ℝ) * h) + lg ^ 6 * √((h : ℝ) / b)
      ≤ (2 + 2 * K) * (lg ^ 24 / ((K : ℝ) * b) ^ ((1 : ℝ) / 3)) := by
  have hn4 := four_le_size hK hb
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set n : ℝ := (K : ℝ) * b with hn
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  set r := n ^ ((1 : ℝ) / 3) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hr3 : r ^ 3 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hl0 : 0 < lg := by linarith
  have t1 : lg ^ 12 / √n ≤ lg ^ 24 / r := by
    refine div_le_div₀ (by positivity) (pow_le_pow_right₀ hlg (by norm_num)) hr0 ?_
    rw [hr, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have t2 : lg ^ 24 / (((1 : ℕ) : ℝ) * h) ≤ lg ^ 24 / r := by
    rw [Nat.cast_one, one_mul]
    exact div_le_div_of_nonneg_left (by positivity) hr0 h1
  have t3 : √((h : ℝ) / b) ≤ 2 * K / r := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ hb0 (by positivity)]
    calc (h : ℝ) * r ^ 2 ≤ 2 * r * r ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * (K : ℝ) * 1 * b := by rw [show 2 * r * r ^ 2 = 2 * r ^ 3 by ring, hr3, hn]; ring
      _ ≤ 2 * (K : ℝ) * (2 * K) * b := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hb0.le
          linarith
      _ = _ := by ring
  have t4 : lg ^ 6 * √((h : ℝ) / b) ≤ 2 * K * (lg ^ 24 / r) := by
    calc lg ^ 6 * √((h : ℝ) / b) ≤ lg ^ 24 * (2 * K / r) :=
          mul_le_mul (pow_le_pow_right₀ hlg (by norm_num)) t3 (by positivity) (by positivity)
      _ = _ := by ring
  linarith

/-- **One round is enough.** With a single round of `h ≈ n^{1/3}` signed sources per fold the variance estimate costs one forward and
one reverse linear pass per fold, whatever the number of training steps, and the coverage error is of order `n^{-1/3}` up to powers of
`log (e n (T + 1))`. Stated for two-layer networks with all weights trained, on Gaussian inputs with labels from an arbitrary
teacher with random flips; the setting is that of `two_layer_network_interval`. -/
theorem two_layer_network_one_round_interval (K : ℕ) (hK : 2 ≤ K) (m : ℕ) (C₀ C₁ ρ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : TwoSchedule d m K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → Measurable y₀ → q.Bounded T V₀ W H₀ →
        ∀ h : ℕ, ((K : ℝ) * b) ^ ((1 : ℝ) / 3) ≤ h → (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ ((1 : ℝ) / 3) → h ≤ b →
        ∀ z α : ℝ, IsTwoSided z α →
          |((sampleLaw K b (gaussTeacher d C₁ y₀ ρ)).prod (Round.lawR K b h 1)).real
              {p | |√((K : ℝ) * b) * (((twoLayerNet q cost).toCV T).Rhat p.1
                    - ((twoLayerNet q cost).toCV T).Rbar (gaussTeacher d C₁ y₀ ρ) p.1)|
                ≤ z * √((twoLayerNet q cost).twoPassVhat T h p.1 p.2)} - (1 - α)|
            ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 24 / ((K : ℝ) * b) ^ ((1 : ℝ) / 3) := by
  obtain ⟨C, hC, H⟩ := two_layer_network_two_pass_interval_of_law K hK m C₀ C₁ (ρ * (1 - ρ)) cost V₀ W H₀ hC₀ hC₁
    (mul_pos hρ0 (by linarith)) hcost0 hcost
  refine ⟨C * (2 + 2 * K), by positivity, ?_⟩
  intro b d y₀ q T hb hd hy hq h h1 h2 hhb z α hz
  obtain ⟨hP, hS, hsym, hn⟩ := gaussTeacher_facts hC₁ hy hρ0.le hρ1.le
  have hn4 := four_le_size hK hb
  have hh : 1 ≤ h := by
    have h3 : (1 : ℝ) ≤ h := (Real.one_le_rpow (by linarith) (by norm_num)).trans h1
    exact_mod_cast h3
  have hRn : 1 ≤ K * b := Nat.mul_pos (by omega) (by omega)
  refine (H b d (gaussTeacher d C₁ y₀ ρ) q T hb hd hS hsym hn hq h 1 hh hhb le_rfl hRn z α hz).trans ?_
  refine (mul_le_mul_of_nonneg_left (one_round_rate_le hK hb (one_le_log_size hK hb T).1 h1 h2) hC).trans (le_of_eq ?_)
  ring

end CVNet
