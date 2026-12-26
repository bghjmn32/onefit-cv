import CVNet.StableTraining.BoundedTime
import CVNet.StableTraining.LogisticHeadInterval
import CVNet.StableTraining.StableTrainingWidth
import CVNet.StableTraining.TwoLayerNetworkRun
import CVNet.StableTraining.TwoPassReading
/-! # Example: two-layer `tanh` networks with all weights trained, for any number of steps

The network `f(x) = ∑ i, v_i tanh ⟨w_i, x⟩` has a fixed number `m` of hidden units and inputs in dimension up to a multiple of the
sample size. Hidden weights and output weights are trained together by gradient descent on the logistic loss, a loss that is not
convex in the weights. The hidden weights start anywhere. The step sizes sum to at most `H₀`, the learning time; the number of
steps is arbitrary. Every hypothesis of the general theorems is verified for a network with bounded output weights, and
the run of the network itself never leaves the region where the two agree. -/

open MeasureTheory ProbabilityTheory Finset Module

namespace CVNet

section
variable {d m K b : ℕ}

/-- With a cutoff with bounded derivatives, the training gradients and the scores satisfy the smoothness conditions of the general
theorems. -/
theorem twoLayer_plainGD {c : ℝ → ℝ} (hc : BoundedC3 c) {q : TwoSchedule d m K b} {cost A₀ W : ℝ}
    (hA₀ : ∀ (y : Bool) (e : TwoRd m), ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (twoGrad c y) e‖ ≤ A₀ ∧
      ‖iteratedFDeriv ℝ i (fun e : TwoRd m => costBrier cost y (twoOut c e)) e‖ ≤ A₀)
    (hlr : ∀ t, 0 ≤ q.lr t) (hwt : ∀ k t s, |q.wt k t s| ≤ W) :
    (twoLayer c hc.smooth.continuous q cost).PlainGD (max A₀ W) where
  mom_zero _ := rfl
  ext_zero _ := rfl
  lr_nonneg := hlr
  wt_le k t s := (hwt k t s).trans (le_max_right _ _)
  grad_smooth z := (boundedC3_twoGrad hc z.2).smooth
  grad_le z e i hi := (hA₀ z.2 e i hi).1.trans (le_max_left _ _)
  score_smooth z := (boundedC3_twoScore hc cost z.2).smooth
  score_le z e i hi := (hA₀ z.2 e i hi).2.trans (le_max_left _ _)

/-- The variance estimate read off the stored runs is the same with and without cutoff. -/
theorem tangentVhat_cutoff_eq {c : ℝ → ℝ} (hc : Continuous c) {q : TwoSchedule d m K b} {cost : ℝ} {T : ℕ} {V₀ W H₀ V : ℝ}
    (hq : q.Bounded T V₀ W H₀) (hW0 : 0 ≤ W) (hV : V₀ + W * H₀ < V) (hcV : ∀ t, |t| < V → c t = t)
    (hT : ∀ (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) (i : Fin m),
      |(twoLayer c hc q cost).par x k B T (.inr i)| < V) (x : Pt K b → Smp d) :
    (twoLayer id continuous_id q cost).tangentVhat T x = (twoLayer c hc q cost).tangentVhat T x := by
  unfold GDSpec.tangentVhat
  rw [toCV_cutoff_eq hc hq hW0 hV hcV hT, tangentTable_cutoff_eq hc hq hW0 hV hcV hT]

/-- The tables with one shared linearisation coincide, with and without cutoff. -/
theorem dtil_cutoff_eq {c : ℝ → ℝ} (hc : Continuous c) {q : TwoSchedule d m K b} {cost : ℝ} {T : ℕ} {V₀ W H₀ V : ℝ}
    (hq : q.Bounded T V₀ W H₀) (hW0 : 0 ≤ W) (hV : V₀ + W * H₀ < V) (hcV : ∀ t, |t| < V → c t = t)
    (hT : ∀ (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) (i : Fin m),
      |(twoLayer c hc q cost).par x k B T (.inr i)| < V) (x : Pt K b → Smp d) (a : Fin K → Finset (Fin b)) :
    (twoLayer id continuous_id q cost).dtil T 1 true x a = (twoLayer c hc q cost).dtil T 1 true x a := by
  funext i j
  have h : ∀ (c : ℝ → ℝ) (hc : Continuous c), (twoLayer c hc q cost).dtil T 1 true x a i j = if i.1 = j.1 then 0 else
      fderiv ℝ (fun e : TwoRd m => costBrier cost (x i).2 (twoOut c e)) (twoRead d m (x i).1 ((twoLayer c hc q cost).par x i.1 ∅ T))
        (twoRead d m (x i).1 ((twoLayer c hc q cost).tan 1 x i.1 (remSet true a j.1) j T).1) := fun _ _ => rfl
  rw [h, h, par_cutoff_eq hc hq hW0 hV hcV x i.1 ∅ le_rfl,
    tan_cutoff_eq hc hq hW0 hV hcV x i.1 (remSet true a j.1) j T le_rfl,
    fderiv_twoScore_eq (c := c) hcV (fun l => hT x i.1 ∅ l)]

/-- The variance estimate from two linear passes per fold is the same with and without cutoff. -/
theorem twoPassVhat_cutoff_eq {c : ℝ → ℝ} (hc : Continuous c) {q : TwoSchedule d m K b} {cost : ℝ} {T : ℕ} {V₀ W H₀ V : ℝ}
    (hq : q.Bounded T V₀ W H₀) (hW0 : 0 ≤ W) (hV : V₀ + W * H₀ < V) (hcV : ∀ t, |t| < V → c t = t)
    (hT : ∀ (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) (i : Fin m),
      |(twoLayer c hc q cost).par x k B T (.inr i)| < V) (h : ℕ) {R : ℕ} (x : Pt K b → Smp d) (ω : Fin R → Round K b) :
    (twoLayer id continuous_id q cost).twoPassVhat T h x ω = (twoLayer c hc q cost).twoPassVhat T h x ω := by
  unfold GDSpec.twoPassVhat
  simp only [dtil_cutoff_eq hc hq hW0 hV hcV hT x]
  rw [toCV_cutoff_eq hc hq hW0 hV hcV hT]

/-- The output of the network is odd in the input. -/
theorem twoOut_neg (x : EuclideanSpace ℝ (Fin d)) (θ : TwoPar d m) :
    twoOut id (twoRead d m (-x) θ) = -twoOut id (twoRead d m x θ) := by
  rw [twoOut_id, twoOut_id, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∑ j, θ (.inl (i, j)) * (-x) j = -∑ j, θ (.inl (i, j)) * x j := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by simp
  rw [h, Real.tanh_neg, mul_neg]

theorem measurable_twoOut : Measurable fun p : EuclideanSpace ℝ (Fin d) × TwoPar d m => twoOut id (twoRead d m p.1 p.2) := by
  have h : Continuous fun p : EuclideanSpace ℝ (Fin d) × TwoPar d m => twoRead d m p.1 p.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    cases i with
    | inl i => exact continuous_finsetSum _ fun j _ =>
        ((PiLp.continuous_apply 2 _ _).comp continuous_snd).mul ((PiLp.continuous_apply 2 _ _).comp continuous_fst)
    | inr i => exact (PiLp.continuous_apply 2 _ _).comp continuous_snd
  exact ((continuous_twoOut continuous_id).comp h).measurable

end

/-- **Every hypothesis of the general theorems holds for two-layer networks with all weights trained.** The network is compared with the
one whose output weights are cut off at a level that no run reaches: the two have the same `K`-fold procedure and the same variance
estimates read off the stored runs, for every data set, and the second one satisfies the conditions of stable training for every
number of steps. The true variance is bounded below. -/
theorem twoLayer_hypotheses (m : ℕ) (C₀ C₁ γ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hγ : 0 ≤ γ) (hcost0 : 0 ≤ cost) :
    ∃ (c : ℝ → ℝ) (hc : Continuous c) (A ϱ Λ : ℝ), 1 ≤ Λ ∧
      ∀ (K b d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (q : TwoSchedule d m K b) (T : ℕ), 2 ≤ K → 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → SubG C₁ P → SymmetricLaw (P.map Prod.fst) → NoisyLabel γ P → q.Bounded T V₀ W H₀ →
          (twoLayer c hc q cost).StableTraining P T A ϱ (((m : ℝ) + 1) * max 2 (C₁ ^ 2)) (Nat.factorial 8 : ℝ) Λ (2 * m) ∧
          γ * ((cost - 1) / 4) ^ 2 ≤ ((twoLayer c hc q cost).toCV T).s2 P ∧
          (twoLayerNet q cost).toCV T = (twoLayer c hc q cost).toCV T ∧
          (∀ x, (twoLayerNet q cost).tangentVhat T x = (twoLayer c hc q cost).tangentVhat T x) ∧
          (∀ (h R : ℕ) (x : Pt K b → Smp d) (ω : Fin R → Round K b),
            (twoLayerNet q cost).twoPassVhat T h x ω = (twoLayer c hc q cost).twoPassVhat T h x ω) ∧
          (sampleLaw K b P).real {x | ¬ ∀ k, (twoLayer c hc q cost).StableSteps T Λ x k}
            ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 := by
  obtain ⟨W', hW'⟩ : ∃ W' : ℝ, W' = max W 0 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W' := by rw [hW']; exact le_max_right _ _
  have hWW : W ≤ W' := by rw [hW']; exact le_max_left _ _
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = V₀ + W' * H₀ + 1 := ⟨_, rfl⟩
  have hV : V₀ + W' * H₀ < V := by rw [hVdef]; linarith
  obtain ⟨c, hc, hcV⟩ := exists_cutoff V
  obtain ⟨A₀, hA0, hA₀⟩ := exists_two_bound hc m cost
  have hcc : Continuous c := hc.smooth.continuous
  refine ⟨c, hcc, max A₀ W', max (stackConst C₀ C₁) 1,
    max 1 (H₀ * Real.exp (2 * max A₀ W' ^ 2 * max (stackConst C₀ C₁) 1 ^ 2 * H₀)), le_max_left _ _, ?_⟩
  intro K b d P _ q T hK hb hd hS hsym hn hq
  have hq' : q.Bounded T V₀ W' H₀ :=
    ⟨hq.init_le, hq.keep_le, hq.lr_nonneg, hq.sum_lr, fun k t s => (hq.wt_le k t s).trans hWW⟩
  have hn0 : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hplain : (twoLayer c hcc q cost).PlainGD (max A₀ W') := twoLayer_plainGD hc hA₀ hq.lr_nonneg hq'.wt_le
  have htime : (twoLayer c hcc q cost).BoundedTime T H₀ := ⟨hq.keep_le, hq.sum_lr⟩
  have hfin : finrank ℝ (TwoRd m) ≤ 2 * m := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]; omega
  have hread : SubGaussianReading (twoLayer c hcc q cost).read P (((m : ℝ) + 1) * max 2 (C₁ ^ 2)) :=
    hS.subGaussianReading_twoRead hC₁ m
  have hstack : (sampleLaw K b P).real {x | ¬ (twoLayer c hcc q cost).BoundedStack (max (stackConst C₀ C₁) 1) x}
      ≤ (Nat.factorial 8 : ℝ) / ((K : ℝ) * b) ^ 8 := hS.prob_stack_twoRead_gt_le hC₀ hC₁ hn0 hd m
  have hT : ∀ (x : Pt K b → Smp d) (k : Fin K) (B : Finset (Pt K b)) (i : Fin m),
      |(twoLayer c hcc q cost).par x k B T (.inr i)| < V :=
    fun x k B i => (abs_par_inr_le' hcc hq' hW0 x k B i le_rfl).trans_lt hV
  have hs2 : γ * ((cost - 1) / 4) ^ 2 ≤ ((twoLayer id continuous_id q cost).toCV T).s2 P :=
    oddLogit_s2_ge (twoLayer id continuous_id q cost) (F := fun ξ θ => twoOut id (twoRead d m ξ θ)) hcost0 measurable_twoOut
      twoOut_neg (fun _ _ => rfl) hsym hγ hn (by omega) (by omega) T
  have e1 := toCV_cutoff_eq hcc hq' hW0 hV hcV hT
  rw [e1] at hs2
  have hsub : {x : Pt K b → Smp d | ¬ ∀ k, (twoLayer c hcc q cost).StableSteps T
        (max 1 (H₀ * Real.exp (2 * max A₀ W' ^ 2 * max (stackConst C₀ C₁) 1 ^ 2 * H₀))) x k}
      ⊆ {x | ¬ (twoLayer c hcc q cost).BoundedStack (max (stackConst C₀ C₁) 1) x} :=
    fun x hx hx' => hx fun k => htime.stableSteps hplain hK hx' k
  have hsteps := (measureReal_mono (μ := sampleLaw K b P) hsub).trans hstack
  exact ⟨htime.stableTraining hplain hK hfin hread hstack, hs2, e1, fun x => tangentVhat_cutoff_eq hcc hq' hW0 hV hcV hT x,
    fun h R x ω => twoPassVhat_cutoff_eq hcc hq' hW0 hV hcV hT h x ω, hsteps⟩

/-- **Two-layer networks with all weights trained: coverage for any number of steps**, for every data law with sub-Gaussian features
whose law is symmetric about zero and with noisy labels. Both variance estimates are covered: the one that refits after each
deletion, and the one read off the `K` stored training runs. -/
theorem two_layer_network_interval_of_law (K : ℕ) (hK : 2 ≤ K) (m : ℕ) (C₀ C₁ γ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hγ : 0 < γ) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (q : TwoSchedule d m K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → SubG C₁ P → SymmetricLaw (P.map Prod.fst) → NoisyLabel γ P →
        q.Bounded T V₀ W H₀ → ∀ z α : ℝ, IsTwoSided z α →
          |((twoLayerNet q cost).toCV T).cover P z - (1 - α)|
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) ∧
            |(sampleLaw K b P).real
                {x | |√((K : ℝ) * b) * (((twoLayerNet q cost).toCV T).Rhat x - ((twoLayerNet q cost).toCV T).Rbar P x)|
                  ≤ z * √((twoLayerNet q cost).tangentVhat T x)} - (1 - α)|
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  have hc₀ : 0 < γ * ((cost - 1) / 4) ^ 2 := by
    have : (cost - 1) / 4 ≠ 0 := div_ne_zero (sub_ne_zero.2 hcost) (by norm_num)
    positivity
  obtain ⟨c, hc, A, ϱ, Λ, hΛ, H⟩ := twoLayer_hypotheses m C₀ C₁ γ cost V₀ W H₀ hC₀ hC₁ hγ.le hcost0
  obtain ⟨C₂, hC₂, H₂⟩ := stable_training_interval.{0, 0, 0} K hK A ϱ (((m : ℝ) + 1) * max 2 (C₁ ^ 2)) (Nat.factorial 8 : ℝ)
    (γ * ((cost - 1) / 4) ^ 2) (2 * m) hc₀
  obtain ⟨C₃, hC₃, H₃⟩ := stable_training_interval_without_retraining.{0, 0, 0} K hK A ϱ (((m : ℝ) + 1) * max 2 (C₁ ^ 2))
    (Nat.factorial 8 : ℝ) (γ * ((cost - 1) / 4) ^ 2) (2 * m) hc₀
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  refine ⟨(C₂ + C₃) * Λ ^ 44, by positivity, ?_⟩
  intro b d P _ q T hb hd hS hsym hn hq z α hz
  obtain ⟨hst, hs2, e1, e2, -, -⟩ := H K b d P q T hK hb hd hS hsym hn hq
  have hlog := zero_le_one.trans (one_le_log_size hK hb T).1
  simp only [e2]
  rw [e1]
  constructor
  · refine (H₂ (Smp d) (TwoPar d m) (TwoRd m) P b (twoLayer c hc q cost) T Λ hb hst hs2 z α hz).trans
      (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  · refine (H₃ (Smp d) (TwoPar d m) (TwoRd m) P b (twoLayer c hc q cost) T Λ hb hst hs2 z α hz).trans
      (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)

/-- **Two-layer networks with all weights trained: the intervals have the right width**, for the data laws of
`two_layer_network_interval_of_law` and for any number of steps. Outside an event of probability at most
`C (log (e n (T + 1)))¹² / (ε² n)` both standard errors are within a factor `1 ± ε` of the true standard deviation. -/
theorem two_layer_network_width_of_law (K : ℕ) (hK : 2 ≤ K) (m : ℕ) (C₀ C₁ γ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hγ : 0 < γ) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b d : ℕ) (P : Measure (Smp d)) [IsProbabilityMeasure P] (q : TwoSchedule d m K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → SubG C₁ P → SymmetricLaw (P.map Prod.fst) → NoisyLabel γ P →
        q.Bounded T V₀ W H₀ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          (sampleLaw K b P).real {x | ¬ |√(((twoLayerNet q cost).toCV T).Vhat x) - √(((twoLayerNet q cost).toCV T).s2 P)|
                ≤ ε * √(((twoLayerNet q cost).toCV T).s2 P)}
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / (ε ^ 2 * ((K : ℝ) * b)) ∧
            (sampleLaw K b P).real {x | ¬ |√((twoLayerNet q cost).tangentVhat T x) - √(((twoLayerNet q cost).toCV T).s2 P)|
                ≤ ε * √(((twoLayerNet q cost).toCV T).s2 P)}
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / (ε ^ 2 * ((K : ℝ) * b)) := by
  have hc₀ : 0 < γ * ((cost - 1) / 4) ^ 2 := by
    have : (cost - 1) / 4 ≠ 0 := div_ne_zero (sub_ne_zero.2 hcost) (by norm_num)
    positivity
  obtain ⟨c, hc, A, ϱ, Λ, hΛ, H⟩ := twoLayer_hypotheses m C₀ C₁ γ cost V₀ W H₀ hC₀ hC₁ hγ.le hcost0
  obtain ⟨C₂, hC₂, H₂⟩ := stable_training_width.{0, 0, 0} K hK A ϱ (((m : ℝ) + 1) * max 2 (C₁ ^ 2)) (Nat.factorial 8 : ℝ)
    (γ * ((cost - 1) / 4) ^ 2) (2 * m) hc₀
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  refine ⟨C₂ * Λ ^ 44, by positivity, ?_⟩
  intro b d P _ q T hb hd hS hsym hn hq ε hε hε1
  obtain ⟨hst, hs2, e1, e2, -, -⟩ := H K b d P q T hK hb hd hS hsym hn hq
  simp only [e2]
  rw [e1]
  exact H₂ (Smp d) (TwoPar d m) (TwoRd m) P b (twoLayer c hc q cost) T Λ hb hst hs2 ε hε hε1

/-- The data law of the example: Gaussian inputs, labels from an arbitrary teacher with random flips. -/
theorem gaussTeacher_facts {d : ℕ} {C₁ ρ : ℝ} {y₀ : EuclideanSpace ℝ (Fin d) → Bool} (hC₁ : 0 < C₁) (hy : Measurable y₀)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : IsProbabilityMeasure (gaussTeacher d C₁ y₀ ρ) ∧ SubG C₁ (gaussTeacher d C₁ y₀ ρ) ∧
      SymmetricLaw ((gaussTeacher d C₁ y₀ ρ).map Prod.fst) ∧ NoisyLabel (ρ * (1 - ρ)) (gaussTeacher d C₁ y₀ ρ) := by
  refine ⟨nd_isProb_teacher _ hy hρ0 hρ1, nd_subG_teacher _ hy hρ0 hρ1 (nd_gaussFeat_subG d hC₁), ?_,
    nd_noisyLabel_teacher _ hy hρ0 hρ1⟩
  rw [gaussTeacher_map_fst hy hρ0 hρ1]; exact gaussFeat_symmetric d _

/-- **Two-layer networks with all weights trained, on Gaussian inputs: coverage for any number of steps, with nothing left to
assume.** `n = K b` samples; inputs `N(0, (C₁/2)² I_d)` in dimension `d ≤ C₀ n`; labels from an arbitrary measurable teacher `y₀`,
flipped with probability `ρ ∈ (0, 1)`. The network `∑ i, v_i tanh ⟨w_i, x⟩` with `m` hidden units is trained in both layers by
gradient descent on the logistic loss, for any number `T` of steps, from any hidden weights and from output weights at most
`V₀`, with step sizes summing to at most `H₀`, decay factors in `[-1, 1]` and sample weights at most `W`; evaluation by the Brier
score with cost ratio `cost ≠ 1`. Then the coverage error is at most `C (log (e n (T + 1)))¹² / √n` at every level, for the
variance estimate that refits after each deletion and for the one read off the `K` stored training runs. -/
theorem two_layer_network_interval (K : ℕ) (hK : 2 ≤ K) (m : ℕ) (C₀ C₁ ρ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : TwoSchedule d m K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → Measurable y₀ → q.Bounded T V₀ W H₀ → ∀ z α : ℝ, IsTwoSided z α →
          |((twoLayerNet q cost).toCV T).cover (gaussTeacher d C₁ y₀ ρ) z - (1 - α)|
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) ∧
            |(sampleLaw K b (gaussTeacher d C₁ y₀ ρ)).real
                {x | |√((K : ℝ) * b) * (((twoLayerNet q cost).toCV T).Rhat x
                      - ((twoLayerNet q cost).toCV T).Rbar (gaussTeacher d C₁ y₀ ρ) x)|
                  ≤ z * √((twoLayerNet q cost).tangentVhat T x)} - (1 - α)|
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / √((K : ℝ) * b) := by
  obtain ⟨C, hC, H⟩ := two_layer_network_interval_of_law K hK m C₀ C₁ (ρ * (1 - ρ)) cost V₀ W H₀ hC₀ hC₁
    (mul_pos hρ0 (by linarith)) hcost0 hcost
  refine ⟨C, hC, ?_⟩
  intro b d y₀ q T hb hd hy hq z α hz
  obtain ⟨hP, hS, hsym, hn⟩ := gaussTeacher_facts hC₁ hy hρ0.le hρ1.le
  exact H b d (gaussTeacher d C₁ y₀ ρ) q T hb hd hS hsym hn hq z α hz

/-- **The same example: the intervals have the right width**, for any number of steps. -/
theorem two_layer_network_width (K : ℕ) (hK : 2 ≤ K) (m : ℕ) (C₀ C₁ ρ cost V₀ W H₀ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hcost0 : 0 ≤ cost) (hcost : cost ≠ 1) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (b d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d) → Bool) (q : TwoSchedule d m K b) (T : ℕ), 2 ≤ b →
        (d : ℝ) ≤ C₀ * ((K : ℝ) * b) → Measurable y₀ → q.Bounded T V₀ W H₀ → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          (sampleLaw K b (gaussTeacher d C₁ y₀ ρ)).real
              {x | ¬ |√(((twoLayerNet q cost).toCV T).Vhat x) - √(((twoLayerNet q cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))|
                ≤ ε * √(((twoLayerNet q cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))}
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / (ε ^ 2 * ((K : ℝ) * b)) ∧
            (sampleLaw K b (gaussTeacher d C₁ y₀ ρ)).real
              {x | ¬ |√((twoLayerNet q cost).tangentVhat T x) - √(((twoLayerNet q cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))|
                ≤ ε * √(((twoLayerNet q cost).toCV T).s2 (gaussTeacher d C₁ y₀ ρ))}
              ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b * (T + 1))) ^ 12 / (ε ^ 2 * ((K : ℝ) * b)) := by
  obtain ⟨C, hC, H⟩ := two_layer_network_width_of_law K hK m C₀ C₁ (ρ * (1 - ρ)) cost V₀ W H₀ hC₀ hC₁
    (mul_pos hρ0 (by linarith)) hcost0 hcost
  refine ⟨C, hC, ?_⟩
  intro b d y₀ q T hb hd hy hq ε hε hε1
  obtain ⟨hP, hS, hsym, hn⟩ := gaussTeacher_facts hC₁ hy hρ0.le hρ1.le
  exact H b d (gaussTeacher d C₁ y₀ ρ) q T hb hd hS hsym hn hq ε hε hε1

end CVNet
