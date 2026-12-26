import CVNet.TwoFoldHistory
import CVNet.BertWitness
/-! # The hypotheses of the two-fold theorem for tanh networks are satisfiable, by training runs with non-zero step sizes

Features `N(0, I_d)`, labels `+1` with probability `3/4`; all folds start from the same point, whose only nonzero entry is an output bias near `log 3`, and are trained by full-batch gradient descent on the logistic loss. Only the
output bias moves (`LSpec.theta_line`), so the expected Brier score stays below the chance level `1/4` by at least `1/80`, and label noise turns this into a lower bound on the true variance that does not depend on the sample
size. -/
open MeasureTheory ProbabilityTheory Finset

namespace CVNet

section
variable {d m H K b : ℕ}

/-- The Brier score of a binary label is the square of the slope of the logistic loss. -/
theorem brier_eq_slope (y : Bool) (f : ℝ) : brier y f = logisSlope y f ^ 2 := by
  have h : (1 + Real.exp (-f))⁻¹ = Real.exp f / (1 + Real.exp f) := by
    have h1 := Real.exp_pos f
    rw [Real.exp_neg]
    field_simp
    ring
  unfold brier logisSlope
  rw [h]

/-- The Brier score changes by at most twice the change of the output. -/
theorem brier_le_add (y : Bool) {f f₀ δ : ℝ} (h : |f - f₀| ≤ δ) : brier y f ≤ brier y f₀ + 2 * δ := by
  rw [brier_eq_slope, brier_eq_slope]
  have h1 := abs_le.1 ((abs_logisSlope_sub_le y f f₀).trans h)
  have h2 := abs_le.1 (abs_logisSlope_le y f)
  have h3 := abs_le.1 (abs_logisSlope_le y f₀)
  generalize logisSlope y f = a at h1 h2 ⊢
  generalize logisSlope y f₀ = a₀ at h1 h3 ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 h1.2) (by linarith [h2.1, h3.1] : 0 ≤ 2 + (a + a₀)), mul_nonneg (by linarith [h1.1] : 0 ≤ δ + (a - a₀)) (by linarith [h2.2, h3.2] : 0 ≤ 2 - (a + a₀))]

/-- At the output `log 3`, the Brier score of a label that is `true` with probability `3/4` has mean `3/16`. -/
theorem coin_brier : 3 / 4 * brier true (Real.log 3) + 1 / 4 * brier false (Real.log 3) = 3 / 16 := by
  rw [brier_eq_slope, brier_eq_slope]
  unfold logisSlope lab
  rw [Real.exp_log (by norm_num)]
  norm_num

/-- At an initial value whose only nonzero entry is the output bias, the gradient used by the training runs has only that entry. -/
theorem netHist_pgrad_biasInit (q : HistHP d m H K b) (t : ℕ) (z : Smp d) (v : ℝ) :
    (netHist q).pgrad t z (v • biasInit d m H 1) = logisSlope z.2 v • biasInit d m H 1 := by
  rw [← biasInit_eq_smul, netHist_pgrad]
  exact gradient_along (N := fun θ : Par d m H => netOut (rdL d m H z.1 θ)) (φ := logis z.2) (hasFDerivAt_netOut_biasInit z.1 v) (nd_netOut_biasInit d m H v z.1) (hasDerivAt_logis z.2 v)
    biasProj_eq_inner

/-- With full batches the example weights are all equal to one on the training points, so they depend on the position inside a fold only. -/
theorem alignedWt_fullBatch (init : Fin K → Par d m H) (lr wd mom : ℕ → ℝ) (hK : 2 ≤ K) (hb : 1 ≤ b) :
    AlignedWt (HistHP.sgd init lr wd mom fun (k : Fin K) (_ : ℕ) => GDSpec.trainPts (b := b) k ∅).wt := by
  have hL : ((K : ℝ) - 1) * b ≠ 0 := by
    have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  refine ⟨fun _ _ => 1, fun k t s hs => ?_⟩
  show (if s ∈ GDSpec.trainPts k ∅ then ((K : ℝ) - 1) * b / (GDSpec.trainPts (b := b) k ∅).card else 0) = 1
  have h1 : s ∈ GDSpec.trainPts (b := b) k ∅ := by
    simp only [GDSpec.trainPts, mem_filter, mem_univ, true_and, notMem_empty, not_false_eq_true, and_true]
    exact hs
  rw [ite_eq_left h1, card_trainPts_empty, div_self hL]

end

/-- **The hypotheses of `tanh_network_two_folds_integrable` are satisfiable, by training runs with non-zero step sizes.** For every dimension, width and depth there is a law with features `N(0, I_d)` and labels `+1` with probability
`3/4` such that for every `K ≥ 2`, `b ≥ 1`, `T`, every output bias `v` within `1/80` of `log 3` and all step sizes up to `1 / (80 (T + 1))`, full-batch gradient descent from the common initial value `biasInit d m H v` satisfies the
bounds with `A = 5`, `C₀ = 2`, all folds start from the same point, the example weights depend on the position inside a fold only, and the true variance is at least `(1/100)²`, uniformly in the sample size. The remaining condition
`d ≤ C₀ K b` of that theorem holds for `b ≥ d`. -/
theorem tanh_network_two_folds_nonvacuous (d m H : ℕ) :
    ∃ P : Measure (Smp d), P = teacherLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) (fun _ => true) (1 / 4) ∧ IsProbabilityMeasure P ∧
      P.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d)) ∧ SubG 2 P ∧
      ∀ (K b T : ℕ), 2 ≤ K → 1 ≤ b → ∀ (v : ℝ) (lr : ℕ → ℝ), |v - Real.log 3| ≤ 1 / 80 → (∀ t < T, |lr t| ≤ 1 / (80 * (T + 1))) →
        ∃ q : HistHP d m H K b, q = HistHP.sgd (fun _ => biasInit d m H v) lr (fun _ => 0) (fun _ => 0) (fun k _ => GDSpec.trainPts k ∅) ∧
          q.Bdd T 5 2 ∧ (∀ k k', q.init k = q.init k') ∧ AlignedWt q.wt ∧ (1 / 100 : ℝ) ^ 2 ≤ ((netHist q).toCV T).s2 P := by
  obtain ⟨-, hr0, hr1⟩ : True ∧ (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 := ⟨trivial, by norm_num, by norm_num⟩
  have hc : Measurable fun _ : EuclideanSpace ℝ (Fin d) => true := measurable_const
  have hP := nd_isProb_teacher (stdGaussian (EuclideanSpace ℝ (Fin d))) hc hr0 hr1
  have hfst : (teacherLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) (fun _ => true) (1 / 4)).map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    have := nd_isProb_flip hr0 hr1
    unfold teacherLaw
    rw [Measure.map_map measurable_fst (nd_measurable_teacher hc)]
    show Measure.map Prod.fst _ = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hn : NoisyLabel (3 / 16) (teacherLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) (fun _ => true) (1 / 4)) := by
    have h := nd_noisyLabel_teacher (stdGaussian (EuclideanSpace ℝ (Fin d))) hc hr0 hr1
    norm_num at h ⊢
    exact h
  refine ⟨_, rfl, hP, hfst, subG_of_gauss hfst, fun K b T hK hb v lr hv hlr => ⟨_, rfl, ?_, fun _ _ => rfl, alignedWt_fullBatch _ _ _ _ hK hb, ?_⟩⟩
  · have hB := trainBatches_full (T := T) hK hb
    have h1 : ∀ t < T, |lr t| ≤ 1 := fun t ht => (hlr t ht).trans (by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ T := Nat.cast_nonneg T
      linarith)
    have h2 := HistHP.sgd_bdd (fun _ : Fin K => biasInit d m H v) lr (fun _ => 0) (fun _ => 0) (fun k _ => GDSpec.trainPts (b := b) k ∅) T (A := 1) (ρ := 1) (C₀ := 2) zero_le_one zero_le_one
      (fun _ => ?_) h1 (fun _ _ => by simp) (fun _ _ => by simp) hB.size
    · norm_num at h2 ⊢
      exact h2
    · have h3 := abs_le.1 hv
      have h4 : Real.log 3 ≤ 3 / 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h5 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num)
        linarith
      have h6 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      rw [nd_norm_biasInit]
      exact abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · have hL : ((K : ℝ) - 1) * b ≠ 0 := by
      have h2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
    set S := netHist (HistHP.sgd (fun _ => biasInit d m H v) lr (fun _ => 0) (fun _ => 0) (fun (k : Fin K) (_ : ℕ) => GDSpec.trainPts (b := b) k ∅)) with hS
    have hstep : ∀ x k D t, S.theta x k D (t + 1) = S.theta x k D t - lr t • (((GDSpec.trainPts (b := b) k ∅).card : ℝ)⁻¹ •
        ∑ s ∈ GDSpec.trainPts k D with s ∈ GDSpec.trainPts (b := b) k ∅, S.pgrad t (x s) (S.theta x k D t)) := fun x k D t => by
      have h := S.theta_sgd lr (fun _ => 0) (fun _ => 0) (fun k _ => GDSpec.trainPts k ∅) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hL x k D t
      rw [zero_smul, zero_smul, add_zero, add_zero] at h
      exact h
    have hT : (0 : ℝ) < 80 * (T + 1) := by positivity
    have key : ∀ x k, ∃ u, S.theta x k ∅ T = biasInit d m H u ∧ |u - Real.log 3| ≤ 1 / 40 := fun x k => by
      obtain ⟨u, h2, h3⟩ := S.theta_line hstep (e := biasInit d m H 1) (g := fun z v => logisSlope z.2 v) (fun t z v => netHist_pgrad_biasInit _ t z v) (fun z v => abs_logisSlope_le _ _)
        hlr x k ∅ (v₀ := v) (biasInit_eq_smul d m H v) T le_rfl
      refine ⟨u, h2.trans (biasInit_eq_smul d m H u).symm, ?_⟩
      have h4 : (T : ℝ) * (1 / (80 * (T + 1))) ≤ 1 / 80 := by
        rw [mul_one_div, div_le_div_iff₀ hT (by norm_num)]
        linarith
      have h5 : u - Real.log 3 = (u - v) + (v - Real.log 3) := by ring
      rw [h5]
      refine (abs_add_le _ _).trans ?_
      linarith
    have hφ : ∀ x k D ζ, (S.toCV T).φ x k D ζ = brier ζ.2 (netOut (rdL d m H ζ.1 (S.theta x k D T))) := fun x k D ζ => rfl
    have hbd : ∀ (y : Bool) (f : ℝ), |brier y f| ≤ 1 := fun y f => by
      rw [brier_eq_slope, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_logisSlope_le y f)
    obtain ⟨i1, i2⟩ := integral_coin_teacher (stdGaussian (EuclideanSpace ℝ (Fin d))) fun y => brier y (Real.log 3) + 2 * (1 / 40)
    have hscore : ∫ x, (S.toCV T).Rhat x ∂sampleLaw K b (teacherLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) (fun _ => true) (1 / 4)) ≤ 1 / 4 - 1 / 80 := by
      refine (integral_Rhat_le (S.toCV T) _ (by omega) (by omega) i1 (fun x k ζ => ?_) fun x k ζ => ?_).trans ?_
      · rw [hφ, brier_eq_slope]; exact sq_nonneg _
      · obtain ⟨u, h2, h3⟩ := key x k
        rw [hφ, h2, nd_netOut_biasInit]
        exact brier_le_add _ h3
      · rw [i2]
        have := coin_brier
        linarith
    obtain ⟨π, hπ, hγπ⟩ := hn
    have h7 := (S.toCV T).s2_ge_of_beats_chance (M := 1) (fun x k B ζ => by rw [hφ]; exact hbd _ _) (by omega) (by omega) hπ (by norm_num : (0 : ℝ) ≤ 3 / 16) hγπ (r₀ := 1 / 4) (κ₀ := 1 / 80)
      (fun x k ξ => by
        rw [hφ, hφ, brier_eq_slope, brier_eq_slope]
        unfold logisSlope lab
        simp only [ite_true, Bool.false_eq_true, ite_false, sub_zero]
        generalize Real.exp (netOut (rdL d m H ξ (S.theta x k ∅ T))) / (1 + Real.exp (netOut (rdL d m H ξ (S.theta x k ∅ T)))) = p
        nlinarith [sq_nonneg (2 * p - 1)]) (by norm_num) hscore
    refine le_trans ?_ h7
    norm_num

end CVNet
