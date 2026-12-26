import CVNet.Nondeg.Nonvacuous
import CVNet.Nondeg.BrierUpper
import CVNet.Nondeg.OpenClassScore
/-! # Training that beats chance -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet

theorem open_class_beats_chance (T m H : ℕ) (A C₀ C₁ : ℝ) (hA : 1 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ η₀ r κ₀ : ℝ, 0 < η₀ ∧ 0 < r ∧ 0 < κ₀ ∧ ∀ (K b d : ℕ), 2 ≤ K → 1 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ π : EuclideanSpace ℝ (Fin d) → ℝ,
        LabelProb π P → (∀ᵐ z ∂P, 3 / 4 ≤ π z.1) → ∀ q : HP d m H K b, q.Near T A (C₀ / 2) r η₀ →
          q.Bdd T A C₀ ∧ ∫ x, ((netSpec q).toCV T).Rhat x ∂sampleLaw K b P ≤ 1 / 4 - κ₀ := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = prob1 (C₀ / 2) := ⟨_, rfl⟩
  have hc2 : 1 / 2 < c := by have := nd_one_sub_two_prob1 (C₀ / 2) (by linarith); rw [hc]; linarith
  have hc1 : c < 1 := by
    rw [hc]; unfold prob1
    exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-(C₀ / 2))])
  obtain ⟨κ₀, hκ⟩ : ∃ κ₀ : ℝ, κ₀ = (c - 1 / 2) * (1 - c) / 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ₀ := by rw [hκ]; exact div_pos (mul_pos (by linarith) (by linarith)) two_pos
  obtain ⟨C, hC, hdev⟩ := nd_dev_x T m H A C₀ C₁ (by linarith) hC₀ hC₁
  obtain ⟨D, hD, hXt⟩ := nd_Xt_mean m H C₀ C₁ hC₀ hC₁
  obtain ⟨E, hE, hdiff⟩ := nd_prob_diff_mean m H C₁ hC₁ (V := C₀) hC₀.le
  have hCD : 0 ≤ C * (1 + D) := by positivity
  have h1 : 0 < 4 * (C * (1 + D)) + 1 := by linarith
  have h2 : 0 < 4 * E + 1 := by linarith
  obtain ⟨η₀, hη⟩ : ∃ η₀ : ℝ, η₀ = min 1 (κ₀ / (4 * (C * (1 + D)) + 1)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (C₀ / 2) (κ₀ / (4 * E + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η₀ := by rw [hη]; exact lt_min one_pos (div_pos hκ0 h1)
  have hη1 : η₀ ≤ 1 := by rw [hη]; exact min_le_left _ _
  have hr0 : 0 < r := by rw [hr]; exact lt_min (by linarith) (div_pos hκ0 h2)
  have hr1 : r ≤ C₀ / 2 := by rw [hr]; exact min_le_left _ _
  have hη2 : 2 * (η₀ * (C * (1 + D))) ≤ κ₀ / 2 := by
    have h3 : η₀ * (4 * (C * (1 + D)) + 1) ≤ κ₀ := (le_div_iff₀ h1).mp (by rw [hη]; exact min_le_right _ _)
    linarith
  have hr2 : 2 * (E * r) ≤ κ₀ / 2 := by
    have h3 : r * (4 * E + 1) ≤ κ₀ := (le_div_iff₀ h2).mp (by rw [hr]; exact min_le_right _ _)
    linarith
  refine ⟨η₀, r, κ₀, hη0, hr0, hκ0, fun K b d hK hb hd P _ hP π hπ hπ34 q hq => ?_⟩
  have hSS := nd_near_smallStep hC₀ hq hr1
  refine ⟨hSS.bdd hA hη1, ?_⟩
  obtain ⟨hXi, hXm⟩ := hXt K b d hK hb hd P hP
  have hbi : ‖biasInit d m H (C₀ / 2)‖ = C₀ / 2 := by rw [nd_norm_biasInit, abs_of_pos (by linarith)]
  have hini : ∀ k, ∫ z : Smp d, |initProb q k z.1 - c| ∂P ≤ E * r := by
    intro k
    have h3 := hdiff d P hP (q.init k) (biasInit d m H (C₀ / 2)) ((WithLp.norm_snd_le _ (q.init k)).trans (hSS.init_le k))
      ((WithLp.norm_snd_le _ (biasInit d m H (C₀ / 2))).trans (by rw [hbi]; linarith))
    simp only [nd_netOut_biasInit, ← hc] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (hq.init_near k) hE)
  have hrisk : ∀ (x : Pt K b → Smp d) (k : Fin K), ∫ ζ, ((netSpec q).toCV T).φ x k ∅ ζ ∂P
      ≤ 1 / 4 - 2 * κ₀ + 2 * (E * r) + 2 * (η₀ * C * (1 + nd_Xt d m H x)) := by
    intro x k
    have h3 := hdev K b d hK hb P hP q η₀ hη0.le hη1 hSS k x
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = (netSpec q).par x k ∅ T := ⟨_, rfl⟩
    rw [← hθ] at h3
    have h4 : ∫ ζ, ((netSpec q).toCV T).φ x k ∅ ζ ∂P = ∫ z : Smp d, brier z.2 (netOut (rdL d m H z.1 θ)) ∂P := by
      rw [hθ]; rfl
    have h5 := nd_risk_le P hπ hπ34 hc2.le hc1.le θ
    have b1 := (nd_bm_prob_fix (d := d) θ).sub (nd_bm_initProb q k)
    have b2 := (nd_bm_initProb q k).sub (BM.const c)
    have b3 := (nd_bm_prob_fix (d := d) θ).sub (BM.const c)
    have h6 : ∫ z : Smp d, |prob1 (netOut (rdL d m H z.1 θ)) - c| ∂P
        ≤ ∫ z : Smp d, |prob1 (netOut (rdL d m H z.1 θ)) - initProb q k z.1| ∂P
          + ∫ z : Smp d, |initProb q k z.1 - c| ∂P := by
      rw [← integral_add b1.abs.integrable b2.abs.integrable]
      exact integral_mono b3.abs.integrable (b1.abs.add b2.abs).integrable fun z => abs_sub_le _ _ _
    have h7 := hini k
    rw [h4]
    have h8 : (c - 1 / 2) * (1 - c) = 2 * κ₀ := by rw [hκ]; ring
    rw [h8] at h5
    linarith
  have i1 : Integrable (fun x : Pt K b → Smp d => 1 + nd_Xt d m H x) (sampleLaw K b P) := (integrable_const 1).add hXi
  have i2 : Integrable (fun x : Pt K b → Smp d => 2 * (η₀ * C * (1 + nd_Xt d m H x))) (sampleLaw K b P) :=
    (i1.const_mul _).const_mul 2
  have hβ : Integrable (fun x : Pt K b → Smp d => 1 / 4 - 2 * κ₀ + 2 * (E * r) + 2 * (η₀ * C * (1 + nd_Xt d m H x)))
      (sampleLaw K b P) := (integrable_const _).add i2
  have hv : ∫ x : Pt K b → Smp d, (1 / 4 - 2 * κ₀ + 2 * (E * r) + 2 * (η₀ * C * (1 + nd_Xt d m H x))) ∂sampleLaw K b P
      = 1 / 4 - 2 * κ₀ + 2 * (E * r) + 2 * (η₀ * C * (1 + ∫ x : Pt K b → Smp d, nd_Xt d m H x ∂sampleLaw K b P)) := by
    rw [integral_add (integrable_const _) i2, integral_const_mul, integral_const_mul,
      integral_add (integrable_const 1) hXi, integral_const, integral_const, probReal_univ, one_smul, one_smul]
  refine (nd_Rhat_le _ P (nd_net_bdd q T) (by omega) (by omega) hβ hrisk).trans ?_
  rw [hv]
  have h9 : η₀ * C * (1 + ∫ x : Pt K b → Smp d, nd_Xt d m H x ∂sampleLaw K b P) ≤ η₀ * (C * (1 + D)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hC) hη0.le
  linarith

theorem tanh_network_beats_chance_nonvacuous (T m H : ℕ) (A C₀ C₁ : ℝ) (hA : 1 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ η₀ r κ₀ : ℝ, 0 < η₀ ∧ 0 < r ∧ 0 < κ₀ ∧ ∀ (K b d : ℕ), 2 ≤ K → 1 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 →
        IsProbabilityMeasure (gaussTeacher d C₁ (fun _ => true) ρ) ∧ SubG C₁ (gaussTeacher d C₁ (fun _ => true) ρ) ∧
        NoisyLabel (ρ * (1 - ρ)) (gaussTeacher d C₁ (fun _ => true) ρ) ∧
        ∀ q : HP d m H K b, q.Near T A (C₀ / 2) r η₀ → q.Bdd T A C₀ ∧
          ∫ x, ((netSpec q).toCV T).Rhat x ∂sampleLaw K b (gaussTeacher d C₁ (fun _ => true) ρ) ≤ 1 / 4 - κ₀ := by
  obtain ⟨η₀, r, κ₀, hη₀, hr, hκ₀, h⟩ := open_class_beats_chance T m H A C₀ C₁ hA hC₀ hC₁
  refine ⟨η₀, r, κ₀, hη₀, hr, hκ₀, fun K b d hK hb hd ρ h0 h1 => ?_⟩
  have h1' : ρ ≤ 1 := by linarith
  have hy : Measurable fun _ : EuclideanSpace ℝ (Fin d) => true := measurable_const
  have hP : IsProbabilityMeasure (gaussTeacher d C₁ (fun _ => true) ρ) := nd_isProb_teacher _ hy h0.le h1'
  have hS : SubG C₁ (gaussTeacher d C₁ (fun _ => true) ρ) := nd_subG_teacher _ hy h0.le h1' (nd_gaussFeat_subG d hC₁)
  refine ⟨hP, hS, nd_noisyLabel_teacher _ hy h0.le h1', fun q hq => ?_⟩
  refine h K b d hK hb hd _ hS _ (nd_labelProb_teacher _ hy h0.le h1') (Filter.Eventually.of_forall fun z => ?_) q hq
  show 3 / 4 ≤ if true then 1 - ρ else ρ
  rw [ite_eq_left rfl]
  linarith

end CVNet
