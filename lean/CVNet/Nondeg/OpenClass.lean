import CVNet.Nondeg.SmallStep
import CVNet.Nondeg.Example
/-! # An open set of initial values with non-degenerate training -/

open MeasureTheory Finset

namespace CVNet

/-- Training settings: the initial values are within `r` of the network that has only the output
bias `c`; no decay; step sizes at most `η₀`; momentum and sample weights at most `A`. -/
structure HP.Near {d m H K b : ℕ} (q : HP d m H K b) (T : ℕ) (A c r η₀ : ℝ) : Prop where
  init_near : ∀ k, ‖q.init k - biasInit d m H c‖ ≤ r
  keep_eq : ∀ t < T, q.keep t = 1
  mom_le : ∀ t < T, |q.mom t| ≤ A
  lr_le : ∀ t < T, |q.lr t| ≤ η₀
  ext_le : ∀ t < T, |q.ext t| ≤ η₀
  wt_le : ∀ k, ∀ t < T, ∀ s, |q.wt k t s| ≤ A

theorem HP.SmallStep.bdd {d m H K b : ℕ} {q : HP d m H K b} {T : ℕ} {A C₀ η : ℝ} (h : q.SmallStep T A C₀ η)
    (hA : 1 ≤ A) (hη : η ≤ 1) : q.Bdd T A C₀ where
  init_le := h.init_le
  keep_le := fun t ht => by rw [h.keep_eq t ht, abs_one]; exact hA
  mom_le := h.mom_le
  lr_le := fun t ht => (h.lr_le t ht).trans (hη.trans hA)
  ext_le := fun t ht => (h.ext_le t ht).trans (hη.trans hA)
  wt_le := h.wt_le

theorem open_class_nondeg (T m H : ℕ) (A C₀ C₁ : ℝ) (hA : 1 ≤ A) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ η₀ r σ₀ : ℝ, 0 < η₀ ∧ 0 < r ∧ 0 < σ₀ ∧ ∀ (K b d : ℕ), 2 ≤ K → 1 ≤ b → (d : ℝ) ≤ C₀ * ((K : ℝ) * b) →
      ∀ (P : Measure (Smp d)) [IsProbabilityMeasure P], SubG C₁ P → ∀ γ : ℝ, 0 ≤ γ → NoisyLabel γ P →
        ∀ q : HP d m H K b, q.Near T A (C₀ / 2) r η₀ → q.Bdd T A C₀ ∧ γ * σ₀ ≤ ((netSpec q).toCV T).s2 P := by
  have hg := nd_one_sub_two_prob1 (C₀ / 2) (by linarith)
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = (1 - 2 * prob1 (C₀ / 2)) ^ 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ₁ := by rw [hδ₁]; nlinarith
  obtain ⟨C, hC, hdiff⟩ := nd_prob_diff_mean m H C₁ hC₁ (V := C₀) hC₀.le
  have h8 : 0 < 8 * C + 1 := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (C₀ / 2) (δ₁ / (8 * C + 1)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min (by linarith) (div_pos hδ0 h8)
  have hr1 : r ≤ C₀ / 2 := by rw [hr]; exact min_le_left _ _
  have hr2 : 4 * (C * r) ≤ δ₁ / 2 := by
    have h1 : r * (8 * C + 1) ≤ δ₁ := (le_div_iff₀ h8).mp (by rw [hr]; exact min_le_right _ _)
    nlinarith
  obtain ⟨η₀, hη0, hη1, hsmall⟩ := small_step_nondeg T m H A C₀ C₁ (δ₁ / 2) (by linarith) hC₀ hC₁ (by linarith)
  refine ⟨η₀, r, δ₁ / 4, hη0, hr0, by linarith, fun K b d hK hb hd P _ hP γ hγ hn q hq => ?_⟩
  have hbi : ‖biasInit d m H (C₀ / 2)‖ = C₀ / 2 := by rw [nd_norm_biasInit, abs_of_pos (by linarith)]
  have hinit : ∀ k, ‖q.init k‖ ≤ C₀ := by
    intro k
    have h1 : ‖q.init k‖ ≤ ‖q.init k - biasInit d m H (C₀ / 2)‖ + ‖biasInit d m H (C₀ / 2)‖ := by
      simpa using norm_add_le (q.init k - biasInit d m H (C₀ / 2)) (biasInit d m H (C₀ / 2))
    have := hq.init_near k
    linarith
  have hSS : q.SmallStep T A C₀ η₀ := ⟨hinit, hq.keep_eq, hq.mom_le, hq.lr_le, hq.ext_le, hq.wt_le⟩
  refine ⟨hSS.bdd hA hη1, ?_⟩
  have hgap : ∀ k, δ₁ / 2 ≤ ∫ z : Smp d, (1 - 2 * initProb q k z.1) ^ 2 ∂P := by
    intro k
    have h1 := nd_sq_gap_ge P (nd_bm_initProb q k) (nd_bm_prob_fix (biasInit d m H (C₀ / 2))) (fun z => (nd_prob1_pos _).le)
      (fun z => nd_prob1_le_one _)
    have h2 := hdiff d P hP (q.init k) (biasInit d m H (C₀ / 2)) ((WithLp.norm_snd_le _ (q.init k)).trans (hinit k))
      ((WithLp.norm_snd_le _ (biasInit d m H (C₀ / 2))).trans (by rw [hbi]; linarith))
    have h3 : ∫ z : Smp d, (1 - 2 * prob1 (netOut (rdL d m H z.1 (biasInit d m H (C₀ / 2))))) ^ 2 ∂P = δ₁ := by
      simp only [nd_netOut_biasInit]
      rw [integral_const, probReal_univ, one_smul, hδ₁]
    have h4 : C * ‖q.init k - biasInit d m H (C₀ / 2)‖ ≤ C * r := mul_le_mul_of_nonneg_left (hq.init_near k) hC
    have h5 : ∫ z : Smp d, |initProb q k z.1 - prob1 (netOut (rdL d m H z.1 (biasInit d m H (C₀ / 2))))| ∂P ≤ C * r :=
      h2.trans h4
    rw [h3] at h1
    linarith
  have h := hsmall K b d hK hb hd P hP γ hγ hn q hSS hgap
  calc γ * (δ₁ / 4) = γ * (δ₁ / 2) / 2 := by ring
    _ ≤ _ := h

end CVNet
