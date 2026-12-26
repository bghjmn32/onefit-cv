import Mathlib
/-! # Closeness of characteristic functions implies uniform closeness of distribution functions -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace CVNet.NormalApprox

lemma gauss_singleton (x : ℝ) : (gaussianReal 0 1) {x} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_singleton x

lemma gauss_cdf_continuous : Continuous (fun u : ℝ => (gaussianReal 0 1).real (Set.Iic u)) := by
  have h1 : (fun u : ℝ => (gaussianReal 0 1).real (Set.Iic u)) = fun u => cdf (gaussianReal 0 1) u := by
    funext u; rw [cdf_eq_real]
  rw [h1, continuous_iff_continuousAt]
  intro x
  rw [(monotone_cdf (gaussianReal 0 1)).continuousAt_iff_leftLim_eq_rightLim]
  have h2 := StieltjesFunction.measure_singleton (cdf (gaussianReal 0 1)) x
  rw [measure_cdf, gauss_singleton] at h2
  have h3 : cdf (gaussianReal 0 1) x ≤ Function.leftLim (cdf (gaussianReal 0 1)) x := by
    have := ENNReal.ofReal_eq_zero.mp h2.symm
    linarith
  have h4 : Function.leftLim (cdf (gaussianReal 0 1)) x ≤ cdf (gaussianReal 0 1) x :=
    (monotone_cdf (gaussianReal 0 1)).leftLim_le le_rfl
  rw [(cdf (gaussianReal 0 1)).rightLim_eq]
  exact le_antisymm h4 h3

lemma gauss_cdf_mono : Monotone (fun u : ℝ => (gaussianReal 0 1).real (Set.Iic u)) :=
  fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)

lemma gauss_cdf_bot : Tendsto (fun u : ℝ => (gaussianReal 0 1).real (Set.Iic u)) atBot (𝓝 0) := by
  have h1 : (fun u : ℝ => (gaussianReal 0 1).real (Set.Iic u)) = fun u => cdf (gaussianReal 0 1) u := by
    funext u; rw [cdf_eq_real]
  rw [h1]; exact tendsto_cdf_atBot _

lemma gauss_cdf_top : Tendsto (fun u : ℝ => (gaussianReal 0 1).real (Set.Iic u)) atTop (𝓝 1) := by
  have h1 : (fun u : ℝ => (gaussianReal 0 1).real (Set.Iic u)) = fun u => cdf (gaussianReal 0 1) u := by
    funext u; rw [cdf_eq_real]
  rw [h1]; exact tendsto_cdf_atTop _

lemma polya {F : ℕ → ℝ → ℝ} {Φ : ℝ → ℝ} (hmono : ∀ m, Monotone (F m)) (h0 : ∀ m u, 0 ≤ F m u)
    (h1 : ∀ m u, F m u ≤ 1) (hΦm : Monotone Φ) (hΦc : Continuous Φ) (hbot : Tendsto Φ atBot (𝓝 0))
    (htop : Tendsto Φ atTop (𝓝 1)) (hlim : ∀ u, Tendsto (fun m => F m u) atTop (𝓝 (Φ u)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop, ∀ u, |F m u - Φ u| ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hNpos : (0:ℝ) < N := lt_trans (by positivity) hN
  have hNε : 1 / (N:ℝ) ≤ ε / 2 := by
    rw [div_lt_iff₀ hε] at hN
    rw [div_le_iff₀ hNpos]; nlinarith
  have hx : ∀ i : ℕ, 0 < i → i < N → ∃ x, Φ x = i / N := by
    intro i hi hiN
    have hmem : (i:ℝ)/N ∈ Set.range Φ := by
      apply mem_range_of_exists_le_of_exists_ge hΦc
      · have hpos : (0:ℝ) < i/N := by positivity
        exact ((hbot.eventually_lt_const hpos).exists).imp fun _ h => h.le
      · have hlt : (i:ℝ)/N < 1 := by rw [div_lt_one hNpos]; exact_mod_cast hiN
        exact ((htop.eventually_const_lt hlt).exists).imp fun _ h => h.le
    exact hmem
  choose! x hx using hx
  have hev : ∀ᶠ m in atTop, ∀ i ∈ Finset.range N, |F m (x i) - Φ (x i)| ≤ ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro i _
    have h2 := ((hlim (x i)).sub_const (Φ (x i))).abs
    rw [sub_self, abs_zero] at h2
    exact h2.eventually_le_const (by positivity)
  have hΦ0 : ∀ u, 0 ≤ Φ u := fun u => hΦm.le_of_tendsto hbot u
  have hΦ1 : ∀ u, Φ u ≤ 1 := fun u => hΦm.ge_of_tendsto htop u
  filter_upwards [hev] with m hm u
  rw [abs_le]
  constructor
  ·
    by_cases hv : Φ u * N ≤ 1
    · have : Φ u ≤ 1 / N := by rw [le_div_iff₀ hNpos]; exact hv
      have := h0 m u
      linarith
    · push Not at hv
      obtain ⟨i, hi1, hi2⟩ : ∃ i : ℕ, (i:ℝ) < Φ u * N ∧ Φ u * N ≤ i + 1 := by
        refine ⟨⌈Φ u * N⌉₊ - 1, ?_, ?_⟩
        · have hc : 0 < ⌈Φ u * N⌉₊ := Nat.ceil_pos.mpr (by linarith)
          exact Nat.lt_ceil.mp (by omega)
        · have hc : 0 < ⌈Φ u * N⌉₊ := Nat.ceil_pos.mpr (by linarith)
          have h3 := Nat.le_ceil (Φ u * N)
          have h4 : ((⌈Φ u * N⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈Φ u * N⌉₊ : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel hc
          rw [h4]; exact h3
      have hi0 : 0 < i := by
        have : (0:ℝ) < i := by linarith
        exact_mod_cast this
      have hiN : i < N := by
        have h5 : (i:ℝ) < N := by nlinarith [hΦ1 u]
        exact_mod_cast h5
      have hxi := hx i hi0 hiN
      have hlt : Φ (x i) < Φ u := by rw [hxi, div_lt_iff₀ hNpos]; exact hi1
      have hle : x i ≤ u := by
        by_contra hcon
        push Not at hcon
        exact absurd (hΦm hcon.le) (not_le.mpr hlt)
      have h6 := hm i (Finset.mem_range.mpr hiN)
      rw [abs_le] at h6
      have h7 := hmono m hle
      have h8 : Φ u ≤ i / N + 1 / N := by
        rw [← add_div, le_div_iff₀ hNpos]; exact hi2
      rw [← hxi] at h8
      linarith [h6.1]
  ·
    have hv0 : 0 ≤ Φ u * N := mul_nonneg (hΦ0 u) hNpos.le
    have h9 : Φ u * N < (⌊Φ u * N⌋₊ + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one (Φ u * N)
    have h10 : ((⌊Φ u * N⌋₊ + 1 : ℕ) : ℝ) ≤ Φ u * N + 1 := by
      push_cast
      linarith [Nat.floor_le hv0]
    set i : ℕ := ⌊Φ u * N⌋₊ + 1 with hi
    by_cases hiN : i < N
    · have hxi := hx i (by omega) hiN
      have hlt : Φ u < Φ (x i) := by rw [hxi, lt_div_iff₀ hNpos]; exact h9
      have hle : u ≤ x i := by
        by_contra hcon
        push Not at hcon
        exact absurd (hΦm hcon.le) (not_le.mpr hlt)
      have h6 := hm i (Finset.mem_range.mpr hiN)
      rw [abs_le] at h6
      have h7 := hmono m hle
      have h8 : Φ (x i) ≤ Φ u + 1 / N := by
        rw [hxi, div_le_iff₀ hNpos, add_mul, one_div, inv_mul_cancel₀ hNpos.ne']; exact h10
      linarith [h6.2]
    · push Not at hiN
      have h11 : (N:ℝ) ≤ i := by exact_mod_cast hiN
      have h12 : 1 ≤ Φ u + 1 / N := by
        have : (N:ℝ) ≤ (Φ u + 1 / N) * N := by
          rw [add_mul, one_div, inv_mul_cancel₀ hNpos.ne']; linarith
        by_contra hcon
        push Not at hcon
        nlinarith
      have := h1 m u
      linarith

theorem cdf_close_of_charFun (η : ℝ) (hη : 0 < η) (g : ℝ → ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      (∀ t, ‖charFun ν t - charFun (gaussianReal 0 1) t‖ ≤ δ * g t) →
      ∀ u, |ν.real (Set.Iic u) - (gaussianReal 0 1).real (Set.Iic u)| ≤ η := by
  by_contra hcon
  push Not at hcon
  have hδ : ∀ m : ℕ, (0:ℝ) < 1 / ((m:ℝ) + 1) := fun m => by positivity
  choose ν hνp hν u hu using fun m : ℕ => hcon (1 / ((m:ℝ) + 1)) (hδ m)
  let νs : ℕ → ProbabilityMeasure ℝ := fun m => ⟨ν m, hνp m⟩
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hconv : Tendsto νs atTop (𝓝 γ) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun m : ℕ => 1 / ((m:ℝ) + 1) * g t) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (g t)
      simpa using this
    exact squeeze_zero (fun m => norm_nonneg _) (fun m => hν m t) hz
  have hpt : ∀ w : ℝ, Tendsto (fun m => (ν m).real (Set.Iic w)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic w))) := by
    intro w
    have hfr : (γ : Measure ℝ) (frontier (Set.Iic w)) = 0 := by
      rw [frontier_Iic]; exact gauss_singleton w
    have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hconv hfr
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  have hpol := polya (F := fun m w => (ν m).real (Set.Iic w))
    (Φ := fun w => (gaussianReal 0 1).real (Set.Iic w))
    (fun m => fun _ _ h => haveI := hνp m; measureReal_mono (Set.Iic_subset_Iic.mpr h))
    (fun m w => measureReal_nonneg) (fun m w => haveI := hνp m; measureReal_le_one)
    gauss_cdf_mono gauss_cdf_continuous gauss_cdf_bot gauss_cdf_top hpt hη
  obtain ⟨m, hm⟩ := hpol.exists
  exact absurd (hm (u m)) (not_le.mpr (hu m))

end CVNet.NormalApprox
