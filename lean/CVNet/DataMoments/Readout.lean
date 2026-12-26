import CVNet.NetDef
import CVNet.Traj.StackNorm
/-! # Readout norm and moments in a single direction -/

open MeasureTheory Finset
open scoped ENNReal

namespace CVNet
variable {d m H : ℕ}

/-- The `i`-th row of the first-layer weights. -/
noncomputable def feat_row (ϑ : Par d m H) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => ϑ.fst (i, j)

theorem feat_rdL_fst (x : EuclideanSpace ℝ (Fin d)) (ϑ : Par d m H) (i : Fin m) :
    (rdL d m H x ϑ).fst i = inner ℝ x (feat_row ϑ i) := by
  rw [rdL_fst, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [feat_row]

theorem feat_norm_rdL_sq (x : EuclideanSpace ℝ (Fin d)) (ϑ : Par d m H) :
    ‖rdL d m H x ϑ‖ ^ 2 = ∑ i, (inner ℝ x (feat_row ϑ i)) ^ 2 + ‖ϑ.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, rdL_snd]
  simp only [feat_rdL_fst]

theorem feat_norm_sq (ϑ : Par d m H) :
    ‖ϑ‖ ^ 2 = ∑ i, ‖feat_row ϑ i‖ ^ 2 + ‖ϑ.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [EuclideanSpace.real_norm_sq_eq, feat_row]

theorem feat_row_le (ϑ : Par d m H) (i : Fin m) : ‖feat_row ϑ i‖ ≤ ‖ϑ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [feat_norm_sq ϑ]
  have h := Finset.single_le_sum (f := fun i => ‖feat_row ϑ i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 := sq_nonneg ‖ϑ.snd‖
  linarith

theorem feat_snd_le (ϑ : Par d m H) : ‖ϑ.snd‖ ≤ ‖ϑ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [feat_norm_sq ϑ]
  have h : 0 ≤ ∑ i, ‖feat_row ϑ i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem feat_meas_inner (u : EuclideanSpace ℝ (Fin d)) : Measurable fun z : Smp d => (inner ℝ z.1 u : ℝ) := by
  fun_prop

theorem feat_exp_int {C₁ : ℝ} {P : Measure (Smp d)} (hP : SubG C₁ P)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ ≤ 1) :
    Integrable (fun z : Smp d => Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2)) P ∧
      ∫ z : Smp d, Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2) ∂P ≤ 2 := by
  have hm : Measurable fun z : Smp d => Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2) :=
    Real.measurable_exp.comp (((feat_meas_inner u).pow_const 2).div_const _)
  have hpos : ∀ z : Smp d, 0 ≤ Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2) := fun z => (Real.exp_pos _).le
  have hle := hP u hu
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hpos)]
    exact lt_of_le_of_lt hle (by simp)
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hpos) hm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hle)

theorem feat_pow_le_exp {t : ℝ} (ht : 0 ≤ t) (q : ℕ) : t ^ q ≤ q.factorial * Real.exp t := by
  have h := Real.pow_div_factorial_le_exp t ht q
  rwa [div_le_iff₀' (by positivity)] at h

theorem feat_sq_pow_le {C₁ : ℝ} (hC₁ : 0 < C₁) (a : ℝ) (q : ℕ) :
    (a ^ 2) ^ q ≤ (C₁ ^ 2) ^ q * (q.factorial * Real.exp (a ^ 2 / C₁ ^ 2)) := by
  have h := feat_pow_le_exp (t := a ^ 2 / C₁ ^ 2) (by positivity) q
  rw [div_pow, div_le_iff₀' (by positivity)] at h
  exact h

theorem feat_pow_le_one_add {t : ℝ} (ht : 0 ≤ t) (q : ℕ) : t ^ q ≤ 1 + (t ^ 2) ^ q := by
  have h : 0 ≤ (t ^ 2) ^ q := by positivity
  rcases le_total t 1 with h1 | h1
  · have := pow_le_one₀ (n := q) ht h1
    linarith
  · have : t ≤ t ^ 2 := by nlinarith
    have := pow_le_pow_left₀ ht this q
    linarith

theorem feat_sum_add_one_pow_le (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (q : ℕ) :
    (∑ i, a i + 1) ^ q ≤ ((m : ℝ) + 1) ^ q * (∑ i, a i ^ q + 1) := by
  classical
  by_cases h : ∃ i, 1 ≤ a i
  · obtain ⟨i₀, hi₀⟩ := h
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ a ⟨i₀, Finset.mem_univ _⟩
    have h1 : 1 ≤ a j := hi₀.trans (hj i₀ (Finset.mem_univ _))
    have h2 : ∑ i, a i ≤ m * a j := by
      have := Finset.sum_le_card_nsmul Finset.univ a (a j) hj
      simpa using this
    have h3 : ∑ i, a i + 1 ≤ ((m : ℝ) + 1) * a j := by linarith
    have h0 : 0 ≤ ∑ i, a i + 1 := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ha i
      linarith
    calc (∑ i, a i + 1) ^ q ≤ (((m : ℝ) + 1) * a j) ^ q := pow_le_pow_left₀ h0 h3 q
      _ = ((m : ℝ) + 1) ^ q * a j ^ q := mul_pow _ _ _
      _ ≤ ((m : ℝ) + 1) ^ q * (∑ i, a i ^ q + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := Finset.single_le_sum (f := fun i => a i ^ q) (fun i _ => pow_nonneg (ha i) q) (Finset.mem_univ j)
        linarith
  · push Not at h
    have h2 : ∑ i, a i ≤ m := by
      have := Finset.sum_le_card_nsmul Finset.univ a 1 fun i _ => (h i).le
      simpa using this
    have h0 : 0 ≤ ∑ i, a i + 1 := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ha i
      linarith
    have h4 : 0 ≤ ∑ i, a i ^ q := Finset.sum_nonneg fun i _ => pow_nonneg (ha i) q
    calc (∑ i, a i + 1) ^ q ≤ ((m : ℝ) + 1) ^ q := pow_le_pow_left₀ h0 (by linarith) q
      _ = ((m : ℝ) + 1) ^ q * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end CVNet
