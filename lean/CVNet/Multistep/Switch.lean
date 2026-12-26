import CVNet.Compare.Blocks
/-! # Smooth switches for the clock coordinate -/

open MeasureTheory Finset

namespace CVNet

theorem exists_iter_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ i ≤ 3, ∀ τ, ‖iteratedFDeriv ℝ i f τ‖ ≤ C := by
  have h : ∀ i : ℕ, ∃ C : ℝ, i ≤ 3 → ∀ τ, ‖iteratedFDeriv ℝ i f τ‖ ≤ C := by
    intro i
    by_cases hi : i ≤ 3
    · have h1 : Continuous (iteratedFDeriv ℝ i f) := hf.continuous_iteratedFDeriv (by exact_mod_cast hi)
      obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support (hc.iteratedFDeriv i)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose C hC using h
  refine ⟨∑ i ∈ range 4, |C i|, fun i hi τ => (hC i hi τ).trans ((le_abs_self _).trans ?_)⟩
  exact single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))

theorem clock_gap {T r t : ℕ} (hr : r ≤ T) (ht : t ≤ T) (h : r ≠ t) :
    ((2 : ℝ) ^ T)⁻¹ ≤ dist (((2 : ℝ) ^ t)⁻¹) (((2 : ℝ) ^ r)⁻¹) := by
  have key : ∀ a c : ℕ, a < c → c ≤ T → ((2 : ℝ) ^ T)⁻¹ ≤ ((2 : ℝ) ^ a)⁻¹ - ((2 : ℝ) ^ c)⁻¹ := by
    intro a c hac hcT
    have h1 : ((2 : ℝ) ^ T)⁻¹ ≤ ((2 : ℝ) ^ c)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hcT)
    have h2 : 2 * ((2 : ℝ) ^ c)⁻¹ ≤ ((2 : ℝ) ^ a)⁻¹ := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hac
      have h3 : ((2 : ℝ) ^ (a + d + 1))⁻¹ = ((2 : ℝ) ^ (a + d))⁻¹ * (1 / 2) := by rw [pow_succ, mul_inv]; ring
      have h4 : ((2 : ℝ) ^ (a + d))⁻¹ ≤ ((2 : ℝ) ^ a)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right a d))
      rw [h3]; linarith
    linarith
  rw [Real.dist_eq]
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · rw [abs_sub_comm]
    exact (key r t h1 ht).trans (le_abs_self _)
  · exact (key t r h1 hr).trans (le_abs_self _)

theorem exists_switch (T : ℕ) : ∃ (ρ : ℕ → ℝ → ℝ) (C : ℝ), 1 ≤ C ∧ (∀ r, ContDiff ℝ 3 (ρ r)) ∧
    (∀ r < T, ∀ i ≤ 3, ∀ τ, ‖iteratedFDeriv ℝ i (ρ r) τ‖ ≤ C) ∧
    ∀ r < T, ∀ t < T, ρ r (((2 : ℝ) ^ t)⁻¹) = if r = t then 1 else 0 := by
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ T)⁻¹ := by positivity
  let B : ∀ r : ℕ, ContDiffBump (((2 : ℝ) ^ r)⁻¹) := fun r =>
    { rIn := ((2 : ℝ) ^ T)⁻¹ / 2, rOut := ((2 : ℝ) ^ T)⁻¹, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hs : ∀ r, ContDiff ℝ 3 (B r) := fun r => (B r).contDiff
  choose C hC using fun r => exists_iter_bound (hs r) (B r).hasCompactSupport
  refine ⟨fun r => B r, 1 + ∑ r ∈ range T, |C r|, ?_, hs, fun r hr i hi τ => ?_, fun r hr t ht => ?_⟩
  · have : 0 ≤ ∑ r ∈ range T, |C r| := sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have h1 := single_le_sum (f := fun r => |C r|) (fun _ _ => abs_nonneg _) (mem_range.mpr hr)
    linarith [hC r i hi τ, le_abs_self (C r)]
  · split_ifs with h
    · subst h
      exact (B r).one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    · exact (B r).zero_of_le_dist (clock_gap hr.le ht.le h)

/-- A fixed choice of switches. -/
noncomputable def swt (T : ℕ) : ℕ → ℝ → ℝ := (exists_switch T).choose
/-- Derivative bounds of the switches. -/
noncomputable def swC (T : ℕ) : ℝ := (exists_switch T).choose_spec.choose
theorem one_le_swC (T : ℕ) : 1 ≤ swC T := (exists_switch T).choose_spec.choose_spec.1
theorem swt_smooth (T r : ℕ) : ContDiff ℝ 3 (swt T r) := (exists_switch T).choose_spec.choose_spec.2.1 r
theorem swt_meas (T r : ℕ) : Measurable (swt T r) := (swt_smooth T r).continuous.measurable
theorem swt_bound {T r : ℕ} (hr : r < T) {i : ℕ} (hi : i ≤ 3) (τ : ℝ) : ‖iteratedFDeriv ℝ i (swt T r) τ‖ ≤ swC T :=
  (exists_switch T).choose_spec.choose_spec.2.2.1 r hr i hi τ
theorem swt_switch (T : ℕ) : ∀ r < T, ∀ t < T, swt T r (((2 : ℝ) ^ t)⁻¹) = if r = t then 1 else 0 :=
  (exists_switch T).choose_spec.choose_spec.2.2.2

section
variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem norm_iter_comp_right_le {f : G → H} (hf : ContDiff ℝ 3 f) (L : F →L[ℝ] G) {i : ℕ} (hi : i ≤ 3) (x : F) :
    ‖iteratedFDeriv ℝ i (fun y => f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖ ^ i := by
  have h1 := L.iteratedFDeriv_comp_right hf x (i := i) (by exact_mod_cast hi)
  have h2 : iteratedFDeriv ℝ i (fun y => f (L y)) x = (iteratedFDeriv ℝ i f (L x)).compContinuousLinearMap fun _ => L := h1
  rw [h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp

theorem poly_comp_right {f : G → H} (hf : ContDiff ℝ 3 f) {C : ℝ} {c : ℕ} (hC : 0 ≤ C)
    (hb : ∀ y, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f y‖ ≤ C * (1 + ‖y‖) ^ c) (L : F →L[ℝ] G) {D : ℝ} (hD : 1 ≤ D) (hL : ‖L‖ ≤ D)
    {i : ℕ} (hi : i ≤ 3) (x : F) :
    ‖iteratedFDeriv ℝ i (fun y => f (L y)) x‖ ≤ D ^ 3 * D ^ c * C * (1 + ‖x‖) ^ c := by
  have h1 := norm_iter_comp_right_le hf L hi x
  have h2 : ‖L x‖ ≤ D * ‖x‖ := (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg x))
  have h3 : 1 + ‖L x‖ ≤ D * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
  have h4 : (1 + ‖L x‖) ^ c ≤ D ^ c * (1 + ‖x‖) ^ c := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h3 c
  have h5 : ‖L‖ ^ i ≤ D ^ 3 := (pow_le_pow_left₀ (norm_nonneg L) hL i).trans (pow_le_pow_right₀ hD hi)
  calc ‖iteratedFDeriv ℝ i (fun y => f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ‖L‖ ^ i := h1
    _ ≤ (C * (D ^ c * (1 + ‖x‖) ^ c)) * D ^ 3 :=
        mul_le_mul ((hb _ i hi).trans (mul_le_mul_of_nonneg_left h4 hC)) h5 (by positivity) (by positivity)
    _ = D ^ 3 * D ^ c * C * (1 + ‖x‖) ^ c := by ring

theorem poly_smul {p : F → ℝ} {f : F → H} (hp : ContDiff ℝ 3 p) (hf : ContDiff ℝ 3 f) {R C : ℝ} {x : F}
    (hR : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i p x‖ ≤ R) (hC : ∀ i ≤ 3, ‖iteratedFDeriv ℝ i f x‖ ≤ C) {i : ℕ} (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun y => p y • f y) x‖ ≤ 8 * (R * C) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (by norm_num))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
  refine (norm_iteratedFDeriv_smul_le hp hf x (n := i) (by exact_mod_cast hi)).trans ?_
  have h1 : ∀ l ∈ range (i + 1), (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l p x‖ * ‖iteratedFDeriv ℝ (i - l) f x‖
      ≤ (i.choose l : ℝ) * (R * C) := by
    intro l hl
    have hl' : l ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hR l (hl'.trans hi)) (hC _ ((Nat.sub_le i l).trans hi)) (norm_nonneg _) hR0)
      (Nat.cast_nonneg _)
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  have h2 : (∑ l ∈ range (i + 1), (i.choose l : ℝ)) = 2 ^ i := by exact_mod_cast Nat.sum_range_choose i
  rw [h2]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hR0 hC0)
  calc (2 : ℝ) ^ i ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hi
    _ = 8 := by norm_num

theorem norm_iter_comp_left_le {f : F → G} (hf : ContDiff ℝ 3 f) (L : G →L[ℝ] H) {D : ℝ} (hL : ‖L‖ ≤ D) {C : ℝ} {i : ℕ}
    (hi : i ≤ 3) (x : F) (hC : ‖iteratedFDeriv ℝ i f x‖ ≤ C) :
    ‖iteratedFDeriv ℝ i (fun y => L (f y)) x‖ ≤ D * C := by
  have h1 := L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (x := x)) (n := i) (by exact_mod_cast hi)
  exact h1.trans (mul_le_mul hL hC (norm_nonneg _) ((norm_nonneg _).trans hL))
end

theorem sum_pow_le_card {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) {N : ℝ}
    (hN : (s.card : ℝ) ≤ N) (hN1 : 1 ≤ N) (q : ℕ) : (∑ i ∈ s, f i) ^ q ≤ N ^ q * ∑ i ∈ s, f i ^ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    simpa using h1
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    have h1 := pow_sum_le_card_mul_sum_pow (s := s) (f := f) hf m
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i hi => pow_nonneg (hf i hi) _)
    calc ((s.card : ℝ)) ^ m ≤ N ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hN m
      _ ≤ N ^ (m + 1) := pow_le_pow_right₀ hN1 (Nat.le_succ m)

theorem add_pow_le_two (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (q : ℕ) : (u + v) ^ q ≤ 2 ^ q * (u ^ q + v ^ q) := by
  have h := sum_pow_le_card (s := (univ : Finset Bool)) ⟨true, mem_univ _⟩ (fun e => if e then u else v)
    (fun e _ => by cases e <;> simp [hu, hv]) (N := 2) (by simp) (by norm_num) q
  simpa [Fintype.sum_bool] using h

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K b : ℕ}

omit [MeasurableSpace Z] in
theorem stackNorm_le_of (read : Z → Θ →L[ℝ] E) (x : Pt K b → Z) {B : ℝ}
    (h : ∀ ϑ : Θ, ‖ϑ‖ ≤ 1 → √(∑ s, ‖read (x s) ϑ‖ ^ 2) ≤ B) : stackNorm read x ≤ B := by
  refine csSup_le ⟨_, Set.mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one)⟩ ?_
  rintro _ ⟨ϑ, hϑ, rfl⟩
  exact h ϑ (by simpa using hϑ)

theorem measurable_stackNorm_of [FiniteDimensional ℝ Θ] (read : Z → Θ →L[ℝ] E)
    (hr : ∀ ϑ : Θ, Measurable fun z => ‖read z ϑ‖) : Measurable fun x : Pt K b → Z => stackNorm read x := by
  have : ProperSpace Θ := FiniteDimensional.proper_real Θ
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Metric.closedBall (0 : Θ) 1)
  have hcount : Countable D := hDc.to_subtype
  have key : ∀ x : Pt K b → Z, stackNorm read x =
      ⨆ ϑ : D, √(∑ s, ‖read (x s) ((ϑ : Metric.closedBall (0 : Θ) 1) : Θ)‖ ^ 2) := by
    intro x
    rw [stackNorm, sSup_image']
    exact (hDd.ciSup' (f := fun ϑ : Metric.closedBall (0 : Θ) 1 => √(∑ s, ‖read (x s) (ϑ : Θ)‖ ^ 2))
      ((continuous_stack read x).comp continuous_subtypeVal)).symm
  simp only [key]
  refine Measurable.iSup fun ϑ => ?_
  refine Real.continuous_sqrt.measurable.comp ?_
  refine Finset.measurable_sum _ fun s _ => ?_
  exact ((hr _).comp (measurable_pi_apply s)).pow_const 2

omit [MeasurableSpace Z] in
theorem stack_sq_le [FiniteDimensional ℝ Θ] (read : Z → Θ →L[ℝ] E) (x : Pt K b → Z) (ϑ : Θ) :
    ∑ s, ‖read (x s) ϑ‖ ^ 2 ≤ stackNorm read x ^ 2 * ‖ϑ‖ ^ 2 := by
  have h1 := stack_le read x ϑ
  have h0 : 0 ≤ ∑ s, ‖read (x s) ϑ‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rwa [Real.sq_sqrt h0, mul_pow] at h2
end

end CVNet
