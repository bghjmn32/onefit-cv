import CVNet.TemperateGrowth
/-! # Functions with bounded derivatives up to order three

The class is closed under sums, products and composition, contains the smooth functions of compact support and the
bounded solutions of polynomial differential equations such as the sigmoid and `tanh`. It is used to verify the smoothness
hypotheses on training gradients and scores. -/

open Finset

namespace CVNet

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Three times continuously differentiable, and bounded together with the derivatives up to order three. -/
structure BoundedC3 (f : E → F) : Prop where
  smooth : ContDiff ℝ 3 f
  bound : ∃ C : ℝ, ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C

namespace BoundedC3

theorem exists_ge {f : E → F} (h : BoundedC3 f) : ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.bound
  exact ⟨max 1 C, le_max_left _ _, fun i hi x => (hC i hi x).trans (le_max_right _ _)⟩

theorem const (c : F) : BoundedC3 fun _ : E => c := by
  refine ⟨contDiff_const, ‖c‖, fun i _ x => ?_⟩
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem add {f g : E → F} (hf : BoundedC3 f) (hg : BoundedC3 g) : BoundedC3 fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  refine ⟨hf.smooth.add hg.smooth, C + D, fun i hi x => ?_⟩
  have hi3 : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
  rw [show (fun x => f x + g x) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.smooth.of_le hi3).contDiffAt (hg.smooth.of_le hi3).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hC i hi x) (hD i hi x))

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E → F} (h : ∀ i ∈ s, BoundedC3 (f i)) : BoundedC3 fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (0 : F) : BoundedC3 fun _ : E => (0 : F))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem mul {f g : E → ℝ} (hf : BoundedC3 f) (hg : BoundedC3 g) : BoundedC3 fun x => f x * g x := by
  obtain ⟨C, hC1, hC⟩ := hf.exists_ge
  obtain ⟨D, hD1, hD⟩ := hg.exists_ge
  refine ⟨hf.smooth.mul hg.smooth, 8 * (C * D), fun i hi x => ?_⟩
  have hi3 : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
  have hCD : 0 ≤ C * D := mul_nonneg (by linarith) (by linarith)
  refine (norm_iteratedFDeriv_mul_le hf.smooth hg.smooth x hi3).trans ?_
  have h1 : ∀ j ∈ range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (i - j) g x‖
      ≤ (i.choose j : ℝ) * (C * D) := by
    intro j hj
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact mul_le_mul (hC j (by have := mem_range.1 hj; omega) x) (hD (i - j) (by omega) x) (norm_nonneg _) (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  have h2 : ((2 ^ i : ℕ) : ℝ) ≤ 8 := by
    have h3 : 2 ^ i ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hi
    exact_mod_cast h3
  exact mul_le_mul_of_nonneg_right h2 hCD

theorem sub {f g : E → ℝ} (hf : BoundedC3 f) (hg : BoundedC3 g) : BoundedC3 fun x => f x - g x := by
  have h := hf.add ((const (E := E) (-1 : ℝ)).mul hg)
  simpa [sub_eq_add_neg] using h

theorem pow_two {f : E → ℝ} (hf : BoundedC3 f) : BoundedC3 fun x => f x ^ 2 := by
  simpa [sq] using hf.mul hf

/-- Composition with a continuous linear map on the left. -/
theorem clm_comp (L : F →L[ℝ] G) {f : E → F} (hf : BoundedC3 f) : BoundedC3 fun x => L (f x) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine ⟨L.contDiff.comp hf.smooth, ‖L‖ * C, fun i hi x => ?_⟩
  have hi3 : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
  exact (L.norm_iteratedFDeriv_comp_left hf.smooth.contDiffAt hi3).trans (mul_le_mul_of_nonneg_left (hC i hi x) (norm_nonneg _))

/-- Composition with a continuous linear map on the right. -/
theorem comp_clm {f : F → G} (hf : BoundedC3 f) (L : E →L[ℝ] F) : BoundedC3 fun x => f (L x) := by
  obtain ⟨C, hC1, hC⟩ := hf.exists_ge
  refine ⟨hf.smooth.comp L.contDiff, C * max 1 ‖L‖ ^ 3, fun i hi x => ?_⟩
  have hi3 : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
  rw [show (fun x => f (L x)) = f ∘ L from rfl, L.iteratedFDeriv_comp_right hf.smooth x hi3]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul (hC i hi _) ?_ (pow_nonneg (norm_nonneg _) _) (by linarith)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) i).trans (pow_le_pow_right₀ (le_max_left _ _) hi)

theorem comp {g : F → G} {f : E → F} (hg : BoundedC3 g) (hf : BoundedC3 f) : BoundedC3 fun x => g (f x) := by
  obtain ⟨C, hC1, hC⟩ := hg.exists_ge
  obtain ⟨D, hD1, hD⟩ := hf.exists_ge
  refine ⟨hg.smooth.comp hf.smooth, 6 * C * D ^ 3, fun i hi x => ?_⟩
  have hi3 : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
  refine (norm_iteratedFDeriv_comp_le hg.smooth hf.smooth hi3 x (C := C) (D := D) (fun j hj => hC j (by omega) _)
    fun j hj1 hj => (hD j (by omega) x).trans (le_self_pow₀ hD1 (by omega))).trans ?_
  have h1 : ((i.factorial : ℕ) : ℝ) ≤ 6 := by
    have h2 : i.factorial ≤ (3 : ℕ).factorial := Nat.factorial_le hi
    have h3 : (3 : ℕ).factorial = 6 := rfl
    rw [h3] at h2; exact_mod_cast h2
  have hC0 : 0 ≤ C := by linarith
  have hD0 : 0 ≤ D := by linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hC0) (pow_le_pow_right₀ hD1 hi) (by positivity) (by positivity)

/-- Smooth functions of compact support. -/
theorem of_hasCompactSupport {f : E → F} (hs : ContDiff ℝ 3 f) (hc : HasCompactSupport f) : BoundedC3 f := by
  have h : ∀ i : ℕ, ∃ C : ℝ, i ≤ 3 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
    intro i
    by_cases hi : i ≤ 3
    · have hi3 : (i : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hi
      obtain ⟨C, hC⟩ := (hs.continuous_iteratedFDeriv hi3).bounded_above_of_compact_support (hc.iteratedFDeriv i)
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose C hC using h
  refine ⟨hs, ∑ i ∈ range 4, |C i|, fun i hi x => (hC i hi x).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))

/-- A vector-valued function is in the class if its coordinates are. -/
theorem of_coords {ι : Type*} [Fintype ι] [DecidableEq ι] {f : E → EuclideanSpace ℝ ι} (h : ∀ i, BoundedC3 fun x => f x i) :
    BoundedC3 f := by
  have h1 : BoundedC3 fun x => ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))) (f x i) :=
    sum univ fun i _ => clm_comp _ (h i)
  have e : (fun x => ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))) (f x i)) = f := by
    funext x
    ext j
    simp [ContinuousLinearMap.toSpanSingleton_apply, Pi.single_apply]
  rwa [e] at h1

end BoundedC3

/-- Derivatives of a polynomial in a solution of `φ' = r(φ)` are polynomials in `φ`. -/
theorem iteratedDeriv_poly_ode {φ : ℝ → ℝ} {r : Polynomial ℝ} (hφ : ∀ x, HasDerivAt φ (r.eval (φ x)) x) (q : Polynomial ℝ)
    (n : ℕ) : ∃ p : Polynomial ℝ, iteratedDeriv n (fun x => q.eval (φ x)) = fun x => p.eval (φ x) := by
  induction n with
  | zero => exact ⟨q, by simp [iteratedDeriv_zero]⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Polynomial.derivative p * r, ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext x
    have h : HasDerivAt (fun x => p.eval (φ x)) ((Polynomial.derivative p).eval (φ x) * r.eval (φ x)) x :=
      (p.hasDerivAt (φ x)).comp x (hφ x)
    rw [h.deriv, Polynomial.eval_mul]

/-- Polynomials in a bounded solution of a polynomial differential equation have bounded derivatives. -/
theorem BoundedC3.of_poly_ode {φ : ℝ → ℝ} {r : Polynomial ℝ} (hs : ContDiff ℝ 3 φ) (hφ : ∀ x, HasDerivAt φ (r.eval (φ x)) x)
    (hb : ∀ x, φ x ∈ Set.Icc (-1 : ℝ) 1) (q : Polynomial ℝ) : BoundedC3 fun x => q.eval (φ x) := by
  have h : ∀ i : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i (fun x => q.eval (φ x)) x‖ ≤ C := by
    intro i
    obtain ⟨p, hp⟩ := iteratedDeriv_poly_ode hφ q i
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn p.continuous.continuousOn
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp]
    exact hC _ (hb x)
  choose C hC using h
  have h1 := Polynomial.contDiff_aeval (𝕜 := ℝ) q 3
  simp only [Polynomial.coe_aeval_eq_eval] at h1
  refine ⟨h1.comp hs, ∑ i ∈ range 4, |C i|, fun i hi x => (hC i x).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (by omega))

theorem boundedC3_tanh : BoundedC3 Real.tanh := by
  have h := BoundedC3.of_poly_ode (φ := Real.tanh) (r := 1 - Polynomial.X ^ 2)
    (by exact_mod_cast contDiff_infty.1 tg_temperate_tanh.1 3) (fun x => by simpa using tg_hasDerivAt_tanh x)
    (fun x => ⟨(Real.neg_one_lt_tanh x).le, (Real.tanh_lt_one x).le⟩) Polynomial.X
  simpa using h

/-- **A smooth cutoff**: bounded together with its derivatives, and equal to the identity on `(-V, V)`. -/
theorem exists_cutoff (V : ℝ) : ∃ c : ℝ → ℝ, BoundedC3 c ∧ ∀ t, |t| < V → c t = t := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨|V| + 1, |V| + 2, by positivity, by linarith⟩
  refine ⟨fun t => ψ t * t, BoundedC3.of_hasCompactSupport (ψ.contDiff.mul contDiff_id) ψ.hasCompactSupport.mul_right, ?_⟩
  intro t ht
  have h1 : ψ t = 1 := ψ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    show |t| ≤ |V| + 1
    linarith [le_abs_self V])
  show ψ t * t = t
  rw [h1, one_mul]

end
end CVNet
