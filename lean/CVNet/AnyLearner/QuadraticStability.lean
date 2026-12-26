import CVNet.Variance.SampleVariance
/-! # Stability of bounded quadratic forms, by duality

`D r` is the change of a vector `a` when the point `r` is removed. If all linear combinations satisfy
`|∑ c_r D_r|² ≤ U |c|²`, then the changes of a bounded quadratic form have a small sum of
squares: the sum over `r` costs no factor `n`. -/

open Finset

set_option linter.unusedSectionVars false

namespace CVNet

section
variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Duality: a bound for all linear combinations gives a bound for the sum of squares. -/
theorem sum_sq_le_of_dual (w : ρ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : ρ → ℝ, (∑ r, c r * w r) ^ 2 ≤ B * ∑ r, c r ^ 2) : ∑ r, w r ^ 2 ≤ B := by
  have h1 := h w
  have h2 : ∑ r, w r * w r = ∑ r, w r ^ 2 := Finset.sum_congr rfl fun r _ => (sq _).symm
  rw [h2] at h1
  have h0 : 0 ≤ ∑ r, w r ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
  rcases h0.eq_or_lt with h3 | h3
  · rw [← h3]; exact hB
  · have h4 : (∑ r, w r ^ 2) * (∑ r, w r ^ 2) ≤ B * ∑ r, w r ^ 2 := by rw [← sq]; exact h1
    exact le_of_mul_le_mul_right h4 h3

variable [DecidableEq ρ]

theorem sum_sq_single {D : ρ → ι → ℝ} {U : ℝ}
    (hD : ∀ c : ρ → ℝ, ∑ i, (∑ r, c r * D r i) ^ 2 ≤ U * ∑ r, c r ^ 2) (r : ρ) :
    ∑ i, D r i ^ 2 ≤ U := by
  have h := hD (Pi.single r 1)
  have e1 : ∀ i, ∑ s, (Pi.single r (1 : ℝ) : ρ → ℝ) s * D s i = D r i := fun i => by
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · intro h; exact absurd (mem_univ r) h
  have e2 : ∑ s, (Pi.single r (1 : ℝ) : ρ → ℝ) s ^ 2 = 1 := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · intro h; exact absurd (mem_univ r) h
  simpa only [e1, e2, mul_one] using h

theorem linear_stability (L M : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hL : ∀ u, ∑ j, L u j ^ 2 ≤ τ * ∑ i, u i ^ 2) (hM : ∀ u, ∑ j, M u j ^ 2 ≤ τ * ∑ i, u i ^ 2)
    (a : ι → ℝ) (D : ρ → ι → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hD : ∀ c : ρ → ℝ, ∑ i, (∑ r, c r * D r i) ^ 2 ≤ U * ∑ r, c r ^ 2) :
    ∑ r, (∑ j, L (D r) j * M a j) ^ 2 ≤ τ ^ 2 * U * ∑ i, a i ^ 2 := by
  have ha : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine sum_sq_le_of_dual _ (by positivity) fun c => ?_
  have e : ∑ r, c r * ∑ j, L (D r) j * M a j = ∑ j, L (∑ r, c r • D r) j * M a j := by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
  rw [e]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have h1 := hL (∑ r, c r • D r)
  have h2 : ∑ i, (∑ r, c r • D r) i ^ 2 ≤ U * ∑ r, c r ^ 2 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hD c
  have hc : 0 ≤ ∑ r, c r ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
  calc _ ≤ (τ * (U * ∑ r, c r ^ 2)) * (τ * ∑ i, a i ^ 2) :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 hτ)) (hM a)
          (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- Change of the quadratic form `a ↦ ∑ (L a) (M a)` when each point is removed in turn. -/
theorem form_stability (L M : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hL : ∀ u, ∑ j, L u j ^ 2 ≤ τ * ∑ i, u i ^ 2) (hM : ∀ u, ∑ j, M u j ^ 2 ≤ τ * ∑ i, u i ^ 2)
    (a : ι → ℝ) (a' : ρ → ι → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hD : ∀ c : ρ → ℝ, ∑ i, (∑ r, c r * (a i - a' r i)) ^ 2 ≤ U * ∑ r, c r ^ 2) :
    ∑ r, (∑ j, L a j * M a j - ∑ j, L (a' r) j * M (a' r) j) ^ 2
      ≤ τ ^ 2 * U * (6 * ∑ i, a i ^ 2 + 3 * Fintype.card ρ * U) := by
  set D : ρ → ι → ℝ := fun r i => a i - a' r i with hDdef
  have h1 := linear_stability L M hτ hL hM a D hU hD
  have h2 := linear_stability M L hτ hM hL a D hU hD
  have h3 : ∀ r, (∑ j, L (D r) j * M (D r) j) ^ 2 ≤ τ ^ 2 * U ^ 2 := by
    intro r
    have h4 := sum_sq_single hD r
    have h0 : 0 ≤ ∑ i, D r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    calc _ ≤ (τ * U) * (τ * U) :=
          mul_le_mul ((hL _).trans (mul_le_mul_of_nonneg_left h4 hτ))
            ((hM _).trans (mul_le_mul_of_nonneg_left h4 hτ))
            (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have e : ∀ r, ∑ j, L a j * M a j - ∑ j, L (a' r) j * M (a' r) j
      = ∑ j, L (D r) j * M a j + ∑ j, M (D r) j * L a j - ∑ j, L (D r) j * M (D r) j := by
    intro r
    have h5 : a' r = a - D r := by ext i; simp [hDdef]
    rw [h5, map_sub, map_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply]
    ring
  have h6 : ∀ r, (∑ j, L a j * M a j - ∑ j, L (a' r) j * M (a' r) j) ^ 2
      ≤ 3 * (∑ j, L (D r) j * M a j) ^ 2 + 3 * (∑ j, M (D r) j * L a j) ^ 2 + 3 * (τ ^ 2 * U ^ 2) := by
    intro r
    rw [e]
    have := h3 r
    set p := ∑ j, L (D r) j * M a j
    set q := ∑ j, M (D r) j * L a j
    set s := ∑ j, L (D r) j * M (D r) j
    nlinarith [sq_nonneg (p - q), sq_nonneg (p + s), sq_nonneg (q + s)]
  refine (Finset.sum_le_sum fun r _ => h6 r).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  nlinarith [h1, h2]

end

/-! ## The two quadratic forms of the variance estimate -/

section
variable {K b : ℕ}

/-- Subtract the mean of each fold. -/
noncomputable def foldCenter : (Pt K b → ℝ) →ₗ[ℝ] (Pt K b → ℝ) where
  toFun u p := u p - (∑ v : Fin b, u (p.1, v)) / b
  map_add' u v := by
    ext p; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c u := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring

/-- Average of the sample variances within the folds, as a quadratic form. -/
noncomputable def withinForm (u : Pt K b → ℝ) : ℝ :=
  (∑ k : Fin K, (∑ i : Fin b, (u (k, i) - (∑ v : Fin b, u (k, v)) / b) ^ 2) / ((b : ℝ) - 1)) / K

theorem withinForm_eq (u : Pt K b → ℝ) :
    withinForm u = (∑ p, foldCenter u p * foldCenter u p) / (((b : ℝ) - 1) * K) := by
  unfold withinForm foldCenter
  rw [← Finset.sum_div, div_div, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  exact sq _

theorem foldCenter_sq_le (hb : 2 ≤ b) (u : Pt K b → ℝ) : ∑ p, foldCenter u p ^ 2 ≤ 1 * ∑ p, u p ^ 2 := by
  rw [one_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := sum_sq_sub_mean (by omega : b ≠ 0) (fun i => u (k, i)) 0
  simp only [sub_zero] at h
  have e : ∑ i : Fin b, foldCenter u (k, i) ^ 2 = ∑ i : Fin b, (u (k, i) - (∑ v, u (k, v)) / b) ^ 2 := rfl
  rw [e, h]
  have : 0 ≤ (∑ i : Fin b, u (k, i)) ^ 2 / b := by positivity
  linarith

/-- Leave-one-out centring of a table, kept at pairs in different folds. -/
noncomputable def tableCenter : (Pt K b × Pt K b → ℝ) →ₗ[ℝ] (Pt K b × Pt K b → ℝ) where
  toFun u s := if s.1.1 = s.2.1 then 0 else center (fun p q => u (p, q)) s.1 s.2
  map_add' u v := by
    ext s
    by_cases h : s.1.1 = s.2.1
    · simp [h]
    · simp only [h, ite_false, Pi.add_apply, center, Finset.sum_add_distrib]; ring
  map_smul' c u := by
    ext s
    by_cases h : s.1.1 = s.2.1
    · simp [h]
    · simp only [h, ite_false, Pi.smul_apply, center, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring

/-- The same, transposed. -/
noncomputable def tableCenterT : (Pt K b × Pt K b → ℝ) →ₗ[ℝ] (Pt K b × Pt K b → ℝ) where
  toFun u s := tableCenter u (s.2, s.1)
  map_add' u v := by ext s; simp
  map_smul' c u := by ext s; simp

theorem Qform_center_eq (T : Pt K b → Pt K b → ℝ) :
    Qform (center T) = (∑ s, tableCenter (fun s => T s.1 s.2) s * tableCenterT (fun s => T s.1 s.2) s)
      / ((K : ℝ) * b) := by
  unfold Qform
  rw [Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b)]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.1 = q.1
  · simp [tableCenter, h]
  · have h' : ¬ q.1 = p.1 := fun e => h e.symm
    simp [tableCenter, tableCenterT, h, h']

theorem center_col_sq_le (hb : 2 ≤ b) (w : Fin b → ℝ) :
    ∑ i, (w i - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), w u) / ((b : ℝ) - 1)) ^ 2 ≤ 4 * ∑ i, w i ^ 2 := by
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have e : ∀ i, w i - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), w u) / ((b : ℝ) - 1)
      = b / ((b : ℝ) - 1) * (w i - (∑ u, w u) / b) := by
    intro i
    have h : ∑ u ∈ univ.filter (fun u : Fin b => u ≠ i), w u = ∑ u, w u - w i := by
      have h1 : univ.filter (fun u : Fin b => u ≠ i) = univ.erase i := by ext u; simp
      rw [h1, ← Finset.add_sum_erase univ w (mem_univ i)]; ring
    rw [h]; field_simp; ring
  simp only [e, mul_pow, ← Finset.mul_sum]
  have h2 := sum_sq_sub_mean (by omega : b ≠ 0) w 0
  simp only [sub_zero] at h2
  have h3 : 0 ≤ (∑ i, w i) ^ 2 / b := by positivity
  have h4 : ∑ i, (w i - (∑ u, w u) / b) ^ 2 ≤ ∑ i, w i ^ 2 := by rw [h2]; linarith
  have h5 : ((b : ℝ) / ((b : ℝ) - 1)) ^ 2 ≤ 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]; nlinarith
  exact mul_le_mul h5 h4 (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)

theorem tableCenter_sq_le (hb : 2 ≤ b) (u : Pt K b × Pt K b → ℝ) :
    ∑ s, tableCenter u s ^ 2 ≤ 4 * ∑ s, u s ^ 2 := by
  have h1 : ∑ s, tableCenter u s ^ 2 ≤ ∑ s : Pt K b × Pt K b, center (fun p q => u (p, q)) s.1 s.2 ^ 2 := by
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases h : s.1.1 = s.2.1
    · have e : tableCenter u s = 0 := by simp [tableCenter, h]
      rw [e, zero_pow two_ne_zero]
      exact sq_nonneg _
    · simp [tableCenter, h]
  refine h1.trans ?_
  have e1 : ∀ f : Pt K b × Pt K b → ℝ, ∑ s, f s = ∑ q, ∑ k, ∑ i, f ((k, i), q) := fun f => by
    rw [Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b), Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Fintype.sum_prod_type _
  rw [e1, e1, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact center_col_sq_le hb fun i => u ((k, i), q)

theorem tableCenterT_sq_le (hb : 2 ≤ b) (u : Pt K b × Pt K b → ℝ) :
    ∑ s, tableCenterT u s ^ 2 ≤ 4 * ∑ s, u s ^ 2 := by
  have h : ∑ s, tableCenterT u s ^ 2 = ∑ s, tableCenter u s ^ 2 := by
    rw [Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b), Finset.sum_comm,
      Fintype.sum_prod_type (γ := ℝ) (α₁ := Pt K b) (α₂ := Pt K b)]
    rfl
  rw [h]
  exact tableCenter_sq_le hb u

end
end CVNet
