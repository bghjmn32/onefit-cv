import CVNet.DeployedModel
/-! # The training recursion: linearity of one step, sizes, a discrete Gronwall inequality -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

/-- Discrete Gronwall. -/
theorem gron {x y : ℕ → ℝ} {B : ℝ} {T : ℕ} (hB : 1 ≤ B) (hy : ∀ t < T, 0 ≤ y t) (h0 : x 0 ≤ 0)
    (h : ∀ t < T, x (t + 1) ≤ B * (x t + y t)) : ∀ t ≤ T, x t ≤ B ^ t * ∑ i ∈ range t, y i := by
  intro t
  induction t with
  | zero => intro _; simpa using h0
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    have hyt := hy t (by omega)
    have hp : (1 : ℝ) ≤ B ^ t := one_le_pow₀ hB
    rw [Finset.sum_range_succ]
    calc x (t + 1) ≤ B * (x t + y t) := h t (by omega)
      _ ≤ B * (B ^ t * ∑ i ∈ range t, y i + B ^ t * y t) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ih' ?_) (by linarith)
          exact le_mul_of_one_le_left hyt hp
      _ = _ := by ring

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

/-- The size of a state. -/
def nrm (u : Θ × Θ) : ℝ := ‖u.1‖ + ‖u.2‖

theorem nrm_nonneg (u : Θ × Θ) : 0 ≤ nrm u := add_nonneg (norm_nonneg _) (norm_nonneg _)
theorem fst_le_nrm (u : Θ × Θ) : ‖u.1‖ ≤ nrm u := le_add_of_nonneg_right (norm_nonneg _)

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- One update is linear in (state, gradient). -/
noncomputable def stpL (t : ℕ) : ((Θ × Θ) × Θ) →ₗ[ℝ] Θ × Θ where
  toFun q := S.stp t q.1 q.2
  map_add' p q := by
    refine Prod.ext ?_ ?_ <;> simp only [stp, Prod.fst_add, Prod.snd_add] <;> module
  map_smul' c q := by
    refine Prod.ext ?_ ?_ <;> simp only [stp, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module

theorem stp_eq (t : ℕ) (u : Θ × Θ) (g : Θ) : S.stp t u g = S.stpL t (u, g) := rfl

theorem stp_zero (t : ℕ) : S.stp t 0 0 = 0 := (S.stpL t).map_zero

theorem stp_sub (t : ℕ) (u u' : Θ × Θ) (g g' : Θ) : S.stp t u g - S.stp t u' g' = S.stp t (u - u') (g - g') := by
  rw [stp_eq, stp_eq, stp_eq, ← map_sub]; rfl

theorem stp_smul (t : ℕ) (c : ℝ) (u : Θ × Θ) (g : Θ) : c • S.stp t u g = S.stp t (c • u) (c • g) := by
  rw [stp_eq, stp_eq, ← map_smul]; rfl

theorem stp_sum {ι : Type*} (s : Finset ι) (t : ℕ) (u : ι → Θ × Θ) (g : ι → Θ) :
    ∑ i ∈ s, S.stp t (u i) (g i) = S.stp t (∑ i ∈ s, u i) (∑ i ∈ s, g i) := by
  simp only [stp_eq]
  rw [← map_sum]
  congr 1
  exact Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])

theorem continuous_stp (t : ℕ) : Continuous fun q : (Θ × Θ) × Θ => S.stp t q.1 q.2 :=
  (S.stpL t).continuous_of_finiteDimensional

/-- One update enlarges the state by at most the factor `3 A²`. -/
theorem nrm_stp {A : ℝ} (hA : 1 ≤ A) {t : ℕ} (h1 : |S.keep t| ≤ A) (h2 : |S.mom t| ≤ A) (h3 : |S.lr t| ≤ A)
    (h4 : |S.ext t| ≤ A) (u : Θ × Θ) (g : Θ) : nrm (S.stp t u g) ≤ 3 * A ^ 2 * (nrm u + ‖g‖) := by
  obtain ⟨a, ha⟩ : ∃ a, a = ‖u.1‖ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ‖u.2‖ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ‖g‖ := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have m0 : 0 ≤ m := by rw [hm]; exact norm_nonneg _
  have e0 : 0 ≤ e := by rw [he]; exact norm_nonneg _
  have sm : ∀ (c : ℝ) (v : Θ), |c| ≤ A → ‖c • v‖ ≤ A * ‖v‖ := fun c v hc => by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have k1 : ‖S.mom t • u.2 + g‖ ≤ A * m + e := (norm_add_le _ _).trans (by rw [hm, he]; exact add_le_add (sm _ _ h2) le_rfl)
  have k2 : ‖S.keep t • u.1 - S.lr t • (S.mom t • u.2 + g) - S.ext t • g‖ ≤ A * a + A * (A * m + e) + A * e := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [ha]; exact sm _ _ h1
    · exact (sm _ _ h3).trans (mul_le_mul_of_nonneg_left k1 (by linarith))
    · rw [he]; exact sm _ _ h4
  have hA2 : A ≤ A ^ 2 := by nlinarith
  calc nrm (S.stp t u g) ≤ (A * a + A * (A * m + e) + A * e) + (A * m + e) := add_le_add k2 k1
    _ = A * a + (A ^ 2 + A) * m + (2 * A + 1) * e := by ring
    _ ≤ 3 * A ^ 2 * a + 3 * A ^ 2 * m + 3 * A ^ 2 * e := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_right (by nlinarith) a0
        · exact mul_le_mul_of_nonneg_right (by nlinarith) m0
        · exact mul_le_mul_of_nonneg_right (by nlinarith) e0
    _ = _ := by unfold nrm; rw [← ha, ← hm, ← he]; ring

end GDSpec
end
end CVNet
