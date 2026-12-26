import CVNet.Multistep.Defs
/-! # Unrolling momentum, learning-rate schedules and weight decay -/

open MeasureTheory Finset

set_option linter.unusedSectionVars false

namespace CVNet
universe u

section
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

namespace GDSpec
variable (S : GDSpec Z Θ E K b)

/-- Coefficient of the initial value, `α_t = ∏_{s<t} keep s`. -/
noncomputable def alph : ℕ → ℝ
  | 0 => 1
  | t + 1 => S.keep t * alph t
/-- Coefficient of the gradient of step `r` in the momentum at step `t`. -/
noncomputable def muc : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun r => S.mom t * muc t r + (if r = t then 1 else 0)
/-- Coefficient of the gradient of step `r` in the parameters at step `t`. -/
noncomputable def chi : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun r => S.keep t * chi t r - S.lr t * muc S (t + 1) r - S.ext t * (if r = t then 1 else 0)

theorem muc_zero_of_le {t r : ℕ} (h : t ≤ r) : S.muc t r = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : r ≠ t := by omega
    simp only [muc, ih (by omega), h1, ite_false, mul_zero, add_zero]
theorem chi_zero_of_le {t r : ℕ} (h : t ≤ r) : S.chi t r = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : r ≠ t := by omega
    simp only [chi, ih (by omega), S.muc_zero_of_le h, h1, ite_false, mul_zero, sub_zero]

theorem run_unroll (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    S.run x k B t = (S.alph t • S.init k + ∑ r ∈ range t, S.chi t r • S.gsum x k B r (S.par x k B r),
      ∑ r ∈ range t, S.muc t r • S.gsum x k B r (S.par x k B r)) := by
  induction t with
  | zero => simp [run, alph]
  | succ t ih =>
    set g : ℕ → Θ := fun r => S.gsum x k B r (S.par x k B r) with hg
    have h0 : S.run x k B (t + 1) = (S.keep t • (S.run x k B t).1 - S.lr t • (S.mom t • (S.run x k B t).2 + g t)
        - S.ext t • g t, S.mom t • (S.run x k B t).2 + g t) := rfl
    have hm : S.mom t • (S.run x k B t).2 + g t = ∑ r ∈ range (t + 1), S.muc (t + 1) r • g r := by
      rw [ih, sum_range_succ, smul_sum]
      congr 1
      · refine sum_congr rfl fun r hr => ?_
        have h1 : r ≠ t := (mem_range.mp hr).ne
        simp only [muc, h1, ite_false, add_zero, smul_smul]
        rfl
      · simp only [muc, S.muc_zero_of_le le_rfl, ite_true, mul_zero, zero_add, one_smul]
    rw [h0, hm]
    refine Prod.ext ?_ rfl
    show S.keep t • (S.run x k B t).1 - S.lr t • ∑ r ∈ range (t + 1), S.muc (t + 1) r • g r - S.ext t • g t
      = S.alph (t + 1) • S.init k + ∑ r ∈ range (t + 1), S.chi (t + 1) r • g r
    rw [ih]
    have h2 : ∑ r ∈ range (t + 1), S.chi (t + 1) r • g r
        = S.keep t • ∑ r ∈ range t, S.chi t r • g r - S.lr t • ∑ r ∈ range (t + 1), S.muc (t + 1) r • g r
          - S.ext t • g t := by
      have h3 : ∀ r ∈ range (t + 1), S.chi (t + 1) r • g r
          = S.keep t • (S.chi t r • g r) - S.lr t • (S.muc (t + 1) r • g r)
            - (S.ext t * (if r = t then 1 else 0)) • g r := by
        intro r _
        simp only [chi, sub_smul, mul_smul]
      rw [sum_congr rfl h3, sum_sub_distrib, sum_sub_distrib, ← smul_sum, ← smul_sum, sum_range_succ (fun r => S.chi t r • g r),
        S.chi_zero_of_le le_rfl, zero_smul, add_zero]
      congr 1
      rw [sum_eq_single t]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self t)) h
    rw [h2, alph, mul_smul, smul_add]
    abel

theorem par_unroll (x : Pt K b → Z) (k : Fin K) (B : Finset (Pt K b)) (t : ℕ) :
    S.par x k B t = S.alph t • S.init k + ∑ r ∈ range t, S.chi t r • S.gsum x k B r (S.par x k B r) :=
  congrArg Prod.fst (S.run_unroll x k B t)

variable {S} {T : ℕ} {A : ℝ}

theorem abs_alph_le (hA : 1 ≤ A) (h : ∀ t < T, |S.keep t| ≤ A) {t : ℕ} (ht : t ≤ T) : |S.alph t| ≤ A ^ T := by
  have h1 : |S.alph t| ≤ A ^ t := by
    induction t with
    | zero => simp [alph]
    | succ t ih =>
      rw [alph, abs_mul, pow_succ, mul_comm (A ^ t)]
      exact mul_le_mul (h t ht) (ih (Nat.le_of_succ_le ht)) (abs_nonneg _) (by linarith)
  exact h1.trans (pow_le_pow_right₀ hA ht)

theorem abs_muc_le (hA : 1 ≤ A) (h : ∀ t < T, |S.mom t| ≤ A) {t : ℕ} (ht : t ≤ T) (r : ℕ) :
    |S.muc t r| ≤ (2 * A) ^ t := by
  induction t with
  | zero => simp [muc]
  | succ t ih =>
    have h1 := ih (Nat.le_of_succ_le ht)
    have h2 : (1 : ℝ) ≤ (2 * A) ^ t := one_le_pow₀ (by linarith)
    have h3 : |(if r = t then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    rw [muc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h4 : |S.mom t| * |S.muc t r| ≤ A * (2 * A) ^ t := mul_le_mul (h t ht) h1 (abs_nonneg _) (by linarith)
    rw [pow_succ]
    nlinarith

theorem abs_chi_le (hA : 1 ≤ A) (hk : ∀ t < T, |S.keep t| ≤ A) (hm : ∀ t < T, |S.mom t| ≤ A) (hl : ∀ t < T, |S.lr t| ≤ A)
    (he : ∀ t < T, |S.ext t| ≤ A) {t : ℕ} (ht : t ≤ T) (r : ℕ) : |S.chi t r| ≤ (4 * A) ^ (2 * T) := by
  have h1 : |S.chi t r| ≤ (4 * A) ^ (2 * t) := by
    induction t with
    | zero => simp [chi]
    | succ t ih =>
      have h1 := ih (Nat.le_of_succ_le ht)
      set U : ℝ := (4 * A) ^ (2 * t) with hU
      have hU1 : 1 ≤ U := one_le_pow₀ (by linarith)
      have h2 : |S.muc (t + 1) r| ≤ 2 * A * U := by
        refine (abs_muc_le hA hm ht r).trans ?_
        rw [pow_succ, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc (2 * A) ^ t ≤ (4 * A) ^ t := pow_le_pow_left₀ (by linarith) (by linarith) t
          _ ≤ (4 * A) ^ (2 * t) := pow_le_pow_right₀ (by linarith) (by omega)
      have h3 : |(if r = t then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      have h4 : |S.chi (t + 1) r| ≤ |S.keep t| * |S.chi t r| + |S.lr t| * |S.muc (t + 1) r|
          + |S.ext t| * |(if r = t then (1 : ℝ) else 0)| := by
        rw [chi, ← abs_mul, ← abs_mul, ← abs_mul]
        exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have h5 : |S.keep t| * |S.chi t r| ≤ A * U := mul_le_mul (hk t ht) h1 (abs_nonneg _) (by linarith)
      have h6 : |S.lr t| * |S.muc (t + 1) r| ≤ A * (2 * A * U) := mul_le_mul (hl t ht) h2 (abs_nonneg _) (by linarith)
      have h7 : |S.ext t| * |(if r = t then (1 : ℝ) else 0)| ≤ A * 1 := mul_le_mul (he t ht) h3 (abs_nonneg _) (by linarith)
      have h8 : (4 * A) ^ (2 * (t + 1)) = 16 * A ^ 2 * U := by rw [hU]; ring
      have h11 : 0 ≤ A ^ 2 * U := by positivity
      rw [h8]
      have h9 : A * U ≤ A ^ 2 * U := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      have h10 : A * 1 ≤ A ^ 2 * U := (mul_le_mul_of_nonneg_left hU1 (by linarith)).trans h9
      linarith
  exact h1.trans (pow_le_pow_right₀ (by linarith) (by omega))

end GDSpec
end
end CVNet
