import Freeze.RecentInterval
/-! # Contractive steps forget their past

After about `log n / (1 - ϱ)` contractive steps the starting value matters by at most `1 / n` times the diameter of the
set in which the parameters stay. The final parameters are therefore close to parameters that depend on the last
batches only. -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u v

section
variable {X : Type u} {Θ : Type v}

/-- Iteration of data-dependent steps: `run g θ x t` is the value after `t` steps from `θ`. -/
def run (g : ℕ → X → Θ → Θ) (θ : Θ) (x : X) : ℕ → Θ
  | 0 => θ
  | t + 1 => g t x (run g θ x t)

theorem run_add (g : ℕ → X → Θ → Θ) (θ : Θ) (x : X) (t₁ s : ℕ) :
    run g θ x (t₁ + s) = run (fun i => g (t₁ + i)) (run g θ x t₁) x s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    show g (t₁ + s) x (run g θ x (t₁ + s)) = g (t₁ + s) x (run (fun i => g (t₁ + i)) (run g θ x t₁) x s)
    rw [ih]

theorem run_congr {g : ℕ → X → Θ → Θ} {θ : Θ} {x x' : X} {T : ℕ} (h : ∀ t < T, g t x = g t x') :
    run g θ x T = run g θ x' T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    show g T x (run g θ x T) = g T x' (run g θ x' T)
    rw [h T (Nat.lt_succ_self T), ih fun t ht => h t (by omega)]

theorem run_mem {g : ℕ → X → Θ → Θ} {θ : Θ} {x : X} {Θ₀ : Set Θ} {T : ℕ} (hθ : θ ∈ Θ₀)
    (h : ∀ t < T, ∀ θ ∈ Θ₀, g t x θ ∈ Θ₀) : ∀ t ≤ T, run g θ x t ∈ Θ₀ := by
  intro t
  induction t with
  | zero => intro _; exact hθ
  | succ t ih => intro ht; exact h t (by omega) _ (ih (by omega))

theorem measurable_run [MeasurableSpace X] [MeasurableSpace Θ] {g : ℕ → X → Θ → Θ}
    (hg : ∀ t, Measurable fun q : X × Θ => g t q.1 q.2) (θ : Θ) (t : ℕ) : Measurable fun x => run g θ x t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact (hg t).comp (measurable_id.prodMk ih)

theorem dist_run_le [PseudoMetricSpace Θ] {g : ℕ → X → Θ → Θ} {x : X} {Θ₀ : Set Θ} {ϱ : ℝ} {s : ℕ} (h0 : 0 ≤ ϱ)
    (hm : ∀ t < s, ∀ θ ∈ Θ₀, g t x θ ∈ Θ₀)
    (hc : ∀ t < s, ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀, dist (g t x θ) (g t x θ') ≤ ϱ * dist θ θ') {θ θ' : Θ} (h : θ ∈ Θ₀) (h' : θ' ∈ Θ₀) :
    ∀ t ≤ s, dist (run g θ x t) (run g θ' x t) ≤ ϱ ^ t * dist θ θ' := by
  intro t
  induction t with
  | zero => intro _; simp [run]
  | succ t ih =>
    intro ht
    have h1 := hc t (by omega) _ (run_mem h hm t (by omega)) _ (run_mem h' hm t (by omega))
    refine h1.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) h0).trans (le_of_eq ?_))
    rw [pow_succ]; ring

end

/-- Number of steps after which the past is forgotten up to `1 / n`. -/
noncomputable def memory (n ϱ : ℝ) : ℕ := ⌈Real.log n / (1 - ϱ)⌉₊

theorem rate_pow_memory_le {n ϱ : ℝ} (hn : 1 ≤ n) (h0 : 0 ≤ ϱ) (h1 : ϱ < 1) : ϱ ^ memory n ϱ ≤ 1 / n := by
  have h2 : 0 < 1 - ϱ := by linarith
  have h3 : ϱ ≤ Real.exp (ϱ - 1) := by linarith [Real.add_one_le_exp (ϱ - 1)]
  have h4 : Real.log n ≤ memory n ϱ * (1 - ϱ) := (div_le_iff₀ h2).mp (Nat.le_ceil _)
  calc ϱ ^ memory n ϱ ≤ Real.exp (ϱ - 1) ^ memory n ϱ := pow_le_pow_left₀ h0 h3 _
    _ = Real.exp (memory n ϱ * (ϱ - 1)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-Real.log n) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / n := by rw [Real.exp_neg, Real.exp_log (by linarith), one_div]

theorem memory_le {n ϱ : ℝ} (hn : 1 ≤ n) (h0 : 0 ≤ ϱ) (h1 : ϱ < 1) :
    (memory n ϱ : ℝ) ≤ Real.log (Real.exp 1 * n) / (1 - ϱ) := by
  have h2 : 0 < 1 - ϱ := by linarith
  have h3 : 0 ≤ Real.log n := Real.log_nonneg hn
  have h4 := (Nat.ceil_lt_add_one (div_nonneg h3 h2.le)).le
  have h5 : 1 ≤ 1 / (1 - ϱ) := (one_le_div h2).mpr (by linarith)
  rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp, add_div]
  unfold memory
  linarith

/-- Running only the last `memory n ϱ` steps from the starting value changes the result by at most `R₁ / n`. -/
theorem dist_run_recent_le {X : Type u} {Θ : Type v} [PseudoMetricSpace Θ] {g : ℕ → X → Θ → Θ} {x : X} {Θ₀ : Set Θ}
    {n ϱ R₁ : ℝ} {T : ℕ} (hn : 1 ≤ n) (h0 : 0 ≤ ϱ) (h1 : ϱ < 1) (hm : ∀ t < T, ∀ θ ∈ Θ₀, g t x θ ∈ Θ₀)
    (hc : ∀ t < T, ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀, dist (g t x θ) (g t x θ') ≤ ϱ * dist θ θ')
    (hR : ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀, dist θ θ' ≤ R₁) {θ : Θ} (hθ : θ ∈ Θ₀) :
    dist (run g θ x T) (run (fun i => g (T - memory n ϱ + i)) θ x (T - (T - memory n ϱ))) ≤ R₁ / n := by
  have hR0 : 0 ≤ R₁ := dist_nonneg.trans (hR θ hθ θ hθ)
  set m := memory n ϱ with hmdef
  have e : T - m + (T - (T - m)) = T := by omega
  have e1 : run g θ x T = run (fun i => g (T - m + i)) (run g θ x (T - m)) x (T - (T - m)) := by
    rw [← run_add, e]
  have h2 := dist_run_le (g := fun i => g (T - m + i)) (x := x) (Θ₀ := Θ₀) (s := T - (T - m)) h0
    (fun t ht => hm _ (by omega)) (fun t ht => hc _ (by omega)) (run_mem hθ hm (T - m) (by omega)) hθ _ le_rfl
  rw [e1]
  refine h2.trans ?_
  rcases le_or_gt T m with h3 | h3
  · have e2 : T - m = 0 := by omega
    have e3 : dist (run g θ x (T - m)) θ = 0 := by rw [e2]; exact dist_self θ
    rw [e3, mul_zero]
    exact div_nonneg hR0 (by linarith)
  · have e2 : T - (T - m) = m := by omega
    rw [e2, div_eq_inv_mul, ← one_div]
    exact mul_le_mul (rate_pow_memory_le hn h0 h1) (hR _ (run_mem hθ hm _ (by omega)) _ hθ) dist_nonneg
      (by positivity)

end Freeze
