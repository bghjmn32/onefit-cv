import Freeze.RecentSteps
import Freeze.Interval
/-! # Fixed batch and step size: coverage of the standard interval, with every definition written out

No definition of this library appears in the statement of `constant_step_coverage`. The training is the one of
`constant_step`; nothing about masked examples is needed for the standard interval. -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u v

/-- Number of points in the last batches of all folds. -/
theorem card_recent_le {K b B : ℕ} (batch : Fin K → ℕ → Finset (Pt K b)) (t₁ s : ℕ)
    (hB : ∀ k, ∀ i < s, (batch k (t₁ + i)).card ≤ B) :
    (univ.biUnion fun k : Fin K => (range s).biUnion fun i => batch k (t₁ + i)).card ≤ K * (s * B) := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (s * B) fun k _ => ?_).trans (le_of_eq ?_))
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ B fun i hi => hB k i (Finset.mem_range.mp hi)).trans
      (le_of_eq ?_))
    simp
  · simp

/-- Arithmetic: the number of recent points is at most `K B log (e n) / (1 - ϱ)`. -/
theorem recent_count_le {K B q L ϱ m : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) (h0 : 0 ≤ ϱ) (h1 : ϱ < 1) (hL : 1 ≤ L)
    (hm : m ≤ L / (1 - ϱ)) (hq : q ≤ K * (m * B)) : 1 + q + L ≤ 2 * (1 + K * B * L / (1 - ϱ)) := by
  have h2 : 0 < 1 - ϱ := by linarith
  have h3 : K * (m * B) ≤ K * B * L / (1 - ϱ) := by
    calc K * (m * B) = K * B * m := by ring
      _ ≤ K * B * (L / (1 - ϱ)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring
  have h4 : L ≤ K * B * L / (1 - ϱ) := by
    rw [le_div_iff₀ h2]
    have h5 : 1 ≤ K * B := by nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ L) h0]
  linarith

/-- **Contractive training at a fixed batch and step size: coverage of the standard interval, written out.** The
standard interval `Rhat ± z √(V / n)`, with `V` the average of the within-fold sample variances, covers the average risk
`Rbar` of the `K` trained models with error at most `C n^{-1/2} (1 + K B log (e n) / (1 - ϱ))`, at every level, for
every number of steps `T`, every sample size `n = K b` and all batches of at most `B` points.

* `batch`, `θ₀`: batches and starting values are fixed before the data are seen; fold `k` is trained on points outside
  fold `k` only.
* `step k t S x θ`: the parameters after step `t` of fold `k` from `θ`, with the gradient terms of the examples in `S`;
  a step reads the examples of `S` only. The training uses `S = batch k t`.
* `Θ₀`: contains the starting values, has diameter at most `R₁`, and every step maps it into itself and contracts
  distances by the factor `ϱ < 1`, for all data.
* `ψ`: the score; on `Θ₀` it is bounded by `A₀` and Lipschitz in the parameters with constant `Λ`, and its variance at a
  new point is at least `c₀`.
* `θ x k t`: parameters of fold `k` after `t` steps.
* `C` depends on `K`, `A₀`, `c₀` and on the bound `D₁` for `Λ R₁` only. -/
theorem constant_step_coverage (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ D₁ : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (Θ : Type v) [MeasurableSpace Θ] [PseudoMetricSpace Θ]
      (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ), 2 ≤ b →
    -- preset batches outside the fold, steps that read their batch only, measurability
    ∀ (T : ℕ) (θ₀ : Fin K → Θ) (batch : Fin K → ℕ → Finset (Fin K × Fin b))
      (step : Fin K → ℕ → Finset (Fin K × Fin b) → (Fin K × Fin b → Z) → Θ → Θ) (ψ : Θ → Z → ℝ),
      (∀ k t, ∀ p ∈ batch k t, p.1 ≠ k) →
      (∀ k t S x x', (∀ p ∈ S, x p = x' p) → step k t S x = step k t S x') →
      (∀ k t S, Measurable fun q : (Fin K × Fin b → Z) × Θ => step k t S q.1 q.2) →
      (Measurable fun q : Θ × Z => ψ q.1 q.2) →
    ∀ (Θ₀ : Set Θ) (ϱ Λ R₁ : ℝ) (B : ℕ), 0 ≤ ϱ → ϱ < 1 → 0 ≤ Λ → Λ * R₁ ≤ D₁ → 1 ≤ B →
      -- the set `Θ₀`: starting values, invariance, contraction, diameter
      (∀ k, θ₀ k ∈ Θ₀) →
      (∀ k, ∀ t < T, ∀ x, ∀ θ ∈ Θ₀, step k t (batch k t) x θ ∈ Θ₀) →
      (∀ k, ∀ t < T, ∀ x, ∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀,
        dist (step k t (batch k t) x θ) (step k t (batch k t) x θ') ≤ ϱ * dist θ θ') →
      (∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀, dist θ θ' ≤ R₁) →
      (∀ k, ∀ t < T, (batch k t).card ≤ B) →
      -- the score: bounded, Lipschitz, variance bounded below
      (∀ θ ∈ Θ₀, ∀ ζ, |ψ θ ζ| ≤ A₀) →
      (∀ θ ∈ Θ₀, ∀ θ' ∈ Θ₀, ∀ ζ, |ψ θ ζ - ψ θ' ζ| ≤ Λ * dist θ θ') →
      (∀ θ ∈ Θ₀, c₀ ≤ ∫ ζ, (ψ θ ζ - ∫ ζ', ψ θ ζ' ∂P) ^ 2 ∂P) →
    -- the trained parameters
    ∀ θ : (Fin K × Fin b → Z) → Fin K → ℕ → Θ, (∀ x k, θ x k 0 = θ₀ k) →
      (∀ x k t, θ x k (t + 1) = step k t (batch k t) x (θ x k t)) →
    -- the cross-validation estimate, its target, the average of the within-fold sample variances
    ∀ Rhat Rbar V : (Fin K × Fin b → Z) → ℝ,
      (∀ x, Rhat x = (∑ p : Fin K × Fin b, ψ (θ x p.1 T) (x p)) / ((K : ℝ) * b)) →
      (∀ x, Rbar x = (∑ k : Fin K, ∫ ζ, ψ (θ x k T) ζ ∂P) / K) →
      (∀ x, V x = (∑ k : Fin K, (∑ i : Fin b, (ψ (θ x k T) (x (k, i))
        - (∑ u : Fin b, ψ (θ x k T) (x (k, u))) / b) ^ 2) / ((b : ℝ) - 1)) / K) →
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      |(Measure.pi fun _ : Fin K × Fin b => P).real
          {x | Rbar x ∈ Set.Icc (Rhat x - z * √(V x / ((K : ℝ) * b))) (Rhat x + z * √(V x / ((K : ℝ) * b)))} - (1 - α)|
        ≤ C / √((K : ℝ) * b) * (1 + K * B * Real.log (Real.exp 1 * ((K : ℝ) * b)) / (1 - ϱ)) := by
  obtain ⟨C, hC0, hC⟩ := recent_coverage.{u} K hK A₀ c₀ D₁ hc
  refine ⟨2 * C, by positivity, ?_⟩
  intro Z _ Θ _ _ P _ b hb T θ₀ batch step ψ hout hreads hmeas hψm Θ₀ ϱ Λ R₁ B h0 h1 hΛ hD hB1 hinit hmaps hcontr hdiam
    hB hψb hψl hvar θ hθ0 hθ1 Rhat Rbar V eR eT eV z α hz hα
  have hn4 := four_le_size hK hb
  have hn : 0 < (K : ℝ) * b := by linarith
  have hs := Real.sqrt_pos.mpr hn
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  obtain ⟨hL1, -, -⟩ := log_size_nonneg hK hb
  let k₀ : Fin K := ⟨0, by omega⟩
  obtain ⟨ζ₀⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure P
  have hA : 0 ≤ A₀ := (abs_nonneg _).trans (hψb _ (hinit k₀) ζ₀)
  have hR : 0 ≤ R₁ := dist_nonneg.trans (hdiam _ (hinit k₀) _ (hinit k₀))
  -- the trained parameters as iterates
  set g : Fin K → ℕ → (Pt K b → Z) → Θ → Θ := fun k t x => step k t (batch k t) x with hg
  have eθ : ∀ x k t, θ x k t = run (g k) (θ₀ k) x t := by
    intro x k t
    induction t with
    | zero => exact hθ0 x k
    | succ t ih => rw [hθ1, ih]; rfl
  have hmem : ∀ x k, run (g k) (θ₀ k) x T ∈ Θ₀ := fun x k =>
    run_mem (hinit k) (fun t ht => hmaps k t ht x) T le_rfl
  let F : Fitted Z K b := ⟨fun x k ζ => ψ (run (g k) (θ₀ k) x T) ζ, fun k x x' hx => by
      funext ζ
      rw [run_congr (g := g k) (x := x) (x' := x') fun t _ => hreads k t _ x x' fun p hp => hx p (hout k t p hp)],
    fun k => hψm.comp (((measurable_run (fun t => hmeas k t (batch k t)) (θ₀ k) T).comp measurable_fst).prodMk
      measurable_snd)⟩
  -- the last steps, and the points they read
  set m := memory ((K : ℝ) * b) ϱ with hm
  set S : Finset (Pt K b) := univ.biUnion fun k : Fin K => (range (T - (T - m))).biUnion fun i => batch k (T - m + i)
    with hS
  set h : (Pt K b → Z) → Fin K → Z → ℝ :=
    fun x k ζ => ψ (run (fun i => g k (T - m + i)) (θ₀ k) x (T - (T - m))) ζ with hh
  have hmem' : ∀ x k, run (fun i => g k (T - m + i)) (θ₀ k) x (T - (T - m)) ∈ Θ₀ := fun x k =>
    run_mem (hinit k) (fun t ht => hmaps k _ (by omega) x) _ le_rfl
  have H : Recent P F S h A₀ c₀ D₁ :=
    { nonneg := hA
      D_nonneg := (mul_nonneg hΛ hR).trans hD
      bddF := fun x k ζ => hψb _ (hmem x k) ζ
      bddh := fun x k ζ => hψb _ (hmem' x k) ζ
      meas := fun x k => hψm.comp (measurable_const.prodMk measurable_id)
      free := fun x x' hx => by
        funext k ζ
        show ψ (run (fun i => g k (T - m + i)) (θ₀ k) x (T - (T - m))) ζ
          = ψ (run (fun i => g k (T - m + i)) (θ₀ k) x' (T - (T - m))) ζ
        rw [run_congr (x := x) (x' := x') fun i hi => hreads k (T - m + i) _ x x' fun p hp => hx p ?_]
        rw [hS]
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hp⟩⟩
      close := fun x k ζ => by
        refine (hψl _ (hmem x k) _ (hmem' x k) ζ).trans ?_
        refine (mul_le_mul_of_nonneg_left (dist_run_recent_le (g := g k) (x := x) (Θ₀ := Θ₀) (by linarith) h0 h1
          (fun t ht => hmaps k t ht x) (fun t ht => hcontr k t ht x) hdiam (hinit k)) hΛ).trans ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hD hn.le
      var := fun x k => hvar _ (hmem' x k) }
  have hcard : (S.card : ℝ) ≤ (K : ℝ) * ((m : ℝ) * B) := by
    have h2 : S.card ≤ K * ((T - (T - m)) * B) := card_recent_le batch (T - m) (T - (T - m)) fun k i hi => hB k _ (by omega)
    have h3 : K * ((T - (T - m)) * B) ≤ K * (m * B) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast h2.trans h3
  have hsum := recent_count_le (K := K) (B := B) (by exact_mod_cast (by omega : 1 ≤ K)) (by exact_mod_cast hB1) h0 h1 hL1
    (memory_le (by linarith) h0 h1) hcard
  have main := hC Z b hb P F S h H z α ⟨hz, hα⟩
  have e1 : ∀ x, √((K : ℝ) * b) * (Rhat x - Rbar x) = F.stat P x := by
    intro x
    rw [eR, eT]
    simp only [eθ]
    rfl
  have e2 : ∀ x, V x = F.Dhat x := by
    intro x
    rw [eV]
    simp only [eθ]
    rfl
  have hV : ∀ x, 0 ≤ V x := by
    intro x
    rw [eV]
    exact div_nonneg (Finset.sum_nonneg fun k _ => div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hb1.le)
      (Nat.cast_nonneg K)
  have e3 : {x : Fin K × Fin b → Z | Rbar x ∈ Set.Icc (Rhat x - z * √(V x / ((K : ℝ) * b)))
      (Rhat x + z * √(V x / ((K : ℝ) * b)))} = {x | |F.stat P x| ≤ z * √(F.Dhat x)} := by
    ext x
    show _ ↔ |F.stat P x| ≤ z * √(F.Dhat x)
    rw [← e1 x, ← e2 x, abs_le_iff_mem_Icc hn, max_eq_left (hV x)]
    exact Iff.rfl
  rw [e3]
  refine main.trans ?_
  calc C * ((1 + S.card + Real.log (Real.exp 1 * ((K : ℝ) * b))) / √((K : ℝ) * b))
      ≤ C * (2 * (1 + K * B * Real.log (Real.exp 1 * ((K : ℝ) * b)) / (1 - ϱ)) / √((K : ℝ) * b)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hs.le) hC0
    _ = _ := by ring

end Freeze
