import CVNet.AnyLearner.Example
import CVNet.AnyLearner.ApproximateReading
import CVNet.AnyLearner.SmoothTraining
/-! # The coverage theorem with every definition written out

No definition of the library appears in the statement. The learner is an arbitrary function `φ`: `φ x k B ζ` is
the loss at the test point `ζ` of the model of fold `k` trained on the sample `x` without fold `k` and without the
points of `B`. The sample is indexed by pairs (fold, position in the fold). -/

open MeasureTheory ProbabilityTheory Finset

namespace CVNet
universe u

/-- **Coverage of the interval for an arbitrary learner, written out.** `V x` is the variance estimate: the average
within-fold sample variance plus the quadratic form of the centred table `dc` of deletion differences. -/
theorem any_learner_ci_spelled (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ), 2 ≤ b →
    ∀ (φ : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → Z → ℝ),
      -- the model of fold `k` reads the points outside fold `k` and outside `B` only
      (∀ (k : Fin K) (B B' : Finset (Fin K × Fin b)) (x x' : Fin K × Fin b → Z),
        (∀ p : Fin K × Fin b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) →
        (∀ p : Fin K × Fin b, p.1 ≠ k → p ∉ B → x p = x' p) → φ x k B = φ x' k B') →
      (∀ (k : Fin K) (B : Finset (Fin K × Fin b)), Measurable fun q : (Fin K × Fin b → Z) × Z => φ q.1 k B q.2) →
      -- bounded losses
      (∀ x k B ζ, |φ x k B ζ| ≤ A₀) →
    ∀ ℓ : ℝ, 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 →
    -- the good event
    ∀ G : Set (Fin K × Fin b → Z), MeasurableSet G →
      (Measure.pi fun _ : Fin K × Fin b => P).real Gᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- one deletion, possibly after another one, moves each held-out loss by at most `ℓ / √n`
      (∀ x ∈ G, ∀ (p j : Fin K × Fin b) (B : Finset (Fin K × Fin b)), p.1 ≠ j.1 → B.card ≤ 1 →
        |φ x p.1 B (x p) - φ x p.1 (insert j B) (x p)| ≤ ℓ / √((K : ℝ) * b)) →
      -- operator norm of the table of first-order deletion differences of each fold
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k),
            c r * (φ x k ∅ (x (k, i)) - φ x k {r} (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      -- operator norm of the table of second-order deletion differences of each fold
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Fin K × Fin b => q.1 ≠ k),
            (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k ∧ r ≠ q), c r *
              (φ x k ∅ (x (k, i)) - φ x k {q} (x (k, i)) - φ x k {r} (x (k, i)) + φ x k {r, q} (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
    -- the cross-validation estimate, its target, the deletion table, its centring, the variance estimate
    ∀ (Rhat Rbar V : (Fin K × Fin b → Z) → ℝ) (d dc : (Fin K × Fin b → Z) → Fin K × Fin b → Fin K × Fin b → ℝ),
      (∀ x, Rhat x = (∑ p : Fin K × Fin b, φ x p.1 ∅ (x p)) / ((K : ℝ) * b)) →
      (∀ x, Rbar x = (∑ k : Fin K, ∫ ζ, φ x k ∅ ζ ∂P) / K) →
      (∀ x p q, d x p q = if p.1 = q.1 then 0 else φ x p.1 ∅ (x p) - φ x p.1 {q} (x p)) →
      (∀ x p q, dc x p q = d x p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), d x (p.1, u) q) / ((b : ℝ) - 1)) →
      (∀ x, V x = (∑ k : Fin K, (∑ i : Fin b, (φ x k ∅ (x (k, i)) - (∑ u : Fin b, φ x k ∅ (x (k, u))) / b) ^ 2)
            / ((b : ℝ) - 1)) / K
          + (∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else dc x p q * dc x q p) / ((K : ℝ) * b)) →
      -- the true variance is bounded below
      c₀ ≤ ((K : ℝ) * b) * ∫ x, (Rhat x - Rbar x) ^ 2 ∂(Measure.pi fun _ : Fin K × Fin b => P) →
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      |(Measure.pi fun _ : Fin K × Fin b => P).real {x | Rbar x ∈ Set.Icc
          (Rhat x - z * √(max (V x) 0 / ((K : ℝ) * b))) (Rhat x + z * √(max (V x) 0 / ((K : ℝ) * b)))} - (1 - α)|
        ≤ C * ℓ ^ 4 / √((K : ℝ) * b) := by
  obtain ⟨C, hC0, hC⟩ := any_learner_ci.{u} K hK A₀ c₀ Cω hc
  refine ⟨C, hC0, ?_⟩
  intro Z _ P _ b hb φ hreads hmeas hbdd ℓ hℓ hlog G hG hP h0 h1 h2 Rhat Rbar V d dc eR eT ed edc eV hs z α hz hα
  let A : CVArray Z K b := ⟨φ, hreads, hmeas⟩
  have e1 : Rhat = A.Rhat := funext eR
  have e2 : Rbar = A.Rbar P := funext eT
  have e3 : d = A.delTable := funext fun x => funext fun p => funext fun q => ed x p q
  have e4 : dc = fun x => center (A.delTable x) := by
    subst e3; exact funext fun x => funext fun p => funext fun q => edc x p q
  have e5 : V = A.Vhat := by subst e4; exact funext eV
  subst e1 e2 e5
  exact hC Z P b A ℓ hb
    { good := G, measurable_good := hG, bdd := hbdd, prob := hP, entry := h0, first := h1, second := h2, one_le := hℓ,
      log_le := hlog, nondeg := hs } z α ⟨hz, hα⟩

/-! ### The estimate from sampled sources, written out -/

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVArray Z K b) {h R : ℕ} (x : Pt K b → Z) (ω : Fin R → Round K b)

/-- Without signs: products of the two reflected cells of the centred table over sampled pairs. -/
theorem sampledVhat_unsigned : A.sampledVhat false h x ω = A.Dhat x + (∑ ρ, ((b : ℝ) / h) ^ 2 *
    (∑ i ∈ srcPts (ω ρ).src, ∑ j ∈ srcPts (ω ρ).src,
      center (A.delTable x) i j * center (A.delTable x) j i) / ((K : ℝ) * b)) / R := by
  simp [CVArray.sampledVhat, CVArray.avgReading, sampledForm]

/-- With signs: products of a signed row sum and a signed column sum over the sampled points. -/
theorem sampledVhat_signed : A.sampledVhat true h x ω = A.Dhat x + (∑ ρ, ((b : ℝ) / h) ^ 2 *
    (∑ i ∈ srcPts (ω ρ).src, (∑ j ∈ srcPts (ω ρ).src, sg ((ω ρ).sign j) * center (A.delTable x) i j)
      * (∑ j ∈ srcPts (ω ρ).src, sg ((ω ρ).sign j) * center (A.delTable x) j i)) / ((K : ℝ) * b)) / R := by
  simp [CVArray.sampledVhat, CVArray.avgReading, sampledForm]

end

end CVNet
