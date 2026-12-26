import Freeze.CompareCoverage
import Freeze.Interval
/-! # Any stopping rule, any tuning rule: coverage when the chosen value falls in a preset window

The tuned quantity takes values in an arbitrary set: checkpoints, penalties on a grid, configurations. No smoothness
is assumed, and nothing is assumed about how the rule works. Every definition is written out in the statements. -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u v

/-- **Coverage for any stopping rule, written out.** No definition of the library appears in the statement. `n = K b`;
points are indexed by pairs (fold, position in the fold).

* `e x k B t ζ`: loss at `ζ` of the model of fold `k` trained on the sample `x` without fold `k` and without the points
  of `B`, when the tuned quantity (for example the stopping time) is `t`. The set `𝒯` of possible values is arbitrary.
* `stop x k`: value chosen in fold `k`, by any rule that reads the training data of the fold only.
* `t₀ k`, `W k`: a value and a window that do not depend on the data.
* `G`: event of probability at least `1 - Cω / n⁸` on which the conditions hold.
  Preset value: with the quantity fixed at `t₀`, one deletion moves each held-out loss by at most `ℓ / √n`, and for each
  fold the tables of first- and second-order deletion differences have operator norm at most `ℓ`.
  Window: for `t` in the window, each held-out loss is within `ϱ` of its value at `t₀`, and the effect of one deletion
  is within `ϱ ℓ / √n` of the effect at `t₀`.
* `ε₁`: bound on the probability that the rule leaves the window of a given fold.
* `d`: the frozen table. The deleted point is left out of the training and the chosen value `stop x k` is kept. `dc`:
  the table centred inside the folds. `V`: the variance estimate computed from it.

Conclusion: the interval `Rhat ± z √(V / n)` covers the average risk `Rbar` of the `K` models with error at most
`C (ℓ⁴ / √n + ℓ² ϱ + ε₁)`, at every level; `C` depends on `K`, `A₀`, `c₀`, `Cω` only. -/
theorem any_stopping_rule (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ), 2 ≤ b →
    ∀ (𝒯 : Type v) (e : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → 𝒯 → Z → ℝ)
      (stop : (Fin K × Fin b → Z) → Fin K → 𝒯) (t₀ : Fin K → 𝒯) (W : Fin K → Set 𝒯),
      -- the models of fold `k` read the points outside fold `k` and outside `B` only; the rule reads the training data
      (∀ (k : Fin K) (B B' : Finset (Fin K × Fin b)) (x x' : Fin K × Fin b → Z),
        (∀ p : Fin K × Fin b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) → (∀ p : Fin K × Fin b, p.1 ≠ k → p ∉ B → x p = x' p) →
          e x k B = e x' k B') →
      (∀ (k : Fin K) (x x' : Fin K × Fin b → Z), (∀ p : Fin K × Fin b, p.1 ≠ k → x p = x' p) → stop x k = stop x' k) →
      -- measurability
      (∀ (k : Fin K) (B : Finset (Fin K × Fin b)), Measurable fun q : (Fin K × Fin b → Z) × Z => e q.1 k B (t₀ k) q.2) →
      (∀ k : Fin K, Measurable fun q : (Fin K × Fin b → Z) × Z => e q.1 k ∅ (stop q.1 k) q.2) →
      (∀ k : Fin K, MeasurableSet {x : Fin K × Fin b → Z | stop x k ∈ W k}) →
      -- bounded losses
      (∀ x k B ζ, |e x k B (t₀ k) ζ| ≤ A₀) → (∀ x k ζ, |e x k ∅ (stop x k) ζ| ≤ A₀) →
    ∀ ℓ ϱ ε₁ : ℝ, 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 → 0 ≤ ϱ →
    -- the event
    ∀ G : Set (Fin K × Fin b → Z), MeasurableSet G →
      (Measure.pi fun _ : Fin K × Fin b => P).real Gᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- the learner with the preset value: one deletion, first-order table, second-order table
      (∀ x ∈ G, ∀ (p j : Fin K × Fin b) (B : Finset (Fin K × Fin b)), p.1 ≠ j.1 → B.card ≤ 1 →
        |e x p.1 B (t₀ p.1) (x p) - e x p.1 (insert j B) (t₀ p.1) (x p)| ≤ ℓ / √((K : ℝ) * b)) →
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k),
            c r * (e x k ∅ (t₀ k) (x (k, i)) - e x k {r} (t₀ k) (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Fin K × Fin b => q.1 ≠ k),
            (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k ∧ r ≠ q), c r * (e x k ∅ (t₀ k) (x (k, i))
              - e x k {q} (t₀ k) (x (k, i)) - e x k {r} (t₀ k) (x (k, i)) + e x k {r, q} (t₀ k) (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      -- inside the window the losses and the effects of one deletion are close to those at the preset value
      (∀ x ∈ G, ∀ p : Fin K × Fin b, ∀ t ∈ W p.1, |e x p.1 ∅ t (x p) - e x p.1 ∅ (t₀ p.1) (x p)| ≤ ϱ) →
      (∀ x ∈ G, ∀ p j : Fin K × Fin b, p.1 ≠ j.1 → ∀ t ∈ W p.1,
        |(e x p.1 ∅ t (x p) - e x p.1 {j} t (x p)) - (e x p.1 ∅ (t₀ p.1) (x p) - e x p.1 {j} (t₀ p.1) (x p))|
          ≤ ϱ * ℓ / √((K : ℝ) * b)) →
      -- the rule leaves the window with probability at most `ε₁`
      (∀ k : Fin K, (Measure.pi fun _ : Fin K × Fin b => P).real {x | stop x k ∉ W k} ≤ ε₁) →
    -- the cross-validation estimate, its target, the frozen table, its centring, the variance estimate
    ∀ (Rhat Rbar V : (Fin K × Fin b → Z) → ℝ) (d dc : (Fin K × Fin b → Z) → Fin K × Fin b → Fin K × Fin b → ℝ),
      (∀ x, Rhat x = (∑ p : Fin K × Fin b, e x p.1 ∅ (stop x p.1) (x p)) / ((K : ℝ) * b)) →
      (∀ x, Rbar x = (∑ k : Fin K, ∫ ζ, e x k ∅ (stop x k) ζ ∂P) / K) →
      (∀ x p q, d x p q = if p.1 = q.1 then 0 else e x p.1 ∅ (stop x p.1) (x p) - e x p.1 {q} (stop x p.1) (x p)) →
      (∀ x p q, dc x p q = d x p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), d x (p.1, u) q) / ((b : ℝ) - 1)) →
      (∀ x, V x = (∑ k : Fin K, (∑ i : Fin b, (e x k ∅ (stop x k) (x (k, i))
              - (∑ u : Fin b, e x k ∅ (stop x k) (x (k, u))) / b) ^ 2) / ((b : ℝ) - 1)) / K
          + (∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else dc x p q * dc x q p) / ((K : ℝ) * b)) →
      -- the true variance is bounded below
      2 * c₀ ≤ ((K : ℝ) * b) * ∫ x, (Rhat x - Rbar x) ^ 2 ∂(Measure.pi fun _ : Fin K × Fin b => P) →
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      |(Measure.pi fun _ : Fin K × Fin b => P).real {x | Rbar x ∈ Set.Icc
          (Rhat x - z * √(max (V x) 0 / ((K : ℝ) * b))) (Rhat x + z * √(max (V x) 0 / ((K : ℝ) * b)))} - (1 - α)|
        ≤ C * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * ϱ + ε₁) := by
  obtain ⟨C, hC0, hC⟩ := compare_coverage.{u} K hK A₀ c₀ Cω hc
  refine ⟨C, hC0, ?_⟩
  intro Z _ P _ b hb 𝒯 e stop t₀ W hreads hstop hm0 hm1 hmW hb0 hb1 ℓ ϱ ε₁ hℓ hlog hϱ G hG hP h0 h1 h2 hw1 hw2 hε
    Rhat Rbar V d dc eR eT ed edc eV hs z α hz hα
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  let A : CVArray Z K b := ⟨fun x k B ζ => e x k B (t₀ k) ζ, fun k B B' x x' h h' => by
    funext ζ; rw [hreads k B B' x x' h h'], hm0⟩
  let F : Fitted Z K b := ⟨fun x k ζ => e x k ∅ (stop x k) ζ, fun k x x' h => by
    funext ζ; rw [hreads k ∅ ∅ x x' (fun _ _ => Iff.rfl) fun p hp _ => h p hp, hstop k x x' h], hm1⟩
  have e4 : dc = fun x => center (d x) := funext fun x => funext fun p => funext fun q => edc x p q
  have e5 : V = fun x => F.Dhat x + Qform (center (d x)) := by subst e4; exact funext eV
  have e1 : ∀ x, √((K : ℝ) * b) * (Rhat x - Rbar x) = F.stat P x := by
    intro x; rw [eR, eT]; rfl
  have hcl : Close P F A G (fun k => {x | stop x k ∈ W k}) d A₀ c₀ Cω ℓ ϱ ε₁ :=
    { one_le := hℓ
      log_le := hlog
      bddF := hb1
      bddA := hb0
      measG := hG
      probG := hP
      tables := fun hs => ⟨⟨G, hG, hb0, hP, h0, h1, h2, hℓ, hlog, hs⟩, rfl⟩
      measN := hmW
      refillN := fun k x y => by
        show stop (refill k x y) k ∈ W k ↔ stop x k ∈ W k
        rw [hstop k (refill k x y) x fun p hp => refill_other x y hp]
      probN := hε
      loss := fun x hx k hk i => hw1 x hx (k, i) _ hk
      table := fun x hx hN p q hpq => by
        have : A.delTable x p q = e x p.1 ∅ (t₀ p.1) (x p) - e x p.1 {q} (t₀ p.1) (x p) := ite_eq_right hpq
        rw [this, ed, ite_eq_right hpq]
        exact hw2 x hx p q hpq _ (hN p.1)
      nondeg := by
        refine hs.trans (le_of_eq ?_)
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show (K : ℝ) * b * (Rhat x - Rbar x) ^ 2 = F.stat P x ^ 2
        rw [← e1, mul_pow, Real.sq_sqrt hn.le] }
  subst e5
  refine le_trans (le_of_eq ?_) (hC Z P b F A G _ d ℓ ϱ ε₁ hb hϱ hcl z α ⟨hz, hα⟩)
  congr 2
  show (sampleLaw K b P).real _ = _
  congr 1
  ext x
  show _ ↔ |F.stat P x| ≤ _
  rw [← e1 x]
  exact (abs_le_iff_mem_Icc hn).symm

end Freeze
