import Freeze.StoppingRule
/-! # Early stopping by any rule: conditions along the training path

The chosen quantity is the number of a checkpoint. If one step of training moves each held-out loss by at most `ℓ / T` and
moves the effect of one deletion by at most `ℓ / (T √n)`, a window of width `ω T` around a preset checkpoint satisfies
the conditions of `any_stopping_rule`. Every definition is written out in the statement. -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u

/-- Values at two checkpoints differ by at most the number of steps between them times the largest change per step. -/
theorem abs_sub_le_of_steps {f : ℕ → ℝ} {T : ℕ} {a : ℝ} (h : ∀ s < T, |f (s + 1) - f s| ≤ a) :
    ∀ s ≤ T, ∀ s' ≤ T, |f s - f s'| ≤ |(s : ℝ) - s'| * a := by
  have key : ∀ s' d : ℕ, s' + d ≤ T → |f (s' + d) - f s'| ≤ d * a := by
    intro s' d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := abs_sub_le (f (s' + (d + 1))) (f (s' + d)) (f s')
      have h2 := h (s' + d) (by omega)
      have h3 := ih (by omega)
      have h4 : ((d + 1 : ℕ) : ℝ) * a = d * a + a := by push_cast; ring
      rw [h4]
      exact h1.trans (by rw [← add_assoc s' d 1]; linarith)
  intro s hs s' hs'
  rcases le_total s' s with h1 | h1
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    have e : |((s' + d : ℕ) : ℝ) - s'| = d := by push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [e]; exact key s' d hs
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    have e : |(s : ℝ) - ((s + d : ℕ) : ℝ)| = d := by
      push_cast; rw [abs_sub_comm, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [e, abs_sub_comm]; exact key s d hs'

/-- **Coverage for early stopping by any rule, conditions along the path, written out.** No definition of the library
appears in the statement. `n = K b`; points are indexed by pairs (fold, position in the fold).

* `e x k B s ζ`: loss at `ζ` of the model of fold `k` at checkpoint `s ∈ {0, …, T}`, trained on the sample `x` without
  fold `k` and without the points of `B`.
* `stop x k`: checkpoint chosen in fold `k`, by any rule that reads the training data of the fold only.
* `s₀ k`: a checkpoint that does not depend on the data. The rule stops farther than `ω T` from it with probability at
  most `ε₁`.
* `G`: event of probability at least `1 - Cω / n⁸` on which the conditions hold. At the preset checkpoint: one deletion
  moves each held-out loss by at most `ℓ / √n`, and the tables of first- and second-order deletion differences of each
  fold have operator norm at most `ℓ`. Along the path: one step moves each held-out loss by at most `ℓ / T`, and the
  effect of one deletion by at most `ℓ / (T √n)`.
* `d`: the frozen table. The deleted point is left out of the training and the chosen checkpoint `stop x k` is kept.
  `dc`: the table centred inside the folds. `V`: the variance estimate computed from it.

Conclusion: the interval `Rhat ± z √(V / n)` covers the average risk `Rbar` of the `K` stopped models with error at most
`C (ℓ⁴ / √n + ℓ³ ω + ε₁)`, at every level; `C` depends on `K`, `A₀`, `c₀`, `Cω` only. -/
theorem any_stopping_time (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ), 2 ≤ b →
    ∀ (T : ℕ), 0 < T →
    ∀ (e : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → ℕ → Z → ℝ)
      (stop : (Fin K × Fin b → Z) → Fin K → ℕ) (s₀ : Fin K → ℕ),
      -- the models of fold `k` read the points outside fold `k` and outside `B` only; the rule reads the training data
      (∀ (k : Fin K) (B B' : Finset (Fin K × Fin b)) (x x' : Fin K × Fin b → Z),
        (∀ p : Fin K × Fin b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) → (∀ p : Fin K × Fin b, p.1 ≠ k → p ∉ B → x p = x' p) →
          e x k B = e x' k B') →
      (∀ (k : Fin K) (x x' : Fin K × Fin b → Z), (∀ p : Fin K × Fin b, p.1 ≠ k → x p = x' p) → stop x k = stop x' k) →
      -- measurability, bounded losses, range of the checkpoints
      (∀ (k : Fin K) (B : Finset (Fin K × Fin b)) (s : ℕ), Measurable fun q : (Fin K × Fin b → Z) × Z => e q.1 k B s q.2) →
      (∀ k : Fin K, Measurable fun x : Fin K × Fin b → Z => stop x k) →
      (∀ x k B s ζ, |e x k B s ζ| ≤ A₀) → (∀ x k, stop x k ≤ T) → (∀ k, s₀ k ≤ T) →
    ∀ ℓ ω ε₁ : ℝ, 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 → 0 ≤ ω →
    -- the event
    ∀ G : Set (Fin K × Fin b → Z), MeasurableSet G →
      (Measure.pi fun _ : Fin K × Fin b => P).real Gᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      -- the preset checkpoint: one deletion, first-order table, second-order table
      (∀ x ∈ G, ∀ (p j : Fin K × Fin b) (B : Finset (Fin K × Fin b)), p.1 ≠ j.1 → B.card ≤ 1 →
        |e x p.1 B (s₀ p.1) (x p) - e x p.1 (insert j B) (s₀ p.1) (x p)| ≤ ℓ / √((K : ℝ) * b)) →
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k),
            c r * (e x k ∅ (s₀ k) (x (k, i)) - e x k {r} (s₀ k) (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Fin K × Fin b => q.1 ≠ k),
            (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k ∧ r ≠ q), c r * (e x k ∅ (s₀ k) (x (k, i))
              - e x k {q} (s₀ k) (x (k, i)) - e x k {r} (s₀ k) (x (k, i)) + e x k {r, q} (s₀ k) (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      -- the path: change of a held-out loss, and of the effect of one deletion on it, in one step
      (∀ x ∈ G, ∀ p : Fin K × Fin b, ∀ s < T, (T : ℝ) * |e x p.1 ∅ (s + 1) (x p) - e x p.1 ∅ s (x p)| ≤ ℓ) →
      (∀ x ∈ G, ∀ p j : Fin K × Fin b, p.1 ≠ j.1 → ∀ s < T,
        (T : ℝ) * |(e x p.1 ∅ (s + 1) (x p) - e x p.1 {j} (s + 1) (x p)) - (e x p.1 ∅ s (x p) - e x p.1 {j} s (x p))|
          ≤ ℓ / √((K : ℝ) * b)) →
      -- the rule stops far from the preset checkpoint with probability at most `ε₁`
      (∀ k : Fin K, (Measure.pi fun _ : Fin K × Fin b => P).real {x | ω * T < |(stop x k : ℝ) - s₀ k|} ≤ ε₁) →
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
        ≤ C * (ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 3 * ω + ε₁) := by
  obtain ⟨C, hC0, hC⟩ := any_stopping_rule.{u, 0} K hK A₀ c₀ Cω hc
  refine ⟨C, hC0, ?_⟩
  intro Z _ P _ b hb T hT e stop s₀ hreads hstop hm hsm hbd hsT hs₀ ℓ ω ε₁ hℓ hlog hω G hG hP h0 h1 h2 hp1 hp2 hε
    Rhat Rbar V d dc eR eT ed edc eV hs z α hz hα
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hr := Real.sqrt_pos.mpr hn
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hℓ0 : 0 < ℓ := by linarith
  have key : ∀ (f : ℕ → ℝ) (a : ℝ), 0 ≤ a → (∀ s < T, (T : ℝ) * |f (s + 1) - f s| ≤ a) → ∀ s ≤ T, ∀ s' ≤ T,
      |(s : ℝ) - s'| ≤ ω * T → |f s - f s'| ≤ ω * a := by
    intro f a ha hf s hs s' hs' hw
    have h3 := abs_sub_le_of_steps (f := f) (T := T) (a := a / T) (fun s hs => by
      rw [le_div_iff₀ hT0, mul_comm]; exact hf s hs) s hs s' hs'
    calc |f s - f s'| ≤ |(s : ℝ) - s'| * (a / T) := h3
      _ ≤ ω * T * (a / T) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = ω * a := by field_simp
  have e3 : ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 3 * ω + ε₁ = ℓ ^ 4 / √((K : ℝ) * b) + ℓ ^ 2 * (ω * ℓ) + ε₁ := by ring
  rw [e3]
  refine hC Z P b hb ℕ e stop s₀ (fun k => {s | s ≤ T ∧ |(s : ℝ) - s₀ k| ≤ ω * T}) hreads hstop
    (fun k B => hm k B (s₀ k)) (fun k => ?_) (fun k => hsm k (MeasurableSet.of_discrete)) (fun x k B ζ => hbd x k B _ ζ)
    (fun x k ζ => hbd x k ∅ _ ζ) ℓ (ω * ℓ) ε₁ hℓ hlog (by positivity) G hG hP h0 h1 h2 ?_ ?_ (fun k => ?_)
    Rhat Rbar V d dc eR eT ed edc eV hs z α hz hα
  · have h3 : Measurable fun q : ((Fin K × Fin b → Z) × Z) × ℕ => e q.1.1 k ∅ q.2 q.1.2 :=
      measurable_from_prod_countable_left fun s => hm k ∅ s
    exact h3.comp (measurable_id.prodMk ((hsm k).comp measurable_fst))
  · intro x hx p t ht
    exact key (fun s => e x p.1 ∅ s (x p)) ℓ hℓ0.le (fun s hs => hp1 x hx p s hs) t ht.1 _ (hs₀ p.1) ht.2
  · intro x hx p j hpj t ht
    refine (key (fun s => e x p.1 ∅ s (x p) - e x p.1 {j} s (x p)) (ℓ / √((K : ℝ) * b)) (by positivity)
      (fun s hs => hp2 x hx p j hpj s hs) t ht.1 _ (hs₀ p.1) ht.2).trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hr.le
    exact le_mul_of_one_le_right (by positivity) hℓ
  · refine le_trans (measureReal_mono fun x hx => ?_) (hε k)
    by_contra h3
    exact hx ⟨hsT x k, not_lt.mp h3⟩

end Freeze
