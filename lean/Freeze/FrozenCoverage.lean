import Freeze.TunedSecond
import Freeze.Interval
/-! # Coverage of the interval that keeps tuned quantities fixed in the deletions

The learner chooses a quantity from the training data and is then trained with it. The variance estimate needs one
refit for each deleted point. In these refits the quantity may be kept at its full-data value: the interval has the
nominal coverage up to `C (ℓ (λ² + λ₂))⁴ / √n`. -/

open MeasureTheory ProbabilityTheory Finset CVNet

namespace Freeze
universe u v

section
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- On a sample satisfying the conditions, the frozen table and the deletion table give the same quadratic form up to
`24 K² ℓ² λ² / n`. -/
theorem SmoothTuning.abs_Qform_frozen_sub_le {S : Tuned Z H K b} {x : Pt K b → Z} {H₀ : Set H}
    {g : Pt K b → Finset (Pt K b) → H → H} {ℓ lam lam₂ : ℝ} (T : SmoothTuning S x H₀ g ℓ lam lam₂) (hK : 2 ≤ K)
    (hb : 2 ≤ b) (hℓ : 0 ≤ ℓ) (hl : 1 ≤ lam) :
    |Qform (S.frozen x) - Qform (S.toCV.delTable x)| ≤ 24 * K ^ 2 * ℓ ^ 2 * lam ^ 2 / ((K : ℝ) * b)
    ∧ |Qform (center (S.frozen x)) - Qform (center (S.toCV.delTable x))| ≤ 24 * K ^ 2 * ℓ ^ 2 * lam ^ 2 / ((K : ℝ) * b) := by
  have h := frozen_table hK hb H₀ T.conv ℓ lam hℓ hl (fun k => S.tune x k ∅) (fun k j => S.tune x k {j})
    (fun k => T.mem k ∅ (by simp)) (fun k j _ => T.mem k {j} (by simp)) (fun p u => S.e x p.1 ∅ u (x p))
    (fun p j u => S.e x p.1 {j} u (x p)) (fun p => g p ∅ (S.tune x p.1 ∅)) (fun p j => g p {j})
    (fun k c => T.first k _ (T.mem k ∅ (by simp)) c) (fun p j _ => T.grad p {j} (by simp))
    (fun p => T.grad_le p ∅ (by simp) _ (T.mem p.1 ∅ (by simp))) (fun p j _ => T.grad_le p {j} (by simp))
    (fun p j _ => T.grad_lip p {j} (by simp))
    (fun p j hpj => by simpa only [insert_empty_eq] using T.grad_del p j ∅ hpj (by simp) _ (T.mem p.1 ∅ (by simp)))
    (fun k => by simpa only [insert_empty_eq] using T.tune_one k ∅ (by simp))
    (S.toCV.delTable x) (S.frozen x) (center (S.toCV.delTable x)) (center (S.frozen x)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨by rw [abs_sub_comm]; exact h.1, by rw [abs_sub_comm]; exact h.2⟩

/-- A learner with a tuned quantity satisfies the interface with constant `23 ℓ (λ² + λ₂)`. -/
def Tuned.deletionTables (S : Tuned Z H K b) (P : Measure Z) {A₀ c₀ Cω ℓ lam lam₂ : ℝ} (hK : 2 ≤ K) (hb : 2 ≤ b)
    (hℓ : 1 ≤ ℓ) (hlog : Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2) (hl : 1 ≤ lam) (hl2 : 1 ≤ lam₂) {H₀ : Set H}
    {g : (Pt K b → Z) → Pt K b → Finset (Pt K b) → H → H} (hbdd : ∀ x k B ζ, |S.toCV.φ x k B ζ| ≤ A₀)
    {G : Set (Pt K b → Z)} (hG : MeasurableSet G) (hP : (sampleLaw K b P).real Gᶜ ≤ Cω / ((K : ℝ) * b) ^ 8)
    (hT : ∀ x ∈ G, SmoothTuning S x H₀ (g x) ℓ lam lam₂) (hs : c₀ ≤ S.toCV.s2 P) :
    S.toCV.DeletionTables P A₀ c₀ Cω (23 * ℓ * (lam ^ 2 + lam₂)) := by
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  have hbn : (b : ℝ) ≤ (K : ℝ) * b := by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  have h1 : lam ≤ lam ^ 2 := by nlinarith
  have h2 : 2 * ℓ * lam ≤ 23 * ℓ * (lam ^ 2 + lam₂) := by nlinarith [mul_nonneg hℓ0 (zero_le_one.trans hl2), mul_le_mul_of_nonneg_left h1 hℓ0]
  have h3 : 1 ≤ lam ^ 2 := one_le_pow₀ hl
  have h4 : ℓ ≤ 23 * ℓ * (lam ^ 2 + lam₂) := by nlinarith
  exact
  { good := G
    measurable_good := hG
    bdd := hbdd
    prob := hP
    entry := fun x hx p j B hpj hB => ((hT x hx).entry_le hn hℓ0 hl p j B hpj hB).trans
      (div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg _))
    first := fun x hx k c => ((hT x hx).first_le hn hbn hl k c).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h2 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    second := fun x hx k c => (hT x hx).second_le hn hbn hℓ0 hl hl2 k c
    one_le := hℓ.trans h4
    log_le := hlog.trans (pow_le_pow_left₀ hℓ0 h4 2)
    nondeg := hs }

end

/-- Coverage of the frozen interval, in the notation of the library. -/
theorem frozen_coverage_aux (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (H : Type v) [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] (b : ℕ) (S : Tuned Z H K b) (H₀ : Set H)
      (g : (Pt K b → Z) → Pt K b → Finset (Pt K b) → H → H) (ℓ lam lam₂ : ℝ) (G : Set (Pt K b → Z)), 2 ≤ b → 1 ≤ ℓ →
      Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 → 1 ≤ lam → 1 ≤ lam₂ → (∀ x k B ζ, |S.toCV.φ x k B ζ| ≤ A₀) →
      MeasurableSet G → (sampleLaw K b P).real Gᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      (∀ x ∈ G, SmoothTuning S x H₀ (g x) ℓ lam lam₂) → c₀ ≤ S.toCV.s2 P → ∀ z α : ℝ, IsTwoSided z α →
        |(sampleLaw K b P).real {x | |√((K : ℝ) * b) * (S.toCV.Rhat x - S.toCV.Rbar P x)|
            ≤ z * √(S.toCV.Dhat x + Qform (center (S.frozen x)))} - (1 - α)|
          ≤ C * (ℓ * (lam ^ 2 + lam₂)) ^ 4 / √((K : ℝ) * b) := by
  obtain ⟨C, hC0, hC⟩ := any_learner_interval_approx.{u} K hK A₀ c₀ Cω hc
  refine ⟨C * (23 ^ 4 + 24 * K ^ 2) + |Cω|, by positivity, ?_⟩
  intro Z _ P _ H _ _ _ b S H₀ g ℓ lam lam₂ G hb hℓ hlog hl hl2 hbdd hG hP hT hs z α hz
  have hn4 := four_le_size hK hb
  have hn : 0 < (K : ℝ) * b := by linarith
  have hsn := Real.sqrt_pos.mpr hn
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hl0 : 0 ≤ lam := zero_le_one.trans hl
  have T := S.deletionTables P hK hb hℓ hlog hl hl2 hbdd hG hP hT hs
  have hclose : (sampleLaw K b P).real {x | 24 * K ^ 2 * ℓ ^ 2 * lam ^ 2 / ((K : ℝ) * b)
      < |S.toCV.Dhat x + Qform (center (S.frozen x)) - S.toCV.Vhat x|} ≤ Cω / ((K : ℝ) * b) ^ 8 := by
    refine (measureReal_mono fun x hx => ?_).trans hP
    intro hg
    have h1 := ((hT x hg).abs_Qform_frozen_sub_le hK hb hℓ0 hl).2
    have h2 : 24 * K ^ 2 * ℓ ^ 2 * lam ^ 2 / ((K : ℝ) * b)
      < |S.toCV.Dhat x + Qform (center (S.frozen x)) - S.toCV.Vhat x| := hx
    rw [CVArray.Vhat, add_sub_add_left_eq_sub] at h2
    exact absurd h1 (not_le.mpr h2)
  refine (hC Z P b S.toCV _ hb T _ _ _ (by positivity) hclose z α hz).trans ?_
  set m := ℓ * (lam ^ 2 + lam₂) with hm
  have h3 : 1 ≤ lam ^ 2 := one_le_pow₀ hl
  have hm1 : ℓ * lam ≤ m := mul_le_mul_of_nonneg_left (by nlinarith) hℓ0
  have hm2 : 1 ≤ m := by nlinarith
  have hs4 : √((K : ℝ) * b) ≤ (K : ℝ) * b := by rw [Real.sqrt_le_left hn.le]; nlinarith
  have h5 : Cω / ((K : ℝ) * b) ^ 8 ≤ |Cω| * (m ^ 4 / √((K : ℝ) * b)) := by
    have h6 : √((K : ℝ) * b) ≤ ((K : ℝ) * b) ^ 8 := hs4.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc Cω / ((K : ℝ) * b) ^ 8 ≤ |Cω| / ((K : ℝ) * b) ^ 8 := by gcongr; exact le_abs_self _
      _ ≤ |Cω| / √((K : ℝ) * b) := div_le_div_of_nonneg_left (abs_nonneg _) hsn h6
      _ ≤ |Cω| * m ^ 4 / √((K : ℝ) * b) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hm2)) hsn.le
      _ = _ := by ring
  have h7 : 24 * K ^ 2 * ℓ ^ 2 * lam ^ 2 / ((K : ℝ) * b) ≤ 24 * K ^ 2 * (m ^ 4 / √((K : ℝ) * b)) := by
    have h8 : (ℓ * lam) ^ 2 ≤ m ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hm1 2).trans (pow_le_pow_right₀ hm2 (by norm_num))
    calc 24 * K ^ 2 * ℓ ^ 2 * lam ^ 2 / ((K : ℝ) * b) = 24 * K ^ 2 * ((ℓ * lam) ^ 2 / ((K : ℝ) * b)) := by ring
      _ ≤ 24 * K ^ 2 * (m ^ 4 / √((K : ℝ) * b)) := by gcongr
  have h9 : (23 * ℓ * (lam ^ 2 + lam₂)) ^ 4 / √((K : ℝ) * b) = 23 ^ 4 * (m ^ 4 / √((K : ℝ) * b)) := by rw [hm]; ring
  rw [h9]
  set u := m ^ 4 / √((K : ℝ) * b) with hu
  calc C * (23 ^ 4 * u + 24 * K ^ 2 * ℓ ^ 2 * lam ^ 2 / ((K : ℝ) * b)) + Cω / ((K : ℝ) * b) ^ 8
      ≤ C * (23 ^ 4 * u + 24 * K ^ 2 * u) + |Cω| * u := by gcongr
    _ = (C * (23 ^ 4 + 24 * K ^ 2) + |Cω|) * m ^ 4 / √((K : ℝ) * b) := by rw [hu]; ring

/-- **Coverage when tuned quantities are kept fixed in the deletions, written out.** No definition of the library
appears in the statement. `n = K b`; points are indexed by pairs (fold, position in the fold).

* `tune x k B`: the quantity chosen on the training data of fold `k` without the points of `B`, in a convex set `H₀` of
  a Hilbert space `H` of any dimension. `e x k B h ζ`: loss at `ζ` of the model trained on the same data with the
  quantity set to `h`. The learner is `e x k B (tune x k B)`.
* `G`: event of probability at least `1 - Cω / n⁸` on which the following conditions hold.
  (F1) at every fixed `h`: one deletion moves each held-out loss by at most `ℓ / √n`, and for each fold the tables of
  first- and second-order deletion differences have operator norm at most `ℓ`.
  (F2) `h ↦ e x k B h (x p)` is differentiable with gradient `g x p B h`, bounded by `ℓ` and Lipschitz with constant
  `ℓ`, and one deletion moves the gradient by at most `ℓ / √n`.
  (F3) deleting the training points one at a time moves the chosen quantity by at most `λ² / n` in total squared
  length, also after one point has been deleted; the array of its second-order deletion differences has operator norm
  at most `λ₂ / √n`.
* `d`: the frozen table. The deleted point is left out of the training, the quantity keeps its full-data value
  `tune x k ∅`. `dc`: the table centred inside the folds. `V`: the variance estimate computed from it.

Conclusion: the interval `Rhat ± z √(V / n)` covers the average risk `Rbar` of the `K` models with error at most
`C (ℓ (λ² + λ₂))⁴ / √n`, at every level; `C` depends on `K`, `A₀`, `c₀`, `Cω` only. -/
theorem frozen_coverage (K : ℕ) (hK : 2 ≤ K) (A₀ c₀ Cω : ℝ) (hc : 0 < c₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (H : Type v) [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] (b : ℕ), 2 ≤ b →
    ∀ (e : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → H → Z → ℝ)
      (tune : (Fin K × Fin b → Z) → Fin K → Finset (Fin K × Fin b) → H),
      -- both stages read the points outside fold `k` and outside `B` only
      (∀ (k : Fin K) (B B' : Finset (Fin K × Fin b)) (x x' : Fin K × Fin b → Z),
        (∀ p : Fin K × Fin b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) → (∀ p : Fin K × Fin b, p.1 ≠ k → p ∉ B → x p = x' p) →
          e x k B = e x' k B' ∧ tune x k B = tune x' k B') →
      (∀ (k : Fin K) (B : Finset (Fin K × Fin b)),
        Measurable fun q : (Fin K × Fin b → Z) × Z => e q.1 k B (tune q.1 k B) q.2) →
      -- bounded losses
      (∀ x k B ζ, |e x k B (tune x k B) ζ| ≤ A₀) →
    ∀ ℓ lam lam₂ : ℝ, 1 ≤ ℓ → Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2 → 1 ≤ lam → 1 ≤ lam₂ →
    ∀ H₀ : Set H, Convex ℝ H₀ →
    -- the event
    ∀ G : Set (Fin K × Fin b → Z), MeasurableSet G →
      (Measure.pi fun _ : Fin K × Fin b => P).real Gᶜ ≤ Cω / ((K : ℝ) * b) ^ 8 →
      (∀ x ∈ G, ∀ (k : Fin K) (B : Finset (Fin K × Fin b)), B.card ≤ 2 → tune x k B ∈ H₀) →
      -- (F1) the learner at fixed values of the quantity
      (∀ x ∈ G, ∀ (p j : Fin K × Fin b) (B : Finset (Fin K × Fin b)), p.1 ≠ j.1 → B.card ≤ 1 → ∀ h ∈ H₀,
        |e x p.1 B h (x p) - e x p.1 (insert j B) h (x p)| ≤ ℓ / √((K : ℝ) * b)) →
      (∀ x ∈ G, ∀ (k : Fin K), ∀ h ∈ H₀, ∀ c : Fin K × Fin b → ℝ,
        ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k),
            c r * (e x k ∅ h (x (k, i)) - e x k {r} h (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
      (∀ x ∈ G, ∀ (k : Fin K), ∀ h ∈ H₀, ∀ c : Fin K × Fin b → ℝ,
        ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Fin K × Fin b => q.1 ≠ k),
            (∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k ∧ r ≠ q), c r * (e x k ∅ h (x (k, i))
              - e x k {q} h (x (k, i)) - e x k {r} h (x (k, i)) + e x k {r, q} h (x (k, i)))) ^ 2
          ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
    -- (F2) smoothness in the quantity
    ∀ g : (Fin K × Fin b → Z) → Fin K × Fin b → Finset (Fin K × Fin b) → H → H,
      (∀ x ∈ G, ∀ (p : Fin K × Fin b) (B : Finset (Fin K × Fin b)), B.card ≤ 2 → ∀ h ∈ H₀,
        HasGradientWithinAt (fun u => e x p.1 B u (x p)) (g x p B h) H₀ h ∧ ‖g x p B h‖ ≤ ℓ
          ∧ ∀ h' ∈ H₀, ‖g x p B h - g x p B h'‖ ≤ ℓ * ‖h - h'‖) →
      (∀ x ∈ G, ∀ (p j : Fin K × Fin b) (B : Finset (Fin K × Fin b)), p.1 ≠ j.1 → B.card ≤ 1 → ∀ h ∈ H₀,
        ‖g x p B h - g x p (insert j B) h‖ ≤ ℓ / √((K : ℝ) * b)) →
      -- (F3) reaction of the quantity to one and two deletions
      (∀ x ∈ G, ∀ (k : Fin K) (B : Finset (Fin K × Fin b)), B.card ≤ 1 →
        ∑ j ∈ univ.filter (fun j : Fin K × Fin b => j.1 ≠ k), ‖tune x k B - tune x k (insert j B)‖ ^ 2
          ≤ lam ^ 2 / ((K : ℝ) * b)) →
      (∀ x ∈ G, ∀ (k : Fin K) (c : Fin K × Fin b → ℝ),
        ∑ q ∈ univ.filter (fun q : Fin K × Fin b => q.1 ≠ k),
            ‖∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k ∧ r ≠ q),
              c r • (tune x k ∅ - tune x k {q} - tune x k {r} + tune x k {r, q})‖ ^ 2
          ≤ lam₂ ^ 2 / ((K : ℝ) * b) * ∑ r ∈ univ.filter (fun r : Fin K × Fin b => r.1 ≠ k), c r ^ 2) →
    -- the cross-validation estimate, its target, the frozen table, its centring, the variance estimate
    ∀ (Rhat Rbar V : (Fin K × Fin b → Z) → ℝ) (d dc : (Fin K × Fin b → Z) → Fin K × Fin b → Fin K × Fin b → ℝ),
      (∀ x, Rhat x = (∑ p : Fin K × Fin b, e x p.1 ∅ (tune x p.1 ∅) (x p)) / ((K : ℝ) * b)) →
      (∀ x, Rbar x = (∑ k : Fin K, ∫ ζ, e x k ∅ (tune x k ∅) ζ ∂P) / K) →
      (∀ x p q, d x p q = if p.1 = q.1 then 0 else
        e x p.1 ∅ (tune x p.1 ∅) (x p) - e x p.1 {q} (tune x p.1 ∅) (x p)) →
      (∀ x p q, dc x p q = d x p q - (∑ u ∈ univ.filter (fun u : Fin b => u ≠ p.2), d x (p.1, u) q) / ((b : ℝ) - 1)) →
      (∀ x, V x = (∑ k : Fin K, (∑ i : Fin b, (e x k ∅ (tune x k ∅) (x (k, i))
              - (∑ u : Fin b, e x k ∅ (tune x k ∅) (x (k, u))) / b) ^ 2) / ((b : ℝ) - 1)) / K
          + (∑ p : Fin K × Fin b, ∑ q : Fin K × Fin b, if p.1 = q.1 then 0 else dc x p q * dc x q p) / ((K : ℝ) * b)) →
      -- the true variance is bounded below
      c₀ ≤ ((K : ℝ) * b) * ∫ x, (Rhat x - Rbar x) ^ 2 ∂(Measure.pi fun _ : Fin K × Fin b => P) →
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      |(Measure.pi fun _ : Fin K × Fin b => P).real {x | Rbar x ∈ Set.Icc
          (Rhat x - z * √(max (V x) 0 / ((K : ℝ) * b))) (Rhat x + z * √(max (V x) 0 / ((K : ℝ) * b)))} - (1 - α)|
        ≤ C * (ℓ * (lam ^ 2 + lam₂)) ^ 4 / √((K : ℝ) * b) := by
  obtain ⟨C, hC0, hC⟩ := frozen_coverage_aux.{u, v} K hK A₀ c₀ Cω hc
  refine ⟨C, hC0, ?_⟩
  intro Z _ P _ H _ _ _ b hb e tune hreads hmeas hbdd ℓ lam lam₂ hℓ hlog hl hl2 H₀ hconv G hG hP hmem h0 h1 h2 g hg hgd
    ht1 ht2 Rhat Rbar V d dc eR eT ed edc eV hs z α hz hα
  have hn : 0 < (K : ℝ) * b := by linarith [four_le_size hK hb]
  let S : Tuned Z H K b := ⟨e, tune, fun k B B' x x' h h' => (hreads k B B' x x' h h').1,
    fun k B B' x x' h h' => (hreads k B B' x x' h h').2, hmeas⟩
  have e1 : Rhat = S.toCV.Rhat := funext eR
  have e2 : Rbar = S.toCV.Rbar P := funext eT
  have e3 : d = S.frozen := funext fun x => funext fun p => funext fun q => ed x p q
  have e4 : dc = fun x => center (S.frozen x) := by
    subst e3; exact funext fun x => funext fun p => funext fun q => edc x p q
  have e5 : V = fun x => S.toCV.Dhat x + Qform (center (S.frozen x)) := by subst e4; exact funext eV
  have hT : ∀ x ∈ G, SmoothTuning S x H₀ (g x) ℓ lam lam₂ := fun x hx =>
    ⟨hconv, hmem x hx, h0 x hx, h1 x hx, h2 x hx, fun p B hB h hh => (hg x hx p B hB h hh).1,
      fun p B hB h hh => (hg x hx p B hB h hh).2.1, fun p B hB h hh => (hg x hx p B hB h hh).2.2, hgd x hx, ht1 x hx,
      ht2 x hx⟩
  subst e1 e2 e5
  have h3 := hC Z P H b S H₀ g ℓ lam lam₂ G hb hℓ hlog hl hl2 hbdd hG hP hT hs z α ⟨hz, hα⟩
  refine le_trans (le_of_eq ?_) h3
  congr 2
  show (sampleLaw K b P).real _ = _
  congr 1
  ext x
  exact (abs_le_iff_mem_Icc hn).symm

end Freeze
