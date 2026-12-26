import Freeze.FrozenTable
/-! # A learner with a tuned quantity satisfies the deletion-table interface

The learner first computes a quantity `tune` from its training data (a stopping time, a penalty, a step size, …) and is
then trained with that quantity. If, at each fixed value of the quantity, the trained losses satisfy the deletion-table
bounds with constant `ℓ`, if the losses are smooth in the quantity, and if the quantity itself reacts to deletions with
small energy (`λ` at first order, `λ₂` at second order), then the whole learner satisfies the same deletion-table
bounds with constant `23 ℓ (λ² + λ₂)`. -/

open MeasureTheory ProbabilityTheory Finset CVNet
open scoped RealInnerProductSpace

namespace Freeze

/-- A learner in two stages. `tune x k B` is the quantity chosen on the training data of fold `k` without the points of
`B`; `e x k B h ζ` is the loss at `ζ` of the model trained on the same data with the quantity set to `h`. -/
structure Tuned (Z : Type*) [MeasurableSpace Z] (H : Type*) (K b : ℕ) where
  e : (Pt K b → Z) → Fin K → Finset (Pt K b) → H → Z → ℝ
  tune : (Pt K b → Z) → Fin K → Finset (Pt K b) → H
  reads_e : ∀ (k : Fin K) (B B' : Finset (Pt K b)) (x x' : Pt K b → Z),
    (∀ p : Pt K b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) → (∀ p : Pt K b, p.1 ≠ k → p ∉ B → x p = x' p) → e x k B = e x' k B'
  reads_tune : ∀ (k : Fin K) (B B' : Finset (Pt K b)) (x x' : Pt K b → Z),
    (∀ p : Pt K b, p.1 ≠ k → (p ∈ B ↔ p ∈ B')) → (∀ p : Pt K b, p.1 ≠ k → p ∉ B → x p = x' p) →
      tune x k B = tune x' k B'
  meas : ∀ (k : Fin K) (B : Finset (Pt K b)), Measurable fun q : (Pt K b → Z) × Z => e q.1 k B (tune q.1 k B) q.2

namespace Tuned
variable {Z : Type*} [MeasurableSpace Z] {H : Type*} {K b : ℕ} (S : Tuned Z H K b)

/-- The learner as a whole: after a deletion the quantity is chosen again. -/
def toCV : CVArray Z K b where
  φ x k B ζ := S.e x k B (S.tune x k B) ζ
  reads k B B' x x' h h' := by funext ζ; rw [S.reads_e k B B' x x' h h', S.reads_tune k B B' x x' h h']
  meas := S.meas

/-- The frozen table: a deleted point is left out of the training, the tuned quantity keeps its full-data value. -/
def frozen (x : Pt K b → Z) (p q : Pt K b) : ℝ :=
  if p.1 = q.1 then 0 else S.e x p.1 ∅ (S.tune x p.1 ∅) (x p) - S.e x p.1 {q} (S.tune x p.1 ∅) (x p)

end Tuned

/-- A table whose entries are dominated by square-summable weights. -/
theorem sum_sq_le_of_entry {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ) (T : Finset κ) (ht : ∀ q ∈ s, t q ⊆ T)
    (c : κ → ℝ) (D W : ι → κ → ℝ) (h : ∀ q ∈ s, ∀ r ∈ t q, |D q r| ≤ W q r) :
    ∑ q ∈ s, (∑ r ∈ t q, c r * D q r) ^ 2 ≤ (∑ r ∈ T, c r ^ 2) * ∑ q ∈ s, ∑ r ∈ t q, W q r ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine mul_le_mul (Finset.sum_le_sum_of_subset_of_nonneg (ht q hq) fun _ _ _ => sq_nonneg _)
    (Finset.sum_le_sum fun r hr => ?_) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 := h q hq r hr
  rw [← sq_abs (D q r)]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- The conditions on one sample `x`. `ℓ`: bounds at fixed values of the tuned quantity (`entry`, `first`, `second`) and
smoothness in the quantity (`grad*`). `lam`, `lam₂`: first- and second-order reaction of the quantity to deletions. -/
structure SmoothTuning (S : Tuned Z H K b) (x : Pt K b → Z) (H₀ : Set H) (g : Pt K b → Finset (Pt K b) → H → H)
    (ℓ lam lam₂ : ℝ) : Prop where
  conv : Convex ℝ H₀
  mem : ∀ (k : Fin K) (B : Finset (Pt K b)), B.card ≤ 2 → S.tune x k B ∈ H₀
  entry : ∀ (p j : Pt K b) (B : Finset (Pt K b)), p.1 ≠ j.1 → B.card ≤ 1 → ∀ h ∈ H₀,
    |S.e x p.1 B h (x p) - S.e x p.1 (insert j B) h (x p)| ≤ ℓ / √((K : ℝ) * b)
  first : ∀ (k : Fin K), ∀ h ∈ H₀, ∀ c : Pt K b → ℝ,
    ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k),
        c r * (S.e x k ∅ h (x (k, i)) - S.e x k {r} h (x (k, i)))) ^ 2
      ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2
  second : ∀ (k : Fin K), ∀ h ∈ H₀, ∀ c : Pt K b → ℝ,
    ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Pt K b => q.1 ≠ k),
        (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k ∧ r ≠ q), c r * (S.e x k ∅ h (x (k, i)) - S.e x k {q} h (x (k, i))
          - S.e x k {r} h (x (k, i)) + S.e x k {r, q} h (x (k, i)))) ^ 2
      ≤ ℓ ^ 2 * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2
  grad : ∀ (p : Pt K b) (B : Finset (Pt K b)), B.card ≤ 2 → ∀ h ∈ H₀,
    HasGradientWithinAt (fun u => S.e x p.1 B u (x p)) (g p B h) H₀ h
  grad_le : ∀ (p : Pt K b) (B : Finset (Pt K b)), B.card ≤ 2 → ∀ h ∈ H₀, ‖g p B h‖ ≤ ℓ
  grad_lip : ∀ (p : Pt K b) (B : Finset (Pt K b)), B.card ≤ 2 → ∀ h ∈ H₀, ∀ h' ∈ H₀,
    ‖g p B h - g p B h'‖ ≤ ℓ * ‖h - h'‖
  grad_del : ∀ (p j : Pt K b) (B : Finset (Pt K b)), p.1 ≠ j.1 → B.card ≤ 1 → ∀ h ∈ H₀,
    ‖g p B h - g p (insert j B) h‖ ≤ ℓ / √((K : ℝ) * b)
  tune_one : ∀ (k : Fin K) (B : Finset (Pt K b)), B.card ≤ 1 →
    ∑ j ∈ univ.filter (fun j : Pt K b => j.1 ≠ k), ‖S.tune x k B - S.tune x k (insert j B)‖ ^ 2 ≤ lam ^ 2 / ((K : ℝ) * b)
  tune_two : ∀ (k : Fin K) (c : Pt K b → ℝ),
    ∑ q ∈ univ.filter (fun q : Pt K b => q.1 ≠ k), ‖∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k ∧ r ≠ q),
        c r • (S.tune x k ∅ - S.tune x k {q} - S.tune x k {r} + S.tune x k {r, q})‖ ^ 2
      ≤ lam₂ ^ 2 / ((K : ℝ) * b) * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2

namespace SmoothTuning
variable {S : Tuned Z H K b} {x : Pt K b → Z} {H₀ : Set H} {g : Pt K b → Finset (Pt K b) → H → H} {ℓ lam lam₂ : ℝ}

omit [CompleteSpace H] in
theorem card_insert_le_two {j : Pt K b} {B : Finset (Pt K b)} (hB : B.card ≤ 1) : (insert j B).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by omega)

/-- One deletion moves the tuned quantity by at most `λ / √n`. -/
theorem norm_tune_sub_le (T : SmoothTuning S x H₀ g ℓ lam lam₂) (hn : 0 < (K : ℝ) * b) (hl : 0 ≤ lam) (k : Fin K)
    {B : Finset (Pt K b)} (hB : B.card ≤ 1) {j : Pt K b} (hj : j.1 ≠ k) :
    ‖S.tune x k B - S.tune x k (insert j B)‖ ≤ lam / √((K : ℝ) * b) := by
  have hs := Real.sqrt_pos.mpr hn
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [div_pow, Real.sq_sqrt hn.le]
  exact (Finset.single_le_sum (f := fun j : Pt K b => ‖S.tune x k B - S.tune x k (insert j B)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)).trans (T.tune_one k B hB)

theorem entry_le (T : SmoothTuning S x H₀ g ℓ lam lam₂) (hn : 0 < (K : ℝ) * b) (hℓ : 0 ≤ ℓ) (hl : 1 ≤ lam)
    (p j : Pt K b) (B : Finset (Pt K b)) (hpj : p.1 ≠ j.1) (hB : B.card ≤ 1) :
    |S.toCV.loss x p B - S.toCV.loss x p (insert j B)| ≤ 2 * ℓ * lam / √((K : ℝ) * b) := by
  have hs := Real.sqrt_pos.mpr hn
  have h1 := T.entry p j B hpj hB _ (T.mem p.1 B (by omega))
  have h2 := abs_sub_le_of_gradient T.conv (T.grad p (insert j B) (card_insert_le_two hB))
    (T.grad_le p (insert j B) (card_insert_le_two hB)) (T.mem p.1 B (by omega)) (T.mem p.1 (insert j B) (card_insert_le_two hB))
  have h3 := mul_le_mul_of_nonneg_left (T.norm_tune_sub_le hn (zero_le_one.trans hl) p.1 hB (Ne.symm hpj)) hℓ
  have h4 : ℓ / √((K : ℝ) * b) ≤ ℓ * (lam / √((K : ℝ) * b)) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hℓ hl) hs.le
  have e1 : S.toCV.loss x p B - S.toCV.loss x p (insert j B)
      = (S.e x p.1 B (S.tune x p.1 B) (x p) - S.e x p.1 (insert j B) (S.tune x p.1 B) (x p))
        + (S.e x p.1 (insert j B) (S.tune x p.1 B) (x p)
          - S.e x p.1 (insert j B) (S.tune x p.1 (insert j B)) (x p)) := by
    show S.e x p.1 B (S.tune x p.1 B) (x p) - S.e x p.1 (insert j B) (S.tune x p.1 (insert j B)) (x p) = _
    ring
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add h1 (h2.trans h3)).trans ?_)
  calc _ ≤ ℓ * (lam / √((K : ℝ) * b)) + ℓ * (lam / √((K : ℝ) * b)) := add_le_add h4 le_rfl
    _ = _ := by ring

theorem first_le (T : SmoothTuning S x H₀ g ℓ lam lam₂) (hn : 0 < (K : ℝ) * b) (hbn : (b : ℝ) ≤ (K : ℝ) * b)
    (hl : 1 ≤ lam) (k : Fin K) (c : Pt K b → ℝ) :
    ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k),
        c r * (S.toCV.loss x (k, i) ∅ - S.toCV.loss x (k, i) {r})) ^ 2
      ≤ (2 * ℓ * lam) ^ 2 * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2 := by
  set F : Fin b → Pt K b → ℝ := fun i r =>
    S.e x k ∅ (S.tune x k ∅) (x (k, i)) - S.e x k {r} (S.tune x k ∅) (x (k, i)) with hF
  set E : Fin b → Pt K b → ℝ := fun i r =>
    S.e x k {r} (S.tune x k ∅) (x (k, i)) - S.e x k {r} (S.tune x k {r}) (x (k, i)) with hE
  set N := ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * F i r) ^ 2 ≤ ℓ ^ 2 * N :=
    T.first k _ (T.mem k ∅ (by simp)) c
  have h2 : ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * E i r) ^ 2 ≤ ℓ ^ 2 * lam ^ 2 * N := by
    refine (sum_sq_le_of_entry univ (fun _ => univ.filter (fun r : Pt K b => r.1 ≠ k)) _ (fun _ _ => le_rfl) c E
      (fun _ r => ℓ * ‖S.tune x k ∅ - S.tune x k {r}‖) ?_).trans ?_
    · intro i _ r _
      exact abs_sub_le_of_gradient T.conv (T.grad (k, i) {r} (by simp)) (T.grad_le (k, i) {r} (by simp))
        (T.mem k ∅ (by simp)) (T.mem k {r} (by simp))
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [mul_pow]
      rw [← Finset.mul_sum]
      have h3 := T.tune_one k ∅ (by simp)
      simp only [insert_empty_eq] at h3
      calc _ ≤ N * ((b : ℝ) * (ℓ ^ 2 * (lam ^ 2 / ((K : ℝ) * b)))) := by gcongr
        _ = N * ((b : ℝ) / ((K : ℝ) * b)) * (ℓ ^ 2 * lam ^ 2) := by ring
        _ ≤ N * 1 * (ℓ ^ 2 * lam ^ 2) := by gcongr; exact (div_le_one hn).mpr hbn
        _ = _ := by ring
  have h4 : 1 ≤ lam ^ 2 := one_le_pow₀ hl
  calc _ = ∑ i : Fin b, ((∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * F i r)
        + ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * E i r) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        show c r * (S.e x k ∅ (S.tune x k ∅) (x (k, i)) - S.e x k {r} (S.tune x k {r}) (x (k, i))) = _
        simp only [hF, hE]; ring
    _ ≤ ∑ i : Fin b, (2 * (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * F i r) ^ 2
        + 2 * (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * E i r) ^ 2) :=
        Finset.sum_le_sum fun i _ => by
          nlinarith [sq_nonneg ((∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * F i r)
            - ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r * E i r)]
    _ ≤ 2 * (ℓ ^ 2 * N) + 2 * (ℓ ^ 2 * lam ^ 2 * N) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg ℓ) hN0]

end SmoothTuning

end Freeze
