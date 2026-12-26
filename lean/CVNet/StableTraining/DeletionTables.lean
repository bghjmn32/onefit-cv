import CVNet.StableTraining.FoldRuns
import CVNet.StableTraining.GroupedPairs
import CVNet.StableTraining.HeldOutSecond
import CVNet.AnyLearner.Interface
/-! # Stable training gives the deletion inequalities

For gradient descent without momentum whose linearised runs have a bounded accumulated
amplification `Λ`, the three inequalities asked for by `CVArray.DeletionTables` hold on every data
set that satisfies `GDSpec.StableAt`, with `ℓ = C Λ¹¹ τ⁶`. The constant depends only on the
derivative bound `A` and on the data-matrix constant `ϱ`. The number of training steps is
arbitrary and does not enter. -/

open Finset

namespace CVNet

namespace StableTraining
variable {Z Θ E : Type*} [MeasurableSpace Z]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K b : ℕ}

theorem sum_fold (k : Fin K) (f : Pt K b → ℝ) :
    ∑ p ∈ univ.filter (fun p : Pt K b => p.1 = k), f p = ∑ i : Fin b, f (k, i) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [hk']) (fun h => absurd (Finset.mem_univ k) h)]
  simp

theorem filter_ne_fold (k : Fin K) : (univ.filter fun r : Pt K b => r.1 ≠ k) = GDSpec.trainPts k ∅ := by
  ext r; simp [GDSpec.trainPts]

theorem filter_ne_fold_ne (k : Fin K) (q : Pt K b) :
    (univ.filter fun r : Pt K b => r.1 ≠ k ∧ r ≠ q) = GDSpec.trainPts k ∅ \ {q} := by
  ext r; simp [GDSpec.trainPts]

/-- the three inequalities with explicit constants, `H = 1 + |A| + A² + |ϱ|` -/
theorem deletion_tables_explicit {S : GDSpec Z Θ E K b} {A ϱ Λ τ : ℝ} {T : ℕ} {x : Pt K b → Z}
    (hK : 2 ≤ K) (hb : 1 ≤ b) (hS : S.PlainGD A) (hΛ : 1 ≤ Λ) (hτ : 1 ≤ τ)
    (hsm : 40800 * hbd A ϱ ^ 16 * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b))
    (hx : ∀ k, S.StableAt T ϱ Λ τ x k) :
    (∀ (p j : Pt K b) (B : Finset (Pt K b)), p.1 ≠ j.1 → B.card ≤ 1 →
      |(S.toCV T).loss x p B - (S.toCV T).loss x p (insert j B)|
        ≤ 3 * hbd A ϱ ^ 3 * Λ * τ / √((K : ℝ) * b)) ∧
    (∀ (k : Fin K) (c : Pt K b → ℝ),
      ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k),
          c r * ((S.toCV T).loss x (k, i) ∅ - (S.toCV T).loss x (k, i) {r})) ^ 2
        ≤ (5000 * hbd A ϱ ^ 18 * Λ ^ 7 * τ ^ 4) ^ 2
          * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2) ∧
    (∀ (k : Fin K) (c : Pt K b → ℝ),
      ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Pt K b => q.1 ≠ k),
          (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k ∧ r ≠ q),
            c r * (S.toCV T).del2 x (k, i) q r) ^ 2
        ≤ (30000000 * hbd A ϱ ^ 30 * Λ ^ 11 * τ ^ 6) ^ 2
          * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2) := by
  have hH := one_le_hbd A ϱ
  refine ⟨fun p j B hpj hB => ?_, fun k c => ?_, fun k c => ?_⟩
  · obtain ⟨w, C⟩ := foldRuns_ctl hS x p.1 hK hb hΛ hτ hsm (hx p.1)
    have Q := foldRuns_heldOut hS x p.1 hK hb (hx p.1)
    by_cases hjB : j ∈ B
    · rw [Finset.insert_eq_of_mem hjB, sub_self, abs_zero]
      positivity
    · have hj : j ∈ (foldRuns hS x p.1).J \ B := by
        show j ∈ GDSpec.trainPts p.1 ∅ \ B
        rw [← trainPts_eq_sdiff]
        simp [GDSpec.trainPts, Ne.symm hpj, hjB]
      exact C.eval_entry Q hB (i := p) (by simp) hj
  · obtain ⟨w, C⟩ := foldRuns_ctl hS x k hK hb hΛ hτ hsm (hx k)
    have Q := foldRuns_heldOut hS x k hK hb (hx k)
    have h1 := C.eval_first Q c
    rw [sum_fold] at h1
    rw [filter_ne_fold]
    exact h1
  · obtain ⟨w, C⟩ := foldRuns_ctl hS x k hK hb hΛ hτ hsm (hx k)
    have Q := foldRuns_heldOut hS x k hK hb (hx k)
    have h1 := C.eval_second Q c (C.grouped_pairs c le_rfl)
    rw [sum_fold] at h1
    simp only [filter_ne_fold, filter_ne_fold_ne]
    exact h1

end StableTraining

open StableTraining

universe u v w

/-- Stable training gives the three deletion inequalities, with a constant that depends only on
the derivative bound `A` and the data-matrix bound `ϱ`: not on the number of steps `T`, the sample
size, the dimensions, the step sizes, the weight decay or the initial value. -/
theorem deletion_tables_of_stable (A ϱ : ℝ) : ∃ C₀ C : ℝ, 1 ≤ C₀ ∧ 1 ≤ C ∧
    ∀ (Z : Type u) (Θ : Type v) (E : Type w) [MeasurableSpace Z]
      [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
      [MeasurableSpace Θ] [BorelSpace Θ]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (K b : ℕ) (S : GDSpec Z Θ E K b) (T : ℕ) (Λ τ : ℝ)
      (x : Pt K b → Z), 2 ≤ K → 1 ≤ b → S.PlainGD A → 1 ≤ Λ → 1 ≤ τ →
      C₀ * Λ ^ 6 * τ ^ 2 ≤ √((K : ℝ) * b) → (∀ k, S.StableAt T ϱ Λ τ x k) →
      -- one deletion moves each held-out loss by at most `ℓ / √n`
      (∀ (p j : Pt K b) (B : Finset (Pt K b)), p.1 ≠ j.1 → B.card ≤ 1 →
        |(S.toCV T).loss x p B - (S.toCV T).loss x p (insert j B)|
          ≤ C * Λ ^ 11 * τ ^ 6 / √((K : ℝ) * b)) ∧
      -- the table of first-order deletion differences has operator norm at most `ℓ`
      (∀ (k : Fin K) (c : Pt K b → ℝ),
        ∑ i : Fin b, (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k),
            c r * ((S.toCV T).loss x (k, i) ∅ - (S.toCV T).loss x (k, i) {r})) ^ 2
          ≤ (C * Λ ^ 11 * τ ^ 6) ^ 2 * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2) ∧
      -- so has the table of second-order deletion differences
      (∀ (k : Fin K) (c : Pt K b → ℝ),
        ∑ i : Fin b, ∑ q ∈ univ.filter (fun q : Pt K b => q.1 ≠ k),
            (∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k ∧ r ≠ q),
              c r * (S.toCV T).del2 x (k, i) q r) ^ 2
          ≤ (C * Λ ^ 11 * τ ^ 6) ^ 2 * ∑ r ∈ univ.filter (fun r : Pt K b => r.1 ≠ k), c r ^ 2) := by
  have hH := one_le_hbd A ϱ
  refine ⟨40800 * hbd A ϱ ^ 16, 30000000 * hbd A ϱ ^ 30, ?_, ?_, ?_⟩
  · nlinarith [one_le_pow₀ hH (n := 16)]
  · nlinarith [one_le_pow₀ hH (n := 30)]
  intro Z Θ E _ _ _ _ _ _ _ _ _ _ _ K b S T Λ τ x hK hb hS hΛ hτ hsm hx
  obtain ⟨h1, h2, h3⟩ := deletion_tables_explicit hK hb hS hΛ hτ hsm hx
  have hH0 : 0 < hbd A ϱ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hτ0 : 0 < τ := by linarith
  refine ⟨fun p j B hpj hB => (h1 p j B hpj hB).trans ?_, fun k c => (h2 k c).trans ?_, h3⟩
  · refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have := mono_le hH hΛ hτ (c := 3) (c' := 30000000) (by norm_num) (by norm_num)
      (show 3 ≤ 30 by norm_num) (show 1 ≤ 11 by norm_num) (show 1 ≤ 6 by norm_num)
    simpa only [pow_one] using this
  · refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mono_le hH hΛ hτ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CVNet
