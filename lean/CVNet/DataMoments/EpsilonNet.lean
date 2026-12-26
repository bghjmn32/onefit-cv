import CVNet.DataMoments.Readout
import CVNet.DataMoments.StackMeasurable
/-! # Separated sets in balls and exponential moments of the operator norm -/

open MeasureTheory Finset Module
open scoped ENNReal

namespace CVNet

theorem feat_exists_net (d : ℕ) : ∃ N : Finset (EuclideanSpace ℝ (Fin d)), N.card ≤ 5 ^ d ∧
    (∀ c ∈ N, ‖c‖ ≤ 2) ∧ ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 2 → ∃ c ∈ N, ‖v - c‖ < 1 := by
  classical
  let good : Finset (EuclideanSpace ℝ (Fin d)) → Prop := fun s =>
    (∀ c ∈ s, ‖c‖ ≤ 2) ∧ ∀ c ∈ s, ∀ e ∈ s, c ≠ e → 1 ≤ ‖c - e‖
  have hcard : ∀ s, good s → s.card ≤ 5 ^ d := by
    intro s hs
    have := Besicovitch.card_le_of_separated s hs.1 hs.2
    simpa using this
  let p : ℕ → Prop := fun k => ∃ s, good s ∧ s.card = k
  have hp0 : p 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨N, hN, hNc⟩ : p (Nat.findGreatest p (5 ^ d)) := Nat.findGreatest_spec (Nat.zero_le _) hp0
  refine ⟨N, hcard N hN, hN.1, fun v hv => ?_⟩
  by_contra hcon
  push Not at hcon
  have hvN : v ∉ N := by
    intro hmem
    have := hcon v hmem
    simp at this
    linarith
  have hgood : good (insert v N) := by
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hv
      · exact hN.1 c hc
    · intro c hc e he hce
      rcases Finset.mem_insert.1 hc with hc' | hc'
      · rcases Finset.mem_insert.1 he with he' | he'
        · exact absurd (hc'.trans he'.symm) hce
        · rw [hc']
          exact hcon e he'
      · rcases Finset.mem_insert.1 he with he' | he'
        · rw [he', norm_sub_rev]
          exact hcon c hc'
        · exact hN.2 c hc' e he' hce
  have h1 : (insert v N).card = N.card + 1 := Finset.card_insert_of_notMem hvN
  have h2 : N.card + 1 ≤ Nat.findGreatest p (5 ^ d) :=
    Nat.le_findGreatest (h1 ▸ hcard _ hgood) ⟨_, hgood, h1⟩
  omega

/-- Readout of the data matrix itself, `u ↦ ⟨x, u⟩`. -/
noncomputable def feat_dot (d : ℕ) (z : Smp d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ z.1

theorem feat_dot_apply {d : ℕ} (z : Smp d) (u : EuclideanSpace ℝ (Fin d)) : feat_dot d z u = inner ℝ z.1 u := rfl

/-- Operator norm of the data matrix. -/
noncomputable def feat_op {d K b : ℕ} (x : Pt K b → Smp d) : ℝ := stackNorm (feat_dot d) x

theorem feat_op_nonneg {d K b : ℕ} (x : Pt K b → Smp d) : 0 ≤ feat_op x := stackNorm_nonneg _ _

theorem feat_op_measurable {d K b : ℕ} : Measurable fun x : Pt K b → Smp d => feat_op x :=
  feat_measurable_stackNorm _ fun u => by
    simp only [feat_dot_apply]
    exact (feat_meas_inner u).norm

theorem feat_stack_add {d K b : ℕ} (x : Pt K b → Smp d) (u v : EuclideanSpace ℝ (Fin d)) :
    √(∑ s, ‖feat_dot d (x s) (u + v)‖ ^ 2) ≤
      √(∑ s, ‖feat_dot d (x s) u‖ ^ 2) + √(∑ s, ‖feat_dot d (x s) v‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 (fun s => feat_dot d (x s) u) : EuclideanSpace ℝ (Pt K b))
    (WithLp.toLp 2 (fun s => feat_dot d (x s) v))
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  simpa only [map_add, PiLp.add_apply] using h

theorem feat_op_le_net {d K b : ℕ} (N : Finset (EuclideanSpace ℝ (Fin d)))
    (hN : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ 2 → ∃ c ∈ N, ‖v - c‖ < 1) (x : Pt K b → Smp d) :
    ∃ c ∈ N, feat_op x ≤ √(∑ s, ‖feat_dot d (x s) c‖ ^ 2) := by
  classical
  obtain ⟨c₀, hc₀, -⟩ := hN 0 (by simp)
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image N (fun c => √(∑ s, ‖feat_dot d (x s) c‖ ^ 2)) ⟨c₀, hc₀⟩
  refine ⟨c, hc, ?_⟩
  set B := √(∑ s, ‖feat_dot d (x s) c‖ ^ 2) with hB
  have key : feat_op x ≤ (B + feat_op x) / 2 := by
    refine feat_stackNorm_le _ _ fun u hu => ?_
    have h2u : ‖(2 : ℝ) • u‖ ≤ 2 := by
      rw [norm_smul]
      simp
      linarith
    obtain ⟨e, he, hue⟩ := hN _ h2u
    have h1 := feat_stack_add x e ((2 : ℝ) • u - e)
    rw [add_sub_cancel] at h1
    have h3 : √(∑ s, ‖feat_dot d (x s) ((2 : ℝ) • u - e)‖ ^ 2) ≤ feat_op x := by
      refine (stack_le (feat_dot d) x _).trans ?_
      exact mul_le_of_le_one_right (feat_op_nonneg x) hue.le
    have h4 : √(∑ s, ‖feat_dot d (x s) ((2 : ℝ) • u)‖ ^ 2) = 2 * √(∑ s, ‖feat_dot d (x s) u‖ ^ 2) := by
      have : ∑ s, ‖feat_dot d (x s) ((2 : ℝ) • u)‖ ^ 2 = 2 ^ 2 * ∑ s, ‖feat_dot d (x s) u‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_smul, norm_smul, mul_pow]
        simp
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h5 := hmax e he
    rw [h4] at h1
    linarith
  linarith

end CVNet
