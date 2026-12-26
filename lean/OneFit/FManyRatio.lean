import OneFit.FTwo
import OneFit.FManyFinal
/-! # `m + 1` fits in total: the ratio of the two parts of the variance

The model of fold `k` and `m` models of fold `q`, each trained without its own random group of points of fold `k`, give the ratio of the
two parts of the variance of the `K`-fold run. No other model is trained. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset

namespace OneFit

universe u

namespace BlkF

/-- **Only the model of fold `k` and the `m` additional models are used.** If two learners give the same model for fold `k` in the complete run
and the same models for fold `q` after a group of points of fold `k` has been removed, the averages of the readings and the sample
variances of fold `k` are the same. -/
theorem uses_these_models {Z : Type u} [MeasurableSpace Z] {K b m : ℕ} (A A' : CVNet.CVArray Z K b) (s M : ℝ) (h : ℕ) (k q : Fin K)
    (x : CVNet.Pt K b → Z) (t : Fin m → Fin b → ℝ) (hk : A.φ x k ∅ = A'.φ x k ∅)
    (hq : ∀ r, A.φ x q ((EchoFit.pick (incls A s M h k x) (t r)).map (EchoFit.emb k))
      = A'.φ x q ((EchoFit.pick (incls A s M h k x) (t r)).map (EchoFit.emb k))) :
    ConeAvg A s M h (fun _ : Fin m => (k, q)) x t = ConeAvg A' s M h (fun _ : Fin m => (k, q)) x t ∧ foldVar A k x = foldVar A' k x := by
  refine ⟨?_, ?_⟩
  · unfold ConeAvg
    congr 1
    exact Finset.sum_congr rfl fun r _ => (uses_two_models (t := t r) hk (hq r)).1
  · unfold foldVar CVNet.CVArray.loss
    simp only [hk]

end BlkF

open BlkF

/-- **`m + 1` fits read the ratio of the two parts of the variance**, for every number of folds `K ≥ 2` and every learner with bounded
deletion tables that treats the folds alike. The error probability is `C ρ (1 + 1/t)` with
`ρ = n h^{-3/2} m^{-1/2} + ℓ √n / h + ℓ³ h / n`; the group size may be any `h` with `√n ≤ h ≤ b / 4`. -/
theorem many_fits_read_ratio {K : ℕ} (hK : 2 ≤ K) {s A₀ c₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hc : 0 < c₀) (Cω : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b) (ℓ : ℝ), 2 ≤ b →
      EchoFit.DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → EchoFit.EqualPairs A P → EqualFolds A P → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      ∀ k q : Fin K, k ≠ q → ∀ m : ℕ, 0 < m → ∀ t : ℝ, 0 < t →
        ((CVNet.sampleLaw K b P).prod (diceRounds (Fin m) b)).real
            {y | t < |ConeAvg A s A₀ h (fun _ : Fin m => (k, q)) y.1 y.2 / foldVar A k y.1 - A.Cn P / A.Dn P|}
          ≤ C * rateRounds K b h m ℓ * (1 + 1 / t) := by
  obtain ⟨Cp, hCp0, hCp⟩ := many_readings.{u} hK hs0 hs1 hA Cω
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set CD : ℝ := (EchoFit.cD K A₀ (max Cω 0) + 1) / 2 with hCD
  have hCD0 : 0 ≤ CD := by have := EchoFit.cD_nonneg (K := K) (A₀ := A₀) (le_max_right Cω 0); positivity
  refine ⟨2 * (1 + K) / (c₀ / K) * (Cp + K * CD), by positivity, ?_⟩
  intro Z _ P _ b h A ℓ hb T hE hF hh h4 k q hkq m hm t ht
  have S : BlkA.Sizes K b h ℓ := ⟨hK, hb, hh, h4, T.one_le⟩
  have hh1 : 1 ≤ h := S.h_pos'
  have T1 : A.DeletionTables P A₀ c₀ (max Cω 0) ℓ := (T.weaken le_rfl (le_max_left Cω 0)).toTables (by omega)
  have H := hCp Z P b h A c₀ ℓ hb T hh h4 k q hkq m hm
  rw [← EchoFit.Cn_eq_pairTarget hK (by omega) A P T.bdd hE hkq] at H
  obtain ⟨f1, f2⟩ := part_facts hK (by omega) T.bdd T.nondeg
  have eD : ∫ y, A.condVar P y k ∅ ∂CVNet.sampleLaw K b P = A.Dn P := by
    unfold CVNet.CVArray.Dn
    rw [Finset.sum_congr rfl fun l _ => hF l k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨o1, o2⟩ := integral_abs_foldVar_sub T1 hK hb (le_max_right _ _) k
  rw [eD] at o2
  refine (ratio_markov (by positivity) hK0.le f1 f2 H o1 o2 ht).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_mul, ← mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (k5 S) (by positivity)) _

end OneFit
