import OneFit.AFinal
import OneFit.FRatio
/-! # Two fits with a look between them

The reading uses the held-out losses of fold `k` and the additional model, and the within-fold part can be estimated from fold `k` alone. So
two fits give the ratio of the two parts of the variance of `K`-fold cross-validation, for every number `K` of folds: first the ordinary
model of fold `k`; then, after a look at its held-out losses, the model of fold `q` without the selected group of points of fold `k`. The
other `K - 2` models are not needed. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset Filter

namespace OneFit
universe u

section Models
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ}

/-- **Only two models are used.** The reading and the sample variance of fold `k` are determined by the model of fold `k` and by the model
of fold `q` that is trained without the selected group. The group is determined by the losses of the first model and by the random
numbers. -/
theorem uses_two_models {A A' : CVNet.CVArray Z K b} {s M : ℝ} {h : ℕ} {k q : Fin K} {x : CVNet.Pt K b → Z} {t : Fin b → ℝ}
    (h1 : A.φ x k ∅ = A'.φ x k ∅)
    (h2 : A.φ x q ((EchoFit.pick (incls A s M h k x) t).map (EchoFit.emb k))
      = A'.φ x q ((EchoFit.pick (incls A s M h k x) t).map (EchoFit.emb k))) :
    Cone A s M h k q x t = Cone A' s M h k q x t ∧ foldVar A k x = foldVar A' k x := by
  have e1 : ∀ i, A.loss x (k, i) ∅ = A'.loss x (k, i) ∅ := fun i => congrFun h1 (x (k, i))
  have e2 : incls A s M h k x = incls A' s M h k x := funext fun i => by unfold incls; rw [e1 i]
  rw [e2] at h2
  refine ⟨?_, by unfold foldVar; simp only [e1]⟩
  have e3 : ∀ i, EchoFit.cross A x q k (EchoFit.pick (incls A' s M h k x) t) i
      = EchoFit.cross A' x q k (EchoFit.pick (incls A' s M h k x) t) i := fun i => congrFun h2 (x (q, i))
  have e4 : ∀ i, back A x q k (EchoFit.pick (incls A' s M h k x) t) i
      = back A' x q k (EchoFit.pick (incls A' s M h k x) t) i := fun i => congrFun h2 (x (k, i))
  unfold Cone
  simp only [e2, reading, e3, e4, e1]

end Models

open BlkF

/-- **Two fits read the ratio of the two parts of the variance of `K`-fold cross-validation**, for every number of folds `K ≥ 2` and every
learner with bounded deletion tables that treats the folds alike (equal contributions of the pairs of folds, equal average variances of
the loss at a new point). The group size may be any `h` with `√n ≤ h ≤ b / 4`. -/
theorem two_fits_read_ratio {K : ℕ} (hK : 2 ≤ K) {s A₀ c₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hc : 0 < c₀) (Cω : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b h : ℕ) (A : CVNet.CVArray Z K b) (ℓ : ℝ), 2 ≤ b →
      EchoFit.DeletionTablesUpTo A P A₀ c₀ Cω ℓ (2 * h) → EchoFit.EqualPairs A P → EqualFolds A P → √((K : ℝ) * b) ≤ h → 4 * h ≤ b →
      ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
        ((CVNet.sampleLaw K b P).prod (dice b)).real {y | t < |Cone A s A₀ h k q y.1 y.2 / foldVar A k y.1 - A.Cn P / A.Dn P|}
          ≤ C * rate K b h ℓ * (1 + 1 / t) := by
  obtain ⟨Cp, hCp0, hCp⟩ := pairMean.{u} hK hs0 hs1 hA Cω
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set CD : ℝ := (EchoFit.cD K A₀ (max Cω 0) + 1) / 2 with hCD
  have hCD0 : 0 ≤ CD := by have := EchoFit.cD_nonneg (K := K) (A₀ := A₀) (le_max_right Cω 0); positivity
  refine ⟨2 * (1 + K) / (c₀ / K) * (Cp + K * CD), by positivity, ?_⟩
  intro Z _ P _ b h A ℓ hb T hE hF hh h4 k q hkq t ht
  have hn1 : 1 ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_pos (show 0 < K by omega) (show 0 < b by omega)
  have hhr : (1 : ℝ) ≤ h := (Real.one_le_sqrt.mpr hn1).trans hh
  have hh1 : 1 ≤ h := by exact_mod_cast hhr
  have T1 : A.DeletionTables P A₀ c₀ (max Cω 0) ℓ := (T.weaken le_rfl (le_max_left Cω 0)).toTables (by omega)
  have H := hCp Z P b h A c₀ ℓ hb T hh h4 k q hkq
  rw [← EchoFit.Cn_eq_pairTarget hK (by omega) A P T.bdd hE hkq] at H
  obtain ⟨f1, f2⟩ := part_facts hK (by omega) T.bdd T.nondeg
  have hℓ := T.one_le
  have g : ℓ ^ 2 / √((K : ℝ) * b) ≤ rate K b h ℓ := by
    have g1 : ℓ ^ 2 / √((K : ℝ) * b) ≤ ℓ ^ 3 * h / ((K : ℝ) * b) := by
      rw [div_le_div_iff₀ (by linarith [Real.one_le_sqrt.mpr hn1]) (by linarith)]
      calc ℓ ^ 2 * ((K : ℝ) * b) = ℓ ^ 2 * (√((K : ℝ) * b) * √((K : ℝ) * b)) := by rw [Real.mul_self_sqrt (by linarith)]
        _ ≤ ℓ ^ 3 * (h * √((K : ℝ) * b)) := mul_le_mul (pow_le_pow_right₀ hℓ (by norm_num))
          (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)) (by positivity) (by positivity)
        _ = ℓ ^ 3 * h * √((K : ℝ) * b) := by ring
    have g2 : 0 ≤ (K : ℝ) * b / (h * √(h : ℝ)) := by positivity
    unfold rate
    linarith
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
  exact add_le_add_right (mul_le_mul_of_nonneg_left g (by positivity)) _

/-- **The rate for two fits with a group of `⌈n^{4/5}⌉` points.** With `Λ = log (e n)` and tables bounded by `κ √Λ` the ratio is missed by
more than `t` with probability at most `C Λ^{3/2} n^{-1/5} (1 + 1/t)`. -/
theorem two_fits_read_ratio_rate {K : ℕ} (hK : 2 ≤ K) {s A₀ c₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hA : 0 < A₀) (hc : 0 < c₀)
    (Cω κ : ℝ) : ∃ (C : ℝ) (b₀ : ℕ), 0 ≤ C ∧
    ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P] (b : ℕ) (A : CVNet.CVArray Z K b), b₀ ≤ b →
      Nonempty (EchoFit.DeletionTablesUpTo A P A₀ c₀ Cω (κ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) b) →
      EchoFit.EqualPairs A P → EqualFolds A P → ∀ k q : Fin K, k ≠ q → ∀ t : ℝ, 0 < t →
        ((CVNet.sampleLaw K b P).prod (dice b)).real
            {y | t < |Cone A s A₀ (size K b) k q y.1 y.2 / foldVar A k y.1 - A.Cn P / A.Dn P|}
          ≤ C * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * (1 + 1 / t) := by
  obtain ⟨C₁, hC0, hC⟩ := two_fits_read_ratio.{u} hK hs0 hs1 hA hc Cω
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp (eventually_size (K := K) (by omega) 4)
  refine ⟨C₁ * 3 * |κ| ^ 3, max b₁ 2, by positivity, ?_⟩
  intro Z _ P _ b A hb ⟨T⟩ hE hF k q hkq t ht
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  have h4 := hb₁ b ((le_max_left _ _).trans hb)
  have hn1 : 1 ≤ (K : ℝ) * b := by exact_mod_cast Nat.mul_pos (show 0 < K by omega) (show 0 < b by omega)
  have hΛ : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := EchoFit.BlkD.one_le_logE (by omega) (by omega)
  obtain ⟨g1, -⟩ := rate_size_le hn1 T.one_le
  refine (hC Z P b (size K b) A _ hb2 (BlindFit.BlkA.fewer T (by omega)) hE hF (sqrt_le_size hn1) h4 k q hkq t ht).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left g1 hC0).trans ?_
  rw [cube_eq (by linarith)]
  have h5 : κ ^ 3 ≤ |κ| ^ 3 := by rw [← abs_pow]; exact le_abs_self _
  have h6 : 0 ≤ C₁ * 3 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) := by positivity
  calc C₁ * (3 * (κ ^ 3 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ)))
      = C₁ * 3 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * κ ^ 3 := by ring
    _ ≤ C₁ * 3 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ (3 / 2 : ℝ) / ((K : ℝ) * b) ^ (1 / 5 : ℝ) * |κ| ^ 3 :=
      mul_le_mul_of_nonneg_left h5 h6
    _ = _ := by ring

end OneFit
