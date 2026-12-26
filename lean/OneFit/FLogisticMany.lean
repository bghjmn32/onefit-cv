import OneFit.FLogisticSpell
/-! # Logistic regression: `m + 1` fits, and the `K`-fold run and `m` more fits, every definition written out

The same setting as in the previous file. After the complete `K`-fold run, one pair of folds is read `m` times, each time with one more fit
and its own random numbers, and the readings are averaged. With groups of about `n^{3/4}` points and at least `n^{1/4}` fits the error of the
coverage is of the order `n^{-1/8}` up to logarithms, and the relative error of the usual variance estimate is read with an error of the order
`n^{-1/4}` from `m + 1` fits in total. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset CVNet
open EchoFit (logisticObjective)

namespace OneFit
namespace BlkF

/-- Groups of at most `2 n^{3/4}` points are small compared with a fold when the fold has at least `4096 K³` points. -/
theorem four_mul_le_of_quarter {K b h : ℕ} (hK : 1 ≤ K) (hb : 4096 * K ^ 3 ≤ b) (h2 : (h : ℝ) ≤ 2 * ((K : ℝ) * b) ^ (3 / 4 : ℝ)) :
    4 * h ≤ b := by
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb0 : 4096 * (K : ℝ) ^ 3 ≤ b := by exact_mod_cast hb
  have hbp : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb0
  have hn : (0 : ℝ) ≤ (K : ℝ) * b := by positivity
  have e1 : ((K : ℝ) * b) ^ (3 / 4 : ℝ) = (((K : ℝ) * b) ^ (1 / 4 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
  have e2 : (K : ℝ) * b = (((K : ℝ) * b) ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
  have h0 : 0 ≤ ((K : ℝ) * b) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hn _
  rw [e1] at h2
  generalize ((K : ℝ) * b) ^ (1 / 4 : ℝ) = r at h2 e2 h0
  have h3 : 8 * (K : ℝ) ≤ r := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) h0 ?_
    rw [← e2]
    calc (8 * (K : ℝ)) ^ 4 = K * (4096 * (K : ℝ) ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb0 (by linarith)
  have h4 : (K : ℝ) * (4 * h) ≤ K * b := by
    calc (K : ℝ) * (4 * h) ≤ K * (4 * (2 * r ^ 3)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 8 * K * r ^ 3 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = K * b := by rw [e2]; ring
  exact_mod_cast le_of_mul_le_mul_left h4 (by linarith)

end BlkF

open BlkF

/-- **Logistic regression: `m` more fits after the `K`-fold run.** For all numbers of folds `K ≥ 2`, all penalties `lam > 0` and all numbers
`C₀, C₁, γ, μ` there are constants `C` and `b₀` such that the following holds for all folds with at least `b₀` points, all data laws that
satisfy the four conditions below, all group sizes `h` between `n^{3/4}` and `2 n^{3/4}` and all `m ≥ n^{1/4}`. -/
theorem logistic_regression_many_spelled (K : ℕ) (hK : 2 ≤ K) (C₀ C₁ γ μ lam : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hγ : 0 < γ) (hμ : 0 < μ)
    (hlam : 0 < lam) : ∃ (C : ℝ) (b₀ : ℕ), ∀ (b d : ℕ) (n : ℝ), b₀ ≤ b → n = (K : ℝ) * b →
    -- **Data.** `K` folds of `b` independent samples `(ξ, y)` with law `P`: a vector `ξ` of `d` features and a label `y`. The law `PX` of the
    -- sample is the product law
    ∀ (P : Measure (EuclideanSpace ℝ (Fin d) × Bool)) [IsProbabilityMeasure P]
      (PX : Measure (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool)), (PX = Measure.pi fun _ => P) →
    -- Condition 1: the number of features is at most `C₀ √n`
    (d : ℝ) ≤ C₀ * √n →
    -- Condition 2: the features are sub-Gaussian in every direction, `E exp(⟨ξ, u⟩² / C₁²) ≤ 2`
    (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 → ∫⁻ z, ENNReal.ofReal (Real.exp ((inner ℝ z.1 u) ^ 2 / C₁ ^ 2)) ∂P ≤ 2) →
    -- Condition 3: the labels are noisy. `π ξ` is the conditional probability of the label `true`, and `π (1 - π) ≥ γ`
    (∃ π : EuclideanSpace ℝ (Fin d) → ℝ, Measurable π ∧ (∀ ξ, 0 ≤ π ξ) ∧ (∀ ξ, π ξ ≤ 1) ∧
      (∀ g : EuclideanSpace ℝ (Fin d) → ℝ, (Measurable g ∧ ∃ M, ∀ ξ, |g ξ| ≤ M) →
        ∫ z, g z.1 * (if z.2 then 1 else 0) ∂P = ∫ z, g z.1 * π z.1 ∂P) ∧ ∀ᵐ z ∂P, γ ≤ π z.1 * (1 - π z.1)) →
    -- **Training.** `J x k B` is the penalised logistic loss on the data outside fold `k` without the points `B`, and `θ x k B` is its minimiser
    ∀ (J : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) → Fin K → Finset (Fin K × Fin b) → EuclideanSpace ℝ (Fin d) → ℝ)
      (θ : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) → Fin K → Finset (Fin K × Fin b) → EuclideanSpace ℝ (Fin d)),
      (∀ x k B v, J x k B v = (∑ p ∈ univ.filter (fun p : Fin K × Fin b => p.1 ≠ k ∧ p ∉ B),
        (Real.log (1 + Real.exp (inner ℝ (x p).1 v)) - (if (x p).2 then 1 else 0) * inner ℝ (x p).1 v)) / (((K : ℝ) - 1) * b)
          + lam / 2 * ‖v‖ ^ 2) →
      (∀ x k B v, J x k B (θ x k B) ≤ J x k B v) →
    -- **Evaluation.** `S v z` is the Brier score of the parameter `v` at the sample `z`: the squared difference of the predicted probability and
    -- the label. `e x p` is the held-out score of the point `p`, and `R x k` is the risk of the model of fold `k` at a new sample
    ∀ (S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × Bool → ℝ)
      (e : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) → Fin K × Fin b → ℝ)
      (R : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) → Fin K → ℝ),
      (∀ v z, S v z = ((1 + Real.exp (-inner ℝ z.1 v))⁻¹ - (if z.2 then 1 else 0)) ^ 2) →
      (∀ x p, e x p = S (θ x p.1 ∅) (x p)) → (∀ x k, R x k = ∫ z, S (θ x k ∅) z ∂P) →
    -- Condition 4: the expected cross-validated score is below the chance level `1 / 4` by at least `μ`
    ∫ x, (∑ p, e x p) / n ∂PX ≤ 1 / 4 - μ →
    -- **`m` fits after a look.** `y = (x, u)` consists of the data and of `m` rows of independent uniform numbers, one number for each point of
    -- fold `k`
    ∀ k q : Fin K, k ≠ q → ∀ (h m : ℕ), n ^ (3 / 4 : ℝ) ≤ h → (h : ℝ) ≤ 2 * n ^ (3 / 4 : ℝ) → n ^ (1 / 4 : ℝ) ≤ m →
      ∀ (ν : Measure ((Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) × (Fin m → Fin b → ℝ)))
      (p : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) → Fin b → ℝ)
      (D : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) × (Fin m → Fin b → ℝ) → Fin m → Finset (Fin b))
      (v : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) × (Fin m → Fin b → ℝ) → Fin m → EuclideanSpace ℝ (Fin d))
      (Ch : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) × (Fin m → Fin b → ℝ) → Fin m → ℝ)
      (V : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) → Fin K → ℝ),
      (ν = PX.prod (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the look: in round `r` the point `i` of fold `k` enters the group `D y r` with a probability that grows linearly with its held-out score
      (∀ x i, p x i = h * (2 + e x (k, i)) / (3 * b)) → (∀ y r, D y r = univ.filter fun i => y.2 r i ≤ p y.1 i) →
      -- the fit of round `r`: the training set of fold `q` without the group `D y r`
      (∀ y r, v y r = θ y.1 q ({k} ×ˢ D y r)) →
      -- the reading of round `r`: the score of the new model on fold `q` against its score on the group, weighted by the inverse probabilities and
      -- corrected with the old scores of fold `k`
      (∀ y r, Ch y r = 3 * ((K : ℝ) - 1) * b / h * ((∑ i, e y.1 (k, i)) / b
        + (∑ i ∈ D y r, (S (v y r) (y.1 (k, i)) - e y.1 (k, i)) / p y.1 i) / b - (∑ j, S (v y r) (y.1 (q, j))) / b)) →
      -- `V x l` is the sample variance of the held-out scores of fold `l`
      (∀ x l, V x l = (∑ i, (e x (l, i) - (∑ j, e x (l, j)) / b) ^ 2) / ((b : ℝ) - 1)) →
      -- **`m + 1` fits in total.** `W` is the average variance of the score of a model at a new sample; the usual variance estimate, the average of
      -- the numbers `V x l`, estimates `W`. `T` is the variance of the cross-validation error, scaled by `n`. The relative error `(T - W) / W` of the
      -- usual estimate is read from the model of fold `k` and the `m` models `v y r`; no other model is used
      (∀ W T : ℝ, W = (∑ l, ∫ x, ∫ z, (S (θ x l ∅) z - R x l) ^ 2 ∂P ∂PX) / K →
        T = n * ∫ x, ((∑ p, e x p) / n - (∑ l, R x l) / K) ^ 2 ∂PX → ∀ t : ℝ, 0 < t →
          ν.real {y | t < |(∑ r, Ch y r) / m / V y.1 k - (T - W) / W|}
            ≤ C * Real.log (Real.exp 1 * n) ^ (3 / 2 : ℝ) / n ^ (1 / 4 : ℝ) * (1 + 1 / t)) ∧
    -- **`K` fits and `m` more.** `z` is the quantile of the normal law for the level `1 - α`
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      -- the interval for the average risk of the `K` models of the complete run; its variance is the average of the sample variances plus the average of
      -- the `m` readings
      |ν.real {y | |(∑ p, e y.1 p) / n - (∑ l, R y.1 l) / K| ≤ z * √(((∑ l, V y.1 l) / K + (∑ r, Ch y r) / m) / n)} - (1 - α)|
        ≤ C * Real.log (Real.exp 1 * n) ^ 2 / n ^ (1 / 8 : ℝ) := by
  obtain ⟨B₀, D₀, C, hD₀, hC, H⟩ := exact_ridge_logistic_one_fit_brier hK (s := 1 / 2) (by norm_num) (by norm_num) (κ₀ := 0) le_rfl C₀ C₁ γ μ
    lam 1 hC₀ hC₁ hγ hμ hlam
  refine ⟨4 * C * D₀ ^ 4, max (4096 * K ^ 3) ⌈B₀ ^ 2⌉₊, ?_⟩
  intro b d n hb hn P _ PX hPX hd hsub hnoise J θ hJ hθ S e R hS he hR hbeat k q hkq h m hh1 hh2 hm1 ν p D v Ch V hν hp hD hv hCh hV
  have hb3 : 4096 * K ^ 3 ≤ b := (le_max_left _ _).trans hb
  have hb2 : 2 ≤ b := by
    have h1 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  subst hn
  have h4 : 4 * h ≤ b := four_mul_le_of_quarter (by omega) hb3 hh2
  have hB₀ : B₀ ≤ √((K : ℝ) * b) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : B₀ ^ 2 ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hb)
    nlinarith
  have hn1 : 1 ≤ (K : ℝ) * b := by nlinarith
  have hlo : √((K : ℝ) * b) ≤ h := by
    refine le_trans ?_ hh1
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hh0 : 0 < h := by
    have h2 : 1 ≤ √((K : ℝ) * b) := Real.one_le_sqrt.mpr hn1
    exact_mod_cast lt_of_lt_of_le zero_lt_one (h2.trans hlo)
  have hm0 : 0 < m := by exact_mod_cast lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hm1
  -- the learner
  have hw : ∀ (_ : Fin K) (_ : Pt K b), (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have hobj : ∀ x k B v, logisticObjective (fun _ _ => 1) lam x k B v = J x k B v := fun x k B v => by
    rw [hJ, div_eq_inv_mul]
    unfold logisticObjective logis lab GDSpec.trainPts
    simp only [one_mul]
  have hfit : ∀ x k B v, logisticObjective (fun _ _ => 1) lam x k B (θ x k B) ≤ logisticObjective (fun _ _ => 1) lam x k B v :=
    fun x k B v => by rw [hobj, hobj]; exact hθ x k B v
  set L := logisticLearner 1 hlam hw θ hfit with hLdef
  have hφ : ∀ x k B z, L.φ x k B z = S (θ x k B) z := fun x k B z => by
    rw [hS]
    show costBrier 1 z.2 (inner ℝ z.1 (θ x k B)) = _
    rw [costBrier_one]; rfl
  have hφ' : ∀ x k B z, L.φ x k B z = brier z.2 (inner ℝ z.1 (θ x k B)) := fun x k B z => by
    show costBrier 1 z.2 (inner ℝ z.1 (θ x k B)) = _
    rw [costBrier_one]
  have hloss : ∀ x p, L.loss x p ∅ = e x p := fun x p => by rw [he, ← hφ]; rfl
  have hrisk : ∀ x k, L.risk P x k ∅ = R x k := fun x k => by
    rw [hR]; unfold CVArray.risk; simp only [hφ]
  have hsym : EchoFit.FoldSymmetric L := exact_logistic_foldSymmetric (w := fun _ _ => 1) zero_le_one hlam (fun _ _ => rfl) hfit
    fun x k B ζ => rfl
  -- the conditions
  have hN : NoisyLabel γ P := by
    obtain ⟨π, h1, h2, h3, h5, h6⟩ := hnoise
    exact ⟨π, ⟨h1, h2, h3, fun g hg => h5 g hg⟩, h6⟩
  have hbeat' : ∫ x, L.Rhat x ∂sampleLaw K b P ≤ 1 / 4 - μ := by
    unfold CVArray.Rhat
    simp only [hloss]
    rw [hPX] at hbeat
    exact hbeat
  have W := H b h d P (fun _ _ => 1) L θ hb2 hB₀ hlo h4 hd hsub hN (fun _ _ => ⟨zero_le_one, le_rfl⟩) hfit hφ' hbeat'
  -- the readings
  have hCone : ∀ (y : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) × (Fin m → Fin b → ℝ)) (r : Fin m),
      Cone L (1 / 2) 1 h k q y.1 (y.2 r) = Ch y r := fun y r => by
    rw [Cone_half L (by omega) hh0 k q y.1 (y.2 r) (p := p y.1) (D := D y r) (fun i => ?_) (hD y r), hCh]
    · have e1 : ∀ i, L.φ y.1 k ∅ (y.1 (k, i)) = e y.1 (k, i) := fun i => hloss y.1 (k, i)
      simp only [e1, hφ, ← hv]
    · rw [hp, ← hloss]; rfl
  have hAvg : ∀ y : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) × (Fin m → Fin b → ℝ),
      ConeAvg L (1 / 2) 1 h (fun _ : Fin m => (k, q)) y.1 y.2 = (∑ r, Ch y r) / m := fun y => by
    unfold ConeAvg
    simp only [hCone, Fintype.card_fin]
  have hνeq : (sampleLaw K b P).prod (diceRounds (Fin m) b) = ν := by rw [hν, hPX]; rfl
  have hVD : ∀ x, L.Dhat x = (∑ l, V x l) / K := fun x => by
    unfold CVArray.Dhat; simp only [hloss, hV]
  have hΛ : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := EchoFit.BlkD.one_le_logE (by omega) (by omega)
  have hℓ : 1 ≤ D₀ * √(Real.log (Real.exp 1 * ((K : ℝ) * b))) := one_le_mul_of_one_le_of_one_le hD₀ (Real.one_le_sqrt.mpr hΛ)
  refine ⟨fun W' T hW hT t ht => ?_, fun z α hz hα => ?_⟩
  · have h1 := W.ratio_many hsym (by omega) (by omega) hC hℓ hm0 hh1 hh2 hm1 hkq ht
    have a1 : L.Dn P = W' := by
      rw [hW, hPX]; unfold CVArray.Dn CVArray.condVar; simp only [hφ, hrisk]; rfl
    have a2 : L.s2 P = T := by
      rw [hT, hPX]; unfold CVArray.s2 CVArray.Rhat CVArray.Rbar; simp only [hloss, hrisk]; rfl
    have a3 : L.Cn P = T - W' := by
      have h2 := (s2_decomp hK (by omega) P L (M := max 1 1) fun x k B ζ => costBrier_abs_le zero_le_one _ _).1
      rw [a1, a2] at h2; linarith
    have a4 : ∀ x, foldVar L k x = V x k := fun x => by unfold foldVar; simp only [hloss, hV]
    rw [hνeq] at h1
    simp only [hAvg, a4, a1, a3] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)) (by positivity))
    rw [cube_eq (by linarith), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD₀ (by norm_num)) (by positivity))
      (Real.rpow_nonneg (by linarith) _)
  have W₁ := W.coverage_many (EchoFit.equalPairs_of_foldSymmetric L P hsym) (by omega) (by omega) hC hℓ hm0 hh1 hh2 hm1 hkq ⟨hz, hα⟩
  rw [hνeq] at W₁
  simp only [bar_iff (by linarith : 0 < (K : ℝ) * b), hVD, hAvg] at W₁
  unfold CVArray.Rhat CVArray.Rbar at W₁
  simp only [hloss, hrisk] at W₁
  have e4 : (D₀ * √(Real.log (Real.exp 1 * ((K : ℝ) * b)))) ^ 4 = D₀ ^ 4 * Real.log (Real.exp 1 * ((K : ℝ) * b)) ^ 2 := by
    rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul √_, Real.sq_sqrt (by linarith)]
  refine W₁.trans (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _))
  rw [e4, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)
  linarith

end OneFit
