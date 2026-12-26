import OneFit.FExact
/-! # Logistic regression: two fits, `K` fits and `K + 1` fits, every definition written out

The learner is logistic regression with a ridge penalty, fitted exactly. Nothing is assumed about the learner: its stability is proved, and
the only condition that involves the fits is that the expected cross-validated Brier score is below the chance level. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset CVNet
open EchoFit (logisticObjective)

namespace OneFit
namespace BlkF

/-- The two forms of the event that the interval contains its target. -/
theorem bar_iff {m r z v : ℝ} (hm : 0 < m) : |√m * r| ≤ z * √v ↔ |r| ≤ z * √(v / m) := by
  have h : 0 < √m := Real.sqrt_pos.mpr hm
  rw [abs_mul, abs_of_pos h, Real.sqrt_div' _ hm.le, mul_div_assoc', le_div_iff₀ h, mul_comm]

/-- The reading with slope parameter `1 / 2` and losses in `[0, 1]`. -/
theorem Cone_half {Z : Type*} [MeasurableSpace Z] {K b h : ℕ} (A : CVArray Z K b) (hb : 0 < b) (hh : 0 < h) (k q : Fin K)
    (x : Pt K b → Z) (t : Fin b → ℝ) {p : Fin b → ℝ} {D : Finset (Fin b)}
    (hp : ∀ i, p i = h * (2 + A.φ x k ∅ (x (k, i))) / (3 * b)) (hD : D = univ.filter fun i => t i ≤ p i) :
    Cone A (1 / 2) 1 h k q x t = 3 * ((K : ℝ) - 1) * b / h * ((∑ i, A.φ x k ∅ (x (k, i))) / b
      + (∑ i ∈ D, (A.φ x q ({k} ×ˢ D) (x (k, i)) - A.φ x k ∅ (x (k, i))) / p i) / b
      - (∑ j, A.φ x q ({k} ×ˢ D) (x (q, j))) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have a1 : ∀ i, incls A (1 / 2) 1 h k x i = p i := fun i => by
    rw [hp]; unfold incls incl slope base CVArray.loss
    field_simp
    ring
  have a2 : EchoFit.pick (incls A (1 / 2) 1 h k x) t = D := by
    rw [hD]; unfold EchoFit.pick; simp only [a1]
  have a3 : ∀ i, incl (1 / 2) 1 b h (A.φ x k ∅ (x (k, i))) = p i := fun i => a1 i
  have a4 : ((K : ℝ) - 1) / slope (1 / 2) 1 b h = 3 * ((K : ℝ) - 1) * b / h := by
    unfold slope base; field_simp; ring
  have a5 : D.map (EchoFit.emb k) = {k} ×ˢ D := by rw [Finset.singleton_product]; rfl
  have a6 : ∀ j, EchoFit.cross A x q k D j = A.φ x q ({k} ×ˢ D) (x (q, j)) := fun j => by rw [← a5]; rfl
  have a7 : ∀ i, back A x q k D i = A.φ x q ({k} ×ˢ D) (x (k, i)) := fun i => by rw [← a5]; rfl
  have a8 : ∀ i, A.loss x (k, i) ∅ = A.φ x k ∅ (x (k, i)) := fun _ => rfl
  unfold Cone
  simp only [a2]
  unfold reading
  simp only [a3, a4, a6, a7, a8]
  ring

end BlkF

open BlkF

/-- **Logistic regression: the relative error of the usual variance estimate from two fits, and an error bar from `K` fits in total.** For all
numbers of folds `K ≥ 2`, all penalties `lam > 0` and all numbers `C₀, C₁, γ, μ` there are constants `C` and `b₀` such that the following
holds for all folds with at least `b₀` points and all data laws that satisfy the four conditions below. -/
theorem logistic_regression_spelled (K : ℕ) (hK : 2 ≤ K) (C₀ C₁ γ μ lam : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hγ : 0 < γ) (hμ : 0 < μ)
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
    -- **One fit after a look.** `y = (x, u)` consists of the data and of one independent uniform number for each point of fold `k`
    ∀ k q : Fin K, k ≠ q → ∀ (h : ℕ) (ν : Measure ((Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) × (Fin b → ℝ)))
      (p : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) → Fin b → ℝ)
      (D : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) × (Fin b → ℝ) → Finset (Fin b))
      (v : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) × (Fin b → ℝ) → EuclideanSpace ℝ (Fin d))
      (Ch : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) × (Fin b → ℝ) → ℝ)
      (V : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) → Fin K → ℝ),
      h = ⌈n ^ (4 / 5 : ℝ)⌉₊ → (ν = PX.prod (Measure.pi fun _ : Fin b => volume.restrict (Set.Icc (0 : ℝ) 1))) →
      -- the look: the point `i` of fold `k` enters the group `D` with a probability that grows linearly with its held-out score
      (∀ x i, p x i = h * (2 + e x (k, i)) / (3 * b)) → (∀ y, D y = univ.filter fun i => y.2 i ≤ p y.1 i) →
      -- the one fit: the training set of fold `q` without the group `D`
      (∀ y, v y = θ y.1 q ({k} ×ˢ D y)) →
      -- the reading: the score of the new model on fold `q` against its score on the group, weighted by the inverse probabilities and corrected
      -- with the old scores of fold `k`
      (∀ y, Ch y = 3 * ((K : ℝ) - 1) * b / h * ((∑ i, e y.1 (k, i)) / b
        + (∑ i ∈ D y, (S (v y) (y.1 (k, i)) - e y.1 (k, i)) / p y.1 i) / b - (∑ j, S (v y) (y.1 (q, j))) / b)) →
      -- `V x l` is the sample variance of the held-out scores of fold `l`
      (∀ x l, V x l = (∑ i, (e x (l, i) - (∑ j, e x (l, j)) / b) ^ 2) / ((b : ℝ) - 1)) →
      -- **Two fits in total.** `W` is the average variance of the score of a model at a new sample; the usual variance estimate, the average of
      -- the numbers `V x l`, estimates `W`. `T` is the variance of the cross-validation error, scaled by `n`. The relative error `(T - W) / W` of the
      -- usual estimate is read from the model of fold `k` and the model `v y`; no other model is used
      (∀ W T : ℝ, W = (∑ l, ∫ x, ∫ z, (S (θ x l ∅) z - R x l) ^ 2 ∂P ∂PX) / K →
        T = n * ∫ x, ((∑ p, e x p) / n - (∑ l, R x l) / K) ^ 2 ∂PX → ∀ t : ℝ, 0 < t →
          ν.real {y | t < |Ch y / V y.1 k - (T - W) / W|}
            ≤ C * Real.log (Real.exp 1 * n) ^ (3 / 2 : ℝ) / n ^ (1 / 5 : ℝ) * (1 + 1 / t)) ∧
    -- `z` is the quantile of the normal law for the level `1 - α`
    ∀ z α : ℝ, 0 < z → (gaussianReal 0 1).real (Set.Icc (-z) z) = 1 - α →
      -- **`K` fits in total.** The model of fold `q` is trained only once, without the group `D`. The interval is for the average risk of the other
      -- `K - 1` models. It is centred at their average held-out score, and its variance is the average of their sample variances plus
      -- `(K - 2) / (K - 1)` times the reading, divided by the number `(K - 1) b` of scores
      |ν.real {y | |(∑ l ∈ univ.erase q, ∑ i, e y.1 (l, i)) / (((K : ℝ) - 1) * b) - (∑ l ∈ univ.erase q, R y.1 l) / ((K : ℝ) - 1)|
          ≤ z * √(((∑ l ∈ univ.erase q, V y.1 l) / ((K : ℝ) - 1) + ((K : ℝ) - 2) / ((K : ℝ) - 1) * Ch y) / (((K : ℝ) - 1) * b))}
        - (1 - α)| ≤ C * Real.log (Real.exp 1 * n) ^ 2 / n ^ (1 / 10 : ℝ) ∧
      -- **`K` fits and one more.** The interval is for the average risk of the `K` models of the complete run
      |ν.real {y | |(∑ p, e y.1 p) / n - (∑ l, R y.1 l) / K| ≤ z * √(((∑ l, V y.1 l) / K + Ch y) / n)} - (1 - α)|
        ≤ C * Real.log (Real.exp 1 * n) ^ 2 / n ^ (1 / 10 : ℝ) := by
  obtain ⟨B₀, D₀, C, hD₀, hC, H⟩ := exact_ridge_logistic_one_fit_brier hK (s := 1 / 2) (by norm_num) (by norm_num) (κ₀ := 0) le_rfl C₀ C₁ γ μ
    lam 1 hC₀ hC₁ hγ hμ hlam
  obtain ⟨b₁, hb₁⟩ := Filter.eventually_atTop.mp (eventually_size (K := K) (by omega) 4)
  refine ⟨3 * C * D₀ ^ 4, max (max b₁ 2) ⌈B₀ ^ 2⌉₊, ?_⟩
  intro b d n hb hn P _ PX hPX hd hsub hnoise J θ hJ hθ S e R hS he hR hbeat k q hkq h ν p D v Ch V hh hν hp hD hv hCh hV
  have hb2 : 2 ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have h4 : 4 * size K b ≤ b := hb₁ b (((le_max_left _ _).trans (le_max_left _ _)).trans hb)
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  subst hn
  have hB₀ : B₀ ≤ √((K : ℝ) * b) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : B₀ ^ 2 ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hb)
    nlinarith
  have hn1 : 1 ≤ (K : ℝ) * b := by nlinarith
  have hh' : h = size K b := hh
  have hh0 : 0 < h := by
    have h1 := sqrt_le_size hn1
    have h2 : 1 ≤ √((K : ℝ) * b) := Real.one_le_sqrt.mpr hn1
    rw [hh']; exact_mod_cast lt_of_lt_of_le zero_lt_one (h2.trans h1)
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
  have W := H b (size K b) d P (fun _ _ => 1) L θ hb2 hB₀ (sqrt_le_size hn1) h4 hd hsub hN (fun _ _ => ⟨zero_le_one, le_rfl⟩) hfit hφ' hbeat'
  -- the reading
  have hCone : ∀ y : (Fin K × Fin b → EuclideanSpace ℝ (Fin d) × Bool) × (Fin b → ℝ), Cone L (1 / 2) 1 (size K b) k q y.1 y.2 = Ch y :=
    fun y => by
    rw [← hh', Cone_half L (by omega) hh0 k q y.1 y.2 (p := p y.1) (D := D y) (fun i => ?_) (hD y), hCh]
    · have e1 : ∀ i, L.φ y.1 k ∅ (y.1 (k, i)) = e y.1 (k, i) := fun i => hloss y.1 (k, i)
      simp only [e1, hφ, ← hv]
    · rw [hp, ← hloss]; rfl
  have hνeq : (sampleLaw K b P).prod (dice b) = ν := by rw [hν, hPX]; rfl
  have hVD : ∀ x, L.Dhat x = (∑ l, V x l) / K := fun x => by
    unfold CVArray.Dhat; simp only [hloss, hV]
  have hVO : ∀ x, DhatOff L q x = (∑ l ∈ univ.erase q, V x l) / ((K : ℝ) - 1) := fun x => by
    unfold DhatOff; simp only [hloss, hV]
  have hm : 0 < ((K : ℝ) - 1) * b := by nlinarith
  refine ⟨fun W' T hW hT t ht => ?_, fun z α hz hα => ?_⟩
  · have h1 := W.ratio (by omega) (by omega) hC hD₀ hsym hkq ht
    have a1 : L.Dn P = W' := by
      rw [hW, hPX]; unfold CVArray.Dn CVArray.condVar; simp only [hφ, hrisk]; rfl
    have a2 : L.s2 P = T := by
      rw [hT, hPX]; unfold CVArray.s2 CVArray.Rhat CVArray.Rbar; simp only [hloss, hrisk]; rfl
    have a3 : L.Cn P = T - W' := by
      have h2 := (s2_decomp hK (by omega) P L (M := max 1 1) fun x k B ζ => costBrier_abs_le zero_le_one _ _).1
      rw [a1, a2] at h2; linarith
    have a4 : ∀ x, foldVar L k x = V x k := fun x => by unfold foldVar; simp only [hloss, hV]
    rw [hνeq] at h1
    simp only [hCone, a4, a1, a3] at h1
    have hΛ : 1 ≤ Real.log (Real.exp 1 * ((K : ℝ) * b)) := EchoFit.BlkD.one_le_logE (by omega) (by omega)
    refine h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hD₀ (by norm_num)) (by positivity)) (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _))
      (by positivity))
  obtain ⟨W₁, W₂⟩ := W.coverage (by omega) (by omega) hC hD₀ hkq ⟨hz, hα⟩
  have W₁ := W₁ (EchoFit.equalPairs_of_foldSymmetric L P hsym)
  have W₂ := W₂ hsym
  refine ⟨?_, ?_⟩
  · rw [hνeq] at W₂
    simp only [bar_iff hm, hVO, ConeOff, hCone] at W₂
    unfold RhatOff RbarOff at W₂
    simp only [hloss, hrisk] at W₂
    exact W₂
  · rw [hνeq] at W₁
    simp only [bar_iff (by linarith : 0 < (K : ℝ) * b), hVD, hCone] at W₁
    unfold CVArray.Rhat CVArray.Rbar at W₁
    simp only [hloss, hrisk] at W₁
    exact W₁

end OneFit
