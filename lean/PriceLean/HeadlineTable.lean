import PriceLean.TableVariance
import PriceLean.SameTable
/-! # Headline: what the loss table alone says about the variance of cross-validation

The statements use nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace PriceOfTable

attribute [local irreducible] Reciprocity.gl

section Spell
variable {Z : Type} [MeasurableSpace Z] {K b : ℕ}

/-- The numbers whose greatest one is `μ_{K,b}`. -/
lemma eq_mu (hK : 2 ≤ K) (hb : 1 ≤ b) {μ : ℝ}
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ) : μ = mu K b :=
  hμ.unique (mu_isGreatest hK hb)

lemma sum_ne_eq (f : Pt K b → Pt K b → ℝ) :
    ∑ p, ∑ q with q.1 ≠ p.1, f p q = ∑ p : Pt K b, ∑ q : Pt K b, if p.1 = q.1 then 0 else f p q :=
  Finset.sum_congr rfl fun p _ => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p.1 = q.1
    · rw [ite_eq_left h, ite_eq_right fun h' => h' h.symm]
    · rw [ite_eq_right h, ite_eq_left fun h' => h h'.symm]

end Spell

/-- **Without another fit a variance estimate has to be widened by `1 + μ`.** `K ≥ 2` folds of `b ≥ 1` rows. `μ` is the greatest of the
numbers `k C((K-2)b, k-1) / C((K-1)b-1, k-1)`, `1 ≤ k ≤ (K-1)b`; for large folds it tends to `(K-1)((K-2)/(K-1))^{K-2}`. For all `η, M > 0`
there are a space of rows and a learner, symmetric in its training rows, such that for every `D₀ > 0` there are two laws `P₀` and `P₁` of a
row with the following properties. `e x p` is the loss at the row `p` of the model that is trained without the fold of `p`, `risk P x k` the
risk of the model of fold `k`, `J` the loss minus this risk, `D` the mean of `J²` and `C` the sum of the covariances of `J` over pairs of rows in
different folds, divided by `K b`. All of these are square integrable (integrable for the risks); `D = D₀` for both laws; `C = 0` for `P₀`, so
that the true variance `K b E(Rhat - Rbar)²` is `D₀` there; the laws of the two loss tables differ by at most `η` in total variation. Let `V` be
any variance estimate that reads the loss table and an independent random number and has values in `[0, M D₀]`. If `V` is not too small in the
mean for `P₁`, then its mean for `P₀` is at least `(1 + μ - η) D₀`. In the library: `table_mean_floor`. -/
theorem table_estimate_must_widen (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (η M : ℝ) (hη : 0 < η) (hM : 0 < M) (μ : ℝ)
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (loss : Multiset Z → Z → ℝ),
    ∀ (e : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (risk : Measure Z → (Fin K × Fin b → Z) → Fin K → ℝ)
      (J : Measure Z → (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (Rhat : (Fin K × Fin b → Z) → ℝ)
      (Rbar : Measure Z → (Fin K × Fin b → Z) → ℝ) (D C : Measure Z → ℝ),
      (∀ x p, e x p = loss ((univ.filter fun q => q.1 ≠ p.1).val.map x) (x p)) →
      (∀ P x k, risk P x k = ∫ z, loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z ∂P) →
      (∀ P x p, J P x p = e x p - risk P x p.1) →
      (∀ x, Rhat x = (∑ p, e x p) / (K * b)) → (∀ P x, Rbar P x = (∑ k, risk P x k) / K) →
      (∀ P, D P = (∑ p, ∫ x, J P x p ^ 2 ∂Measure.pi fun _ => P) / (K * b)) →
      (∀ P, C P = (∑ p, ∑ q with q.1 ≠ p.1, ∫ x, J P x p * J P x q ∂Measure.pi fun _ => P) / (K * b)) →
    Measurable e ∧ ∀ D₀ : ℝ, 0 < D₀ → ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      (∀ P, P = P₀ ∨ P = P₁ →
        (∀ x k, Integrable (fun z => loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z) P) ∧
        (∀ p, MemLp (fun x => e x p) 2 (Measure.pi fun _ => P)) ∧ (∀ p, MemLp (fun x => J P x p) 2 (Measure.pi fun _ => P)) ∧
        (∀ k, Integrable (fun x => risk P x k) (Measure.pi fun _ => P)) ∧ Measurable (Rbar P) ∧ D P = D₀) ∧
      C P₀ = 0 ∧ K * b * ∫ x, (Rhat x - Rbar P₀ x) ^ 2 ∂(Measure.pi fun _ => P₀) = D₀ ∧
      (∀ S, MeasurableSet S → |((Measure.pi fun _ => P₀).map e).real S - ((Measure.pi fun _ => P₁).map e).real S| ≤ η) ∧
      ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ρ : Measure 𝒰), IsProbabilityMeasure ρ →
        ∀ V : (Fin K × Fin b → ℝ) × 𝒰 → ℝ, Measurable V → (∀ t, 0 ≤ V t) → (∀ t, V t ≤ M * D₀) →
          K * b * ∫ x, (Rhat x - Rbar P₁ x) ^ 2 ∂(Measure.pi fun _ => P₁) ≤ ∫ q, V (e q.1, q.2) ∂(Measure.pi fun _ => P₁).prod ρ →
          (1 + μ - η) * D₀ ≤ ∫ q, V (e q.1, q.2) ∂(Measure.pi fun _ => P₀).prod ρ := by
  obtain rfl := eq_mu hK hb hμ
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := table_mean_floor hK hb hη hM
  refine ⟨Z, mZ, ℓ, fun e risk J Rhat' Rbar' D C he hrisk hJ hRhat hRbar hD hC => ?_⟩
  obtain rfl : e = lossTable ℓ := funext fun x => funext fun p => he x p
  obtain rfl : risk = fun P x k => foldRisk ℓ P x k := funext fun P => funext fun x => funext fun k => hrisk P x k
  obtain rfl : J = fun P x p => resid ℓ P x p := funext fun P => funext fun x => funext fun p => hJ P x p
  obtain rfl : Rhat' = fun x => Rhat (lossTable ℓ x) := funext fun x => hRhat x
  obtain rfl : Rbar' = fun P x => Rbar ℓ P x := funext fun P => funext fun x => hRbar P x
  obtain rfl : D = fun P => Dn K b ℓ P := funext fun P => hD P
  obtain rfl : C = fun P => Cn K b ℓ P := funext fun P => (hC P).trans (by unfold Cn sampleLaw; rw [sum_ne_eq])
  refine ⟨hℓ, fun D₀ hD₀ => ?_⟩
  obtain ⟨P₀, P₁, p0, p1, r0, r1, d0, d1, c0, hT, hV⟩ := H D₀ hD₀
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) hb
    exact_mod_cast this
  refine ⟨P₀, P₁, p0, p1, ?_, c0, ?_, hT, hV⟩
  · rintro P (rfl | rfl)
    · exact ⟨r0.newLoss, r0.loss, r0.resid, r0.risk, r0.target, d0⟩
    · exact ⟨r1.newLoss, r1.loss, r1.resid, r1.risk, r1.target, d1⟩
  · have h := mse_eq (P := P₀) (by omega) hb hℓ r0.loss
    rw [d0, c0, add_zero] at h
    exact (congrArg (fun t => (K : ℝ) * b * t) h).trans (mul_div_cancel₀ _ hn.ne')

/-- **The factor `1 + μ` is always enough.** `K ≥ 2` folds of `b ≥ 2` rows, any law `P` of a row, any learner that is symmetric in its
training rows, square integrable, with one seed `u` that all fits share (a constant seed gives a learner without randomness). `e ω p` is the
loss at the row `p` of the model that is trained without the fold of `p`, `Rhat` the mean of all these losses, `Rbar` the mean risk of the `K`
models and `Dhat` the average of the `K` sample variances inside the folds. `μ` is the number of `table_estimate_must_widen`. Then
`K b E(Rhat - Rbar)² ≤ E[(1 + μ) Dhat]`. In the library: `widened_mean`. -/
theorem widened_estimate_never_short {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K b L : ℕ) (hK : 2 ≤ K) (hb : 2 ≤ b) (hL : L = (K - 1) * b) (μ : ℝ)
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (e : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = loss ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (Rhat Rbar Dhat : (Fin K × Fin b → Z) × 𝒰 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K) :
    Integrable Dhat ((Measure.pi fun _ => P).prod ν) ∧
    K * b * ∫ ω, (Rhat ω - Rbar ω) ^ 2 ∂(Measure.pi fun _ => P).prod ν ≤ ∫ ω, (1 + μ) * Dhat ω ∂(Measure.pi fun _ => P).prod ν := by
  subst hL
  obtain rfl := eq_mu hK (by omega : 1 ≤ b) hμ
  have hs : Reciprocity.SqAt loss P ν ((K - 1) * b) := ⟨hmeas, hsq⟩
  have eS : ∀ k : Fin K, (univ.filter fun q : Fin K × Fin b => q.1 ≠ k) = outFold K b k := fun _ => rfl
  simp only [eS] at he hRbar
  obtain ⟨d1, d2⟩ := Reciprocity.dhat_mean hs (by omega) hb
  have eD : Dhat = fun ω => (∑ k, Reciprocity.svar (Reciprocity.foldRows b k)
      fun p => loss ω.2 ((outFold K b k).val.map ω.1) (ω.1 p)) / K := funext fun ω => by
    rw [hDhat]; simp only [Reciprocity.svar_foldRows, he]
  have hn : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have eJ : ∀ ω, (Rhat ω - Rbar ω) ^ 2
      = (∑ p, Reciprocity.held loss P (outFold K b p.1) p ω) ^ 2 / ((K : ℝ) * b) ^ 2 := fun ω => by
    rw [← div_pow, ← Reciprocity.cv_dev (by omega) (by omega), hRhat, hRbar]; simp only [he]
  refine ⟨by rw [eD]; exact d1, ?_⟩
  simp only [eJ]
  rw [integral_div, Reciprocity.sum_held_sq hs, integral_const_mul, eD, d2]
  refine le_trans (le_of_eq ?_) (widened_mean hs hK (by omega))
  field_simp

/-- **Two learners with one and the same law of the loss table.** Leave-one-out on `K ≥ 2` rows. A row is a pair `z = (a, s)` of two
independent fair signs; the seed `u` is another independent fair sign, shared by all fits. Learner `0` has the loss `a + s · ∏ s_j`, the
product over its training rows; learner `1` has the loss `a + u`. Both are symmetric in their training rows. `e m ω k` is the loss of learner
`m` at the row `k` of its model trained on the other rows, `r` the risk of this model, `J = e - r`. The laws of the two loss tables are equal,
so everything that is computed from the table, with or without further independent random numbers, has the same law for both. The true variance
`K Var(mean of e - mean of r)` is `K + 1` for learner `0` and `1` for learner `1`; the covariance between the folds,
`C = K⁻¹ ∑_{k ≠ l} E J_k J_l`, is `K - 1` and `0`; the mean of `J²` is `2` and `1`. In the library: `mp_signs`,
`mp_seed`, `pair_shifted`. -/
theorem same_table_different_variance (K : ℕ) (hK : 2 ≤ K) (coin : Measure ℝ)
    (hcoin : coin = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1))
    (law : Measure ((Fin K → ℝ × ℝ) × ℝ)) (hlaw : law = (Measure.pi fun _ => coin.prod coin).prod coin)
    (loss : Fin 2 → ℝ → Multiset (ℝ × ℝ) → ℝ × ℝ → ℝ)
    (h0 : ∀ u S z, loss 0 u S z = z.1 + z.2 * (S.map Prod.snd).prod) (h1 : ∀ u S z, loss 1 u S z = z.1 + u)
    (e r J : Fin 2 → (Fin K → ℝ × ℝ) × ℝ → Fin K → ℝ)
    (he : ∀ m ω k, e m ω k = loss m ω.2 ((univ.filter fun j => j ≠ k).val.map ω.1) (ω.1 k))
    (hr : ∀ m ω k, r m ω k = ∫ ζ, loss m ω.2 ((univ.filter fun j => j ≠ k).val.map ω.1) ζ ∂coin.prod coin)
    (hJ : ∀ m ω k, J m ω k = e m ω k - r m ω k) :
    IsProbabilityMeasure law ∧ (∀ m, Measurable (e m)) ∧ law.map (e 0) = law.map (e 1) ∧
    (∀ (𝒱 𝒲 : Type*) [MeasurableSpace 𝒱] [MeasurableSpace 𝒲] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ] (V : (Fin K → ℝ) × 𝒱 → 𝒲),
      Measurable V → (law.prod ρ).map (fun q => V (e 0 q.1, q.2)) = (law.prod ρ).map (fun q => V (e 1 q.1, q.2))) ∧
    K * Var[fun ω => (∑ k, e 0 ω k) / K - (∑ k, r 0 ω k) / K; law] = K + 1 ∧
    K * Var[fun ω => (∑ k, e 1 ω k) / K - (∑ k, r 1 ω k) / K; law] = 1 ∧
    (∑ k, ∑ l with l ≠ k, ∫ ω, J 0 ω k * J 0 ω l ∂law) / K = K - 1 ∧
    (∑ k, ∑ l with l ≠ k, ∫ ω, J 1 ω k * J 1 ω l ∂law) / K = 0 ∧
    (∑ k, ∫ ω, J 0 ω k ^ 2 ∂law) / K = 2 ∧ (∑ k, ∫ ω, J 1 ω k ^ 2 ∂law) / K = 1 := by
  have hK1 : 1 ≤ K := by omega
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  obtain rfl : coin = TwoStepNetwork.signCoin := hcoin
  subst hlaw
  have a0 := mp_signs (K := K) hK1
  have a1 := mp_seed (K := K)
  -- the two tables are one function of two vectors with the same law
  have t0 : e 0 = (fun w : (Fin K → ℝ) × ℝ => fun k => w.1 k + w.2) ∘ fun ω => ((fun k => (ω.1 k).1), ∏ j, (ω.1 j).2) := by
    funext ω k
    rw [he, h0, Multiset.map_map]
    show (ω.1 k).1 + (ω.1 k).2 * ∏ j ∈ univ.filter fun j => j ≠ k, (ω.1 j).2 = (ω.1 k).1 + ∏ j, (ω.1 j).2
    rw [Finset.filter_ne' univ k, Finset.mul_prod_erase univ (fun j => (ω.1 j).2) (Finset.mem_univ k)]
  have t1 : e 1 = (fun w : (Fin K → ℝ) × ℝ => fun k => w.1 k + w.2) ∘ fun ω => ((fun k => (ω.1 k).1), ω.2) := by
    funext ω k; rw [he, h1]; rfl
  have mF : Measurable fun w : (Fin K → ℝ) × ℝ => fun k => w.1 k + w.2 := by fun_prop
  have me : ∀ m, Measurable (e m) := fun m => by
    fin_cases m
    · show Measurable (e 0)
      rw [t0]; exact mF.comp a0.measurable
    · show Measurable (e 1)
      rw [t1]; exact mF.comp a1.measurable
  have same : ((Measure.pi fun _ => TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin).prod TwoStepNetwork.signCoin).map (e 0)
      = ((Measure.pi fun _ => TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin).prod TwoStepNetwork.signCoin).map (e 1) := by
    rw [t0, t1, ← Measure.map_map mF a0.measurable, ← Measure.map_map mF a1.measurable, a0.map_eq, a1.map_eq]
  -- the risks
  have i1 : Integrable (fun ζ : ℝ × ℝ => ζ.1) (TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin) := by
    have : MemLp (fun x : ℝ => x) 1 TwoStepNetwork.signCoin := MemLp.of_bound (by fun_prop) 1 (by
      filter_upwards [TwoStepNetwork.signCoin_ae] with x hx
      rcases hx with h | h <;> rw [h] <;> norm_num)
    exact (memLp_one_iff_integrable.1 this).comp_fst _
  have i2 : Integrable (fun ζ : ℝ × ℝ => ζ.2) (TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin) := by
    have : MemLp (fun x : ℝ => x) 1 TwoStepNetwork.signCoin := MemLp.of_bound (by fun_prop) 1 (by
      filter_upwards [TwoStepNetwork.signCoin_ae] with x hx
      rcases hx with h | h <;> rw [h] <;> norm_num)
    exact (memLp_one_iff_integrable.1 this).comp_snd _
  have c1 : ∫ ζ : ℝ × ℝ, ζ.1 ∂TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin = 0 := by
    rw [integral_fun_fst (fun x : ℝ => x), TwoStepNetwork.integral_signCoin]; norm_num
  have c2 : ∫ ζ : ℝ × ℝ, ζ.2 ∂TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin = 0 := by
    rw [integral_fun_snd (fun x : ℝ => x), TwoStepNetwork.integral_signCoin]; norm_num
  have r0 : ∀ ω k, r 0 ω k = 0 := fun ω k => by
    rw [hr]; simp only [h0]
    rw [integral_add i1 (i2.mul_const _), integral_mul_const, c1, c2]; ring
  have r1 : ∀ ω k, r 1 ω k = ω.2 := fun ω k => by
    rw [hr]; simp only [h1]
    rw [integral_add i1 (integrable_const _), c1, integral_const, probReal_univ]; simp
  -- the centred losses
  have j0 : ∀ ω k, J 0 ω k = (ω.1 k).1 + ∏ j, (ω.1 j).2 := fun ω k => by rw [hJ, r0, sub_zero, t0]; rfl
  have j1 : ∀ ω k, J 1 ω k = (ω.1 k).1 := fun ω k => by
    rw [hJ, r1, t1]; show (ω.1 k).1 + ω.2 - ω.2 = _
    ring
  have p0 : ∀ k l, ∫ ω, J 0 ω k * J 0 ω l ∂(Measure.pi fun _ => TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin).prod
      TwoStepNetwork.signCoin = if k = l then 2 else 1 := fun k l => by
    simp only [j0]
    exact (Ladder.mp_integral (f := fun w : (Fin K → ℝ) × ℝ => (w.1 k + w.2) * (w.1 l + w.2)) a0 (by fun_prop)).trans (pair_shifted k l)
  have p1 : ∀ k l, ∫ ω, J 1 ω k * J 1 ω l ∂(Measure.pi fun _ => TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin).prod
      TwoStepNetwork.signCoin = if k = l then 1 else 0 := fun k l => by
    simp only [j1]
    exact (Ladder.mp_integral (f := fun w : (Fin K → ℝ) × ℝ => w.1 k * w.1 l) a1 (by fun_prop)).trans (pair_plain k l)
  have s0 : ∀ k, MemLp (fun ω => J 0 ω k) 2 ((Measure.pi fun _ => TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin).prod
      TwoStepNetwork.signCoin) := fun k => by
    simp only [j0]; exact ((memLp_sign k).add memLp_last).comp_measurePreserving a0
  have s1 : ∀ k, MemLp (fun ω => J 1 ω k) 2 ((Measure.pi fun _ => TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin).prod
      TwoStepNetwork.signCoin) := fun k => by
    simp only [j1]; exact (memLp_sign k).comp_measurePreserving a1
  have z0 : ∀ k, ∫ ω, J 0 ω k ∂(Measure.pi fun _ => TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin).prod
      TwoStepNetwork.signCoin = 0 := fun k => by
    simp only [j0]
    refine (Ladder.mp_integral (f := fun w : (Fin K → ℝ) × ℝ => w.1 k + w.2) a0 (by fun_prop)).trans ?_
    rw [integral_add ((memLp_sign k).integrable one_le_two) (memLp_last.integrable one_le_two), mean_sign, mean_last, add_zero]
  have z1 : ∀ k, ∫ ω, J 1 ω k ∂(Measure.pi fun _ => TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin).prod
      TwoStepNetwork.signCoin = 0 := fun k => by
    simp only [j1]
    exact (Ladder.mp_integral (f := fun w : (Fin K → ℝ) × ℝ => w.1 k) a1 (by fun_prop)).trans (mean_sign k)
  have dev : ∀ m ω, (∑ k, e m ω k) / K - (∑ k, r m ω k) / K = (∑ k, J m ω k) / K := fun m ω => by
    simp only [hJ]; rw [Finset.sum_sub_distrib, sub_div]
  have cK : ∀ k : Fin K, ((univ.filter fun l => l ≠ k).card : ℝ) = K - 1 := fun k => by
    rw [Finset.filter_ne' univ k, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.cast_sub hK1,
      Nat.cast_one]
  have off : ∀ (β α : ℝ) (k : Fin K), ∑ l with l ≠ k, (if k = l then α else β) = (K - 1) * β := fun β α k => by
    have h : ∀ l ∈ univ.filter fun l => l ≠ k, (if k = l then α else β) = β := fun l hl =>
      ite_eq_right fun h : k = l => (Finset.mem_filter.1 hl).2 h.symm
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, cK]
  refine ⟨inferInstance, me, same, fun 𝒱 𝒲 _ _ ρ _ V hV => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have key : ∀ m, (((Measure.pi fun _ => TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin).prod TwoStepNetwork.signCoin).prod ρ).map
        (fun q => V (e m q.1, q.2)) = ((((Measure.pi fun _ => TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin).prod
          TwoStepNetwork.signCoin).map (e m)).prod ρ).map V := fun m => by
      have h := Measure.map_prod_map ((Measure.pi fun _ : Fin K => TwoStepNetwork.signCoin.prod TwoStepNetwork.signCoin).prod
        TwoStepNetwork.signCoin) ρ (me m) measurable_id
      rw [Measure.map_id] at h
      rw [h, Measure.map_map hV ((me m).prodMap measurable_id)]
      rfl
    rw [key 0, key 1, same]
  · simp only [dev]
    rw [var_mean_of_pairs hK1 s0 z0 p0]; ring
  · simp only [dev]
    rw [var_mean_of_pairs hK1 s1 z1 p1]; ring
  · simp only [p0, off, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp only [p1, off, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp
  · simp only [sq, p0, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp only [sq, p1, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- **The omitted covariance cannot be estimated from the loss table.** The setting and the notation are those of
`table_estimate_must_widen`. For all `ε, δ > 0` there are a space of rows and a learner, symmetric in its training rows, such that for every
`D₀ > 0` there are two laws of a row with `D = D₀` for both, whose loss tables differ by at most `ε` in total variation, while the omitted
covariances `C` differ by at least `(1 + μ - δ) D₀`. Every estimate of `C` that reads the loss table and an independent random number is off by at
least half of this distance with probability at least `(1 - ε) / 2` for one of the two laws. In the library: `cov_not_estimable`. -/
theorem omitted_covariance_not_estimable (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (μ : ℝ)
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (loss : Multiset Z → Z → ℝ),
    ∀ (e : (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (risk : Measure Z → (Fin K × Fin b → Z) → Fin K → ℝ)
      (J : Measure Z → (Fin K × Fin b → Z) → Fin K × Fin b → ℝ) (Rbar : Measure Z → (Fin K × Fin b → Z) → ℝ) (D C : Measure Z → ℝ),
      (∀ x p, e x p = loss ((univ.filter fun q => q.1 ≠ p.1).val.map x) (x p)) →
      (∀ P x k, risk P x k = ∫ z, loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z ∂P) →
      (∀ P x p, J P x p = e x p - risk P x p.1) → (∀ P x, Rbar P x = (∑ k, risk P x k) / K) →
      (∀ P, D P = (∑ p, ∫ x, J P x p ^ 2 ∂Measure.pi fun _ => P) / (K * b)) →
      (∀ P, C P = (∑ p, ∑ q with q.1 ≠ p.1, ∫ x, J P x p * J P x q ∂Measure.pi fun _ => P) / (K * b)) →
    Measurable e ∧ ∀ D₀ : ℝ, 0 < D₀ → ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      (∀ P, P = P₀ ∨ P = P₁ →
        (∀ x k, Integrable (fun z => loss ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map x) z) P) ∧
        (∀ p, MemLp (fun x => e x p) 2 (Measure.pi fun _ => P)) ∧ (∀ p, MemLp (fun x => J P x p) 2 (Measure.pi fun _ => P)) ∧
        (∀ k, Integrable (fun x => risk P x k) (Measure.pi fun _ => P)) ∧ Measurable (Rbar P) ∧ D P = D₀) ∧
      (∀ S, MeasurableSet S → |((Measure.pi fun _ => P₀).map e).real S - ((Measure.pi fun _ => P₁).map e).real S| ≤ ε) ∧
      C P₀ + (1 + μ - δ) * D₀ ≤ C P₁ ∧
      ∀ (𝒰 : Type) (_ : MeasurableSpace 𝒰) (ρ : Measure 𝒰), IsProbabilityMeasure ρ →
        ∀ est : (Fin K × Fin b → ℝ) × 𝒰 → ℝ, Measurable est →
          (1 - ε) / 2 ≤ ((Measure.pi fun _ => P₀).prod ρ).real {q | (1 + μ - δ) * D₀ / 2 ≤ |est (e q.1, q.2) - C P₀|} ∨
          (1 - ε) / 2 ≤ ((Measure.pi fun _ => P₁).prod ρ).real {q | (1 + μ - δ) * D₀ / 2 ≤ |est (e q.1, q.2) - C P₁|} := by
  obtain rfl := eq_mu hK hb hμ
  obtain ⟨Z, mZ, ℓ, hℓ, H⟩ := cov_not_estimable hK hb hε hδ
  refine ⟨Z, mZ, ℓ, fun e risk J Rbar' D C he hrisk hJ hRbar hD hC => ?_⟩
  obtain rfl : e = lossTable ℓ := funext fun x => funext fun p => he x p
  obtain rfl : risk = fun P x k => foldRisk ℓ P x k := funext fun P => funext fun x => funext fun k => hrisk P x k
  obtain rfl : J = fun P x p => resid ℓ P x p := funext fun P => funext fun x => funext fun p => hJ P x p
  obtain rfl : Rbar' = fun P x => Rbar ℓ P x := funext fun P => funext fun x => hRbar P x
  obtain rfl : D = fun P => Dn K b ℓ P := funext fun P => hD P
  obtain rfl : C = fun P => Cn K b ℓ P := funext fun P => (hC P).trans (by unfold Cn sampleLaw; rw [sum_ne_eq])
  refine ⟨hℓ, fun D₀ hD₀ => ?_⟩
  obtain ⟨P₀, P₁, p0, p1, r0, r1, d0, d1, hT, hc, hest⟩ := H D₀ hD₀
  refine ⟨P₀, P₁, p0, p1, ?_, hT, hc, hest⟩
  rintro P (rfl | rfl)
  · exact ⟨r0.newLoss, r0.loss, r0.resid, r0.risk, r0.target, d0⟩
  · exact ⟨r1.newLoss, r1.loss, r1.resid, r1.risk, r1.target, d1⟩

end PriceOfTable
