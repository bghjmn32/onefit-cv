import PriceLean.HeadlineTable
import PriceLean.ExactPair
/-! # Headline: for every fold size, one learner and two populations with the same loss table and different omitted covariances

The statements use nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace PriceOfTable

/-- **The law of the loss table does not determine the omitted covariance, for any fold size.** `K ≥ 2` folds have `b ≥ 1` rows each, and
`μ` is the greatest of the numbers `k C((K-2)b, k-1) / C((K-1)b-1, k-1)`, `1 ≤ k ≤ (K-1)b`. Take any two numbers `c 0` and `c 1` strictly
between `-1` and `μ`. There is one learner, symmetric in its training rows, whose `K` fits share one seed `u` with law `ν`, such that for every
`D₀ > 0` there are two laws `P 0` and `P 1` of a row with the following properties. `e ω p` is the loss at the row `p` of the model that is
trained without the fold of `p`, `risk P ω k` the risk of the model of fold `k`, and `J` the loss minus this risk. The two loss tables have
exactly the same law. Under both laws every `J p` has the second moment `D₀`. The omitted covariance, the sum of the covariances of `J` over
pairs of rows in different folds divided by the number of rows, is `c 0 D₀` for `P 0` and `c 1 D₀` for `P 1`. So `K b E(Rhat - Rbar)²` is
`(1 + c 0) D₀` for `P 0` and `(1 + c 1) D₀` for `P 1`. All losses are square integrable.
In the library: `idTable_congr`, `idTable_good`, `small_comb`, `exact_weights`, `seed_integral`. -/
theorem same_table_any_covariance (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (μ : ℝ)
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ) (c : Fin 2 → ℝ) (hc : ∀ m, -1 < c m ∧ c m < μ) :
    ∃ (Z 𝒰 : Type) (_ : MeasurableSpace Z) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (loss : 𝒰 → Multiset Z → Z → ℝ),
    IsProbabilityMeasure ν ∧
    ∀ (e : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ) (law : Measure Z → Measure ((Fin K × Fin b → Z) × 𝒰))
      (risk : Measure Z → (Fin K × Fin b → Z) × 𝒰 → Fin K → ℝ) (J : Measure Z → (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ)
      (Rhat : (Fin K × Fin b → Z) × 𝒰 → ℝ) (Rbar : Measure Z → (Fin K × Fin b → Z) × 𝒰 → ℝ),
      (∀ ω p, e ω p = loss ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p)) →
      (∀ P, law P = (Measure.pi fun _ => P).prod ν) →
      (∀ P ω k, risk P ω k = ∫ z, loss ω.2 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) z ∂P) →
      (∀ P ω p, J P ω p = e ω p - risk P ω p.1) →
      (∀ ω, Rhat ω = (∑ p, e ω p) / (K * b)) → (∀ P ω, Rbar P ω = (∑ k, risk P ω k) / K) →
    Measurable e ∧ ∀ D₀ : ℝ, 0 < D₀ → ∃ P : Fin 2 → Measure Z, (∀ m, IsProbabilityMeasure (P m)) ∧
      (law (P 0)).map e = (law (P 1)).map e ∧ ∀ m,
        (∀ (ω : (Fin K × Fin b → Z) × 𝒰) (k : Fin K),
          Integrable (fun z => loss ω.2 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) z) (P m)) ∧
        (∀ p, MemLp (fun ω => e ω p) 2 (law (P m))) ∧ (∀ p, MemLp (fun ω => J (P m) ω p) 2 (law (P m))) ∧
        (∀ p, ∫ ω, J (P m) ω p ^ 2 ∂law (P m) = D₀) ∧
        (∑ p, ∑ q with q.1 ≠ p.1, ∫ ω, J (P m) ω p * J (P m) ω q ∂law (P m)) / (K * b) = c m * D₀ ∧
        K * b * ∫ ω, (Rhat ω - Rbar (P m) ω) ^ 2 ∂law (P m) = (1 + c m) * D₀ := by
  obtain rfl := eq_mu hK hb hμ
  obtain ⟨𝒥, _, r, n, side, c', h0, h1, hc', H⟩ := exact_pair hK hb hc
  let _ : MeasurableSpace 𝒥 := ⊤
  have : MeasurableSingletonClass 𝒥 := ⟨fun _ => trivial⟩
  obtain ⟨ν, hν, hνi⟩ := exists_seedLaw h0 h1
  refine ⟨Rows n, 𝒥, inferInstance, ⊤, ν, seedRule n K, hν, fun e law risk J Rhat' Rbar' he hlaw hrisk hJ hRhat hRbar => ?_⟩
  obtain rfl : e = fun ω => lossTable (seedRule n K ω.2) ω.1 := funext fun ω => funext fun p => he ω p
  have hJ' : ∀ P ω p, J P ω p = resid (seedRule n K ω.2) P ω.1 p := fun P ω p => by rw [hJ, hrisk]; rfl
  have hRhat' : ∀ ω, Rhat' ω = Rhat (lossTable (seedRule n K ω.2) ω.1) := fun ω => hRhat ω
  have hRbar' : ∀ P ω, Rbar' P ω = Rbar (seedRule n K ω.2) P ω.1 := fun P ω => by rw [hRbar]; simp only [hrisk]; rfl
  have hlaw' : ∀ P, law P = (sampleLaw K b P).prod ν := hlaw
  refine ⟨measurable_seedTable n, fun D₀ hD => ?_⟩
  obtain ⟨π, B, A, cal, hS⟩ := H D₀ hD
  refine ⟨fun m => seedPop n fun j => π (side m j), fun m => inferInstance, ?_, fun m => ?_⟩
  · simp only [hlaw']
    refine Measure.ext fun S mS => ?_
    have h2 := (seed_tableLaw (ρ := ν) n (fun j => π (side 0 j)) mS).trans ((hνi _).trans ((hS S mS).trans
      ((hνi _).symm.trans (seed_tableLaw (ρ := ν) n (fun j => π (side 1 j)) mS).symm)))
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h2
  · obtain ⟨a1, a2, a3, a4, a5⟩ := seed_moments (ρ := ν) n hK hb (π := fun j => π (side m j)) (c := fun j => c' (side m j))
      (B := fun j => B (side m j)) fun j => cal (side m j)
    have ec : ∫ j, c' (side m j) ∂ν = c m := (hνi _).trans (hc' m)
    rw [ec] at a4 a5
    have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos (by omega : 0 < K - 1) hb).ne'
    simp only [hlaw', hJ', hRhat', hRbar']
    refine ⟨fun ω k => seedRule_integrable n hb _ ω.1 ω.2 k, a1, a2, a3, ?_, ?_⟩
    · have s1 : ∀ p : Fin K × Fin b, ∑ q with q.1 ≠ p.1, ∫ ω, resid (seedRule n K ω.2) (seedPop n fun j => π (side m j)) ω.1 p
          * resid (seedRule n K ω.2) (seedPop n fun j => π (side m j)) ω.1 q ∂(sampleLaw K b (seedPop n fun j => π (side m j))).prod ν
          = c m * D₀ := fun p => by
        rw [Finset.sum_congr rfl fun q hq => a4 p q (Ne.symm (Finset.mem_filter.1 hq).2), Finset.sum_const, nsmul_eq_mul,
          show (univ.filter fun q : Fin K × Fin b => q.1 ≠ p.1).card = (K - 1) * b from card_outFold p.1]
        field_simp
      rw [Finset.sum_congr rfl fun p _ => s1 p, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; field_simp
    · rw [a5]; field_simp

/-- **Without another fit a variance estimate has to be widened by `1 + μ`, also if it is unbounded.** `K ≥ 2` folds of `b ≥ 1` rows, `μ` as in
`same_table_any_covariance`, `η > 0`. There is one learner, symmetric in its training rows, whose `K` fits share one seed, such that for every
`D₀ > 0` there are two laws `P₀` and `P₁` of a row with the following properties. Under both laws the loss minus the risk of the same model has
the second moment `D₀`, and `K b E(Rhat - Rbar)²` is `D₀` for `P₀`. Let `V` be any measurable real function of the loss table and of independent
randomness; it does not read the seed, and no bound on `V` is assumed. If `V` is not too small in the mean for `P₁`, then its mean for `P₀` is
at least `(1 + μ - η) D₀`. For `b ≥ 2` the within-fold estimate times `1 + μ` is never too small in the mean (`widened_estimate_never_short`),
so `1 + μ` is the smallest factor. In the library: `same_table_any_covariance`. -/
theorem table_estimate_must_widen_unbounded (K b : ℕ) (hK : 2 ≤ K) (hb : 1 ≤ b) (η : ℝ) (hη : 0 < η) (μ : ℝ)
    (hμ : IsGreatest ((fun k : ℕ => (k : ℝ) * (((K - 2) * b).choose (k - 1) : ℝ) / (((K - 1) * b - 1).choose (k - 1) : ℝ)) ''
      Set.Icc 1 ((K - 1) * b)) μ) :
    ∃ (Z 𝒰 : Type) (_ : MeasurableSpace Z) (_ : MeasurableSpace 𝒰) (ν : Measure 𝒰) (loss : 𝒰 → Multiset Z → Z → ℝ),
    IsProbabilityMeasure ν ∧
    ∀ (e : (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ) (law : Measure Z → Measure ((Fin K × Fin b → Z) × 𝒰))
      (risk : Measure Z → (Fin K × Fin b → Z) × 𝒰 → Fin K → ℝ) (J : Measure Z → (Fin K × Fin b → Z) × 𝒰 → Fin K × Fin b → ℝ)
      (Rhat : (Fin K × Fin b → Z) × 𝒰 → ℝ) (Rbar : Measure Z → (Fin K × Fin b → Z) × 𝒰 → ℝ),
      (∀ ω p, e ω p = loss ω.2 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p)) →
      (∀ P, law P = (Measure.pi fun _ => P).prod ν) →
      (∀ P ω k, risk P ω k = ∫ z, loss ω.2 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) z ∂P) →
      (∀ P ω p, J P ω p = e ω p - risk P ω p.1) →
      (∀ ω, Rhat ω = (∑ p, e ω p) / (K * b)) → (∀ P ω, Rbar P ω = (∑ k, risk P ω k) / K) →
    Measurable e ∧ ∀ D₀ : ℝ, 0 < D₀ → ∃ P₀ P₁ : Measure Z, IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      (∀ P, P = P₀ ∨ P = P₁ → ∀ p, MemLp (fun ω => J P ω p) 2 (law P) ∧ ∫ ω, J P ω p ^ 2 ∂law P = D₀) ∧
      K * b * ∫ ω, (Rhat ω - Rbar P₀ ω) ^ 2 ∂law P₀ = D₀ ∧
      ∀ (𝒱 : Type*) [MeasurableSpace 𝒱] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ] (V : (Fin K × Fin b → ℝ) × 𝒱 → ℝ), Measurable V →
        K * b * ∫ ω, (Rhat ω - Rbar P₁ ω) ^ 2 ∂law P₁ ≤ ∫ q, V (e q.1, q.2) ∂(law P₁).prod ρ →
        (1 + μ - η) * D₀ ≤ ∫ q, V (e q.1, q.2) ∂(law P₀).prod ρ := by
  have hμ0 : 0 < μ := by rw [eq_mu hK hb hμ]; exact mu_pos hK hb
  have m0 : 0 ≤ max 0 (μ - η) := le_max_left _ _
  have m1 : max 0 (μ - η) < μ := max_lt hμ0 (by linarith)
  obtain ⟨Z, 𝒰, mZ, m𝒰, ν, loss, hν, H⟩ := same_table_any_covariance K b hK hb μ hμ ![0, max 0 (μ - η)]
    (Fin.forall_fin_two.2 ⟨⟨by norm_num, hμ0⟩, ⟨by show -1 < max 0 (μ - η); linarith, m1⟩⟩)
  refine ⟨Z, 𝒰, mZ, m𝒰, ν, loss, hν, fun e law risk J Rhat' Rbar' he hlaw hrisk hJ hRhat hRbar => ?_⟩
  obtain ⟨me, G⟩ := H e law risk J Rhat' Rbar' he hlaw hrisk hJ hRhat hRbar
  refine ⟨me, fun D₀ hD => ?_⟩
  obtain ⟨P, hP, hT, hm⟩ := G D₀ hD
  obtain ⟨-, -, a1, a2, -, a3⟩ := hm 0
  obtain ⟨-, -, b1, b2, -, b3⟩ := hm 1
  refine ⟨P 0, P 1, hP 0, hP 1, ?_, ?_, ?_⟩
  · rintro Q (rfl | rfl) p
    · exact ⟨a1 p, a2 p⟩
    · exact ⟨b1 p, b2 p⟩
  · refine a3.trans ?_
    show (1 + 0) * D₀ = D₀
    ring
  · intro 𝒱 _ ρ _ V hV h
    have r : ∀ m, ∫ q, V (e q.1, q.2) ∂(law (P m)).prod ρ = ∫ y, V y ∂((law (P m)).map e).prod ρ := fun m => by
      have := hP m
      have : IsProbabilityMeasure (law (P m)) := by rw [hlaw]; infer_instance
      have h1 := Measure.map_prod_map (law (P m)) ρ me measurable_id
      rw [Measure.map_id] at h1
      rw [h1, integral_map (me.prodMap measurable_id).aemeasurable hV.aestronglyMeasurable]
      rfl
    rw [r 1, ← hT, ← r 0] at h
    refine le_trans ?_ (b3.symm.trans_le h)
    show (1 + μ - η) * D₀ ≤ (1 + max 0 (μ - η)) * D₀
    exact mul_le_mul_of_nonneg_right (by linarith [le_max_right 0 (μ - η)]) hD.le

end PriceOfTable
