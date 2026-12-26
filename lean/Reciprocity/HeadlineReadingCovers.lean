import Reciprocity.ReadingCovers
/-! # Headline: from a reading that is large enough on average to an interval that rarely misses

The statements use nothing but Mathlib. `(gaussianReal 0 1).real (Set.Iic x)` is the standard normal distribution function at `x`. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity

open Covers

/-- **A reading that is seldom too small gives an interval that seldom misses.** `E` is an error, `σ` a positive scale for it, and `V` is any
reading of `N σ²`; `E` and `V` may depend on each other in any way. Suppose that the distribution function of `E / σ` is within `ε` of the
standard normal one, and that `V` falls below `(1 - δ) N σ²` with probability at most `η`. Then the interval of half width `z √(V / N)`
misses with probability at most `2 (1 - Φ(z √(1 - δ))) + 2 ε + η`. -/
theorem reading_covers {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (E V : Ω → ℝ) (hE : AEMeasurable E μ)
    (σ N z δ ε η : ℝ) (hσ : 0 < σ) (hN : 0 < N) (hz : 0 ≤ z)
    (hnormal : ∀ x, |μ.real {ω | E ω / σ ≤ x} - (gaussianReal 0 1).real (Set.Iic x)| ≤ ε)
    (hread : μ.real {ω | V ω < (1 - δ) * (N * σ ^ 2)} ≤ η) :
    μ.real {ω | z * √(V ω / N) < |E ω|} ≤ 2 * (1 - (gaussianReal 0 1).real (Set.Iic (z * √(1 - δ)))) + 2 * ε + η := by
  exact miss_le hE hσ hN hz hnormal hread

/-- **A reading that is large enough on average and does not spread much gives an interval that seldom misses.** As in `reading_covers`,
but the condition on `V` is that its mean is at least `(1 + γ) N σ²` and that its standard deviation is at most `c` times its mean. For
every `β` in `(0, 1)` and `δ = 1 - (1 + γ) (1 - β)`, the reading falls below `(1 - δ) N σ²` with probability at most `c² / (c² + β²)`. -/
theorem reading_covers_of_spread {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (E V : Ω → ℝ)
    (hE : AEMeasurable E μ) (hV : MemLp V 2 μ)
    (σ N z δ ε γ c β : ℝ) (hσ : 0 < σ) (hN : 0 < N) (hz : 0 ≤ z) (hγ : 0 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ : δ = 1 - (1 + γ) * (1 - β))
    (hnormal : ∀ x, |μ.real {ω | E ω / σ ≤ x} - (gaussianReal 0 1).real (Set.Iic x)| ≤ ε)
    (hmean : (1 + γ) * (N * σ ^ 2) ≤ ∫ ω, V ω ∂μ) (hspread : √(Var[V; μ]) ≤ c * ∫ ω, V ω ∂μ) :
    μ.real {ω | V ω < (1 - δ) * (N * σ ^ 2)} ≤ c ^ 2 / (c ^ 2 + β ^ 2) ∧
    μ.real {ω | z * √(V ω / N) < |E ω|}
      ≤ 2 * (1 - (gaussianReal 0 1).real (Set.Iic (z * √(1 - δ)))) + 2 * ε + c ^ 2 / (c ^ 2 + β ^ 2) := by
  subst hδ
  have e : 1 - (1 - (1 + γ) * (1 - β)) = (1 + γ) * (1 - β) := by ring
  rw [e]
  have r := low_reading hV (A := N * σ ^ 2) (by positivity) hγ hβ0 hβ1 hmean hspread
  exact ⟨r, miss_le hE hσ hN hz hnormal r⟩

/-- **The error bar with one more fit seldom misses.** The setting is that of `swap_never_short`: a learner that is symmetric in its
training rows, `K`-fold cross-validation, and one more model trained on the rows outside a new held-out set `N v` that takes `b / K`
rows from every old fold and is drawn independently of the data and of the seed. `Rhat` is the cross-validation average and `Rbar` the mean
risk of the `K` fold models. `Dhat` is the average within-fold sample variance of the losses `e`; `Ghat` is the average over the folds of
half the sample variance of `e - e'` on the rows that the old and the new model have both not seen; the reading is `V = Dhat + K Ghat`
and the interval is `Rhat ± z √(V / n)` with `n = K b`. Let `σ > 0` be the standard deviation of `Rhat - Rbar`. No lower bound on the reading
is assumed: `swap_never_short` gives that its mean is at least `n σ²`. If `(Rhat - Rbar) / σ` is within `ε` of the standard normal law and
the standard deviation of `V` is at most `c` times its mean, then for every `β` in `(0, 1)` the interval misses `Rbar` with probability at
most `2 (1 - Φ(z √(1 - β))) + 2 ε + c² / (c² + β²)`. -/
theorem swap_interval_covers {Z 𝒰 𝒱 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν] (ρ : Measure 𝒱) [IsProbabilityMeasure ρ]
    (K b L : ℕ) (hK : 2 ≤ K) (hKb : K ∣ b) (hb : 2 ≤ b / K) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (N : 𝒱 → Finset (Fin K × Fin b)) (hNm : ∀ s, MeasurableSet {v | N v = s})
    (hN : ∀ v k, ((N v).filter fun q => q.1 = k).card = b / K)
    (μ : Measure ((Fin K × Fin b → Z) × 𝒰 × 𝒱)) (hμ : μ = (Measure.pi fun _ => P).prod (ν.prod ρ))
    (e e' : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → Fin K × Fin b → ℝ)
    (he : ∀ ω p, e ω p = loss ω.2.1 ((univ.filter fun q => q.1 ≠ p.1).val.map ω.1) (ω.1 p))
    (he' : ∀ ω p, e' ω p = loss ω.2.1 ((univ \ N ω.2.2).val.map ω.1) (ω.1 p))
    (Rhat Rbar Dhat Ghat V : (Fin K × Fin b → Z) × 𝒰 × 𝒱 → ℝ)
    (hRhat : ∀ ω, Rhat ω = (∑ p, e ω p) / (K * b))
    (hRbar : ∀ ω, Rbar ω = (∑ k, ∫ ζ, loss ω.2.1 ((univ.filter fun q : Fin K × Fin b => q.1 ≠ k).val.map ω.1) ζ ∂P) / K)
    (hDhat : ∀ ω, Dhat ω = (∑ k, (∑ i, (e ω (k, i) - (∑ j, e ω (k, j)) / b) ^ 2) / (b - 1)) / K)
    (hGhat : ∀ ω, Ghat ω = (∑ k, (∑ p ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω p - e' ω p
        - (∑ q ∈ (N ω.2.2).filter (fun q => q.1 = k), (e ω q - e' ω q)) / (b / K : ℕ)) ^ 2) / ((b / K : ℕ) - 1) / 2) / K)
    (hV : ∀ ω, V ω = Dhat ω + K * Ghat ω)
    (σ z ε c β : ℝ) (hσ : σ = √(Var[fun ω => Rhat ω - Rbar ω; μ])) (hσ0 : 0 < σ) (hz : 0 ≤ z) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hnormal : ∀ x, |μ.real {ω | (Rhat ω - Rbar ω) / σ ≤ x} - (gaussianReal 0 1).real (Set.Iic x)| ≤ ε)
    (hV2 : MemLp V 2 μ) (hspread : √(Var[V; μ]) ≤ c * ∫ ω, V ω ∂μ) :
    μ.real {ω | z * √(V ω / (K * b)) < |Rhat ω - Rbar ω|}
      ≤ 2 * (1 - (gaussianReal 0 1).real (Set.Iic (z * √(1 - β)))) + 2 * ε + c ^ 2 / (c ^ 2 + β ^ 2) := by
  subst hL hμ
  have hs : SqAt loss P ν ((K - 1) * b) := ⟨hmeas, hsq⟩
  have hb2 : 2 ≤ b := hb.trans (Nat.div_le_self b K)
  have hlt : b / K < b := Nat.div_lt_self (by omega) (by omega)
  have hβ : K * (b / K) = b := Nat.mul_div_cancel' hKb
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hh0 : (0 : ℝ) < ((b - b / K : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - b / K by omega)
  -- the training size is `K` times the number of rows that the new model exchanges
  have hLh : (((K - 1) * b : ℕ) : ℝ) = K * ((b - b / K : ℕ) : ℝ) := by
    have : (K - 1) * b = K * (b - b / K) := by rw [Nat.mul_sub, hβ, Nat.sub_mul, one_mul]
    exact_mod_cast this
  have eS : ∀ S : ℝ, K * (S / 2 / K) = K * ((b - b / K : ℕ) : ℝ) / (2 * ((b - b / K : ℕ) : ℝ)) * (S / K) := fun S => by field_simp
  obtain ⟨-, -, -, le⟩ := swap_never_short P ν ρ K b ((K - 1) * b) (b - b / K) hK hKb hb rfl rfl loss hmeas hsq _ (fun _ _ _ => rfl) _
    (fun _ => rfl) N hNm hN e e' he he' Rhat Rbar Dhat (fun ω => K * Ghat ω) hRhat hRbar hDhat fun ω => by
      rw [hGhat, hLh, ← Finset.sum_div]
      exact eS _
  have mE : AEMeasurable (fun ω => Rhat ω - Rbar ω) ((Measure.pi fun _ : Fin K × Fin b => P).prod (ν.prod ρ)) := by
    simp only [hRhat, hRbar, he]
    exact cv_error_meas hs (by omega) (by omega)
  have eσ : σ ^ 2 = Var[fun ω => Rhat ω - Rbar ω; (Measure.pi fun _ : Fin K × Fin b => P).prod (ν.prod ρ)] := by
    rw [hσ, Real.sq_sqrt (variance_nonneg _ _)]
  rw [variance_const_mul, Real.sq_sqrt (by positivity), ← eσ] at le
  have eV : (fun ω => Dhat ω + K * Ghat ω) = V := funext fun ω => (hV ω).symm
  rw [eV] at le
  have r := low_reading hV2 (A := K * b * σ ^ 2) (γ := 0) (by positivity) le_rfl hβ0 hβ1 (by linarith) hspread
  rw [add_zero, one_mul] at r
  exact miss_le mE hσ0 (by positivity) hz hnormal r

end Reciprocity
