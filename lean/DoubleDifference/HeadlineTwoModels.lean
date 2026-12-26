import DoubleDifference.Reading
/-! # Headline: two models that share two test rows show the covariance of their errors

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace DoubleDifference

/-- **The double difference.** The rows `ω.1` are independent with law `P`, the seed `ω.2` has law `ν` and may contain all randomness of
both fits. One model is trained on the rows `W` and tested on the rows `I`, the other is trained on `W'` and tested on `I'`; no model is
tested on its own training rows, and at least two test rows are common to both. The loss `ℓ` of the first model is any square integrable
function of the labelled family of its training rows, of the seed and of the scored row, and so is the loss `ℓ'` of the second model: the two
fits may follow different rules and use different numbers of rows, and neither has to be symmetric in its rows. `r` and `r'` are the true risks
of the two trained models, `m` and `m'` their mean test losses, `mA` and `mA'` the means of the same losses over the common test rows, and `cA`
is the sample covariance of the two losses over the common test rows. Then
`(m - mA) (m' - mA') + (1 / |I| + 1 / |I'| - 1 / |I ∩ I'|) cA`, a function of the test losses alone, is integrable, and its mean is exactly the
covariance of the two errors `m - r` and `m' - r'`. The second form is the same identity for the sums of the losses minus the risks. No
stability is assumed and the sample size is arbitrary. In the library: `reading_mean`, `dev_orth`, `dev_same`. -/
theorem double_difference {Z 𝒰 ι : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (W W' I I' : Finset ι) (hW : Disjoint W I) (hW' : Disjoint W' I') (hA : 2 ≤ (I ∩ I').card)
    (ℓ : (W → Z) × 𝒰 × Z → ℝ) (ℓ' : (W' → Z) × 𝒰 × Z → ℝ)
    (hℓ : MemLp ℓ 2 ((Measure.pi fun _ => P).prod (ν.prod P))) (hℓ' : MemLp ℓ' 2 ((Measure.pi fun _ => P).prod (ν.prod P)))
    (e e' : (ι → Z) × 𝒰 → ι → ℝ)
    (he : ∀ ω i, e ω i = ℓ (fun j => ω.1 j, ω.2, ω.1 i)) (he' : ∀ ω i, e' ω i = ℓ' (fun j => ω.1 j, ω.2, ω.1 i))
    (r r' m m' mA mA' cA : (ι → Z) × 𝒰 → ℝ)
    (hr : ∀ ω, r ω = ∫ ζ, ℓ (fun j => ω.1 j, ω.2, ζ) ∂P) (hr' : ∀ ω, r' ω = ∫ ζ, ℓ' (fun j => ω.1 j, ω.2, ζ) ∂P)
    (hm : ∀ ω, m ω = (∑ i ∈ I, e ω i) / I.card) (hm' : ∀ ω, m' ω = (∑ i ∈ I', e' ω i) / I'.card)
    (hmA : ∀ ω, mA ω = (∑ i ∈ I ∩ I', e ω i) / (I ∩ I').card) (hmA' : ∀ ω, mA' ω = (∑ i ∈ I ∩ I', e' ω i) / (I ∩ I').card)
    (hcA : ∀ ω, cA ω = (∑ i ∈ I ∩ I', (e ω i - mA ω) * (e' ω i - mA' ω)) / ((I ∩ I').card - 1)) :
    Integrable (fun ω => (m ω - mA ω) * (m' ω - mA' ω) + (1 / I.card + 1 / I'.card - 1 / (I ∩ I').card) * cA ω)
      ((Measure.pi fun _ => P).prod ν) ∧
    cov[fun ω => m ω - r ω, fun ω => m' ω - r' ω; (Measure.pi fun _ => P).prod ν]
      = ∫ ω, ((m ω - mA ω) * (m' ω - mA' ω) + (1 / I.card + 1 / I'.card - 1 / (I ∩ I').card) * cA ω) ∂(Measure.pi fun _ => P).prod ν ∧
    ∫ ω, (∑ i ∈ I, (e ω i - r ω)) * (∑ i ∈ I', (e' ω i - r' ω)) ∂(Measure.pi fun _ => P).prod ν
      = I.card * I'.card
        * ∫ ω, ((m ω - mA ω) * (m' ω - mA' ω) + (1 / I.card + 1 / I'.card - 1 / (I ∩ I').card) * cA ω) ∂(Measure.pi fun _ => P).prod ν := by
  have oI : ∀ i ∈ I, i ∉ W := fun i hi hw => Finset.disjoint_left.1 hW hw hi
  have oI' : ∀ i ∈ I', i ∉ W' := fun i hi hw => Finset.disjoint_left.1 hW' hw hi
  have cI : (I.card : ℝ) ≠ 0 := by
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := I) (s₂ := I')); exact_mod_cast (show I.card ≠ 0 by omega)
  have cI' : (I'.card : ℝ) ≠ 0 := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := I')); exact_mod_cast (show I'.card ≠ 0 by omega)
  obtain ⟨a₀, ha₀⟩ : (I ∩ I').Nonempty := Finset.card_pos.1 (by omega)
  have ed : ∀ ω i, e ω i - r ω = dev ℓ P i ω := fun ω i => by rw [he, hr]; rfl
  have ed' : ∀ ω i, e' ω i - r' ω = dev ℓ' P i ω := fun ω i => by rw [he', hr']; rfl
  have L : ∀ i ∈ I, MemLp (dev ℓ P i) 2 ((Measure.pi fun _ => P).prod ν) := fun i hi => memLp_dev hℓ (oI i hi)
  have L' : ∀ i ∈ I', MemLp (dev ℓ' P i) 2 ((Measure.pi fun _ => P).prod ν) := fun i hi => memLp_dev hℓ' (oI' i hi)
  obtain ⟨R1, R2⟩ := reading_mean (e := fun i ω => e ω i) (e' := fun i ω => e' ω i) (s := r) (s' := r')
    (γ := ∫ ω, dev ℓ P a₀ ω * dev ℓ' P a₀ ω ∂(Measure.pi fun _ => P).prod ν) hA L L'
    (fun i hi j hj hji => dev_orth hℓ hℓ' (oI i (Finset.mem_inter.1 hi).1) (oI' i (Finset.mem_inter.1 hi).2) (oI' j hj) hji)
    (fun i hi j hj hij => by
      simp only [mul_comm (dev ℓ P i _)]
      exact dev_orth hℓ' hℓ (oI' j (Finset.mem_inter.1 hj).2) (oI j (Finset.mem_inter.1 hj).1) (oI i hi) hij)
    (fun i hi => (dev_same hℓ hℓ' (oI i (Finset.mem_inter.1 hi).1) (oI' i (Finset.mem_inter.1 hi).2)).trans
      (dev_same hℓ hℓ' (oI a₀ (Finset.mem_inter.1 ha₀).1) (oI' a₀ (Finset.mem_inter.1 ha₀).2)).symm)
    (fun i _ ω => by rw [← ed]; ring) (fun i _ ω => by rw [← ed']; ring)
  have eq : (fun ω => (m ω - mA ω) * (m' ω - mA' ω) + (1 / I.card + 1 / I'.card - 1 / (I ∩ I').card) * cA ω)
      = fun ω => reading I I' (fun i => e ω i) fun i => e' ω i := funext fun ω => by
    unfold reading; rw [hcA, hm, hm', hmA, hmA']
  have es : ∀ ω, m ω - r ω = (∑ i ∈ I, dev ℓ P i ω) / I.card := fun ω => by
    simp only [← ed, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm]; field_simp
  have es' : ∀ ω, m' ω - r' ω = (∑ i ∈ I', dev ℓ' P i ω) / I'.card := fun ω => by
    simp only [← ed', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm']; field_simp
  have z : ∫ ω, (∑ i ∈ I, dev ℓ P i ω) / I.card ∂(Measure.pi fun _ => P).prod ν = 0 := by
    rw [integral_div, integral_finsetSum _ fun i hi => (L i hi).integrable one_le_two,
      Finset.sum_eq_zero fun i hi => dev_mean hℓ (oI i hi), zero_div]
  have z' : ∫ ω, (∑ i ∈ I', dev ℓ' P i ω) / I'.card ∂(Measure.pi fun _ => P).prod ν = 0 := by
    rw [integral_div, integral_finsetSum _ fun i hi => (L' i hi).integrable one_le_two,
      Finset.sum_eq_zero fun i hi => dev_mean hℓ' (oI' i hi), zero_div]
  rw [eq]
  refine ⟨R1, ?_, ?_⟩
  · unfold covariance
    simp only [es, es', z, z', sub_zero, div_mul_div_comm]
    rw [integral_div]
    exact R2.symm
  · rw [R2]
    simp only [ed, ed']
    field_simp

end DoubleDifference
