import DoubleDifference.Reading
/-! # Headline: an exactly unbiased variance for every plan in which each two models share two test rows

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset

namespace DoubleDifference

/-- **An exactly unbiased variance for overlapping test sets.** The rows `ω.1` are independent with law `P`, the seed `ω.2` has law `ν` and
may contain all randomness of all fits. Model `t` is trained on the rows `W t` and tested on the rows `I t`, which it has not seen; its loss
`ℓ t` is any square integrable function of the labelled family of its training rows, of the seed and of the scored row. The plan `W`, `I` and
the weights `c` are fixed in advance, and each two test sets have at least two rows in common; the case `s = t` asks for two test rows per
model. `r ω t` is the true risk of model `t`, `m ω t` its mean test loss, `mA ω s t` the mean loss of model `s` over the test rows that it shares
with model `t`, and `cA ω s t` the sample covariance of the losses of the models `s` and `t` over these rows. Then `V`, a function of the test
losses alone, is integrable, the weighted error `∑ t, c t * (m ω t - r ω t)` has mean zero, and the mean of `V` is exactly its variance. No
symmetry of the fits and no stability is assumed, and the sample size is arbitrary. In the library: `reading_mean`, `dev_orth`, `dev_same`. -/
theorem variance_of_shared_tests {Z 𝒰 ι τ : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] [Fintype ι] [DecidableEq ι] [Fintype τ]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (W I : τ → Finset ι) (hW : ∀ t, Disjoint (W t) (I t)) (hA : ∀ s t, 2 ≤ (I s ∩ I t).card)
    (ℓ : ∀ t, (W t → Z) × 𝒰 × Z → ℝ) (hℓ : ∀ t, MemLp (ℓ t) 2 ((Measure.pi fun _ => P).prod (ν.prod P))) (c : τ → ℝ)
    (e : (ι → Z) × 𝒰 → τ → ι → ℝ) (he : ∀ ω t i, e ω t i = ℓ t (fun j => ω.1 j, ω.2, ω.1 i))
    (r m : (ι → Z) × 𝒰 → τ → ℝ) (hr : ∀ ω t, r ω t = ∫ ζ, ℓ t (fun j => ω.1 j, ω.2, ζ) ∂P)
    (hm : ∀ ω t, m ω t = (∑ i ∈ I t, e ω t i) / (I t).card)
    (mA cA : (ι → Z) × 𝒰 → τ → τ → ℝ) (hmA : ∀ ω s t, mA ω s t = (∑ i ∈ I s ∩ I t, e ω s i) / (I s ∩ I t).card)
    (hcA : ∀ ω s t, cA ω s t = (∑ i ∈ I s ∩ I t, (e ω s i - mA ω s t) * (e ω t i - mA ω t s)) / ((I s ∩ I t).card - 1))
    (V : (ι → Z) × 𝒰 → ℝ)
    (hV : ∀ ω, V ω = ∑ s, ∑ t, c s * c t * ((m ω s - mA ω s t) * (m ω t - mA ω t s)
      + (1 / (I s).card + 1 / (I t).card - 1 / (I s ∩ I t).card) * cA ω s t)) :
    Integrable V ((Measure.pi fun _ => P).prod ν) ∧
    ∫ ω, ∑ t, c t * (m ω t - r ω t) ∂(Measure.pi fun _ => P).prod ν = 0 ∧
    ∫ ω, V ω ∂(Measure.pi fun _ => P).prod ν = Var[fun ω => ∑ t, c t * (m ω t - r ω t); (Measure.pi fun _ => P).prod ν] := by
  have o : ∀ t, ∀ i ∈ I t, i ∉ W t := fun t i hi hw => Finset.disjoint_left.1 (hW t) hw hi
  have cI : ∀ t, ((I t).card : ℝ) ≠ 0 := fun t => by
    have := hA t t; rw [Finset.inter_self] at this; exact_mod_cast (show (I t).card ≠ 0 by omega)
  have ed : ∀ ω t i, e ω t i - r ω t = dev (ℓ t) P i ω := fun ω t i => by rw [he, hr]; rfl
  have L : ∀ t, ∀ i ∈ I t, MemLp (dev (ℓ t) P i) 2 ((Measure.pi fun _ => P).prod ν) := fun t i hi => memLp_dev (hℓ t) (o t i hi)
  -- the reading of each pair
  have R : ∀ s t, Integrable (fun ω => reading (I s) (I t) (fun i => e ω s i) fun i => e ω t i) ((Measure.pi fun _ => P).prod ν) ∧
      ∫ ω, reading (I s) (I t) (fun i => e ω s i) (fun i => e ω t i) ∂(Measure.pi fun _ => P).prod ν
        = (∫ ω, (∑ i ∈ I s, dev (ℓ s) P i ω) * ∑ i ∈ I t, dev (ℓ t) P i ω ∂(Measure.pi fun _ => P).prod ν) / ((I s).card * (I t).card) := by
    intro s t
    obtain ⟨a₀, ha₀⟩ : (I s ∩ I t).Nonempty := Finset.card_pos.1 (by have := hA s t; omega)
    exact reading_mean (e := fun i ω => e ω s i) (e' := fun i ω => e ω t i) (s := fun ω => r ω s) (s' := fun ω => r ω t)
      (γ := ∫ ω, dev (ℓ s) P a₀ ω * dev (ℓ t) P a₀ ω ∂(Measure.pi fun _ => P).prod ν) (hA s t) (L s) (L t)
      (fun i hi j hj hji => dev_orth (hℓ s) (hℓ t) (o s i (Finset.mem_inter.1 hi).1) (o t i (Finset.mem_inter.1 hi).2) (o t j hj) hji)
      (fun i hi j hj hij => by
        simp only [mul_comm (dev (ℓ s) P i _)]
        exact dev_orth (hℓ t) (hℓ s) (o t j (Finset.mem_inter.1 hj).2) (o s j (Finset.mem_inter.1 hj).1) (o s i hi) hij)
      (fun i hi => (dev_same (hℓ s) (hℓ t) (o s i (Finset.mem_inter.1 hi).1) (o t i (Finset.mem_inter.1 hi).2)).trans
        (dev_same (hℓ s) (hℓ t) (o s a₀ (Finset.mem_inter.1 ha₀).1) (o t a₀ (Finset.mem_inter.1 ha₀).2)).symm)
      (fun i _ ω => by rw [← ed]; ring) (fun i _ ω => by rw [← ed]; ring)
  have eV : V = fun ω => ∑ s, ∑ t, c s * c t * reading (I s) (I t) (fun i => e ω s i) fun i => e ω t i := funext fun ω => by
    rw [hV]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    unfold reading; rw [hcA, hm, hm, hmA, hmA, Finset.inter_comm (I t) (I s)]
  have es : ∀ ω t, m ω t - r ω t = (∑ i ∈ I t, dev (ℓ t) P i ω) / (I t).card := fun ω t => by
    have := cI t
    simp only [← ed, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hm]; field_simp
  have M : ∀ t, MemLp (fun ω => c t * (m ω t - r ω t)) 2 ((Measure.pi fun _ => P).prod ν) := fun t => by
    simp only [es, div_eq_mul_inv]
    exact ((memLp_finsetSum _ (L t)).mul_const _).const_mul _
  have z : ∫ ω, ∑ t, c t * (m ω t - r ω t) ∂(Measure.pi fun _ => P).prod ν = 0 := by
    rw [integral_finsetSum _ fun t _ => (M t).integrable one_le_two]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [es]
    rw [integral_const_mul, integral_div, integral_finsetSum _ fun i hi => (L t i hi).integrable one_le_two,
      Finset.sum_eq_zero fun i hi => dev_mean (hℓ t) (o t i hi), zero_div, mul_zero]
  have iV : ∀ s ∈ (univ : Finset τ), Integrable (fun ω => ∑ t, c s * c t * reading (I s) (I t) (fun i => e ω s i) fun i => e ω t i)
      ((Measure.pi fun _ => P).prod ν) := fun s _ => integrable_finsetSum _ fun t _ => (R s t).1.const_mul _
  refine ⟨by rw [eV]; exact integrable_finsetSum _ iV, z, ?_⟩
  rw [variance_of_integral_eq_zero (memLp_finsetSum _ fun t _ => M t).aestronglyMeasurable.aemeasurable z, eV, integral_finsetSum _ iV]
  simp only [sq]
  rw [Ladder.integral_sum_mul_sum univ univ (fun t _ => M t) fun t _ => M t]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ fun t _ => (R s t).1.const_mul _]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_const_mul, (R s t).2]
  have e2 : ∀ ω, c s * (m ω s - r ω s) * (c t * (m ω t - r ω t))
      = c s * c t * (((∑ i ∈ I s, dev (ℓ s) P i ω) * ∑ i ∈ I t, dev (ℓ t) P i ω) / ((I s).card * (I t).card)) := fun ω => by
    rw [es, es]; ring
  simp only [e2]
  rw [integral_const_mul, integral_div]

end DoubleDifference
