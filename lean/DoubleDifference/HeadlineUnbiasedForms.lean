import DoubleDifference.Assemble
/-! # Headline: a whole class of quadratic forms of the losses is unbiased for the reciprocal covariance

The statement uses nothing but Mathlib. -/

open MeasureTheory ProbabilityTheory Finset
open Reciprocity (SqAt held gl ov recip)

namespace DoubleDifference

attribute [local irreducible] gl

/-- **A whole class of unbiased readings.** The `n = K b` rows `ω.1` are independent with law `P`, all models use one seed `ω.2`, and the learner
`loss u S z` is symmetric in its training rows `S` and square integrable at training size `L = (K - 1) b`. There are `R ≥ 2` rounds of `K` folds;
`f r i` is the fold of the row `i` in round `r`, and each two folds of two different rounds have exactly `a = b / K` rows in common. `e ω r i` is the
loss at the held-out row `i` in round `r` and `J ω r i` this loss minus the risk of the same model; `δ r i j` is one if round `r` separates the rows
`i` and `j` and zero otherwise. Take any numbers `Q i j r s` such that nothing changes when a constant is added to all losses of one row (`hrow`,
`hcol`), such that the two total sums of the diagonal entries vanish (`hdiag`, `hdiag'`), and with the normalisation `hone`. Then the mean of
`∑ i ≠ j, ∑ r s, Q i j r s * e r i * e s j` is exactly the covariance of `J ω r i` and `J ω s j` for two rows that the rounds `r ≠ s` both separate,
whatever the learner is. In the library: `pair_moments`. -/
theorem quadratic_forms_unbiased {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]
    (P : Measure Z) [IsProbabilityMeasure P] (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    (K R a b n L : ℕ) (hR : 2 ≤ R) (hb : b = K * a) (hn : n = K * b) (hL : L = (K - 1) * b)
    (loss : 𝒰 → Multiset Z → Z → ℝ)
    (hmeas : Measurable fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2)
    (hsq : MemLp (fun q : 𝒰 × (Fin L → Z) × Z => loss q.1 (univ.val.map q.2.1) q.2.2) 2
      (ν.prod ((Measure.pi fun _ : Fin L => P).prod P)))
    (f : Fin R → Fin n → Fin K) (hf : ∀ r s, r ≠ s → ∀ k l, (univ.filter fun i => f r i = k ∧ f s i = l).card = a)
    (e J : (Fin n → Z) × 𝒰 → Fin R → Fin n → ℝ)
    (he : ∀ ω r i, e ω r i = loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) (ω.1 i))
    (hJ : ∀ ω r i, J ω r i = e ω r i - ∫ ζ, loss ω.2 ((univ.filter fun j => f r j ≠ f r i).val.map ω.1) ζ ∂P)
    (δ : Fin R → Fin n → Fin n → ℝ) (hδ : ∀ r i j, δ r i j = if f r i = f r j then 0 else 1)
    (Q : Fin n → Fin n → Fin R → Fin R → ℝ) (hrow : ∀ i j r, ∑ s, Q i j r s = 0) (hcol : ∀ i j s, ∑ r, Q i j r s = 0)
    (hdiag : ∑ i, ∑ j with j ≠ i, ∑ r, Q i j r r = 0) (hdiag' : ∑ i, ∑ j with j ≠ i, ∑ r, δ r i j * Q i j r r = 0)
    (hone : ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (δ r i j * δ s i j) = 1) :
    Integrable (fun ω => ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (e ω r i * e ω s j)) ((Measure.pi fun _ => P).prod ν) ∧
    ∀ r s i j, r ≠ s → f r i ≠ f r j → f s i ≠ f s j → ∫ ω, J ω r i * J ω s j ∂(Measure.pi fun _ => P).prod ν
      = ∫ ω, ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (e ω r i * e ω s j) ∂(Measure.pi fun _ => P).prod ν := by
  subst hb hL
  have hs : SqAt loss P ν ((K - 1) * (K * a)) := ⟨hmeas, hsq⟩
  have hB : Balanced f a := hf
  obtain ⟨w, χ, α, β, hM⟩ := pair_moments hs hB hR
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = recip loss P ν ((K - 1) * (K * a)) ((K - 1) * (K * a) - (K * a - a)) := ⟨_, rfl⟩
  rw [← hγ] at hM
  have ee : ∀ r i ω, e ω r i = ls loss f r i ω := fun r i ω => he ω r i
  have eJ : ∀ r i ω, J ω r i = held loss P (tr f r (f r i)) i ω := fun r i ω => by rw [hJ, he]; unfold held gl; rfl
  have m := ls_sq hs hB hR
  simp only [ee]
  have i1 : ∀ i j r s, Integrable (fun ω => Q i j r s * (ls loss f r i ω * ls loss f s j ω)) ((Measure.pi fun _ => P).prod ν) :=
    fun i j r s => (Ladder.int_mul (m r i) (m s j)).const_mul _
  have i2 : ∀ i j r, Integrable (fun ω => ∑ s, Q i j r s * (ls loss f r i ω * ls loss f s j ω)) ((Measure.pi fun _ => P).prod ν) :=
    fun i j r => integrable_finsetSum _ fun s _ => i1 i j r s
  have i3 : ∀ i j, Integrable (fun ω => ∑ r, ∑ s, Q i j r s * (ls loss f r i ω * ls loss f s j ω)) ((Measure.pi fun _ => P).prod ν) :=
    fun i j => integrable_finsetSum _ fun r _ => i2 i j r
  have i4 : ∀ i, Integrable (fun ω => ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (ls loss f r i ω * ls loss f s j ω)) ((Measure.pi fun _ => P).prod ν) :=
    fun i => integrable_finsetSum _ fun j _ => i3 i j
  have v : ∀ i j, j ≠ i → ∫ ω, ∑ r, ∑ s, Q i j r s * (ls loss f r i ω * ls loss f s j ω) ∂(Measure.pi fun _ => P).prod ν
      = γ * (∑ r, ∑ s, Q i j r s * (δ r i j * δ s i j)) + α * (∑ r, Q i j r r) + β * ∑ r, δ r i j * Q i j r r := by
    intro i j hij
    rw [integral_finsetSum _ fun r _ => i2 i j r, Finset.sum_congr rfl fun r _ => by
      rw [integral_finsetSum _ fun s _ => i1 i j r s, Finset.sum_congr rfl fun s _ => by rw [integral_const_mul, hM i j hij.symm r s]]]
    have ed : ∀ r, apart f i j r = δ r i j := fun r => (hδ r i j).symm
    simp only [ed]
    have r0 : ∀ r s, Q i j r s * (w + χ * (δ r i j + δ s i j) + γ * (δ r i j * δ s i j) + if r = s then α + β * δ r i j else 0)
        = (w + χ * δ r i j) * Q i j r s + χ * δ s i j * Q i j r s + γ * (Q i j r s * (δ r i j * δ s i j))
          + (if r = s then α * Q i j r s + β * (δ r i j * Q i j r s) else 0) := fun r s => by split_ifs <;> ring
    have z1 : ∑ r, ∑ s, (w + χ * δ r i j) * Q i j r s = 0 := Finset.sum_eq_zero fun r _ => by rw [← Finset.mul_sum, hrow, mul_zero]
    have z2 : ∑ r, ∑ s, χ * δ s i j * Q i j r s = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun s _ => by rw [← Finset.mul_sum, hcol, mul_zero]
    simp only [r0, Finset.sum_add_distrib]
    rw [z1, z2]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  refine ⟨integrable_finsetSum _ fun i _ => i4 i, fun r s i j hrs hi hj => ?_⟩
  have t : ∫ ω, ∑ i, ∑ j with j ≠ i, ∑ r, ∑ s, Q i j r s * (ls loss f r i ω * ls loss f s j ω) ∂(Measure.pi fun _ => P).prod ν = γ := by
    rw [integral_finsetSum _ fun i _ => i4 i, Finset.sum_congr rfl fun i _ => by
      rw [integral_finsetSum _ fun j _ => i3 i j, Finset.sum_congr rfl fun j hj => v i j (Finset.mem_filter.1 hj).2]]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hone, hdiag, hdiag']; ring
  rw [t, hγ]
  simp only [eJ]
  exact Reciprocity.pair_eq hs (hB.tr_card hR _ _) (hB.tr_card hR _ _) notMem_tr notMem_tr (mem_tr.2 (Ne.symm hi)) (mem_tr.2 hj)
    (hB.shared hR hrs _ _)

end DoubleDifference
