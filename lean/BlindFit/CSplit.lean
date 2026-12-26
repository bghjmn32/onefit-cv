import BlindFit.CSin
/-! # Block C, part 2: the two parts of the variance as averages over independent uniform points

The points are the `n` sample points and two further points. Both parts of the variance are sums of averages of products of
two losses. -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit.BlkC
variable {N K b : ℕ}

/-- The points: the sample and two further points. -/
abbrev Ix (K b : ℕ) := CVNet.Pt K b ⊕ Fin 2

/-- The law of independent uniform points. -/
noncomputable def ptsLaw (N K b : ℕ) : Measure (Ix K b → Fin N) := Measure.pi fun _ => unifPt N

instance [NeZero N] : IsProbabilityMeasure (ptsLaw N K b) := by unfold ptsLaw; infer_instance

/-- The loss of the model of fold `k` at the point `a`. -/
noncomputable def val (G : Tab N) (x : CVNet.Pt K b → Fin N) (k : Fin K) (a : Fin N) : ℝ :=
  Real.sin (fit ((K : ℝ) * b) G (rows x k ∅) a)

theorem look_le (G : Tab N) (x : CVNet.Pt K b → Fin N) (k : Fin K) (B : Finset (CVNet.Pt K b)) (a : Fin N) :
    |(look K b G).φ x k B a| ≤ 1 := Real.abs_sin_le_one _

/-- The average over the points of the product of the loss of fold `k` at the point `u` and the loss of fold `l` at the
point `w`. -/
noncomputable def avg (b : ℕ) (G : Tab N) (k l : Fin K) (u w : Ix K b) : ℝ :=
  ∫ y, val G (fun p => y (.inl p)) k (y u) * val G (fun p => y (.inl p)) l (y w) ∂ptsLaw N K b

/-- An average over the points is an iterated average over the sample and the two further points. -/
theorem integral_ptsLaw [NeZero N] (F : (CVNet.Pt K b → Fin N) → Fin N → Fin N → ℝ) :
    ∫ y, F (fun p => y (.inl p)) (y (.inr 0)) (y (.inr 1)) ∂ptsLaw N K b
      = ∫ x, ∫ ζ, ∫ ζ', F x ζ ζ' ∂unifPt N ∂unifPt N ∂CVNet.sampleLaw K b (unifPt N) := by
  have h1 := (measurePreserving_sumPiEquivProdPi (fun _ : Ix K b => unifPt N)).integral_comp'
    (fun z : (CVNet.Pt K b → Fin N) × (Fin 2 → Fin N) => F z.1 (z.2 0) (z.2 1))
  refine Eq.trans h1 ?_
  rw [integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h2 := (measurePreserving_finTwoArrow (unifPt N)).integral_comp' (fun z : Fin N × Fin N => F x z.1 z.2)
  refine Eq.trans h2 ?_
  rw [integral_prod _ Integrable.of_finite]

/-- The first part of the variance. -/
theorem Dn_eq [NeZero N] (G : Tab N) : (look K b G).Dn (unifPt N)
    = (∑ k : Fin K, (avg b G k k (.inr 0) (.inr 0) - avg b G k k (.inr 0) (.inr 1))) / K := by
  unfold CVNet.CVArray.Dn
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold avg
  rw [integral_ptsLaw (fun x ζ _ => val G x k ζ * val G x k ζ),
    integral_ptsLaw (fun x ζ ζ' => val G x k ζ * val G x k ζ'), ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∫ ζ, (val G x k ζ - ∫ ζ, val G x k ζ ∂unifPt N) ^ 2 ∂unifPt N
    = (∫ ζ, ∫ _ζ', val G x k ζ * val G x k ζ ∂unifPt N ∂unifPt N)
      - ∫ ζ, ∫ ζ', val G x k ζ * val G x k ζ' ∂unifPt N ∂unifPt N
  simp only [integral_const, integral_const_mul, integral_mul_const, probReal_univ, one_smul]
  generalize hm : ∫ ζ, val G x k ζ ∂unifPt N = m
  have e : ∀ ζ, (val G x k ζ - m) ^ 2 = val G x k ζ * val G x k ζ - 2 * m * val G x k ζ + m ^ 2 := by
    intro ζ; ring
  simp only [e]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, hm, integral_const, probReal_univ, one_smul]
  ring

/-- The mean of the product of two centred losses. -/
theorem integral_J_mul_J [NeZero N] (G : Tab N) (p q : CVNet.Pt K b) :
    ∫ x, (look K b G).J (unifPt N) x p ∅ * (look K b G).J (unifPt N) x q ∅ ∂CVNet.sampleLaw K b (unifPt N)
      = avg b G p.1 q.1 (.inl p) (.inl q) - avg b G p.1 q.1 (.inl p) (.inr 1)
        - avg b G p.1 q.1 (.inr 0) (.inl q) + avg b G p.1 q.1 (.inr 0) (.inr 1) := by
  unfold avg
  rw [integral_ptsLaw (fun x _ _ => val G x p.1 (x p) * val G x q.1 (x q)),
    integral_ptsLaw (fun x _ ζ' => val G x p.1 (x p) * val G x q.1 ζ'),
    integral_ptsLaw (fun x ζ _ => val G x p.1 ζ * val G x q.1 (x q)),
    integral_ptsLaw (fun x ζ ζ' => val G x p.1 ζ * val G x q.1 ζ'),
    ← integral_sub Integrable.of_finite Integrable.of_finite,
    ← integral_sub Integrable.of_finite Integrable.of_finite,
    ← integral_add Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show (val G x p.1 (x p) - ∫ ζ, val G x p.1 ζ ∂unifPt N) * (val G x q.1 (x q) - ∫ ζ, val G x q.1 ζ ∂unifPt N) = _
  simp only [integral_const, integral_const_mul, integral_mul_const, probReal_univ, one_smul]
  ring

/-- The second part of the variance. -/
theorem Cn_eq [NeZero N] (G : Tab N) : (look K b G).Cn (unifPt N)
    = (∑ p : CVNet.Pt K b, ∑ q : CVNet.Pt K b, if p.1 = q.1 then 0 else
        (avg b G p.1 q.1 (.inl p) (.inl q) - avg b G p.1 q.1 (.inl p) (.inr 1)
          - avg b G p.1 q.1 (.inr 0) (.inl q) + avg b G p.1 q.1 (.inr 0) (.inr 1))) / ((K : ℝ) * b) := by
  rw [(look K b G).Cn_eq (unifPt N) (look_le G)]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.1 = q.1
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rw [← (look K b G).integral_J_mul_diff (unifPt N) (look_le G) h, integral_J_mul_J]

#print axioms Dn_eq
#print axioms Cn_eq

end BlindFit.BlkC
