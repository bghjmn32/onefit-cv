import BlindFit.AGood
import EchoFit.DEqual
/-! # Good tables satisfy the conditions of the theorem on two more fits -/

open MeasureTheory ProbabilityTheory Finset PriceOfTable

namespace BlindFit.BlkA
variable {N K b : ℕ}

theorem tidy_mono {G : Tab N} {ℓ ℓ' : ℝ} (h0 : 0 ≤ ℓ) (h : ℓ ≤ ℓ') {x : CVNet.Pt K b → Fin N} (T : Tidy G ℓ x) :
    Tidy G ℓ' x where
  entry p j B hpj := (T.entry p j B hpj).trans (div_le_div_of_nonneg_right h (Real.sqrt_nonneg _))
  first k B c := (T.first k B c).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  second k B c := (T.second k B c).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

section
variable [NeZero N]

/-- The interface of the theorem on two more fits, for a table with bounded deletion differences. -/
def tablesOf {G : Tab N} {ℓ : ℝ} (m : ℕ) (h1 : 1 ≤ ℓ) (h2 : Real.log (Real.exp 1 * ((K : ℝ) * b)) ≤ ℓ ^ 2)
    (hT : (CVNet.sampleLaw K b (unifPt N)).real {x | ¬ Tidy G ℓ x} ≤ 1 / ((K : ℝ) * b) ^ 8)
    (hs : 1 / 4 ≤ (look K b G).s2 (unifPt N)) :
    EchoFit.DeletionTablesUpTo (look K b G) (unifPt N) 1 (1 / 4) 1 ℓ m where
  good := {x | Tidy G ℓ x}
  measurable_good := (Set.to_countable _).measurableSet
  bdd := look_bdd G
  prob := hT
  entry := fun _ hx p j B h _ => Tidy.entry hx p j B h
  first := fun _ hx k B _ c => Tidy.first hx k B c
  second := fun _ hx k B _ c => Tidy.second hx k B c
  one_le := h1
  log_le := h2
  nondeg := hs

/-- The model depends on the training points only through their multiset, so all pairs of folds are alike. -/
theorem equalPairs_look (G : Tab N) : EchoFit.EqualPairs (look K b G) (unifPt N) := by
  refine EchoFit.equalPairs_of_train (look K b G) (unifPt N)
    (fun S ζ => Real.sin ((S.map (G ζ)).sum / √((K : ℝ) * b))) fun x k ζ => ?_
  show Real.sin (fit ((K : ℝ) * b) G (rows x k ∅) ζ) = _
  rw [fit_rows, Multiset.map_map]
  simp only [Finset.notMem_empty, not_false_eq_true, and_true]
  rfl

/-- What a good table gives: the two parts of the variance are of constant order, and their ratio is close to
`cBar / dBar`. -/
theorem good_facts (hK : 2 ≤ K) (hb : 1 ≤ b) {G : Tab N} {ℓ ρ δ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (hδ : δ ≤ 1 / 40)
    (hG : G ∈ goodTab K b N ℓ ρ δ) :
    1 / 4 ≤ (look K b G).Dn (unifPt N) ∧ 1 / 4 ≤ (look K b G).s2 (unifPt N) ∧
      |(look K b G).Cn (unifPt N)| ≤ (look K b G).Dn (unifPt N) ∧
      |(look K b G).Cn (unifPt N) / (look K b G).Dn (unifPt N) - cBar K b ρ / dBar K| ≤ 8 * δ := by
  obtain ⟨-, g2, g3⟩ := hG
  have hd := dBar_ge hK
  obtain ⟨c1, c2⟩ := cBar_bounds hK hb h0 h1
  have hc0 : 0 ≤ cBar K b ρ := le_trans (by positivity) c1
  have hcd : cBar K b ρ ≤ 10 / 17 * dBar K := by
    refine c2.trans (mul_le_mul_of_nonneg_right ?_ (by linarith)); linarith
  obtain ⟨q1, q2⟩ := quotient_near (C := (look K b G).Cn (unifPt N)) hd hc0 (by linarith) (by linarith) g2 g3
  obtain ⟨a1, a2⟩ := abs_le.mp g2
  obtain ⟨a3, a4⟩ := abs_le.mp g3
  refine ⟨q1, ?_, abs_le.mpr ⟨by linarith, by linarith⟩, q2⟩
  rw [(CVNet.s2_decomp hK hb (unifPt N) (look K b G) (look_bdd G)).1]
  linarith

end

end BlindFit.BlkA
