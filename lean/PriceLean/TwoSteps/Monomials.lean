import PriceLean.AttainUp
/-! # Within-fold variance and cross-fold covariance of a rule whose centred loss is a sum of monomials

If the centred loss at `p` is `c` times the sum of the monomials of degree `r + 1` in the training points, times the
value at the test point, then `D = c² C(L, r+1)` and `C = c² L C((K-2)b, r)` with `L = (K-1)b`. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {Z : Type*} {K b : ℕ}

/-- The count behind the covariance, for monomials of any degree `r + 1`: the monomials of two test points
from different folds share `C((K-2)b, r)` index sets. (`PriceOfTable.count_shared` is the case `r = K - 2`.) -/
lemma count_shared_deg (r : ℕ) (p q : Pt K b) :
    ∑ G ∈ (outFold K b p.1).powersetCard (r + 1), ∑ G' ∈ (outFold K b q.1).powersetCard (r + 1),
      (if insert p G = insert q G' then (1 : ℝ) else 0)
      = if p = q then (((K - 1) * b).choose (r + 1) : ℝ)
        else if p.1 = q.1 then 0 else (((K - 2) * b).choose r : ℝ) := by
  by_cases hpq : p = q
  · subst hpq
    rw [ite_eq_left rfl]
    have inner : ∀ G ∈ (outFold K b p.1).powersetCard (r + 1),
        ∑ G' ∈ (outFold K b p.1).powersetCard (r + 1), (if insert p G = insert p G' then (1 : ℝ) else 0)
          = 1 := by
      intro G hG
      rw [Finset.sum_eq_single_of_mem G hG]
      · simp
      · intro G' hG' hne
        rw [ite_eq_right]
        intro e
        have h1 : p ∉ G := fun h => notMem_outFold p ((Finset.mem_powersetCard.1 hG).1 h)
        have h2 : p ∉ G' := fun h => notMem_outFold p ((Finset.mem_powersetCard.1 hG').1 h)
        apply hne
        rw [← Finset.erase_insert h2, ← e, Finset.erase_insert h1]
    rw [Finset.sum_congr rfl inner, Finset.sum_const, Finset.card_powersetCard, card_outFold]
    simp
  rw [ite_eq_right hpq]
  by_cases hf : p.1 = q.1
  · rw [ite_eq_left hf]
    refine Finset.sum_eq_zero fun G hG => Finset.sum_eq_zero fun G' _ => ite_eq_right fun e => ?_
    have : q ∈ insert p G := e ▸ Finset.mem_insert_self q G'
    rcases Finset.mem_insert.1 this with t | t
    · exact hpq t.symm
    · exact mem_outFold.1 ((Finset.mem_powersetCard.1 hG).1 t) hf.symm
  rw [ite_eq_right hf, ← Finset.sum_product', Finset.sum_boole]
  norm_cast
  rw [← card_out_inter (b := b) hf, ← Finset.card_powersetCard]
  have hq : q ∈ outFold K b p.1 := mem_outFold.2 (Ne.symm hf)
  have hp : p ∈ outFold K b q.1 := mem_outFold.2 hf
  symm
  refine Finset.card_nbij' (fun H => (insert q H, insert p H)) (fun x => x.1.erase q) ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.1 hH
    have qH : q ∉ H := fun h => notMem_outFold q (Finset.mem_inter.1 (hs h)).2
    have pH : p ∉ H := fun h => notMem_outFold p (Finset.mem_inter.1 (hs h)).1
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_powersetCard, mem_ofPred_eq]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Finset.insert_comm p q H⟩
    · exact Finset.insert_subset hq fun x hx => (Finset.mem_inter.1 (hs hx)).1
    · rw [Finset.card_insert_of_notMem qH, hc]
    · exact Finset.insert_subset hp fun x hx => (Finset.mem_inter.1 (hs hx)).2
    · rw [Finset.card_insert_of_notMem pH, hc]
  · rintro ⟨G, G'⟩ hx
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_powersetCard, mem_ofPred_eq] at hx
    obtain ⟨⟨⟨hG, cG⟩, ⟨hG', cG'⟩⟩, e⟩ := hx
    have qG : q ∈ G := by
      have : q ∈ insert p G := e ▸ Finset.mem_insert_self q G'
      rcases Finset.mem_insert.1 this with t | t
      · exact absurd t.symm hpq
      · exact t
    refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩)
    · obtain ⟨hxq, hxG⟩ := Finset.mem_erase.1 hx
      refine Finset.mem_inter.2 ⟨hG hxG, ?_⟩
      have : x ∈ insert q G' := e ▸ Finset.mem_insert_of_mem hxG
      rcases Finset.mem_insert.1 this with t | t
      · exact absurd t hxq
      · exact hG' t
    · show (G.erase q).card = r
      rw [Finset.card_erase_of_mem qG, cG]; omega
  · intro H hH
    obtain ⟨hs, _⟩ := Finset.mem_powersetCard.1 hH
    have qH : q ∉ H := fun h => notMem_outFold q (Finset.mem_inter.1 (hs h)).2
    exact Finset.erase_insert qH
  · rintro ⟨G, G'⟩ hx
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_powersetCard, mem_ofPred_eq] at hx
    obtain ⟨⟨⟨hG, cG⟩, ⟨hG', cG'⟩⟩, e⟩ := hx
    have qG : q ∈ G := by
      have : q ∈ insert p G := e ▸ Finset.mem_insert_self q G'
      rcases Finset.mem_insert.1 this with t | t
      · exact absurd t.symm hpq
      · exact t
    have qG' : q ∉ G' := fun h => notMem_outFold q (hG' h)
    have e1 : insert q (G.erase q) = G := Finset.insert_erase qG
    refine Prod.ext e1 ?_
    show insert p (G.erase q) = G'
    rw [← Finset.erase_insert_of_ne hpq, e, Finset.erase_insert qG']

variable [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]

/-- Products of two monomials are integrable if the variable is square integrable. -/
lemma integrable_prod_psi_two {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : Z → ℝ} (h2 : MemLp ψ 2 P) (G₁ G₂ : Finset ι) :
    Integrable (fun x : ι → Z => (∏ i ∈ G₁, ψ (x i)) * ∏ i ∈ G₂, ψ (x i)) (Measure.pi fun _ => P) := by
  let f : ι → Z → ℝ := fun i z => (if i ∈ G₁ then ψ z else 1) * (if i ∈ G₂ then ψ z else 1)
  have e : (fun x : ι → Z => (∏ i ∈ G₁, ψ (x i)) * ∏ i ∈ G₂, ψ (x i)) = fun x => ∏ i, f i (x i) := funext fun x => by
    simp only [f, Finset.prod_mul_distrib, Fintype.prod_ite_mem]
  rw [e]
  refine Integrable.fintype_prod (f := f) fun i => ?_
  have h1 : Integrable ψ P := h2.integrable one_le_two
  by_cases i1 : i ∈ G₁ <;> by_cases i2 : i ∈ G₂
  · have : f i = fun z => ψ z * ψ z := by funext z; simp [f, i1, i2]
    rw [this]; exact h2.integrable_mul h2
  · have : f i = ψ := by funext z; simp [f, i1, i2]
    rw [this]; exact h1
  · have : f i = ψ := by funext z; simp [f, i1, i2]
    rw [this]; exact h1
  · have : f i = fun _ => 1 := by funext z; simp [f, i1, i2]
    rw [this]; exact integrable_const _

/-- Second moments of the centred loss. -/
lemma mono_cov {ψ : Z → ℝ} (h2 : MemLp ψ 2 P) (h0 : ∫ z, ψ z ∂P = 0) (h1 : ∫ z, ψ z ^ 2 ∂P = 1) {ℓ : Rule Z} {c : ℝ} {r : ℕ}
    (H : ∀ p : Pt K b, ∀ᵐ x ∂sampleLaw K b P, resid ℓ P x p
      = c * ∑ E ∈ (outFold K b p.1).powersetCard (r + 1), ∏ i ∈ insert p E, ψ (x i)) (p q : Pt K b) :
    ∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P
      = c ^ 2 * (if p = q then (((K - 1) * b).choose (r + 1) : ℝ)
            else if p.1 = q.1 then 0 else (((K - 2) * b).choose r : ℝ)) := by
  have e : ∀ᵐ x ∂sampleLaw K b P, resid ℓ P x p * resid ℓ P x q
      = c ^ 2 * ∑ G ∈ (outFold K b p.1).powersetCard (r + 1), ∑ G' ∈ (outFold K b q.1).powersetCard (r + 1),
          (∏ i ∈ insert p G, ψ (x i)) * ∏ i ∈ insert q G', ψ (x i) := by
    filter_upwards [H p, H q] with x hp hq
    rw [hp, hq, ← Finset.sum_mul_sum]; ring
  rw [integral_congr_ae e]
  unfold sampleLaw
  rw [integral_const_mul, integral_finsetSum _ fun G _ => integrable_finsetSum _ fun G' _ =>
    integrable_prod_psi_two h2 _ _]
  have e1 : ∀ G ∈ (outFold K b p.1).powersetCard (r + 1),
      ∫ x : Pt K b → Z, ∑ G' ∈ (outFold K b q.1).powersetCard (r + 1),
        (∏ i ∈ insert p G, ψ (x i)) * ∏ i ∈ insert q G', ψ (x i) ∂(Measure.pi fun _ => P)
      = ∑ G' ∈ (outFold K b q.1).powersetCard (r + 1), (if insert p G = insert q G' then (1 : ℝ) else 0) :=
    fun G _ => by
      rw [integral_finsetSum _ fun G' _ => integrable_prod_psi_two h2 _ _]
      refine Finset.sum_congr rfl fun G' _ => ?_
      rw [int_prod_psi h0, h1, one_pow]
  rw [Finset.sum_congr rfl e1, count_shared_deg r p q]

/-- `D` and `C` of a rule whose centred loss is a multiple of the sum of the monomials of degree `r + 1`. -/
theorem mono_Dn_Cn (hK : 2 ≤ K) (hb : 1 ≤ b) {ψ : Z → ℝ} (h2 : MemLp ψ 2 P) (h0 : ∫ z, ψ z ∂P = 0) (h1 : ∫ z, ψ z ^ 2 ∂P = 1)
    {ℓ : Rule Z} {c : ℝ} {r : ℕ} (H : ∀ p : Pt K b, ∀ᵐ x ∂sampleLaw K b P, resid ℓ P x p
      = c * ∑ E ∈ (outFold K b p.1).powersetCard (r + 1), ∏ i ∈ insert p E, ψ (x i)) :
    Dn K b ℓ P = c ^ 2 * (((K - 1) * b).choose (r + 1) : ℝ) ∧
      Cn K b ℓ P = c ^ 2 * ((((K - 1) * b : ℕ) : ℝ) * (((K - 2) * b).choose r : ℝ)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · unfold Dn
    have e : ∀ p : Pt K b, ∫ x, resid ℓ P x p ^ 2 ∂sampleLaw K b P
        = c ^ 2 * (((K - 1) * b).choose (r + 1) : ℝ) := fun p => by
      have := mono_cov h2 h0 h1 H p p
      rw [ite_eq_left rfl] at this
      exact (integral_congr_ae (ae_of_all _ fun x => pow_two _)).trans this
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  · unfold Cn
    have e : ∀ p q : Pt K b, (if p.1 = q.1 then 0 else
        ∫ x, resid ℓ P x p * resid ℓ P x q ∂sampleLaw K b P)
        = if p.1 = q.1 then 0 else c ^ 2 * (((K - 2) * b).choose r : ℝ) := fun p q => by
      by_cases hf : p.1 = q.1
      · simp [hf]
      · have hpq : p ≠ q := fun h => hf (by rw [h])
        rw [ite_eq_right hf, ite_eq_right hf, mono_cov h2 h0 h1 H p q, ite_eq_right hpq, ite_eq_right hf]
    have e' : ∀ p : Pt K b, (∑ q : Pt K b, if p.1 = q.1 then 0 else c ^ 2 * (((K - 2) * b).choose r : ℝ))
        = (((K - 1) * b : ℕ) : ℝ) * (c ^ 2 * (((K - 2) * b).choose r : ℝ)) := fun p => by
      rw [← card_outFold (b := b) p.1, ← nsmul_eq_mul, ← Finset.sum_const]
      unfold outFold
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hf : p.1 = q.1
      · simp [hf]
      · simp [hf, Ne.symm hf]
    simp only [e, e', Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

end PriceOfTable
