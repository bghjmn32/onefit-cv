import Secret.RawResid
import Secret.RecordBlock
/-! # Most raw data are good -/

open MeasureTheory ProbabilityTheory Finset
open CVNet (Pt sampleLaw GDSpec)
open NetPrice (gs dot)
open scoped ENNReal NNReal

namespace Secret

/-- **Raw-data block.** -/
theorem rawBlock : RawBlock := by
  intro K hK ρ hρ
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set R : ℝ := 48 * (K : ℝ) ^ 2 / ρ + 1 with hRd
  have hR0 : 0 ≤ 48 * (K : ℝ) ^ 2 / ρ := by positivity
  have hR : 1 ≤ R := by linarith
  refine ⟨R, by linarith, 1, one_pos, fun e0 _ _ => ⟨1, fun κ hκ => ⟨κ, fun b hb => ?_⟩⟩⟩
  have S : Big K b (dim K b κ) κ := ⟨hK, hκ, hb, dim_cast hK⟩
  have i0 : IsProbabilityMeasure (dataLaw K b (dim K b κ)) := isProb_dataLaw
  set η : ℝ := 12 / R with hη
  have hη0 : 0 ≤ η := by positivity
  set G1 : Fin K → Fin K → Set (Pt K b → Raw (dim K b κ)) := fun m p => {x | ¬ |dot (gv x m) (gv x p) - if m = p then 1 else 0| ≤ R / κ} with hG1
  set G2 : Fin K → Fin K → Set (Pt K b → Raw (dim K b κ)) := fun k m => {x | ¬ (m ≠ k →
    dot (fun j => gv x m j - mkT x k (qv x m) j) (fun j => gv x m j - mkT x k (qv x m) j) ≤ R / κ)} with hG2
  set G3 : Fin K → Set (Pt K b → Raw (dim K b κ)) := fun m => {x | ¬ dot (qv x m) (qv x m) ≤ R / (κ : ℝ) ^ 2} with hG3
  set G4 : Fin K → Set (Pt K b → Raw (dim K b κ)) := fun l => {x | ¬ dot (mk x l (fv x l)) (mk x l (fv x l)) ≤ R * κ * (dim K b κ : ℕ)} with hG4
  have hsub : {x : Pt K b → Raw (dim K b κ) | ¬ RawGood R κ x} ⊆ (⋃ m, ⋃ p, G1 m p) ∪ ((⋃ k, ⋃ m, G2 k m) ∪ ((⋃ m, G3 m) ∪ ⋃ l, G4 l)) := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, hG1, hG2, hG3, hG4, Set.mem_ofPred_eq, not_not] at hcon
    obtain ⟨c1, c2, c3, c4⟩ := hcon
    exact hx ⟨c1, c2, c3, c4⟩
  have one : ∀ G : Fin K → Set (Pt K b → Raw (dim K b κ)), ∀ v : ℝ, (∀ m, (dataLaw K b (dim K b κ)).real (G m) ≤ v) →
      (dataLaw K b (dim K b κ)).real (⋃ m, G m) ≤ K * v := by
    intro G v hG
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun m _ => hG m).trans (le_of_eq ?_))
    simp
  have u1 := one _ _ fun m => one _ _ fun p => gram_raw S hR m p
  have u2 := one _ _ fun k => one _ _ fun m => resid_raw S hR k m
  have u3 := one _ _ fun m => probe_raw S hR m
  have u4 := one _ _ fun l => held_raw S hR l
  have tot : (K : ℝ) * (K * η) + (K * (K * η) + (K * η + K * η)) ≤ ρ := by
    have h1 : (K : ℝ) * (K * η) + (K * (K * η) + (K * η + K * η)) ≤ 4 * (K : ℝ) ^ 2 * η := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K) hη0]
    have h2 : 4 * (K : ℝ) ^ 2 * η ≤ ρ := by
      rw [hη, ← mul_div_assoc, div_le_iff₀ (by linarith)]
      have h3 : ρ * R = 48 * (K : ℝ) ^ 2 + ρ := by rw [hRd]; field_simp
      rw [h3]; linarith
    exact h1.trans h2
  refine (measureReal_mono hsub).trans (le_trans ?_ tot)
  refine (measureReal_union_le _ _).trans (add_le_add u1 ?_)
  refine (measureReal_union_le _ _).trans (add_le_add u2 ?_)
  exact (measureReal_union_le _ _).trans (add_le_add u3 u4)

end Secret
