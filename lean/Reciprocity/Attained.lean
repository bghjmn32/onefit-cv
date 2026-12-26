import Reciprocity.Attain
/-! # The curve and the reciprocal product of the sign learner -/

open MeasureTheory ProbabilityTheory Finset
open PriceOfTable (outFold card_outFold card_out_inter mem_outFold)

namespace Reciprocity

section Values
variable {Z : Type*} {ψ : Z → ℝ} {β : ℕ → ℝ} {L : ℕ} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
  {𝒰 : Type*} [MeasurableSpace 𝒰] {ν : Measure 𝒰} [IsProbabilityMeasure ν] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A A' : Finset ι} {i j : ι} {v : ℝ}

/-- The curve of the sign learner. -/
theorem ov_sign (mψ : Measurable ψ) (bψ : ∀ z, |ψ z| ≤ 1) (h0 : ∫ z, ψ z ∂P = 0) (hv : ∫ z, ψ z ^ 2 ∂P = v)
    (hβ : ∑ r ∈ range (L + 1), |β r| * L.choose r ≤ 1 / 2) {c : ℕ} (hc : c ≤ L) :
    ov (fun _ : 𝒰 => signRule ψ β L) P ν L c = v * ∑ r ∈ range (L + 1), (c.choose r : ℝ) * (β r ^ 2 * v ^ r) := by
  have iψ : Integrable ψ P := Integrable.of_bound mψ.aestronglyMeasurable 1 (Filter.Eventually.of_forall bψ)
  obtain ⟨A, A', hA, hA', hi⟩ := exists_sets hc
  rw [← ov_sets (sqAt_sign (𝒰 := 𝒰) (ν := ν) mψ bψ hβ) hA hA' hi]
  have e : ∀ q : (Fin L ⊕ Fin L → Z) × (𝒰 × Z),
      gl (fun _ : 𝒰 => signRule ψ β L) P q.2.1 (A.val.map q.1) q.2.2 * gl (fun _ : 𝒰 => signRule ψ β L) P q.2.1 (A'.val.map q.1) q.2.2
        = (mono ψ β A q.1 * mono ψ β A' q.1) * ψ q.2.2 ^ 2 := fun q => by
    rw [gl_sign iψ h0 (by rw [Multiset.card_map]; exact hA), gl_sign iψ h0 (by rw [Multiset.card_map]; exact hA'), esp_map, esp_map]
    ring
  simp only [e]
  have e2 : ∫ q : 𝒰 × Z, ψ q.2 ^ 2 ∂ν.prod P = v := by
    rw [← hv]; exact Ladder.mp_integral measurePreserving_snd (mψ.pow_const 2).aestronglyMeasurable
  rw [integral_prod_mul (fun x : Fin L ⊕ Fin L → Z => mono ψ β A x * mono ψ β A' x) fun q : 𝒰 × Z => ψ q.2 ^ 2, e2,
    mono_mul mψ bψ h0 hv, hi, mul_comm]
  congr 1
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun r _ hr => ?_
  rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.not.1 hr; omega), Nat.cast_zero, zero_mul]

omit [Fintype ι] in
/-- The pairs of sets that carry the reciprocal product. -/
lemma count_pairs (hi : i ∉ A) (hj : j ∉ A') (hij : j ∈ A) (hji : i ∈ A') (f : ℕ → ℕ → ℝ) :
    ∑ E ∈ A.powerset, ∑ E' ∈ A'.powerset, (if insert i E = insert j E' then f E.card E'.card else 0)
      = ∑ B ∈ (A ∩ A').powerset, f (B.card + 1) (B.card + 1) := by
  have hne : i ≠ j := fun h => hi (h ▸ hij)
  rw [← Finset.sum_product', ← Finset.sum_filter]
  have key : ∀ q ∈ (A.powerset ×ˢ A'.powerset).filter (fun q => insert i q.1 = insert j q.2),
      j ∈ q.1 ∧ q.2 = insert i (q.1.erase j) ∧ q.1.erase j ⊆ A ∩ A' := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
    have h3 := Finset.mem_powerset.1 h3
    have h4 := Finset.mem_powerset.1 h4
    have h5 : j ∈ q.1 := by
      have : j ∈ insert i q.1 := h2 ▸ Finset.mem_insert_self j q.2
      exact (Finset.mem_insert.1 this).resolve_left hne.symm
    have h6 : q.2 = insert i (q.1.erase j) := by
      rw [← Finset.erase_insert_of_ne hne, h2, Finset.erase_insert fun h => hj (h4 h)]
    refine ⟨h5, h6, fun k hk => Finset.mem_inter.2 ⟨h3 (Finset.mem_of_mem_erase hk), h4 ?_⟩⟩
    rw [h6]; exact Finset.mem_insert_of_mem hk
  refine Finset.sum_nbij' (fun q => q.1.erase j) (fun B => (insert j B, insert i B)) (fun q hq => ?_) (fun B hB => ?_)
    (fun q hq => ?_) (fun B hB => ?_) fun q hq => ?_
  · exact Finset.mem_powerset.2 (key q hq).2.2
  · have hB := Finset.mem_powerset.1 hB
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_powerset.2 ?_, Finset.mem_powerset.2 ?_⟩, Finset.insert_comm i j B⟩
    · exact Finset.insert_subset hij (hB.trans Finset.inter_subset_left)
    · exact Finset.insert_subset hji (hB.trans Finset.inter_subset_right)
  · obtain ⟨h1, h2, -⟩ := key q hq
    exact Prod.ext (Finset.insert_erase h1) h2.symm
  · have hB := Finset.mem_powerset.1 hB
    exact Finset.erase_insert fun h => hj (Finset.mem_inter.1 (hB h)).2
  · obtain ⟨h1, h2, h3⟩ := key q hq
    have h4 : (q.1.erase j).card + 1 = q.1.card := Finset.card_erase_add_one h1
    have h5 : q.2.card = (q.1.erase j).card + 1 := by
      rw [h2, Finset.card_insert_of_notMem fun h => hi (Finset.mem_inter.1 (h3 h)).1]
    rw [h5, h4]

/-- The reciprocal product of the sign learner. -/
theorem recip_sign (mψ : Measurable ψ) (bψ : ∀ z, |ψ z| ≤ 1) (h0 : ∫ z, ψ z ∂P = 0) (hv : ∫ z, ψ z ^ 2 ∂P = v)
    (hβ : ∑ r ∈ range (L + 1), |β r| * L.choose r ≤ 1 / 2) (hA : A.card = L) (hA' : A'.card = L) (hi : i ∉ A) (hj : j ∉ A')
    (hij : j ∈ A) (hji : i ∈ A') {m : ℕ} (hm : (A ∩ A').card = m) :
    recip (fun _ : 𝒰 => signRule ψ β L) P ν L m = ∑ r ∈ range (m + 1), (m.choose r : ℝ) * (β (r + 1) ^ 2 * v ^ (r + 2)) := by
  have iψ : Integrable ψ P := Integrable.of_bound mψ.aestronglyMeasurable 1 (Filter.Eventually.of_forall bψ)
  have i2 : ∀ E E' : Finset ι, Integrable (fun x : ι → Z => (β E.card * ∏ k ∈ insert i E, ψ (x k)) * (β E'.card * ∏ k ∈ insert j E', ψ (x k)))
      (Measure.pi fun _ : ι => P) := fun E E' =>
    ((PriceOfTable.integrable_prod_psi mψ bψ (insert i E) (insert j E')).const_mul (β E.card * β E'.card)).congr
      (Filter.Eventually.of_forall fun x => by ring)
  have e2 : ∀ E ∈ A.powerset, ∀ E' ∈ A'.powerset, ∫ x : ι → Z, (β E.card * ∏ k ∈ insert i E, ψ (x k))
        * (β E'.card * ∏ k ∈ insert j E', ψ (x k)) ∂(Measure.pi fun _ => P)
      = if insert i E = insert j E' then β E.card * β E'.card * v ^ (E.card + 1) else 0 := fun E hE E' _ => by
    have : ∀ x : ι → Z, (β E.card * ∏ k ∈ insert i E, ψ (x k)) * (β E'.card * ∏ k ∈ insert j E', ψ (x k))
        = (β E.card * β E'.card) * ((∏ k ∈ insert i E, ψ (x k)) * ∏ k ∈ insert j E', ψ (x k)) := fun x => by ring
    simp only [this]
    rw [integral_const_mul, PriceOfTable.int_prod_psi h0, hv,
      Finset.card_insert_of_notMem fun h => hi (Finset.mem_powerset.1 hE h)]
    split_ifs <;> ring
  have e3 : ∀ q : (ι → Z) × 𝒰, held (fun _ : 𝒰 => signRule ψ β L) P A i q * held (fun _ : 𝒰 => signRule ψ β L) P A' j q
      = ∑ E ∈ A.powerset, ∑ E' ∈ A'.powerset, (β E.card * ∏ k ∈ insert i E, ψ (q.1 k)) * (β E'.card * ∏ k ∈ insert j E', ψ (q.1 k)) :=
    fun q => by
    unfold held
    rw [gl_sign iψ h0 (by rw [Multiset.card_map]; exact hA), gl_sign iψ h0 (by rw [Multiset.card_map]; exact hA'), esp_map, esp_map,
      ← Finset.sum_mul_sum]
    unfold mono
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun E hE => ?_
      rw [Finset.prod_insert fun h => hi (Finset.mem_powerset.1 hE h)]; ring
    · refine Finset.sum_congr rfl fun E hE => ?_
      rw [Finset.prod_insert fun h => hj (Finset.mem_powerset.1 hE h)]; ring
  rw [← pair_eq (sqAt_sign (𝒰 := 𝒰) (ν := ν) mψ bψ hβ) hA hA' hi hj hij hji hm]
  simp only [e3]
  rw [Ladder.mp_integral (measurePreserving_fst (μ := Measure.pi fun _ : ι => P) (ν := ν)) (f := fun x : ι → Z =>
      ∑ E ∈ A.powerset, ∑ E' ∈ A'.powerset, (β E.card * ∏ k ∈ insert i E, ψ (x k)) * (β E'.card * ∏ k ∈ insert j E', ψ (x k)))
      (integrable_finsetSum _ fun E _ => integrable_finsetSum _ fun E' _ => i2 E E').aestronglyMeasurable,
    integral_finsetSum _ fun E _ => integrable_finsetSum _ fun E' _ => i2 E E',
    Finset.sum_congr rfl fun E hE => (integral_finsetSum _ fun E' _ => i2 E E').trans
      (Finset.sum_congr rfl fun E' hE' => e2 E hE E' hE'),
    count_pairs hi hj hij hji fun a b => β a * β b * v ^ (a + 1),
    Finset.sum_powerset_apply_card (fun r => β (r + 1) * β (r + 1) * v ^ (r + 1 + 1)), hm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [nsmul_eq_mul, sq]

end Values

end Reciprocity
