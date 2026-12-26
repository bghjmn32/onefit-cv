import Reciprocity.SurplusMeans
/-! # The parts add up to the centred loss, and each has mean zero over each of its rows

These are the two facts that make the parts an orthogonal decomposition. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity.Surplus

/-- The alternating sums over the subsets of `A`, summed over all sets `A`, give the value at the full set. -/
lemma sum_parts {L : ℕ} (F : Finset (Fin L) → ℝ) : ∑ A : Finset (Fin L), ∑ B : Finset (Fin A.card),
    (-1 : ℝ) ^ (A.card - B.card) * F (B.map (A.orderEmbOfFin rfl).toEmbedding) = F univ := by
  have h1 : ∀ A : Finset (Fin L), ∑ B : Finset (Fin A.card), (-1 : ℝ) ^ (A.card - B.card) * F (B.map (A.orderEmbOfFin rfl).toEmbedding)
      = ∑ C : Finset (Fin L), if C ⊆ A then (-1 : ℝ) ^ (A.card - C.card) * F C else 0 := fun A => by
    rw [← Finset.sum_filter, show (univ.filter fun C : Finset (Fin L) => C ⊆ A) = A.powerset by ext; simp]
    refine Finset.sum_bij (fun B _ => B.map (A.orderEmbOfFin rfl).toEmbedding) (fun B _ => Finset.mem_powerset.2 fun x hx => ?_)
      (fun B _ B' _ h => Finset.map_injective _ h) (fun C hC => ?_) fun B _ => by rw [Finset.card_map]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.orderEmbOfFin_mem A rfl k
    · have hC' : C ⊆ (univ : Finset (Fin A.card)).map (A.orderEmbOfFin rfl).toEmbedding := by
        rw [Finset.map_orderEmbOfFin_univ]; exact Finset.mem_powerset.1 hC
      obtain ⟨B, -, rfl⟩ := Finset.subset_map_iff.1 hC'
      exact ⟨B, Finset.mem_univ _, rfl⟩
  have h2 : ∀ C : Finset (Fin L), ∑ A : Finset (Fin L), (if C ⊆ A then (-1 : ℝ) ^ (A.card - C.card) * F C else 0)
      = (if C = univ then 1 else 0) * ((-1 : ℝ) ^ (L - C.card) * F C) := fun C => by
    rw [← alt_above C, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hCA : C ⊆ A
    · have a1 := Finset.card_le_card hCA
      have a2 := Finset.card_le_univ A
      rw [Fintype.card_fin] at a2
      rw [ite_eq_left hCA, ite_eq_left hCA, ← mul_assoc, ← pow_add, show L - A.card + (L - C.card) = 2 * (L - A.card) + (A.card - C.card) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [ite_eq_right hCA, ite_eq_right hCA, zero_mul]
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun C _ => h2 C, Finset.sum_eq_single_of_mem univ (Finset.mem_univ _)]
  · simp
  · intro C _ hC
    rw [ite_eq_right hC, zero_mul]

section Split
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰] {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰}
  [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n r j : ℕ} {ι : Type*} [Fintype ι]

omit [MeasurableSpace 𝒰] in
/-- The parts over all sets of training rows add up to the centred loss. -/
theorem parts_sum (u : 𝒰) (t : Fin n → Z) (z : Z) :
    ∑ A : Finset (Fin n), part Q P n A.card u (t ∘ A.orderEmbOfFin rfl) z = gl Q P u (rows t) z := by
  have e := sum_parts fun C : Finset (Fin n) => avg Q P (n - C.card) u (C.val.map t) z
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, avg_zero] at e
  rw [← e]
  refine Finset.sum_congr rfl fun A _ => ?_
  unfold part
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.card_map, Finset.map_val, Multiset.map_map]
  rfl

/-- A mean of the centred loss has mean zero over the scored row. -/
lemma avg_mean (h : SqAt Q P ν n) (A : Finset ι) (hA : A.card + r = n) : ∀ᵐ q : 𝒰 × (ι → Z) ∂ν.prod (Measure.pi fun _ => P),
    Integrable (fun z => avg Q P r q.1 (A.val.map q.2) z) P ∧ ∫ z, avg Q P r q.1 (A.val.map q.2) z ∂P = 0 := by
  have mp := ((measurePreserving_prodAssoc ν (Measure.pi fun _ : ι => P) P).prod (MeasurePreserving.id (Measure.pi fun _ : Fin r => P))).comp
    (Ladder.mp_assoc' (ν.prod (Measure.pi fun _ : ι => P)) P (Measure.pi fun _ : Fin r => P))
  have g := mp.integrable_comp_of_integrable ((avg_facts h A hA).2.integrable one_le_two)
  filter_upwards [g.prod_right_ae] with q hq
  have hq' : Integrable (fun y : Z × (Fin r → Z) => gl Q P q.1 (A.val.map q.2 + rows y.2) y.1) (P.prod (Measure.pi fun _ => P)) := hq
  refine ⟨hq'.integral_prod_left, ?_⟩
  unfold avg
  rw [integral_integral_swap (f := fun z y => gl Q P q.1 (A.val.map q.2 + rows y) z) hq']
  simp only [gl_mean, integral_zero]

/-- A part has mean zero over the scored row. -/
theorem part_mean_scored (h : SqAt Q P ν n) (hj : j ≤ n) :
    ∀ᵐ q : 𝒰 × (Fin j → Z) ∂ν.prod (Measure.pi fun _ => P), ∫ z, part Q P n j q.1 q.2 z ∂P = 0 := by
  filter_upwards [ae_all_iff.2 fun A : Finset (Fin j) => avg_mean h A (rest hj A)] with q hq
  unfold part
  rw [integral_finsetSum _ fun A _ => (hq A).1.const_mul _]
  exact Finset.sum_eq_zero fun A _ => by rw [integral_const_mul, (hq A).2, mul_zero]

/-- Averaging over one given row gives the mean with one given row less. -/
lemma avg_step (h : SqAt Q P ν n) (A : Finset ι) (hA : A.card + (r + 1) = n) :
    ∀ᵐ q : 𝒰 × (ι → Z) × Z ∂ν.prod ((Measure.pi fun _ => P).prod P),
      Integrable (fun y => avg Q P r q.1 (A.val.map q.2.1 + {y}) q.2.2) P ∧
      ∫ y, avg Q P r q.1 (A.val.map q.2.1 + {y}) q.2.2 ∂P = avg Q P (r + 1) q.1 (A.val.map q.2.1) q.2.2 := by
  obtain ⟨g1, g2⟩ := avg_facts h A hA
  obtain ⟨Ψ, p1, p2⟩ := row_glue P (rfl : r + 1 = r + 1)
  have g := ((MeasurePreserving.id (ν.prod ((Measure.pi fun _ : ι => P).prod P))).prod p1).integrable_comp_of_integrable
    (g2.integrable one_le_two)
  filter_upwards [g.prod_right_ae] with q hq
  have e : ∀ y : Z × (Fin r → Z), gl Q P q.1 (A.val.map q.2.1 + rows (Ψ y)) q.2.2
      = gl Q P q.1 (A.val.map q.2.1 + {y.1} + rows y.2) q.2.2 := fun y => by rw [p2, add_assoc]
  have hq' : Integrable (fun y : Z × (Fin r → Z) => gl Q P q.1 (A.val.map q.2.1 + {y.1} + rows y.2) q.2.2)
      (P.prod (Measure.pi fun _ => P)) := hq.congr (Filter.Eventually.of_forall e)
  refine ⟨hq'.integral_prod_left, ?_⟩
  have m : Measurable fun y : Fin (r + 1) → Z => gl Q P q.1 (A.val.map q.2.1 + rows y) q.2.2 := g1.comp measurable_prodMk_left
  exact (integral_prod _ hq').symm.trans ((integral_congr_ae (Filter.Eventually.of_forall fun y => (e y).symm)).trans
    (Ladder.mp_integral p1 m.aestronglyMeasurable))

/-- A part has mean zero over each of its training rows. -/
theorem part_mean_row (h : SqAt Q P ν n) (hj : j ≤ n) (i : Fin j) :
    ∀ᵐ q : 𝒰 × (Fin j → Z) × Z ∂ν.prod ((Measure.pi fun _ => P).prod P),
      ∫ y, part Q P n j q.1 (Function.update q.2.1 i y) q.2.2 ∂P = 0 := by
  have c : ∀ A : Finset (Fin j), i ∉ A → A.card + 1 ≤ j := fun A hi => by
    have := Finset.card_lt_univ_of_notMem hi
    rwa [Fintype.card_fin] at this
  have a : ∀ A : Finset (Fin j), i ∉ A → ∀ᵐ q : 𝒰 × (Fin j → Z) × Z ∂ν.prod ((Measure.pi fun _ => P).prod P),
      Integrable (fun y => avg Q P (n - (A.card + 1)) q.1 (A.val.map q.2.1 + {y}) q.2.2) P ∧
      ∫ y, avg Q P (n - (A.card + 1)) q.1 (A.val.map q.2.1 + {y}) q.2.2 ∂P = avg Q P (n - A.card) q.1 (A.val.map q.2.1) q.2.2 := fun A hi => by
    have hA := c A hi
    have t := avg_step (r := n - (A.card + 1)) h A (by omega)
    rwa [show n - (A.card + 1) + 1 = n - A.card by omega] at t
  filter_upwards [ae_all_iff.2 fun A : Finset (Fin j) => (ae_all_iff.2 (a A) :)] with q hq
  have u : (univ : Finset (Fin j)) = insert i (univ.erase i) := (Finset.insert_erase (Finset.mem_univ i)).symm
  have k : ∀ A ∈ (univ.erase i).powerset, i ∉ A := fun A hA hi => Finset.notMem_erase i univ (Finset.mem_powerset.1 hA hi)
  have e : ∀ y, part Q P n j q.1 (Function.update q.2.1 i y) q.2.2 = ∑ A ∈ (univ.erase i).powerset,
      ((-1) ^ (j - A.card) * avg Q P (n - A.card) q.1 (A.val.map q.2.1) q.2.2
        + (-1) ^ (j - (A.card + 1)) * avg Q P (n - (A.card + 1)) q.1 (A.val.map q.2.1 + {y}) q.2.2) := fun y => by
    unfold part
    rw [← Finset.powerset_univ, u, Finset.sum_powerset_insert (Finset.notMem_erase i univ), ← Finset.sum_add_distrib, ← u]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hi := k A hA
    have ea : A.val.map (Function.update q.2.1 i y) = A.val.map q.2.1 :=
      Multiset.map_congr rfl fun l hl => Function.update_of_ne (fun e : l = i => hi (e ▸ hl)) _ _
    rw [Finset.card_insert_of_notMem hi, Finset.insert_val_of_notMem hi, Multiset.map_cons, ea, Function.update_self,
      ← Multiset.singleton_add, add_comm ({y} : Multiset Z)]
  simp only [e]
  refine (integral_finsetSum _ fun A hA => ?_).trans (Finset.sum_eq_zero fun A hA => ?_)
  · exact (integrable_const _).add ((hq A (k A hA)).1.const_mul _)
  have hA' := c A (k A hA)
  rw [integral_add (integrable_const _) ((hq A (k A hA)).1.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
    (hq A (k A hA)).2, show j - A.card = j - (A.card + 1) + 1 by omega, pow_succ]
  ring

end Split

end Reciprocity.Surplus
