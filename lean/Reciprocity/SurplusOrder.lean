import Reciprocity.SurplusSwap
/-! # The part of the centred loss that involves exactly `j` training rows

`part n j u t z` is the alternating sum of the means `avg` over the subsets of the `j` rows `t`, for a learner with `n` training rows. Its
second moment is the `j`-th forward difference of `ov` at zero. Its mean product with itself after an exchange of its last row and the
scored row is the forward difference of `recip` at zero, and at most the second moment in absolute value. -/

open MeasureTheory ProbabilityTheory Finset

namespace Reciprocity.Surplus

section Part
variable {Z 𝒰 : Type*} [MeasurableSpace Z] [MeasurableSpace 𝒰]

/-- The part of the centred loss that involves exactly the `j` training rows `t`. -/
noncomputable def part (Q : 𝒰 → Multiset Z → Z → ℝ) (P : Measure Z) (n j : ℕ) (u : 𝒰) (t : Fin j → Z) (z : Z) : ℝ :=
  ∑ A : Finset (Fin j), (-1) ^ (j - A.card) * avg Q P (n - A.card) u (A.val.map t) z

lemma rest {j n : ℕ} (hj : j ≤ n) (A : Finset (Fin j)) : A.card + (n - A.card) = n := by
  have := Finset.card_le_univ A
  rw [Fintype.card_fin] at this
  omega

variable {Q : 𝒰 → Multiset Z → Z → ℝ} {P : Measure Z} {ν : Measure 𝒰} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n i j : ℕ}

lemma part_sq (h : SqAt Q P ν n) (hj : j ≤ n) : MemLp (fun q : 𝒰 × (Fin j → Z) × Z => part Q P n j q.1 q.2.1 q.2.2) 2
    (ν.prod ((Measure.pi fun _ => P).prod P)) :=
  memLp_finsetSum _ fun A _ => (avg_sq h A (rest hj A)).const_mul _

/-- The second moment of a part. -/
theorem part_second (h : SqAt Q P ν n) (hj : j ≤ n) :
    ∫ q : 𝒰 × (Fin j → Z) × Z, part Q P n j q.1 q.2.1 q.2.2 ^ 2 ∂ν.prod ((Measure.pi fun _ => P).prod P)
      = (fwdDiff (1 : ℕ))^[j] (ov Q P ν n) 0 := by
  have m := fun A : Finset (Fin j) => (avg_sq h A (rest hj A)).const_mul ((-1 : ℝ) ^ (j - A.card))
  simp only [sq]
  unfold part
  rw [Ladder.integral_sum_mul_sum univ univ (fun A _ => m A) (fun A _ => m A), ← alt_pairs]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  rw [← avg_mul h A B (rest hj A) (rest hj B), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  show _ = _
  ring

omit [MeasurableSpace Z] in
lemma snoc_rows (A : Finset (Fin i)) (s : Fin i → Z) (a : Z) :
    (A.map Fin.castSuccEmb).val.map (Fin.snoc s a : Fin (i + 1) → Z) = A.val.map s := by
  rw [Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ => Fin.snoc_castSucc (α := fun _ => Z) a s k

lemma last_notMem (A : Finset (Fin i)) : Fin.last i ∉ A.map Fin.castSuccEmb := fun h => by
  obtain ⟨k, -, hk⟩ := Finset.mem_map.1 h
  exact Fin.castSucc_ne_last k hk

lemma sum_unit (F : Finset Unit → ℝ) : ∑ t, F t = F ∅ + F univ := by
  rw [show (univ : Finset (Finset Unit)) = {∅, univ} from by decide]
  exact Finset.sum_pair (by decide)

omit [IsProbabilityMeasure P] [MeasurableSpace 𝒰] in
/-- A part of order `i + 1` with its last row written separately. -/
lemma part_snoc (u : 𝒰) (s : Fin i → Z) (a z : Z) : part Q P n (i + 1) u (Fin.snoc s a) z = ∑ x : Finset (Fin i) × Finset Unit,
    (-1) ^ (i + 1 - (x.1.card + x.2.card)) * avg Q P (n - (x.1.card + x.2.card)) u (x.1.val.map s + x.2.val.map fun _ => a) z := by
  unfold part
  rw [split_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [sum_unit, Finset.card_insert_of_notMem (last_notMem A), Finset.card_map, snoc_rows, Finset.insert_val_of_notMem (last_notMem A),
    Multiset.map_cons, snoc_rows, Fin.snoc_last, ← Multiset.singleton_add, add_comm ({a} : Multiset Z)]
  simp

lemma rest' (hi : i + 1 ≤ n) (x : Finset (Fin i) × Finset Unit) : x.1.card + x.2.card + (n - (x.1.card + x.2.card)) = n := by
  have h1 := Finset.card_le_univ x.1
  have h2 := Finset.card_le_univ x.2
  rw [Fintype.card_fin] at h1
  rw [Fintype.card_unit] at h2
  omega

/-- The mean product of a part with itself after its last row and the scored row have changed places. -/
theorem part_swap (h : SqAt Q P ν n) (hi : i + 1 ≤ n) :
    ∫ q : 𝒰 × (Fin i → Z) × (Z × Z), part Q P n (i + 1) q.1 (Fin.snoc q.2.1 q.2.2.1) q.2.2.2
        * part Q P n (i + 1) q.1 (Fin.snoc q.2.1 q.2.2.2) q.2.2.1 ∂ν.prod ((Measure.pi fun _ => P).prod (P.prod P))
      = (fwdDiff (1 : ℕ))^[i] (recip Q P ν n) 0 := by
  have m := fun x : Finset (Fin i) × Finset Unit => (swap_sq h x.1 x.2 (rest' hi x)).const_mul ((-1 : ℝ) ^ (i + 1 - (x.1.card + x.2.card)))
  simp only [part_snoc]
  refine (Ladder.integral_sum_mul_sum univ univ (fun x _ => m x) fun x _ => (m x).comp_measurePreserving (mp_flip_rows P ν)).trans ?_
  rw [← alt_pairs]
  have e : ∀ x y : Finset (Fin i) × Finset Unit, ∫ q : 𝒰 × (Fin i → Z) × (Z × Z),
      (-1) ^ (i + 1 - (x.1.card + x.2.card)) * avg Q P (n - (x.1.card + x.2.card)) q.1 (x.1.val.map q.2.1 + x.2.val.map fun _ => q.2.2.1) q.2.2.2
        * ((-1) ^ (i + 1 - (y.1.card + y.2.card))
          * avg Q P (n - (y.1.card + y.2.card)) q.1 (y.1.val.map q.2.1 + y.2.val.map fun _ => q.2.2.2) q.2.2.1)
          ∂ν.prod ((Measure.pi fun _ => P).prod (P.prod P))
      = (-1) ^ (i + 1 - (x.1.card + x.2.card)) * (-1) ^ (i + 1 - (y.1.card + y.2.card))
        * if x.2 = univ ∧ y.2 = univ then recip Q P ν n (x.1 ∩ y.1).card else 0 := fun x y => by
    rw [← swap_mul h x.1 y.1 x.2 y.2 (rest' hi x) (rest' hi y), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    show _ = _
    ring
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => e x y).trans ?_
  have u0 : (∅ : Finset Unit) ≠ univ := by decide
  simp only [Fintype.sum_prod_type, sum_unit, u0, false_and, and_false, ite_false, mul_zero, zero_add, Finset.sum_const_zero, and_self, ite_true,
    Finset.card_univ, Fintype.card_unit, Nat.add_sub_add_right]

/-- A block of rows and one more row at its end. -/
lemma mp_snoc (P : Measure Z) [IsProbabilityMeasure P] :
    MeasurePreserving (fun q : (Fin i → Z) × Z => (Fin.snoc q.1 q.2 : Fin (i + 1) → Z)) ((Measure.pi fun _ => P).prod P)
      (Measure.pi fun _ => P) := by
  have h := ((measurePreserving_piFinSuccAbove (fun _ : Fin (i + 1) => P) (Fin.last i)).symm _).comp
    (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Fin i => P) (ν := P))
  have e : (fun q : (Fin i → Z) × Z => (Fin.snoc q.1 q.2 : Fin (i + 1) → Z))
      = (MeasurableEquiv.piFinSuccAbove (fun _ => Z) (Fin.last i)).symm ∘ Prod.swap := by
    funext q
    exact (Fin.insertNth_last' q.2 q.1).symm
  rw [e]; exact h

/-- The first of the two single rows becomes the last training row. -/
lemma mp_put_last (P : Measure Z) (ν : Measure 𝒰) [IsProbabilityMeasure P] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun q : 𝒰 × (Fin i → Z) × (Z × Z) => (q.1, ((Fin.snoc q.2.1 q.2.2.1 : Fin (i + 1) → Z), q.2.2.2)))
      (ν.prod ((Measure.pi fun _ => P).prod (P.prod P))) (ν.prod ((Measure.pi fun _ => P).prod P)) :=
  (MeasurePreserving.id ν).prod (((mp_snoc P).prod (MeasurePreserving.id P)).comp (Ladder.mp_assoc' (Measure.pi fun _ : Fin i => P) P P))

lemma abs_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {V : ℝ}
    (ef : ∫ x, f x ^ 2 ∂μ = V) (eg : ∫ x, g x ^ 2 ∂μ = V) : |∫ x, f x * g x ∂μ| ≤ V := by
  have le : ∫ x, |f x * g x| ∂μ ≤ ∫ x, (f x ^ 2 + g x ^ 2) / 2 ∂μ :=
    integral_mono (Ladder.int_mul hf hg).abs ((hf.integrable_sq.add hg.integrable_sq).div_const 2) fun x => by
      show |f x * g x| ≤ (f x ^ 2 + g x ^ 2) / 2
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (f x + g x), sq_nonneg (f x - g x)]
  rw [integral_div, integral_add hf.integrable_sq hg.integrable_sq, ef, eg] at le
  exact abs_integral_le_integral_abs.trans (le.trans (by linarith))

/-- The exchange of a training row and the scored row cannot increase the second moment. -/
theorem swap_le {F : 𝒰 × (Fin (i + 1) → Z) × Z → ℝ} (hF : MemLp F 2 (ν.prod ((Measure.pi fun _ => P).prod P))) :
    |∫ q : 𝒰 × (Fin i → Z) × (Z × Z), F (q.1, (Fin.snoc q.2.1 q.2.2.1, q.2.2.2)) * F (q.1, (Fin.snoc q.2.1 q.2.2.2, q.2.2.1))
        ∂ν.prod ((Measure.pi fun _ => P).prod (P.prod P))|
      ≤ ∫ q, F q ^ 2 ∂ν.prod ((Measure.pi fun _ => P).prod P) := by
  have mp := mp_put_last (i := i) P ν
  have mp' := mp.comp (mp_flip_rows (ι := Fin i) P ν)
  exact abs_mul_le (hF.comp_measurePreserving mp) (hF.comp_measurePreserving mp')
    (Ladder.mp_integral mp hF.integrable_sq.aestronglyMeasurable) (Ladder.mp_integral mp' hF.integrable_sq.aestronglyMeasurable)

end Part

end Reciprocity.Surplus
