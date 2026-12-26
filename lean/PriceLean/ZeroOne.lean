import PriceLean.Final
/-! # Zero-one losses: two populations with one law of the loss table

A row carries a label in `Fin n` and three fair marks `c, w, t`. If exactly one training row `q` has the label of the test row `p`, the loss is
in the population `true`: `w_q` if `c_p ≠ c_q`, and `t_p + t_q` modulo 2 otherwise;
in the population `false`: `w_q` if `c_p` holds, and `w_p` otherwise.
In all other cases the loss is `0`. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PriceOfTable
namespace ZeroOne
variable {K b n : ℕ}

section Uniform
variable {X X' : Type} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] [Fintype X'] [MeasurableSpace X']
  [DiscreteMeasurableSpace X']

/-- The uniform law on a finite type. -/
noncomputable def unif (X : Type) [Fintype X] [MeasurableSpace X] : Measure X := Measure.uniformOfFinset Finset.univ

lemma unif_singleton (x : X) : unif X {x} = (Fintype.card X : ℝ≥0∞)⁻¹ :=
  Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x)

instance [Nonempty X] : IsProbabilityMeasure (unif X) := by
  constructor
  unfold unif
  rw [Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self]

lemma integral_unif [Nonempty X] (f : X → ℝ) : ∫ x, f x ∂unif X = (∑ x, f x) / Fintype.card X := by
  rw [integral_fintype .of_finite, div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Measure.real, unif_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

/-- A bijection maps the uniform law to the uniform law. -/
lemma mp_bij {e : X → X'} (he : Function.Bijective e) : MeasurePreserving e (unif X) (unif X') := by
  refine ⟨.of_discrete, Measure.ext_of_singleton fun x' => ?_⟩
  obtain ⟨x, rfl⟩ := he.2 x'
  rw [Measure.map_apply .of_discrete (measurableSet_singleton _), show e ⁻¹' {e x} = {x} by ext z; simp [he.1.eq_iff], unif_singleton,
    unif_singleton, Fintype.card_of_bijective he]

lemma pi_unif {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty X] : Measure.pi (fun _ : ι => unif X) = unif (ι → X) := by
  refine Measure.ext_of_singleton fun y => ?_
  rw [Measure.pi_singleton, unif_singleton]
  simp only [unif_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_pi, Nat.cast_pow]
  rw [ENNReal.inv_pow]

end Uniform

section Rule

/-- The marks `c, w, t` of a row. -/
abbrev Mark := Bool × Bool × Bool

/-- A row: the population, the label, the marks. -/
abbrev Row (n : ℕ) := Bool × Fin n × Mark

/-- The loss at a row with the marks `v` if the only training row with its label has the marks `u`. -/
def out (m : Bool) (u v : Mark) : Bool :=
  if m then (if xor v.1 u.1 then u.2.1 else xor v.2.2 u.2.2) else if v.1 then u.2.1 else v.2.1

/-- A truth value as a number. -/
def ind (a : Bool) : ℝ := if a then 1 else 0

open Classical in
/-- The learner. -/
noncomputable def rule (n : ℕ) : Rule (Row n) := fun S z =>
  if h : ∃ y, S.filter (fun y => y.2.1 = z.2.1) = {y} then ind (out z.1 h.choose.2.2 z.2.2) else 0

lemma rule_zero_one (S : Multiset (Row n)) (z : Row n) : rule n S z = 0 ∨ rule n S z = 1 := by
  have h : ∀ a, ind a = 0 ∨ ind a = 1 := fun a => by cases a <;> simp [ind]
  unfold rule; split_ifs
  · exact h _
  · exact Or.inl rfl

/-- The sample with given population, labels and marks. -/
def smp (m : Bool) (h : Pt K b → Fin n) (s : Pt K b → Mark) : Pt K b → Row n := fun j => (m, h j, s j)

/-- `q` is the only row with the label `v` outside the fold `k`. -/
def Ctr (h : Pt K b → Fin n) (k : Fin K) (v : Fin n) (q : Pt K b) : Prop := (outFold K b k).filter (fun j => h j = v) = {q}

/-- The loss at `p` uses the row `q`: the only training row with the label of `p`. -/
abbrev Use (h : Pt K b → Fin n) (p q : Pt K b) : Prop := Ctr h p.1 (h p) q

variable {h : Pt K b → Fin n} {k : Fin K} {v : Fin n} {p q q' : Pt K b}

lemma Ctr.iff (c : Ctr h k v q) (j : Pt K b) : j.1 ≠ k ∧ h j = v ↔ j = q := by
  have := Finset.ext_iff.1 c j
  simpa [outFold] using this

lemma ctr_of (c : ∀ j, j.1 ≠ k ∧ h j = v ↔ j = q) : Ctr h k v q := Finset.ext fun j => by simpa [outFold] using c j

lemma Ctr.unique (c : Ctr h k v q) (c' : Ctr h k v q') : q = q' := Finset.singleton_injective (c.symm.trans c')

lemma use_ne (c : Use h p q) : q.1 ≠ p.1 := ((Ctr.iff c q).2 rfl).1

/-- If `p` uses `q` and `q` uses a row, then `q` uses `p`. -/
lemma use_back (c : Use h p q) (c' : Use h q q') : q' = p :=
  ((Ctr.iff c' p).1 ⟨(use_ne c).symm, ((Ctr.iff c q).2 rfl).2.symm⟩).symm

lemma filter_smp (m : Bool) (h : Pt K b → Fin n) (s : Pt K b → Mark) (k : Fin K) (v : Fin n) :
    (trainSet (smp m h s) k).filter (fun y => y.2.1 = v) = ((outFold K b k).filter fun j => h j = v).val.map (smp m h s) := by
  unfold trainSet; rw [Multiset.filter_map]; rfl

lemma rule_ctr (c : Ctr h k v q) (m : Bool) (s : Pt K b → Mark) (x : Mark) :
    rule n (trainSet (smp m h s) k) (m, v, x) = ind (out m (s q) x) := by
  have h1 : (trainSet (smp m h s) k).filter (fun y => y.2.1 = v) = {smp m h s q} := by rw [filter_smp, c]; rfl
  have h2 : ∃ y, (trainSet (smp m h s) k).filter (fun y => y.2.1 = ((m, v, x) : Row n).2.1) = {y} := ⟨_, h1⟩
  have h3 : smp m h s q = h2.choose := Multiset.singleton_inj.1 (h1.symm.trans h2.choose_spec)
  unfold rule
  rw [dite_eq_left h2, ← h3]
  rfl

lemma rule_no (c : ¬∃ q, Ctr h k v q) (m : Bool) (s : Pt K b → Mark) (x : Mark) : rule n (trainSet (smp m h s) k) (m, v, x) = 0 := by
  unfold rule
  refine dite_eq_right fun h2 => ?_
  obtain ⟨y, hy⟩ := h2
  have h3 : ((outFold K b k).filter fun j => h j = v).card = 1 := by
    have := congrArg Multiset.card ((filter_smp m h s k v).symm.trans hy)
    rwa [Multiset.card_map, Multiset.card_singleton] at this
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h3
  exact c ⟨q, hq⟩

lemma table_ctr (c : Use h p q) (m : Bool) (s : Pt K b → Mark) : lossTable (rule n) (smp m h s) p = ind (out m (s q) (s p)) :=
  rule_ctr c m s (s p)

lemma table_no (c : ¬∃ q, Use h p q) (m : Bool) (s : Pt K b → Mark) : lossTable (rule n) (smp m h s) p = 0 := rule_no c m s (s p)

end Rule

section Law

/-- For two rows that use each other the two losses have one joint law. -/
lemma pair_perm : ∃ T : Equiv.Perm (Mark × Mark), ∀ z,
    (out true z.2 z.1, out true z.1 z.2) = (out false (T z).2 (T z).1, out false (T z).1 (T z).2) := by
  have h : ∀ c : Bool × Bool, Fintype.card {z : Mark × Mark // (out true z.2 z.1, out true z.1 z.2) = c}
      = Fintype.card {z : Mark × Mark // (out false z.2 z.1, out false z.1 z.2) = c} := by decide
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (h c), fun z => (Equiv.ofFiberEquiv_map (fun c => Fintype.equivOfCardEq (h c)) z).symm⟩

/-- New marks of a row for which the loss in the population `false` is the old loss in the population `true`. -/
def trn (u v : Mark) : Mark := if xor v.1 u.1 then (true, v.2.1, v.2.2) else (false, xor v.2.2 u.2.2, v.2.1)

lemma out_trn : ∀ u v, out false u (trn u v) = out true u v := by decide

lemma trn_inj (u : Mark) : Function.Injective (trn u) := by revert u; decide

/-- For given labels, new marks for which the table in the population `false` is the old table in the population `true`. -/
lemma exists_marks (h : Pt K b → Fin n) : ∃ τ : (Pt K b → Mark) → Pt K b → Mark, Function.Injective τ ∧
    ∀ s, lossTable (rule n) (smp true h s) = lossTable (rule n) (smp false h (τ s)) := by
  classical
  obtain ⟨T, hT⟩ := pair_perm
  let τ : (Pt K b → Mark) → Pt K b → Mark := fun s j =>
    if H : ∃ q, Use h j q then
      if ∃ q', Use h H.choose q' then (if j.1 < H.choose.1 then (T (s j, s H.choose)).1 else (T (s H.choose, s j)).2)
      else trn (s H.choose) (s j)
    else s j
  have τ0 : ∀ s j, (¬∃ q, Use h j q) → τ s j = s j := fun s j H => dite_eq_right H
  have τ1 : ∀ s j q, Use h j q → (¬∃ q', Use h q q') → τ s j = trn (s q) (s j) := fun s j q c H => by
    have H' : ∃ q, Use h j q := ⟨q, c⟩
    have e : H'.choose = q := H'.choose_spec.unique c
    refine (dite_eq_left H').trans ?_
    rw [e]; exact ite_eq_right H
  have τ2 : ∀ s j q, Use h j q → (∃ q', Use h q q') → τ s j = if j.1 < q.1 then (T (s j, s q)).1 else (T (s q, s j)).2 := fun s j q c H => by
    have H' : ∃ q, Use h j q := ⟨q, c⟩
    have e : H'.choose = q := H'.choose_spec.unique c
    refine (dite_eq_left H').trans ?_
    rw [e]; exact ite_eq_left H
  refine ⟨τ, fun s s' e => funext fun j => ?_, fun s => funext fun j => ?_⟩
  · have a1 := congrFun e j
    by_cases H : ∃ q, Use h j q
    · obtain ⟨q, c⟩ := H
      have a2 := congrFun e q
      by_cases H' : ∃ q', Use h q q'
      · have c' : Use h q j := by obtain ⟨q', c'⟩ := H'; rwa [use_back c c'] at c'
        rw [τ2 s j q c H', τ2 s' j q c H'] at a1
        rw [τ2 s q j c' ⟨q, c⟩, τ2 s' q j c' ⟨q, c⟩] at a2
        rcases lt_or_gt_of_ne (use_ne c) with o | o
        · rw [ite_eq_right o.not_gt, ite_eq_right o.not_gt] at a1
          rw [ite_eq_left o, ite_eq_left o] at a2
          exact congrArg Prod.snd (T.injective (Prod.ext a2 a1))
        · rw [ite_eq_left o, ite_eq_left o] at a1
          rw [ite_eq_right o.not_gt, ite_eq_right o.not_gt] at a2
          exact congrArg Prod.fst (T.injective (Prod.ext a1 a2))
      · rw [τ0 s q H', τ0 s' q H'] at a2
        rw [τ1 s j q c H', τ1 s' j q c H', a2] at a1
        exact trn_inj _ a1
    · rwa [τ0 s j H, τ0 s' j H] at a1
  · by_cases H : ∃ q, Use h j q
    · obtain ⟨q, c⟩ := H
      rw [table_ctr c, table_ctr c]
      refine congrArg ind ?_
      by_cases H' : ∃ q', Use h q q'
      · have c' : Use h q j := by obtain ⟨q', c'⟩ := H'; rwa [use_back c c'] at c'
        rw [τ2 s j q c H', τ2 s q j c' ⟨q, c⟩]
        rcases lt_or_gt_of_ne (use_ne c) with o | o
        · rw [ite_eq_right o.not_gt, ite_eq_left o]
          exact congrArg Prod.snd (hT (s q, s j))
        · rw [ite_eq_left o, ite_eq_right o.not_gt]
          exact congrArg Prod.fst (hT (s j, s q))
      · rw [τ0 s q H', τ1 s j q c H', out_trn]
    · rw [table_no H, table_no H]

variable [NeZero n]

/-- The law of a row in the population `m`: a uniform label and three independent fair marks. -/
noncomputable def pop (n : ℕ) [NeZero n] (m : Bool) : Measure (Row n) := (unif (Fin n × Mark)).map (Prod.mk m)

instance (m : Bool) : IsProbabilityMeasure (pop n m) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

/-- Labels and marks of the sample. -/
abbrev Base (K b n : ℕ) := (Pt K b → Fin n) × (Pt K b → Mark)

lemma mp_smp (m : Bool) : MeasurePreserving (fun w : Base K b n => smp m w.1 w.2) (unif (Base K b n)) (sampleLaw K b (pop n m)) := by
  have h1 : MeasurePreserving (fun (w : Base K b n) j => (w.1 j, w.2 j)) (unif (Base K b n)) (unif (Pt K b → Fin n × Mark)) :=
    mp_bij (Equiv.arrowProdEquivProdArrow (Pt K b) (fun _ => Fin n) (fun _ => Mark)).symm.bijective
  have h2 := measurePreserving_pi (fun _ : Pt K b => unif (Fin n × Mark)) (fun _ : Pt K b => pop n m)
    fun _ => ⟨Measurable.of_discrete, rfl⟩
  rw [pi_unif] at h2
  exact h2.comp h1

/-- **The two loss tables have one law.** -/
theorem table_law : tableLaw K b (rule n) (pop n false) = tableLaw K b (rule n) (pop n true) := by
  choose τ hτ h using exists_marks (K := K) (b := b) (n := n)
  have h1 : Function.Injective fun w : Base K b n => (w.1, τ w.1 w.2) := fun w w' e => by
    obtain ⟨A, s⟩ := w
    obtain ⟨A', s'⟩ := w'
    rw [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    obtain rfl : A = A' := e1
    exact congrArg (Prod.mk A) (hτ A e2)
  have h2 := mp_bij (Finite.injective_iff_bijective.1 h1)
  have h3 : ∀ m, tableLaw K b (rule n) (pop n m) = (unif (Base K b n)).map fun w => lossTable (rule n) (smp m w.1 w.2) := fun m => by
    unfold tableLaw
    rw [← (mp_smp m).map_eq, Measure.map_map .of_discrete .of_discrete]
    rfl
  rw [h3, h3, ← h2.map_eq, Measure.map_map .of_discrete .of_discrete, h2.map_eq]
  exact congrArg (fun f => (unif (Base K b n)).map f) (funext fun w => (h w.1 w.2).symm)

lemma expect (m : Bool) (f : (Pt K b → Row n) → ℝ) :
    ∫ x, f x ∂sampleLaw K b (pop n m) = (∑ h, ∑ s, f (smp m h s)) / Fintype.card (Base K b n) := by
  rw [← (mp_smp m).map_eq, integral_map (mp_smp m).measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable, integral_unif,
    Fintype.sum_prod_type]

/-- The mean of the squared centred loss is at most `1 / 4`. -/
lemma sq_le (m : Bool) (p : Pt K b) : ∫ x, resid (rule n) (pop n m) x p ^ 2 ∂sampleLaw K b (pop n m) ≤ 1 / 4 := by
  have h1 := update_mp (K := K) (b := b) (pop n m) p
  have h2 : ∀ (x : Pt K b → Row n) z, resid (rule n) (pop n m) (Function.update x p z) p
      = rule n (trainSet x p.1) z - ∫ z, rule n (trainSet x p.1) z ∂pop n m := fun x z => by
    unfold resid foldRisk lossTable; rw [trainSet_update_self, Function.update_self]
  have h3 : ∀ x : Pt K b → Row n, ∫ z, (rule n (trainSet x p.1) z - ∫ z, rule n (trainSet x p.1) z ∂pop n m) ^ 2 ∂pop n m ≤ 1 / 4 :=
    fun x => by
      rw [← variance_eq_integral Measurable.of_discrete.aemeasurable]
      refine (variance_le_sq_of_bounded (a := 0) (b := 1) (ae_of_all _ fun z => ?_) Measurable.of_discrete.aemeasurable).trans (by norm_num)
      rcases rule_zero_one (trainSet x p.1) z with h | h <;> rw [h] <;> norm_num
  rw [← h1.map_eq, integral_map h1.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable, integral_prod _ .of_finite]
  simp only [h2]
  refine (integral_mono .of_finite (integrable_const _) h3).trans ?_
  simp

end Law

section Risk

lemma sum_ind (f : Mark → Bool) : ∑ x, ind (f x) = ((Finset.univ.filter fun x => f x = true).card : ℝ) := by
  simp only [ind, Finset.sum_boole]

lemma sum_out (m : Bool) (u : Mark) : ∑ x : Mark, ind (out m u x) = 4 * ind u.2.1 + 2 := by
  have h : ∀ m (u : Mark), (Finset.univ.filter fun x : Mark => out m u x = true).card = if u.2.1 = true then 6 else 2 := by decide
  rw [sum_ind, h]
  unfold ind; split_ifs <;> norm_num

lemma sum_cross (u : Mark) : ∑ x : Mark, (ind (out false u x) - ind (out true u x)) * (4 * ind x.2.1 + 2) = 4 := by
  obtain ⟨c, w, t⟩ := u
  cases c <;> cases w <;> cases t <;> simp [Fintype.sum_prod_type, out, ind] <;> norm_num

variable {h : Pt K b → Fin n} {k : Fin K} {v : Fin n} {p q : Pt K b}

/-- The sum of the losses at a new row with the label `v` over its marks. -/
noncomputable def prt (h : Pt K b → Fin n) (s : Pt K b → Mark) (k : Fin K) (v : Fin n) : ℝ :=
  ∑ x : Mark, rule n (trainSet (smp false h s) k) (false, v, x)

lemma prt_ctr (c : Ctr h k v q) (s : Pt K b → Mark) : prt h s k v = 4 * ind (s q).2.1 + 2 := by
  unfold prt; simp only [rule_ctr c, sum_out]

lemma prt_no (c : ¬∃ q, Ctr h k v q) (s : Pt K b → Mark) : prt h s k v = 0 := by
  unfold prt; simp only [rule_no c, Finset.sum_const_zero]

/-- The risk is the same function of the labels and the marks in both populations. -/
lemma risk_eq [NeZero n] (m : Bool) (h : Pt K b → Fin n) (s : Pt K b → Mark) (k : Fin K) :
    foldRisk (rule n) (pop n m) (smp m h s) k = (∑ v, prt h s k v) / (n * 8) := by
  have hc : (Fintype.card (Fin n × Mark) : ℝ) = n * 8 := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; push_cast; norm_num
  unfold foldRisk pop
  rw [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable, integral_unif, Fintype.sum_prod_type, hc]
  refine congrArg (· / ((n : ℝ) * 8)) (Finset.sum_congr rfl fun v _ => ?_)
  by_cases c : ∃ q, Ctr h k v q
  · obtain ⟨q, c⟩ := c
    rw [prt_ctr c]; simp only [rule_ctr c, sum_out]
  · rw [prt_no c]; simp only [rule_no c, Finset.sum_const_zero]

open Classical in
/-- The sum over the marks of the row `p` of the difference of its losses times one part of the risk of the model of fold `l`. -/
lemma cross (h : Pt K b → Fin n) (s : Pt K b → Mark) (p : Pt K b) (l : Fin K) (v : Fin n) :
    ∑ x, (lossTable (rule n) (smp false h (Function.update s p x)) p - lossTable (rule n) (smp true h (Function.update s p x)) p)
      * prt h (Function.update s p x) l v = if (∃ q, Use h p q) ∧ Ctr h l v p then 4 else 0 := by
  by_cases c : ∃ q, Use h p q
  · obtain ⟨q, c⟩ := c
    have qp : q ≠ p := fun e => use_ne c (congrArg Prod.fst e)
    have e : ∀ m x, lossTable (rule n) (smp m h (Function.update s p x)) p = ind (out m (s q) x) := fun m x => by
      rw [table_ctr c, Function.update_self, Function.update_of_ne qp]
    simp only [e]
    by_cases d : Ctr h l v p
    · rw [ite_eq_left ⟨⟨q, c⟩, d⟩]
      have r : ∀ x, prt h (Function.update s p x) l v = 4 * ind x.2.1 + 2 := fun x => by rw [prt_ctr d, Function.update_self]
      simp only [r]; exact sum_cross _
    · rw [ite_eq_right fun h => d h.2]
      have r : ∀ x, prt h (Function.update s p x) l v = prt h s l v := fun x => by
        by_cases h' : ∃ q', Ctr h l v q'
        · obtain ⟨q', c'⟩ := h'
          have ne : q' ≠ p := fun e => d (e ▸ c')
          rw [prt_ctr c', prt_ctr c', Function.update_of_ne ne]
        · rw [prt_no h', prt_no h']
      simp only [r]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_out, sum_out, sub_self, zero_mul]
  · rw [ite_eq_right fun h' => c h'.1]
    exact Finset.sum_eq_zero fun x _ => by rw [table_no c, table_no c, sub_self, zero_mul]

lemma sum_update (p : Pt K b) (g : (Pt K b → Mark) → ℝ) : ∑ s, ∑ x, g (Function.update s p x) = 8 * ∑ s, g s := by
  have h : Function.Involutive fun w : (Pt K b → Mark) × Mark => (Function.update w.1 p w.2, w.1 p) := fun w =>
    Prod.ext (by simp) (by simp)
  have h1 := (Equiv.ofBijective _ h.bijective).sum_comp fun w => g w.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Equiv.ofBijective_apply, Fintype.card_prod,
    Fintype.card_bool] at h1
  rw [h1]
  norm_num

/-- The row `p` uses a row and is the only row with its label outside the fold `l`. -/
def Pat (h : Pt K b → Fin n) (p : Pt K b) (l : Fin K) : Prop := (∃ q, Use h p q) ∧ Ctr h l (h p) p

open Classical in
/-- The number of labellings with this pattern. -/
lemma card_pattern {l : Fin K} (hpl : p.1 ≠ l) :
    n * b * (n - 1) ^ (K * b - 2) ≤ (Finset.univ.filter fun h : Pt K b → Fin n => Pat h p l).card := by
  let S : Fin n × Fin b → Pt K b → Finset (Fin n) := fun a j => if j = p ∨ j = (l, a.2) then {a.1} else Finset.univ.erase a.1
  have mS : ∀ a h, h ∈ Fintype.piFinset (S a) ↔ h p = a.1 ∧ h (l, a.2) = a.1 ∧ ∀ j, j ≠ p → j ≠ (l, a.2) → h j ≠ a.1 := fun a h => by
    rw [Fintype.mem_piFinset]
    refine ⟨fun H => ⟨?_, ?_, fun j h1 h2 => ?_⟩, fun H j => ?_⟩
    · have := H p; simpa [S] using this
    · have := H (l, a.2); simpa [S] using this
    · have := H j; simpa [S, h1, h2] using this
    · by_cases h1 : j = p
      · rw [h1]; simp [S, H.1]
      by_cases h2 : j = (l, a.2)
      · rw [h2]; simp [S, H.2.1]
      simp [S, h1, h2, H.2.2 j h1 h2]
  have cS : ∀ a, (Fintype.piFinset (S a)).card = (n - 1) ^ (K * b - 2) := fun a => by
    have ne : p ≠ (l, a.2) := fun e => hpl (congrArg Prod.fst e)
    have e : ∀ j, (S a j).card = if j = p ∨ j = (l, a.2) then 1 else n - 1 := fun j => by
      by_cases hj : j = p ∨ j = (l, a.2)
      · simp [S, hj]
      · simp [S, hj]
    have f : (Finset.univ.filter fun j : Pt K b => ¬(j = p ∨ j = (l, a.2))) = Finset.univ \ {p, (l, a.2)} := by
      ext j; simp
    rw [Fintype.card_piFinset]
    simp only [e]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, f, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_pair ne, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have dis : (↑(Finset.univ : Finset (Fin n × Fin b)) : Set (Fin n × Fin b)).PairwiseDisjoint fun a => Fintype.piFinset (S a) := by
    intro a _ a' _ ne
    refine Finset.disjoint_left.2 fun h h1 h2 => ne ?_
    rw [mS] at h1 h2
    have e1 : a.1 = a'.1 := h1.1.symm.trans h2.1
    refine Prod.ext e1 ?_
    by_contra e2
    exact h2.2.2 (l, a.2) (fun e => hpl (congrArg Prod.fst e).symm) (fun e => e2 (Prod.mk.inj e).2) (h1.2.1.trans e1)
  calc n * b * (n - 1) ^ (K * b - 2) = ∑ a : Fin n × Fin b, (Fintype.piFinset (S a)).card := by
        simp only [cS, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    _ = (Finset.univ.biUnion fun a => Fintype.piFinset (S a)).card := (Finset.card_biUnion dis).symm
    _ ≤ _ := Finset.card_le_card fun h hh => by
        obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hh
        obtain ⟨h1, h2, h3⟩ := (mS a h).1 ha
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(l, a.2), ctr_of fun j => ⟨fun ⟨j1, j2⟩ => ?_, ?_⟩⟩, ctr_of fun j => ⟨fun ⟨j1, j2⟩ => ?_, ?_⟩⟩
        · by_contra j3
          exact h3 j (fun e => j1 (congrArg Prod.fst e)) j3 (j2.trans h1)
        · rintro rfl; exact ⟨hpl.symm, h2.trans h1.symm⟩
        · by_contra j3
          exact h3 j j3 (fun e => j1 (congrArg Prod.fst e)) (j2.trans h1)
        · rintro rfl; exact ⟨hpl, rfl⟩

end Risk

section Pair
variable [NeZero n]

/-- The sum over all samples of the difference of the losses at `p` times the risk of the model of fold `l`. -/
noncomputable def W (n : ℕ) (p : Pt K b) (l : Fin K) : ℝ :=
  ∑ h : Pt K b → Fin n, ∑ s, (lossTable (rule n) (smp false h s) p - lossTable (rule n) (smp true h s) p) * ((∑ v, prt h s l v) / (n * 8))

open Classical in
lemma W_eq (p : Pt K b) (l : Fin K) :
    16 * n * W n p l = 8 ^ (K * b) * ((Finset.univ.filter fun h : Pt K b → Fin n => Pat h p l).card : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h1 : ∀ h : Pt K b → Fin n, 8 * ∑ s, (lossTable (rule n) (smp false h s) p - lossTable (rule n) (smp true h s) p)
      * ((∑ v, prt h s l v) / (n * 8)) = if Pat h p l then (8 : ℝ) ^ (K * b) * (4 / (n * 8)) else 0 := fun h => by
    rw [← sum_update p fun s => (lossTable (rule n) (smp false h s) p - lossTable (rule n) (smp true h s) p) * ((∑ v, prt h s l v) / (n * 8))]
    have h2 : ∀ s : Pt K b → Mark, ∑ x, (lossTable (rule n) (smp false h (Function.update s p x)) p
        - lossTable (rule n) (smp true h (Function.update s p x)) p) * ((∑ v, prt h (Function.update s p x) l v) / (n * 8))
        = if Pat h p l then 4 / ((n : ℝ) * 8) else 0 := fun s => by
      simp only [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
      rw [Finset.sum_comm]
      simp only [cross]
      rw [Finset.sum_eq_single (h p) (fun v _ hv => ite_eq_right fun c => hv ((Ctr.iff c.2 p).2 rfl).2.symm)
        fun c => absurd (Finset.mem_univ _) c]
      unfold Pat
      split_ifs
      · rfl
      · exact zero_div _
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi, Finset.prod_const, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
    split_ifs
    · push_cast; norm_num
    · exact mul_zero _
  have h3 : 8 * W n p l = ∑ h : Pt K b → Fin n, if Pat h p l then (8 : ℝ) ^ (K * b) * (4 / (n * 8)) else 0 := by
    unfold W; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => h1 h
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h3
  rw [show 16 * (n : ℝ) * W n p l = 2 * n * (8 * W n p l) by ring, h3]
  field_simp
  ring

lemma W_self (p : Pt K b) : W n p p.1 = 0 := by
  classical
  have h := W_eq (n := n) p p.1
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [Finset.filter_eq_empty_iff.2 fun h _ c => ((Ctr.iff c.2 p).2 rfl).1 rfl, Finset.card_empty, Nat.cast_zero, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) hn)

omit [NeZero n] in
/-- The number of all samples. -/
lemma card_base : (Fintype.card (Base K b n) : ℝ) = n ^ (K * b) * 8 ^ (K * b) := by
  simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
  push_cast; norm_num

lemma W_ge {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    (b : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (K * b - 2) / (16 * n ^ (K * b)) ≤ W n p q.1 / Fintype.card (Base K b n) := by
  classical
  have h := W_eq (n := n) p q.1
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h1 : ((n : ℝ) * b * ((n - 1 : ℕ) : ℝ) ^ (K * b - 2)) ≤ ((Finset.univ.filter fun h : Pt K b → Fin n => Pat h p q.1).card : ℝ) := by
    exact_mod_cast card_pattern (n := n) hpq
  have h2 : W n p q.1 = 8 ^ (K * b) * ((Finset.univ.filter fun h : Pt K b → Fin n => Pat h p q.1).card : ℝ) / (16 * n) := by
    rw [← h]; field_simp
  rw [card_base, h2, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 8 ^ (K * b) * (16 * n ^ (K * b)) by positivity)
  linarith

/-- The products of the centred losses in the two populations. -/
lemma gap (p q : Pt K b) : ∫ x, resid (rule n) (pop n true) x p * resid (rule n) (pop n true) x q ∂sampleLaw K b (pop n true)
    = ∫ x, resid (rule n) (pop n false) x p * resid (rule n) (pop n false) x q ∂sampleLaw K b (pop n false)
      + (W n p q.1 + W n q p.1) / Fintype.card (Base K b n) := by
  rw [expect, expect, ← add_div]
  congr 1
  unfold W
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  obtain ⟨τ, hτ, e⟩ := exists_marks h
  have h1 : ∑ s, lossTable (rule n) (smp true h s) p * lossTable (rule n) (smp true h s) q
      = ∑ s, lossTable (rule n) (smp false h s) p * lossTable (rule n) (smp false h s) q := by
    simp only [e]
    exact (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)).sum_comp fun s =>
      lossTable (rule n) (smp false h s) p * lossTable (rule n) (smp false h s) q
  have h2 : ∀ m s j, resid (rule n) (pop n m) (smp m h s) j = lossTable (rule n) (smp m h s) j - (∑ v, prt h s j.1 v) / (n * 8) :=
    fun m s j => by unfold resid; rw [risk_eq]
  simp only [h2]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
  rw [← sub_eq_zero, ← h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **One `D`, two values of `C`.** -/
theorem zero_one_pair (hK : 2 ≤ K) (hb : 1 ≤ b) :
    Dn K b (rule n) (pop n false) = Dn K b (rule n) (pop n true) ∧ Dn K b (rule n) (pop n false) ≤ 1 / 4 ∧
      Cn K b (rule n) (pop n false) + (K - 1) * b ^ 2 * ((n - 1 : ℕ) : ℝ) ^ (K * b - 2) / (8 * n ^ (K * b)) ≤ Cn K b (rule n) (pop n true) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hKb : (0 : ℝ) < (K : ℝ) * b := by
    have : 0 < K * b := Nat.mul_pos (by omega) hb
    exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · unfold Dn
    refine congrArg (· / ((K : ℝ) * b)) (Finset.sum_congr rfl fun p _ => ?_)
    have h := gap (n := n) p p
    rw [W_self, add_zero, zero_div, add_zero] at h
    simp only [sq]; exact h.symm
  · unfold Dn
    rw [div_le_iff₀ hKb]
    refine (Finset.sum_le_sum fun p _ => sq_le (n := n) false p).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact (mul_comm _ _).le
  · obtain ⟨w, hw⟩ : ∃ w, w = (b : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (K * b - 2) / (16 * n ^ (K * b)) := ⟨_, rfl⟩
    have le : ∀ p q : Pt K b, (if p.1 = q.1 then 0 else ∫ x, resid (rule n) (pop n false) x p * resid (rule n) (pop n false) x q
        ∂sampleLaw K b (pop n false)) + (if p.1 = q.1 then 0 else 2 * w) ≤ if p.1 = q.1 then 0 else ∫ x, resid (rule n) (pop n true) x p
        * resid (rule n) (pop n true) x q ∂sampleLaw K b (pop n true) := fun p q => by
      split_ifs with hpq
      · exact (add_zero _).le
      · rw [gap p q, add_div]
        have h1 := W_ge (n := n) hpq
        have h2 := W_ge (n := n) (Ne.symm hpq)
        rw [← hw] at h1 h2
        linarith
    have s1 : ∀ p : Pt K b, ∑ q : Pt K b, (if p.1 = q.1 then 0 else 2 * w) = ((K - 1) * b : ℕ) * (2 * w) := fun p => by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, ← card_outFold p.1]
      congr 3
      ext q
      simp only [outFold, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_comm
    have s2 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => le p q
    simp only [Finset.sum_add_distrib, s1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at s2
    unfold Cn
    rw [← sub_nonneg] at s2 ⊢
    have e : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have := div_nonneg s2 hKb.le
    refine this.trans_eq ?_
    rw [hw]; push_cast; rw [e]
    field_simp
    ring

/-- With as many labels as rows the difference does not go to zero as the folds grow. -/
lemma size_le (hK : 2 ≤ K) (hb : 1 ≤ b) :
    ((K : ℝ) - 1) / (22 * K ^ 2) ≤ (K - 1) * b ^ 2 * ((K * b - 1 : ℕ) : ℝ) ^ (K * b - 2) / (8 * ((K * b : ℕ) : ℝ) ^ (K * b)) := by
  obtain ⟨M, hM⟩ : ∃ M, K * b = M + 2 := ⟨K * b - 2, by have := Nat.mul_le_mul hK hb; omega⟩
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hN : (K : ℝ) * b = M + 2 := by exact_mod_cast hM
  have h1 : ((M : ℝ) + 2) ^ M ≤ 11 / 4 * (M + 1) ^ M := by
    have h2 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / ((M : ℝ) + 1))) M
    rw [← Real.exp_natCast_mul] at h2
    have h3 : Real.exp (M * (1 / ((M : ℝ) + 1))) ≤ 11 / 4 := by
      have h4 : (M : ℝ) * (1 / ((M : ℝ) + 1)) ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
      exact ((Real.exp_le_exp.2 h4).trans Real.exp_one_lt_d9.le).trans (by norm_num)
    have h5 : (1 / ((M : ℝ) + 1) + 1) ^ M * (M + 1) ^ M = (M + 2) ^ M := by
      rw [← mul_pow]; congr 1; field_simp; ring
    rw [← h5]
    exact mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
  rw [hM, show M + 2 - 1 = M + 1 by omega, show M + 2 - 2 = M by omega, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have h6 : ((M : ℝ) + 2) ^ (M + 2) = (M + 2) ^ M * (K * b) ^ 2 := by rw [pow_add, hN]
  rw [h6]
  have h7 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 8 * (K - 1) * (K * b) ^ 2 by positivity)
  linarith

end Pair

end ZeroOne
end PriceOfTable
