import PriceLean.HeadlineTable
import PriceLean.ExactWeights
/-! # One law of the loss table and many omitted covariances, without a seed

A row carries an identifier, a sign and normal numbers. A model adds, over its training rows, one linear form of the normal numbers of each
row. The loss at a row contains a second linear form of the numbers of this row, its own part, multiplied by the sign of the row. The own part
is orthogonal to every form that the other models take from the row (`own_tr`), so given the identifiers the law of the table does not depend on
the signs (`ip_table`). The covariances of the centred losses do depend on them (`ip_cross`). -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PriceOfTable
namespace NoSeed
variable {K b n : ℕ}

section Marks
variable {𝒥 κ : Type} [Fintype 𝒥] [MeasurableSpace 𝒥] [MeasurableSingletonClass 𝒥] [Fintype κ]

/-- Law of a row: a mark and independent standard normal numbers. -/
noncomputable def rowLaw (κ : Type) [Fintype κ] (M : Measure 𝒥) : Measure (𝒥 × (κ → ℝ)) := M.prod (Measure.pi fun _ : κ => gaussianReal 0 1)

instance (M : Measure 𝒥) [IsProbabilityMeasure M] : IsProbabilityMeasure (rowLaw κ M) := by unfold rowLaw; infer_instance

/-- A linear form in the normal numbers of all rows with coefficients that depend on the marks. -/
def form (u : (Pt K b → 𝒥) → Pt K b → κ → ℝ) (x : Pt K b → 𝒥 × (κ → ℝ)) : ℝ := lin (u fun q => (x q).1) fun q => (x q).2

lemma measurable_form (u : (Pt K b → 𝒥) → Pt K b → κ → ℝ) : Measurable (form u) := by
  have h : Measurable fun w : (Pt K b → κ → ℝ) × (Pt K b → 𝒥) => lin (u w.2) w.1 := measurable_from_prod_countable_left fun δ => measurable_lin (u δ)
  exact h.comp (by fun_prop : Measurable fun x : Pt K b → 𝒥 × (κ → ℝ) => ((fun q => (x q).2 : Pt K b → κ → ℝ), (fun q => (x q).1 : Pt K b → 𝒥)))

variable (M : Measure 𝒥) [IsProbabilityMeasure M]

omit [MeasurableSingletonClass 𝒥] in
lemma mp_marks : MeasurePreserving (fun (ω : (Pt K b → κ → ℝ) × (Pt K b → 𝒥)) q => (ω.2 q, ω.1 q))
    ((gaussCoord (Pt K b) κ).prod (Measure.pi fun _ => M)) (sampleLaw K b (rowLaw κ M)) := by
  have h := (measurePreserving_arrowProdEquivProdArrow 𝒥 (κ → ℝ) (Pt K b) (fun _ => M) fun _ => Measure.pi fun _ : κ => gaussianReal 0 1).symm
    (MeasurableEquiv.arrowProdEquivProdArrow 𝒥 (κ → ℝ) (Pt K b))
  exact h.comp Measure.measurePreserving_swap

lemma memLp_form (u : (Pt K b → 𝒥) → Pt K b → κ → ℝ) : MemLp (form u) 2 (sampleLaw K b (rowLaw κ M)) := by
  have mp := mp_marks (K := K) (b := b) (κ := κ) M
  rw [← mp.map_eq, memLp_map_measure_iff (measurable_form u).aestronglyMeasurable mp.measurable.aemeasurable]
  exact seed_memLp (ρ := Measure.pi fun _ : Pt K b => M) (μ := gaussCoord (Pt K b) κ) (Q := fun _ => gaussCoord (Pt K b) κ) (φ := fun _ γ => γ)
    (fun _ => MeasurePreserving.id _) (F := fun δ γ => lin (u δ) γ) (fun δ => measurable_lin _) fun δ => memLp_lin _

/-- Second moments: first over the normal numbers, then over the marks. -/
lemma integral_form_mul (u v : (Pt K b → 𝒥) → Pt K b → κ → ℝ) :
    ∫ x, form u x * form v x ∂sampleLaw K b (rowLaw κ M) = ∫ δ, ip (u δ) (v δ) ∂Measure.pi fun _ : Pt K b => M := by
  have mp := mp_marks (K := K) (b := b) (κ := κ) M
  have h := (seed_integral (ρ := Measure.pi fun _ : Pt K b => M) (μ := gaussCoord (Pt K b) κ) (Q := fun _ => gaussCoord (Pt K b) κ)
    (φ := fun _ γ => γ) (fun _ => MeasurePreserving.id _) (F := fun δ γ => lin (u δ) γ * lin (v δ) γ)
    (fun δ => (measurable_lin _).mul (measurable_lin _)) fun δ => integrable_lin_mul _ _).2
  simp only [integral_lin_mul] at h
  exact (Ladder.mp_integral mp ((measurable_form u).mul (measurable_form v)).aestronglyMeasurable).symm.trans h

lemma law_form (u : (Pt K b → 𝒥) → Pt K b → Pt K b → κ → ℝ) {S : Set (Pt K b → ℝ)} (hS : MeasurableSet S) :
    (sampleLaw K b (rowLaw κ M)).map (fun x p => form (fun δ => u δ p) x) S
      = ∫⁻ δ, (gaussCoord (Pt K b) κ).map (fun γ p => lin (u δ p) γ) S ∂Measure.pi fun _ : Pt K b => M := by
  have mp := mp_marks (K := K) (b := b) (κ := κ) M
  have m : Measurable fun (x : Pt K b → 𝒥 × (κ → ℝ)) p => form (fun δ => u δ p) x := Measurable.of_eval fun p => measurable_form _
  rw [Measure.map_apply m hS, ← mp.measure_preimage (m hS).nullMeasurableSet, Measure.prod_apply_symm (mp.measurable (m hS))]
  refine lintegral_congr fun δ => ?_
  rw [Measure.map_apply (Measurable.of_eval fun p => measurable_lin _) hS]
  rfl

end Marks

section Coef
variable {κ : Type} [Fintype κ]

/-- Coefficients of a loss: `w` for the numbers of the own row, `t` for those of every row of the other folds. -/
def coef (w t : κ → ℝ) (p q : Pt K b) (o : κ) : ℝ := if q = p then w o else if q.1 = p.1 then 0 else t o

lemma mem_out {p q : Pt K b} : q ∈ outFold K b p.1 ↔ q.1 ≠ p.1 := by simp [outFold]

lemma lin_coef (w t : κ → ℝ) (p : Pt K b) (γ : Pt K b → κ → ℝ) :
    lin (coef w t p) γ = ∑ o, w o * γ p o + ∑ q ∈ outFold K b p.1, ∑ o, t o * γ q o := by
  have h : ∀ q, ∑ o, coef w t p q o * γ q o
      = (if q = p then ∑ o, w o * γ p o else 0) + if q ∈ outFold K b p.1 then ∑ o, t o * γ q o else 0 := fun q => by
    unfold coef
    rcases eq_or_ne q p with rfl | h1
    · simp [mem_out]
    · by_cases h2 : q.1 = p.1 <;> simp [mem_out, h1, h2]
  unfold lin
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p, Finset.sum_ite_mem, Finset.univ_inter, ite_eq_left (Finset.mem_univ p)]

lemma ip_coef (w t w' t' : κ → ℝ) (p p' : Pt K b) : ip (coef w t p) (coef w' t' p')
    = (if p = p' then ∑ o, w o * w' o else if p.1 = p'.1 then 0 else ∑ o, w o * t' o + ∑ o, t o * w' o)
      + ((outFold K b p.1 ∩ outFold K b p'.1).card : ℝ) * ∑ o, t o * t' o := by
  have h : ∀ q, ∑ o, coef w t p q o * coef w' t' p' q o
      = (if q = p then (if p = p' then ∑ o, w o * w' o else if p.1 = p'.1 then 0 else ∑ o, w o * t' o) else 0)
        + (if q = p' then (if p = p' then 0 else if p.1 = p'.1 then 0 else ∑ o, t o * w' o) else 0)
        + if q ∈ outFold K b p.1 ∩ outFold K b p'.1 then ∑ o, t o * t' o else 0 := fun q => by
    unfold coef
    simp only [Finset.mem_inter, mem_out]
    rcases eq_or_ne q p with rfl | h1
    · rcases eq_or_ne q p' with rfl | h2
      · simp
      · by_cases h3 : q.1 = p'.1 <;> simp [h2, h3]
    · rcases eq_or_ne q p' with rfl | h2
      · by_cases h3 : q.1 = p.1
        · simp [h1, h3]
        · simp [h1, h3, Ne.symm h1, Ne.symm h3]
      · by_cases h3 : q.1 = p.1 <;> by_cases h4 : q.1 = p'.1 <;> simp [h1, h2, h3, h4]
  unfold ip
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p, Finset.sum_ite_eq' Finset.univ p', Finset.sum_ite_mem,
    Finset.univ_inter, ite_eq_left (Finset.mem_univ p), ite_eq_left (Finset.mem_univ p'), Finset.sum_const, nsmul_eq_mul]
  split_ifs <;> ring

end Coef

section Vectors
variable (ρ : ℝ)

/-- Weights of the own part: `ρ` for the identifiers in `A` and `-1` for the last number. -/
def own (A : Finset (Fin n)) : Option (Fin n) → ℝ := fun o => o.elim (-1) fun s => if s ∈ A then ρ else 0

/-- Weights with which a model reads a training row at a test row with identifier `i`. -/
def tr (i : Fin n) : Option (Fin n) → ℝ := fun o => o.elim ρ fun s => if s = i then 1 else 0

/-- The mean of `tr` over the identifiers. -/
noncomputable def av (n : ℕ) : Option (Fin n) → ℝ := fun o => o.elim ρ fun _ => 1 / n

variable {ρ}

/-- **The own part does not see what the other models read.** -/
lemma own_tr {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) : ∑ o, own ρ A o * tr ρ i o = 0 := by
  rw [Fintype.sum_option]
  simp [own, tr, hi]

lemma own_own (A : Finset (Fin n)) : ∑ o, own ρ A o * own ρ A o = 1 + ρ ^ 2 * A.card := by
  rw [Fintype.sum_option]
  simp only [own, Option.elim_none, Option.elim_some, ite_mul, mul_ite, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl fun s _ => show (if s ∈ A then (if s ∈ A then ρ * ρ else 0) else 0) = if s ∈ A then ρ * ρ else 0 by split_ifs <;> rfl]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring

lemma own_av (A : Finset (Fin n)) : ∑ o, own ρ A o * av ρ n o = -ρ * (1 - A.card / n) := by
  rw [Fintype.sum_option]
  simp only [own, av, Option.elim_none, Option.elim_some, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring

lemma tr_tr (hn : 0 < n) (i j : Fin n) :
    ∑ o, (tr ρ i o - av ρ n o) * (tr ρ j o - av ρ n o) = (if i = j then 1 else 0) - 1 / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Fintype.sum_option]
  simp only [tr, av, Option.elim_none, Option.elim_some, sub_self, mul_zero, zero_add]
  have e : ∀ s : Fin n, ((if s = i then (1 : ℝ) else 0) - 1 / n) * ((if s = j then 1 else 0) - 1 / n)
      = (if s = i then (if i = j then 1 else 0) else 0) - (if s = i then 1 / (n : ℝ) else 0) - (if s = j then 1 / (n : ℝ) else 0)
        + 1 / n * (1 / n) := fun s => by
    rcases eq_or_ne s i with rfl | h1
    · split_ifs <;> ring
    · simp only [h1, ite_false]; split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Vectors

section Rule

/-- A row: an identifier and a sign, and the normal numbers. -/
abbrev Row (n : ℕ) := (Fin n × Bool) × (Option (Fin n) → ℝ)

variable (a ρ : ℝ) (pad : Finset (Fin n) → Finset (Fin n))

/-- The learner: the own part with the sign of the test row, and what the model reads from its training rows. -/
noncomputable def rule : Rule (Row n) := fun S z => a * (sg z.1.2 * ∑ o, own ρ (pad (S.map fun w => w.1.1).toFinset) o * z.2 o
  + ρ * (S.map fun w => ∑ o, tr ρ z.1.1 o * w.2 o).sum)

/-- The identifiers of the training rows of a model. -/
def ids (δ : Pt K b → Fin n × Bool) (k : Fin K) : Finset (Fin n) := (outFold K b k).image fun q => (δ q).1

lemma card_ids (δ : Pt K b → Fin n × Bool) (k : Fin K) : (ids δ k).card ≤ (K - 1) * b := Finset.card_image_le.trans (card_outFold k).le

lemma mem_ids (δ : Pt K b → Fin n × Bool) {p q : Pt K b} (h : q.1 ≠ p.1) : (δ q).1 ∈ ids δ p.1 :=
  Finset.mem_image.2 ⟨q, mem_out.2 h, rfl⟩

lemma rule_train (x : Pt K b → Row n) (k : Fin K) (z : Row n) : rule a ρ pad (trainSet x k) z
    = a * (sg z.1.2 * ∑ o, own ρ (pad (ids (fun q => (x q).1) k)) o * z.2 o + ρ * ∑ q ∈ outFold K b k, ∑ o, tr ρ z.1.1 o * (x q).2 o) := by
  have h : ((trainSet x k).map fun w => w.1.1).toFinset = ids (fun q => (x q).1) k := by
    unfold trainSet; rw [Multiset.map_map]; rfl
  unfold rule
  rw [h]
  unfold trainSet
  rw [Multiset.map_map]; rfl

/-- Weights of the numbers of the own row, and of a training row before and after centring. -/
noncomputable def wO (δ : Pt K b → Fin n × Bool) (p : Pt K b) (o : Option (Fin n)) : ℝ := a * (sg (δ p).2 * own ρ (pad (ids δ p.1)) o)
noncomputable def tE (δ : Pt K b → Fin n × Bool) (p : Pt K b) (o : Option (Fin n)) : ℝ := a * (ρ * tr ρ (δ p).1 o)
noncomputable def tJ (δ : Pt K b → Fin n × Bool) (p : Pt K b) (o : Option (Fin n)) : ℝ := a * (ρ * (tr ρ (δ p).1 o - av ρ n o))

lemma lossTable_form (x : Pt K b → Row n) (p : Pt K b) :
    lossTable (rule a ρ pad) x p = form (fun δ => coef (wO a ρ pad δ p) (tE a ρ δ p) p) x := by
  show rule a ρ pad (trainSet x p.1) (x p) = lin _ _
  rw [rule_train, lin_coef]
  simp only [wO, tE, Finset.mul_sum, mul_add, mul_assoc]

lemma normal_lin {κ : Type} [Fintype κ] (f : κ → ℝ) : Integrable (fun y : κ → ℝ => ∑ o, f o * y o) (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∫ y : κ → ℝ, ∑ o, f o * y o ∂(Measure.pi fun _ => gaussianReal 0 1) = 0 := by
  have c : ∀ o, Integrable (fun y : κ → ℝ => y o) (Measure.pi fun _ => gaussianReal 0 1) ∧
      ∫ y : κ → ℝ, y o ∂(Measure.pi fun _ => gaussianReal 0 1) = 0 := fun o => by
    have ev := measurePreserving_eval (fun _ : κ => gaussianReal 0 1) o
    have i : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
    exact ⟨ev.integrable_comp_of_integrable i, (Ladder.mp_integral ev i.aestronglyMeasurable).trans integral_id_gaussianReal⟩
  refine ⟨integrable_finsetSum _ fun o _ => (c o).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun o _ => (c o).1.const_mul _]
  exact Finset.sum_eq_zero fun o _ => by rw [integral_const_mul, (c o).2, mul_zero]

variable {α : Measure (Fin n)} [IsProbabilityMeasure α] (hα : ∀ f : Fin n → ℝ, ∫ i, f i ∂α = ∑ i, 1 / (n : ℝ) * f i)
  (β : Measure Bool) [IsProbabilityMeasure β]

include hα in
lemma int_tr (o : Option (Fin n)) : ∫ i, tr ρ i o ∂α = av ρ n o := by
  cases o with
  | none => simp [tr, av]
  | some s => rw [hα]; simp [tr, av]

include hα in
/-- The risk of a model. -/
lemma rule_new (x : Pt K b → Row n) (k : Fin K) :
    Integrable (fun z => rule a ρ pad (trainSet x k) z) (rowLaw (Option (Fin n)) (α.prod β)) ∧
    ∫ z, rule a ρ pad (trainSet x k) z ∂rowLaw (Option (Fin n)) (α.prod β) = a * (ρ * ∑ q ∈ outFold K b k, ∑ o, av ρ n o * (x q).2 o) := by
  simp only [rule_train]
  obtain ⟨f, hf⟩ : ∃ f, f = own ρ (pad (ids (fun q => (x q).1) k)) := ⟨_, rfl⟩
  rw [← hf]
  have g : ∫ i, ∑ q ∈ outFold K b k, ∑ o, tr ρ i o * (x q).2 o ∂α = ∑ q ∈ outFold K b k, ∑ o, av ρ n o * (x q).2 o := by
    rw [integral_finsetSum _ fun q _ => .of_finite]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_finsetSum _ fun o _ => .of_finite]
    exact Finset.sum_congr rfl fun o _ => by rw [integral_mul_const, int_tr ρ hα]
  have i1 : Integrable (fun z : Row n => sg z.1.2 * ∑ o, f o * z.2 o) (rowLaw (Option (Fin n)) (α.prod β)) :=
    (Integrable.of_finite (f := fun m : Fin n × Bool => sg m.2)).mul_prod (normal_lin f).1
  have i2 : Integrable (fun z : Row n => ρ * ∑ q ∈ outFold K b k, ∑ o, tr ρ z.1.1 o * (x q).2 o) (rowLaw (Option (Fin n)) (α.prod β)) :=
    (Integrable.of_finite (f := fun m : Fin n × Bool => ρ * ∑ q ∈ outFold K b k, ∑ o, tr ρ m.1 o * (x q).2 o)).comp_fst _
  refine ⟨(i1.add i2).const_mul a, ?_⟩
  have z1 : ∫ z : Row n, sg z.1.2 * ∑ o, f o * z.2 o ∂rowLaw (Option (Fin n)) (α.prod β) = 0 := by
    refine (integral_prod_mul (fun m : Fin n × Bool => sg m.2) fun y : Option (Fin n) → ℝ => ∑ o, f o * y o).trans ?_
    rw [(normal_lin f).2, mul_zero]
  have z2 : ∫ z : Row n, ρ * ∑ q ∈ outFold K b k, ∑ o, tr ρ z.1.1 o * (x q).2 o ∂rowLaw (Option (Fin n)) (α.prod β)
      = ρ * ∑ q ∈ outFold K b k, ∑ o, av ρ n o * (x q).2 o := by
    refine (integral_fun_fst fun m : Fin n × Bool => ρ * ∑ q ∈ outFold K b k, ∑ o, tr ρ m.1 o * (x q).2 o).trans ?_
    rw [probReal_univ, one_smul]
    refine (integral_fun_fst fun i : Fin n => ρ * ∑ q ∈ outFold K b k, ∑ o, tr ρ i o * (x q).2 o).trans ?_
    rw [probReal_univ, one_smul, integral_const_mul, g]
  rw [integral_const_mul, integral_add i1 i2, z1, z2, zero_add]

include hα in
lemma resid_form (x : Pt K b → Row n) (p : Pt K b) : resid (rule a ρ pad) (rowLaw (Option (Fin n)) (α.prod β)) x p
    = form (fun δ => coef (wO a ρ pad δ p) (tJ a ρ δ p) p) x := by
  have h : resid (rule a ρ pad) (rowLaw (Option (Fin n)) (α.prod β)) x p
      = lossTable (rule a ρ pad) x p - a * (ρ * ∑ q ∈ outFold K b p.1, ∑ o, av ρ n o * (x q).2 o) := by
    rw [← (rule_new a ρ pad hα β x p.1).2]; rfl
  rw [h, lossTable_form]
  unfold form
  rw [lin_coef, lin_coef, add_sub_assoc]
  congr 1
  simp only [tE, tJ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun o _ => by ring

end Rule

section Law
variable {a ρ : ℝ} {pad : Finset (Fin n) → Finset (Fin n)}
  (hpad : ∀ A : Finset (Fin n), A.card ≤ (K - 1) * b → A ⊆ pad A ∧ (pad A).card = (K - 1) * b)

include hpad in
lemma own_read (δ : Pt K b → Fin n × Bool) {p q : Pt K b} (h : q.1 ≠ p.1) : ∑ o, own ρ (pad (ids δ p.1)) o * tr ρ (δ q).1 o = 0 :=
  own_tr ((hpad _ (card_ids δ p.1)).1 (mem_ids δ h))

include hpad in
/-- Given the identifiers, the inner products for the table do not depend on the signs. -/
lemma ip_table (δ : Pt K b → Fin n × Bool) (p q : Pt K b) :
    ip (coef (wO a ρ pad δ p) (tE a ρ δ p) p) (coef (wO a ρ pad δ q) (tE a ρ δ q) q)
      = ip (coef (wO a ρ pad (fun s => ((δ s).1, true)) p) (tE a ρ (fun s => ((δ s).1, true)) p) p)
        (coef (wO a ρ pad (fun s => ((δ s).1, true)) q) (tE a ρ (fun s => ((δ s).1, true)) q) q) := by
  have z : ∀ (δ : Pt K b → Fin n × Bool) {p q : Pt K b}, q.1 ≠ p.1 → ∑ o, wO a ρ pad δ p o * tE a ρ δ q o = 0 := fun δ p q h => by
    have e : ∀ o, wO a ρ pad δ p o * tE a ρ δ q o = a * sg (δ p).2 * (a * ρ) * (own ρ (pad (ids δ p.1)) o * tr ρ (δ q).1 o) := fun o => by
      unfold wO tE; ring
    simp only [e, ← Finset.mul_sum, own_read hpad δ h, mul_zero]
  have z' : ∀ (δ : Pt K b → Fin n × Bool) {p q : Pt K b}, q.1 ≠ p.1 → ∑ o, tE a ρ δ q o * wO a ρ pad δ p o = 0 := fun δ p q h => by
    simp only [mul_comm (tE a ρ δ q _)]; exact z δ h
  rw [ip_coef, ip_coef]
  congr 1
  rcases eq_or_ne p q with rfl | h1
  · simp only [ite_true]
    refine Finset.sum_congr rfl fun o _ => ?_
    have e : ∀ s : Bool, a * (sg s * own ρ (pad (ids δ p.1)) o) * (a * (sg s * own ρ (pad (ids δ p.1)) o))
        = a ^ 2 * own ρ (pad (ids δ p.1)) o ^ 2 := fun s => by linear_combination a ^ 2 * own ρ (pad (ids δ p.1)) o ^ 2 * sg_mul_self s
    exact (e _).trans (e _).symm
  · simp only [h1, ite_false]
    by_cases h2 : p.1 = q.1
    · simp only [h2, ite_true]
    · simp only [h2, ite_false]
      rw [z δ (Ne.symm h2), z' δ h2, z _ (Ne.symm h2), z' _ h2]

include hpad in
/-- **The law of the table does not depend on the law of the signs.** -/
theorem table_law (α : Measure (Fin n)) [IsProbabilityMeasure α] (β β' : Measure Bool) [IsProbabilityMeasure β] [IsProbabilityMeasure β'] :
    (sampleLaw K b (rowLaw (Option (Fin n)) (α.prod β))).map (lossTable (rule a ρ pad))
      = (sampleLaw K b (rowLaw (Option (Fin n)) (α.prod β'))).map (lossTable (rule a ρ pad)) := by
  have e : lossTable (K := K) (b := b) (rule a ρ pad) = fun x p => form (fun δ => coef (wO a ρ pad δ p) (tE a ρ δ p) p) x :=
    funext fun x => funext fun p => lossTable_form a ρ pad x p
  refine Measure.ext fun S hS => ?_
  have key : ∀ (β : Measure Bool) [IsProbabilityMeasure β], (sampleLaw K b (rowLaw (Option (Fin n)) (α.prod β))).map (lossTable (rule a ρ pad)) S
      = ∫⁻ i, (gaussCoord (Pt K b) (Option (Fin n))).map (fun γ p => lin (coef (wO a ρ pad (fun s => (i s, true)) p)
        (tE a ρ (fun s => (i s, true)) p) p) γ) S ∂Measure.pi fun _ : Pt K b => α := fun β _ => by
    have mp : MeasurePreserving (fun (δ : Pt K b → Fin n × Bool) q => (δ q).1) (Measure.pi fun _ => α.prod β) (Measure.pi fun _ => α) :=
      measurePreserving_pi (fun _ : Pt K b => α.prod β) (fun _ : Pt K b => α) fun _ => measurePreserving_fst
    rw [e, law_form (α.prod β) (fun δ p => coef (wO a ρ pad δ p) (tE a ρ δ p) p) hS, ← mp.lintegral_comp .of_discrete]
    refine lintegral_congr fun δ => ?_
    rw [map_lin_eq_of_ip_eq _ _ fun p q => ip_table (a := a) (ρ := ρ) hpad δ p q]
  rw [key β, key β']

end Law

section Moments
variable {a ρ : ℝ} {pad : Finset (Fin n) → Finset (Fin n)}
  (hpad : ∀ A : Finset (Fin n), A.card ≤ (K - 1) * b → A ⊆ pad A ∧ (pad A).card = (K - 1) * b)

include hpad in
lemma ip_self (hn : 0 < n) (δ : Pt K b → Fin n × Bool) (p : Pt K b) :
    ip (coef (wO a ρ pad δ p) (tJ a ρ δ p) p) (coef (wO a ρ pad δ p) (tJ a ρ δ p) p)
      = a ^ 2 * (1 + ρ ^ 2 * ((K - 1) * b : ℕ)) + ((K - 1) * b : ℕ) * (a ^ 2 * ρ ^ 2 * (1 - 1 / n)) := by
  have h1 : ∑ o, wO a ρ pad δ p o * wO a ρ pad δ p o = a ^ 2 * (1 + ρ ^ 2 * ((K - 1) * b : ℕ)) := by
    have e : ∀ o, wO a ρ pad δ p o * wO a ρ pad δ p o = a ^ 2 * (own ρ (pad (ids δ p.1)) o * own ρ (pad (ids δ p.1)) o) := fun o => by
      unfold wO; linear_combination a ^ 2 * own ρ (pad (ids δ p.1)) o ^ 2 * sg_mul_self (δ p).2
    simp only [e, ← Finset.mul_sum, own_own]
    rw [(hpad _ (card_ids δ p.1)).2]
  have h2 : ∑ o, tJ a ρ δ p o * tJ a ρ δ p o = a ^ 2 * ρ ^ 2 * (1 - 1 / n) := by
    have e : ∀ o, tJ a ρ δ p o * tJ a ρ δ p o
        = a ^ 2 * ρ ^ 2 * ((tr ρ (δ p).1 o - av ρ n o) * (tr ρ (δ p).1 o - av ρ n o)) := fun o => by unfold tJ; ring
    simp only [e, ← Finset.mul_sum, tr_tr hn, ite_true]
  rw [ip_coef, h2, Finset.inter_self, card_outFold]
  simp only [ite_true, h1]

include hpad in
/-- The own part of a row and the centred reading of this row by another model are correlated with the sign of the row. -/
lemma own_centred (δ : Pt K b → Fin n × Bool) {p q : Pt K b} (h : q.1 ≠ p.1) :
    ∑ o, wO a ρ pad δ p o * tJ a ρ δ q o = a ^ 2 * ρ ^ 2 * (1 - ((K - 1) * b : ℕ) / n) * sg (δ p).2 := by
  have e : ∀ o, wO a ρ pad δ p o * tJ a ρ δ q o = a ^ 2 * ρ * sg (δ p).2 * (own ρ (pad (ids δ p.1)) o * tr ρ (δ q).1 o)
      - a ^ 2 * ρ * sg (δ p).2 * (own ρ (pad (ids δ p.1)) o * av ρ n o) := fun o => by unfold wO tJ; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, own_read hpad δ h, own_av]
  rw [(hpad _ (card_ids δ p.1)).2]; ring

include hpad in
lemma ip_cross (hn : 0 < n) (δ : Pt K b → Fin n × Bool) {p q : Pt K b} (h : p.1 ≠ q.1) :
    ip (coef (wO a ρ pad δ p) (tJ a ρ δ p) p) (coef (wO a ρ pad δ q) (tJ a ρ δ q) q)
      = a ^ 2 * ρ ^ 2 * (1 - ((K - 1) * b : ℕ) / n) * (sg (δ p).2 + sg (δ q).2)
        + ((outFold K b p.1 ∩ outFold K b q.1).card : ℝ) * (a ^ 2 * ρ ^ 2 * ((if (δ p).1 = (δ q).1 then 1 else 0) - 1 / n)) := by
  have h2 : ∑ o, tJ a ρ δ p o * tJ a ρ δ q o = a ^ 2 * ρ ^ 2 * ((if (δ p).1 = (δ q).1 then 1 else 0) - 1 / n) := by
    have e : ∀ o, tJ a ρ δ p o * tJ a ρ δ q o
        = a ^ 2 * ρ ^ 2 * ((tr ρ (δ p).1 o - av ρ n o) * (tr ρ (δ q).1 o - av ρ n o)) := fun o => by unfold tJ; ring
    simp only [e, ← Finset.mul_sum, tr_tr hn]
  have h3 : ∑ o, tJ a ρ δ p o * wO a ρ pad δ q o = a ^ 2 * ρ ^ 2 * (1 - ((K - 1) * b : ℕ) / n) * sg (δ q).2 := by
    simp only [mul_comm (tJ a ρ δ p _)]; exact own_centred hpad δ h
  have h4 : p ≠ q := fun e => h (congrArg Prod.fst e)
  rw [ip_coef, h2, h3, own_centred hpad δ (Ne.symm h), ite_eq_right h4, ite_eq_right h]; ring

variable {α : Measure (Fin n)} [IsProbabilityMeasure α] (hα : ∀ f : Fin n → ℝ, ∫ i, f i ∂α = ∑ i, 1 / (n : ℝ) * f i)
  (β : Measure Bool) [IsProbabilityMeasure β]

lemma mean_sg (p : Pt K b) : ∫ δ, sg (δ p).2 ∂(Measure.pi fun _ : Pt K b => α.prod β) = ∫ g, sg g ∂β :=
  (Ladder.mp_integral (f := fun m : Fin n × Bool => sg m.2) (measurePreserving_eval (fun _ : Pt K b => α.prod β) p)
    Measurable.of_discrete.aestronglyMeasurable).trans ((integral_fun_snd fun g => sg g).trans (by rw [probReal_univ, one_smul]))

include hα in
lemma mean_eq {p q : Pt K b} (h : p ≠ q) :
    ∫ δ, (if (δ p).1 = (δ q).1 then (1 : ℝ) else 0) ∂(Measure.pi fun _ : Pt K b => α.prod β) = 1 / n := by
  have mp := update_mp (K := K) (b := b) (α.prod β) p
  refine (Ladder.mp_integral (f := fun δ : Pt K b → Fin n × Bool => if (δ p).1 = (δ q).1 then (1 : ℝ) else 0) mp
    Measurable.of_discrete.aestronglyMeasurable).symm.trans ?_
  rw [integral_prod _ .of_finite]
  have inner : ∀ δ : Pt K b → Fin n × Bool,
      ∫ m, (if (Function.update δ p m p).1 = (Function.update δ p m q).1 then (1 : ℝ) else 0) ∂α.prod β = 1 / n := fun δ => by
    simp only [Function.update_self, Function.update_of_ne (Ne.symm h)]
    refine (integral_fun_fst fun i : Fin n => if i = (δ q).1 then (1 : ℝ) else 0).trans ?_
    rw [probReal_univ, one_smul, hα]; simp
  simp only [inner]; simp

include hpad hα in
/-- The second moments of the centred losses. -/
theorem moments (hn : 0 < n) :
    (∀ p, ∫ x, resid (rule a ρ pad) (rowLaw (Option (Fin n)) (α.prod β)) x p ^ 2 ∂sampleLaw K b (rowLaw (Option (Fin n)) (α.prod β))
      = a ^ 2 * (1 + ρ ^ 2 * ((K - 1) * b : ℕ)) + ((K - 1) * b : ℕ) * (a ^ 2 * ρ ^ 2 * (1 - 1 / n))) ∧
    ∀ p q : Pt K b, p.1 ≠ q.1 → ∫ x, resid (rule a ρ pad) (rowLaw (Option (Fin n)) (α.prod β)) x p
        * resid (rule a ρ pad) (rowLaw (Option (Fin n)) (α.prod β)) x q ∂sampleLaw K b (rowLaw (Option (Fin n)) (α.prod β))
      = 2 * (a ^ 2 * ρ ^ 2 * (1 - ((K - 1) * b : ℕ) / n)) * ∫ g, sg g ∂β := by
  simp only [resid_form a ρ pad hα β, integral_form_mul]
  refine ⟨fun p => ?_, fun p q h => ?_⟩
  · simp only [sq (form _ _)]
    rw [integral_form_mul]
    simp only [ip_self hpad hn, integral_const, probReal_univ, one_smul]
  · have h' : p ≠ q := fun e => h (congrArg Prod.fst e)
    simp only [fun δ => ip_cross (a := a) (ρ := ρ) hpad hn δ h]
    rw [integral_add .of_finite .of_finite, integral_const_mul, integral_add .of_finite .of_finite, mean_sg, mean_sg, integral_const_mul,
      integral_const_mul, integral_sub .of_finite .of_finite, mean_eq hα β h', integral_const, probReal_univ, one_smul]
    ring

end Moments

section Params

/-- The number of identifiers and the two scales. -/
lemma params {L : ℕ} (hL : 1 ≤ L) {c₁ D₀ : ℝ} (hc₁ : c₁ < 1) (hD₀ : 0 < D₀) : ∃ (n : ℕ) (a ρ : ℝ), 0 < n ∧ L ≤ n ∧
    a ^ 2 * (1 + ρ ^ 2 * L) + L * (a ^ 2 * ρ ^ 2 * (1 - 1 / n)) = D₀ ∧
    ∀ c, |c| ≤ c₁ → ∃ r, |r| ≤ 1 ∧ L * (2 * (a ^ 2 * ρ ^ 2 * (1 - L / n)) * r) = c * D₀ := by
  obtain ⟨c₂, h1, h2, h3⟩ : ∃ c₂ : ℝ, 0 ≤ c₂ ∧ c₂ < 1 ∧ c₁ ≤ c₂ := ⟨max c₁ 0, le_max_right _ _, max_lt hc₁ one_pos, le_max_left _ _⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 - c₂ := ⟨_, rfl⟩
  have e0 : 0 < ε := by linarith
  have e1 : ε ≤ 1 := by linarith
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * L / ε)
  rw [div_le_iff₀ e0] at hn
  have n1 : (0 : ℝ) < n := by
    by_contra h
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) e0.le]
  have n2 : (L : ℝ) ≤ n := by nlinarith [mul_le_mul_of_nonneg_left e1 n1.le]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = L / n := ⟨_, rfl⟩
  have x1 : x ≤ ε / 2 := by rw [hx, div_le_iff₀ n1]; linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / n := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have y1 : y ≤ x := by rw [hy, hx]; exact div_le_div_of_nonneg_right hL' n1.le
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 / ε := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have R1 : R * ε = 1 := by rw [hR]; field_simp
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ ^ 2 = R := ⟨√R, Real.sq_sqrt R0.le⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + R * L + L * (R * (1 - y)) := ⟨_, rfl⟩
  have B0 : 0 < B := by
    have : 0 ≤ L * (R * (1 - y)) := mul_nonneg (by linarith) (mul_nonneg R0.le (by linarith))
    rw [hB]; nlinarith [mul_pos R0 (by linarith : (0 : ℝ) < L)]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ^ 2 = D₀ / B := ⟨√(D₀ / B), Real.sq_sqrt (by positivity)⟩
  have ha' : a ^ 2 * B = D₀ := by rw [ha]; field_simp
  have a0 : 0 < a ^ 2 := by rw [ha]; positivity
  have RL : 0 < R * L := mul_pos R0 (by linarith)
  -- the range of the covariance
  have M : c₂ * B ≤ 2 * L * (R * (1 - x)) := by
    have m1 : B ≤ 1 + 2 * (R * L) := by rw [hB]; nlinarith [mul_nonneg RL.le y0]
    have m2 := mul_le_mul_of_nonneg_left m1 h1
    have m3 : R * L * x ≤ R * L * (ε / 2) := mul_le_mul_of_nonneg_left x1 RL.le
    have m4 : R * L * ε = L := by linear_combination L * R1
    have m5 : c₂ = 1 - ε := by linarith
    rw [m5] at m2 ⊢
    nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = L * (2 * (a ^ 2 * R * (1 - x))) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by
    rw [hQ]
    have : 0 < 1 - x := by linarith
    positivity
  have MQ : c₂ * D₀ ≤ Q := by
    have := mul_le_mul_of_nonneg_left M a0.le
    rw [hQ, ← ha']; linarith
  refine ⟨n, a, ρ, by exact_mod_cast n1, by exact_mod_cast n2, ?_, fun c hc => ⟨c * D₀ / Q, ?_, ?_⟩⟩
  · rw [hρ, ← hy]; rw [hB] at ha'; linear_combination ha'
  · rw [abs_div, abs_mul, abs_of_pos hD₀, abs_of_pos Q0, div_le_one Q0]
    exact (mul_le_mul_of_nonneg_right (hc.trans h3) hD₀.le).trans MQ
  · rw [hρ, ← hx]
    have : L * (2 * (a ^ 2 * R * (1 - x)) * (c * D₀ / Q)) = Q * (c * D₀ / Q) := by rw [hQ]; ring
    rw [this, mul_div_cancel₀ _ Q0.ne']

/-- A coin with a given mean of the sign. -/
lemma exists_coin {r : ℝ} (hr : |r| ≤ 1) : ∃ β : Measure Bool, IsProbabilityMeasure β ∧ ∫ g, sg g ∂β = r := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  obtain ⟨β, h3, h4⟩ := exists_seedLaw (r := fun g : Bool => (1 + sg g * r) / 2) (fun g => by cases g <;> simp only [sg] <;> norm_num <;> linarith)
    (by rw [Fintype.sum_bool]; simp only [sg]; norm_num; ring)
  refine ⟨β, h3, ?_⟩
  rw [h4, Fintype.sum_bool]; simp only [sg]; norm_num; ring

lemma exists_fair {n : ℕ} (hn : 0 < n) :
    ∃ α : Measure (Fin n), IsProbabilityMeasure α ∧ ∀ f : Fin n → ℝ, ∫ i, f i ∂α = ∑ i, 1 / (n : ℝ) * f i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact exists_seedLaw (r := fun _ : Fin n => 1 / (n : ℝ)) (fun _ => by positivity) (by simp [hn'])

lemma exists_pad {L : ℕ} (hL : L ≤ n) : ∃ pad : Finset (Fin n) → Finset (Fin n), ∀ A, A.card ≤ L → A ⊆ pad A ∧ (pad A).card = L := by
  have h : ∀ A : Finset (Fin n), ∃ B : Finset (Fin n), A.card ≤ L → A ⊆ B ∧ B.card = L := fun A => by
    by_cases hA : A.card ≤ L
    · obtain ⟨B, h1, h2⟩ := Finset.exists_superset_card_eq hA (by simpa using hL)
      exact ⟨B, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨A, fun h => absurd h hA⟩
  choose pad hpad using h
  exact ⟨pad, hpad⟩

end Params

end NoSeed
end PriceOfTable
