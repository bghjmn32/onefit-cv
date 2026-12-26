import PriceLean.Trunc
import PriceLean.Rule
/-! # Empirical risk minimisation with an affine loss and a quadratic penalty -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable

section Learner
variable {ι : Type*} [Fintype ι]

/-- Affine loss `f(w; (y,x)) = y + ⟨x,w⟩`. -/
def affLoss (w : ι → ℝ) (z : ℝ × (ι → ℝ)) : ℝ := z.1 + ∑ i, z.2 i * w i

/-- Regularised empirical risk `mean_S f(w;·) + ½|w|²`. -/
noncomputable def ridgeObj (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) : ℝ :=
  (S.map (affLoss w)).sum / Multiset.card S + (∑ i, w i ^ 2) / 2

/-- Its minimiser `ŵ(S) = -mean_S x`. -/
noncomputable def ridgeFit (S : Multiset (ℝ × (ι → ℝ))) : ι → ℝ :=
  fun i => -((S.map fun z => z.2 i).sum / Multiset.card S)

/-- The learning rule: quadratically regularised empirical risk minimisation on `S`, followed by
the same affine loss at the test point. -/
noncomputable def ridge (ι : Type*) [Fintype ι] : Rule (ℝ × (ι → ℝ)) := fun S z => affLoss (ridgeFit S) z

lemma sum_affLoss (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) :
    (S.map (affLoss w)).sum = (S.map Prod.fst).sum + ∑ i, (S.map fun z => z.2 i).sum * w i := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, affLoss, add_mul, Finset.sum_add_distrib]
    ring

theorem ridgeObj_eq (S : Multiset (ℝ × (ι → ℝ))) (w : ι → ℝ) :
    ridgeObj S w = ridgeObj S (ridgeFit S) + (∑ i, (w i - ridgeFit S i) ^ 2) / 2 := by
  have e : ∀ v : ι → ℝ, ridgeObj S v = (S.map Prod.fst).sum / Multiset.card S
      + ∑ i, (-(ridgeFit S i) * v i + v i ^ 2 / 2) := by
    intro v
    unfold ridgeObj
    rw [sum_affLoss, add_div, Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ridgeFit
    ring
  rw [e w, e (ridgeFit S), Finset.sum_div, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ridgeFit_lt (S : Multiset (ℝ × (ι → ℝ))) {w : ι → ℝ} (hw : w ≠ ridgeFit S) :
    ridgeObj S (ridgeFit S) < ridgeObj S w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  rw [ridgeObj_eq S w]
  have : 0 < ∑ i, (w i - ridgeFit S i) ^ 2 :=
    Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
      have : w i - ridgeFit S i ≠ 0 := sub_ne_zero.2 hi
      positivity⟩
  linarith

variable {K b : ℕ}

lemma card_trainSet' {Z : Type*} (x : Pt K b → Z) (k : Fin K) :
    Multiset.card (trainSet x k) = (K - 1) * b := by
  unfold trainSet
  rw [Multiset.card_map]
  exact card_outFold k

omit [Fintype ι] in
lemma ridgeFit_trainSet (x : Pt K b → ℝ × (ι → ℝ)) (k : Fin K) (i : ι) :
    ridgeFit (trainSet x k) i = -((∑ a ∈ outFold K b k, (x a).2 i) / (((K - 1) * b : ℕ) : ℝ)) := by
  unfold ridgeFit
  rw [card_trainSet', trainSet, Multiset.map_map]
  rfl

lemma ridge_table (x : Pt K b → ℝ × (ι → ℝ)) (p : Pt K b) :
    lossTable (ridge ι) x p
      = (x p).1 - (∑ a ∈ outFold K b p.1, ∑ i, (x p).2 i * (x a).2 i) / (((K - 1) * b : ℕ) : ℝ) := by
  unfold lossTable ridge affLoss
  simp only [ridgeFit_trainSet, sub_eq_add_neg]
  congr 1
  rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]; ring

lemma measurable_ridge_table : Measurable (lossTable (K := K) (b := b) (ridge ι)) := by
  refine Measurable.of_eval fun p => ?_
  simp only [ridge_table]
  fun_prop

end Learner

section TwoBody
variable {Z : Type*} [MeasurableSpace Z] {K b : ℕ} {P : Measure Z} [IsProbabilityMeasure P]

lemma integral_zero_of_update {F : (Pt K b → Z) → ℝ} (hF : Integrable F (sampleLaw K b P)) (p : Pt K b)
    (h : ∀ x, ∫ z, F (Function.update x p z) ∂P = 0) : ∫ x, F x ∂sampleLaw K b P = 0 := by
  have mp := update_mp P p
  have e : ∫ x, F x ∂sampleLaw K b P
      = ∫ q, F (Function.update q.1 p q.2) ∂((sampleLaw K b P).prod P) := by
    have hF' : AEStronglyMeasurable F (((sampleLaw K b P).prod P).map
        fun q => Function.update q.1 p q.2) := by rw [mp.map_eq]; exact hF.aestronglyMeasurable
    rw [← integral_map mp.measurable.aemeasurable hF', mp.map_eq]
  have i2 : Integrable (fun q : (Pt K b → Z) × Z => F (Function.update q.1 p q.2))
      ((sampleLaw K b P).prod P) := (mp.integrable_comp hF.aestronglyMeasurable).2 hF
  rw [e, integral_prod _ i2]
  simp [h]

lemma pair_mp {p a : Pt K b} (h : p ≠ a) :
    MeasurePreserving (fun x : Pt K b → Z => (x p, x a)) (sampleLaw K b P) (P.prod P) := by
  have m : Measurable fun x : Pt K b → Z => (x p, x a) := by fun_prop
  refine ⟨m, ?_⟩
  have ind : IndepFun (fun x : Pt K b → Z => x p) (fun x => x a) (sampleLaw K b P) := by
    have := iIndepFun_pi (μ := fun _ : Pt K b => P) (X := fun _ z => z) (fun _ => aemeasurable_id)
    exact this.indepFun h
  have e1 : (sampleLaw K b P).map (fun x => x p) = P := (measurePreserving_eval (fun _ : Pt K b => P) p).map_eq
  have e2 : (sampleLaw K b P).map (fun x => x a) = P := (measurePreserving_eval (fun _ : Pt K b => P) a).map_eq
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply p).aemeasurable
    (measurable_pi_apply a).aemeasurable).1 ind, e1, e2]

variable {A : Z → ℝ} {k : Z → Z → ℝ}

/-- One-body term plus degenerate two-body kernel: `J_p = A(x_p) - L⁻¹ ∑_{a outside the fold}
k(x_p, x_a)`. -/
noncomputable def twoBody (K b : ℕ) (A : Z → ℝ) (k : Z → Z → ℝ) (x : Pt K b → Z) (p : Pt K b) : ℝ :=
  A (x p) - (∑ a ∈ outFold K b p.1, k (x p) (x a)) / (((K - 1) * b : ℕ) : ℝ)

structure Degen (P : Measure Z) (A : Z → ℝ) (k : Z → Z → ℝ) : Prop where
  A2 : MemLp A 2 P
  A0 : ∫ z, A z ∂P = 0
  k2 : MemLp (fun q : Z × Z => k q.1 q.2) 2 (P.prod P)
  symm : ∀ z z', k z z' = k z' z
  k0 : ∀ z', ∫ z, k z z' ∂P = 0

variable (h : Degen P A k)
include h

lemma Degen.memA (p : Pt K b) : MemLp (fun x : Pt K b → Z => A (x p)) 2 (sampleLaw K b P) :=
  h.A2.comp_measurePreserving (measurePreserving_eval (fun _ : Pt K b => P) p)

lemma Degen.memk {p a : Pt K b} (hpa : p ≠ a) :
    MemLp (fun x : Pt K b → Z => k (x p) (x a)) 2 (sampleLaw K b P) :=
  h.k2.comp_measurePreserving (pair_mp hpa)

omit [IsProbabilityMeasure P] in
lemma Degen.k0' (z : Z) : ∫ z', k z z' ∂P = 0 := by simpa only [h.symm z] using h.k0 z

lemma Degen.AA {p q : Pt K b} (hpq : p ≠ q) : ∫ x, A (x p) * A (x q) ∂sampleLaw K b P = 0 := by
  refine integral_zero_of_update ((h.memA p).integrable_mul (h.memA q)) p fun x => ?_
  simp only [Function.update_self, Function.update_of_ne hpq.symm, integral_mul_const, h.A0, zero_mul]

lemma Degen.AAself (p : Pt K b) : ∫ x, A (x p) * A (x p) ∂sampleLaw K b P = ∫ z, A z ^ 2 ∂P := by
  have mp := measurePreserving_eval (fun _ : Pt K b => P) p
  have := integral_map (μ := sampleLaw K b P) (φ := fun x : Pt K b → Z => x p) mp.measurable.aemeasurable
    (f := fun z => A z ^ 2) (by rw [show (sampleLaw K b P).map (fun x => x p) = P from mp.map_eq]
                                exact h.A2.aestronglyMeasurable.pow 2)
  rw [show (sampleLaw K b P).map (fun x => x p) = P from mp.map_eq] at this
  rw [this]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

lemma Degen.Ak {p q a : Pt K b} (hqa : q ≠ a) (hpq : p ≠ q ∨ p ≠ a) :
    ∫ x, A (x p) * k (x q) (x a) ∂sampleLaw K b P = 0 := by
  have int := (h.memA (K := K) (b := b) p).integrable_mul (h.memk hqa)
  rcases hpq with hp | hp
  · refine integral_zero_of_update int q fun x => ?_
    simp only [Function.update_self, Function.update_of_ne hp, Function.update_of_ne hqa.symm,
      integral_const_mul, h.k0, mul_zero]
  · refine integral_zero_of_update int a fun x => ?_
    simp only [Function.update_self, Function.update_of_ne hp, Function.update_of_ne hqa,
      integral_const_mul, h.k0', mul_zero]

lemma Degen.kk_self {p a : Pt K b} (hpa : p ≠ a) :
    ∫ x, k (x p) (x a) * k (x p) (x a) ∂sampleLaw K b P = ∫ q, k q.1 q.2 ^ 2 ∂(P.prod P) := by
  have mp := pair_mp (P := P) hpa
  have := integral_map (μ := sampleLaw K b P) (φ := fun x : Pt K b → Z => (x p, x a))
    mp.measurable.aemeasurable (f := fun q => k q.1 q.2 ^ 2)
    (by rw [mp.map_eq]; exact h.k2.aestronglyMeasurable.pow 2)
  rw [mp.map_eq] at this
  rw [this]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)

lemma Degen.kk {p a q a' : Pt K b} (hpa : p ≠ a) (hqa : q ≠ a')
    (hne : (p ≠ q ∧ p ≠ a') ∨ (a ≠ q ∧ a ≠ a')) :
    ∫ x, k (x p) (x a) * k (x q) (x a') ∂sampleLaw K b P = 0 := by
  have int := (h.memk (K := K) (b := b) hpa).integrable_mul (h.memk hqa)
  rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine integral_zero_of_update int p fun x => ?_
    simp only [Function.update_self, Function.update_of_ne hpa.symm, Function.update_of_ne h1.symm,
      Function.update_of_ne h2.symm, integral_mul_const, h.k0, zero_mul]
  · refine integral_zero_of_update int a fun x => ?_
    simp only [Function.update_self, Function.update_of_ne hpa, Function.update_of_ne h1.symm,
      Function.update_of_ne h2.symm, integral_mul_const, h.k0', zero_mul]

lemma Degen.expand (p q : Pt K b) :
    ∫ x, twoBody K b A k x p * twoBody K b A k x q ∂sampleLaw K b P
      = ∫ x, A (x p) * A (x q) ∂sampleLaw K b P
        - (∑ a ∈ outFold K b q.1, ∫ x, A (x p) * k (x q) (x a) ∂sampleLaw K b P) / (((K - 1) * b : ℕ) : ℝ)
        - (∑ a ∈ outFold K b p.1, ∫ x, A (x q) * k (x p) (x a) ∂sampleLaw K b P) / (((K - 1) * b : ℕ) : ℝ)
        + (∑ a ∈ outFold K b p.1, ∑ a' ∈ outFold K b q.1,
            ∫ x, k (x p) (x a) * k (x q) (x a') ∂sampleLaw K b P) / (((K - 1) * b : ℕ) : ℝ) ^ 2 := by
  set L : ℝ := (((K - 1) * b : ℕ) : ℝ) with hL
  have ne : ∀ {p a : Pt K b}, a ∈ outFold K b p.1 → p ≠ a := by
    rintro p a ha rfl; exact notMem_outFold p ha
  have e : ∀ x : Pt K b → Z, twoBody K b A k x p * twoBody K b A k x q
      = A (x p) * A (x q) - (∑ a ∈ outFold K b q.1, A (x p) * k (x q) (x a)) / L
        - (∑ a ∈ outFold K b p.1, A (x q) * k (x p) (x a)) / L
        + (∑ a ∈ outFold K b p.1, ∑ a' ∈ outFold K b q.1, k (x p) (x a) * k (x q) (x a')) / L ^ 2 := by
    intro x
    unfold twoBody
    rw [← Finset.sum_mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hL]
    ring
  have i1 : Integrable (fun x : Pt K b → Z => A (x p) * A (x q)) (sampleLaw K b P) :=
    (h.memA p).integrable_mul (h.memA q)
  have i2 : ∀ (p q : Pt K b), Integrable (fun x : Pt K b → Z =>
      (∑ a ∈ outFold K b q.1, A (x p) * k (x q) (x a)) / L) (sampleLaw K b P) := fun p q =>
    (integrable_finsetSum _ fun a ha => (h.memA p).integrable_mul (h.memk (ne ha))).div_const L
  have i3 : Integrable (fun x : Pt K b → Z => (∑ a ∈ outFold K b p.1, ∑ a' ∈ outFold K b q.1,
      k (x p) (x a) * k (x q) (x a')) / L ^ 2) (sampleLaw K b P) :=
    (integrable_finsetSum _ fun a ha => integrable_finsetSum _ fun a' ha' =>
      (h.memk (ne ha)).integrable_mul (h.memk (ne ha'))).div_const _
  have s1 : ∀ p q : Pt K b, ∫ x, ∑ a ∈ outFold K b q.1, A (x p) * k (x q) (x a) ∂sampleLaw K b P
      = ∑ a ∈ outFold K b q.1, ∫ x, A (x p) * k (x q) (x a) ∂sampleLaw K b P := fun p q =>
    integral_finsetSum _ fun a ha => (h.memA p).integrable_mul (h.memk (ne ha))
  have s2 : ∫ x, ∑ a ∈ outFold K b p.1, ∑ a' ∈ outFold K b q.1, k (x p) (x a) * k (x q) (x a') ∂sampleLaw K b P
      = ∑ a ∈ outFold K b p.1, ∑ a' ∈ outFold K b q.1,
        ∫ x, k (x p) (x a) * k (x q) (x a') ∂sampleLaw K b P :=
    (integral_finsetSum _ fun a ha => integrable_finsetSum _ fun a' ha' =>
      (h.memk (ne ha)).integrable_mul (h.memk (ne ha'))).trans
    (Finset.sum_congr rfl fun a ha => integral_finsetSum _ fun a' ha' =>
      (h.memk (ne ha)).integrable_mul (h.memk (ne ha')))
  have i12 : Integrable (fun x : Pt K b → Z => A (x p) * A (x q)
      - (∑ a ∈ outFold K b q.1, A (x p) * k (x q) (x a)) / L) (sampleLaw K b P) := i1.sub (i2 p q)
  have i122 : Integrable (fun x : Pt K b → Z => A (x p) * A (x q)
      - (∑ a ∈ outFold K b q.1, A (x p) * k (x q) (x a)) / L
      - (∑ a ∈ outFold K b p.1, A (x q) * k (x p) (x a)) / L) (sampleLaw K b P) := i12.sub (i2 q p)
  simp only [e]
  rw [integral_add i122 i3, integral_sub i12 (i2 q p), integral_sub i1 (i2 p q), integral_div, integral_div, integral_div,
    s1 p q, s1 q p, s2]

theorem Degen.sq (hK : 2 ≤ K) (hb : 1 ≤ b) (p : Pt K b) :
    ∫ x, twoBody K b A k x p ^ 2 ∂sampleLaw K b P
      = ∫ z, A z ^ 2 ∂P + (∫ q, k q.1 q.2 ^ 2 ∂(P.prod P)) / (((K - 1) * b : ℕ) : ℝ) := by
  have ne : ∀ {a : Pt K b}, a ∈ outFold K b p.1 → p ≠ a := by
    rintro a ha rfl; exact notMem_outFold p ha
  have hL : (((K - 1) * b : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (K - 1) * b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this.ne'
  simp only [pow_two (twoBody K b A k _ p)]
  rw [h.expand p p, h.AAself p]
  have z1 : ∑ a ∈ outFold K b p.1, ∫ x, A (x p) * k (x p) (x a) ∂sampleLaw K b P = 0 :=
    Finset.sum_eq_zero fun a ha => h.Ak (ne ha) (Or.inr (ne ha))
  have z2 : ∑ a ∈ outFold K b p.1, ∑ a' ∈ outFold K b p.1,
      ∫ x, k (x p) (x a) * k (x p) (x a') ∂sampleLaw K b P
        = (((K - 1) * b : ℕ) : ℝ) * ∫ q, k q.1 q.2 ^ 2 ∂(P.prod P) := by
    have : ∀ a ∈ outFold K b p.1, ∑ a' ∈ outFold K b p.1,
        ∫ x, k (x p) (x a) * k (x p) (x a') ∂sampleLaw K b P = ∫ q, k q.1 q.2 ^ 2 ∂(P.prod P) := by
      intro a ha
      rw [Finset.sum_eq_single a, h.kk_self (ne ha)]
      · intro a' ha' haa
        exact h.kk (ne ha) (ne ha') (Or.inr ⟨(ne ha).symm, haa.symm⟩)
      · exact fun hh => absurd ha hh
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_outFold, nsmul_eq_mul]
  rw [z1, z2]
  field_simp
  ring

theorem Degen.cross {p q : Pt K b} (hpq : p.1 ≠ q.1) :
    ∫ x, twoBody K b A k x p * twoBody K b A k x q ∂sampleLaw K b P
      = (∫ q, k q.1 q.2 ^ 2 ∂(P.prod P)) / (((K - 1) * b : ℕ) : ℝ) ^ 2 := by
  have ne : ∀ {p a : Pt K b}, a ∈ outFold K b p.1 → p ≠ a := by
    rintro p a ha rfl; exact notMem_outFold p ha
  have hne : p ≠ q := fun h => hpq (by rw [h])
  have mq : q ∈ outFold K b p.1 := by simp [outFold, hpq.symm]
  have mp : p ∈ outFold K b q.1 := by simp [outFold, hpq]
  rw [h.expand p q, h.AA hne,
    Finset.sum_eq_zero fun a ha => h.Ak (ne ha) (Or.inl hne),
    Finset.sum_eq_zero fun a ha => h.Ak (ne ha) (Or.inl hne.symm)]
  have z : ∑ a ∈ outFold K b p.1, ∑ a' ∈ outFold K b q.1,
      ∫ x, k (x p) (x a) * k (x q) (x a') ∂sampleLaw K b P = ∫ q, k q.1 q.2 ^ 2 ∂(P.prod P) := by
    rw [Finset.sum_eq_single q, Finset.sum_eq_single p, ← h.kk_self hne]
    · exact integral_congr_ae (ae_of_all _ fun x => by simp only [h.symm (x q) (x p)])
    · intro a' ha' haa
      exact h.kk hne (ne ha') (Or.inl ⟨hne, haa.symm⟩)
    · exact fun hh => absurd mp hh
    · intro a ha haq
      refine Finset.sum_eq_zero fun a' ha' => ?_
      by_cases hp : p = a'
      · subst hp
        have := h.kk (p := q) (a := p) (q := p) (a' := a) hne.symm (ne ha) (Or.inl ⟨hne.symm, haq.symm⟩)
        rw [← this]
        exact integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
      · exact h.kk (ne ha) (ne ha') (Or.inl ⟨hne, hp⟩)
    · exact fun hh => absurd mq hh
  rw [z]; ring

end TwoBody

end PriceOfTable
