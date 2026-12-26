import PriceLean.Upper
/-! # The lower end `C = -D` is attained -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PriceOfTable
variable {Z : Type*} {K b : ℕ}

/-- Centred indicator function. -/
noncomputable def cInd (A : Set Z) (a : ℝ) (z : Z) : ℝ := A.indicator (fun _ => (1 : ℝ)) z - a

lemma cInd_mem {A : Set Z} {a : ℝ} {z : Z} (h : z ∈ A) : cInd A a z = 1 - a := by simp [cInd, h]
lemma cInd_notMem {A : Set Z} {a : ℝ} {z : Z} (h : z ∉ A) : cInd A a z = -a := by simp [cInd, h]

lemma abs_cInd_le {A : Set Z} {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (z : Z) : |cInd A a z| ≤ 1 := by
  by_cases h : z ∈ A
  · rw [cInd_mem h, abs_le]; constructor <;> linarith
  · rw [cInd_notMem h, abs_le]; constructor <;> linarith

lemma measurable_cInd [MeasurableSpace Z] {A : Set Z} (hA : MeasurableSet A) (a : ℝ) : Measurable (cInd A a) :=
  (measurable_const.indicator hA).sub measurable_const

lemma integral_cInd [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {A : Set Z} (hA : MeasurableSet A) :
    ∫ z, cInd A (P.real A) z ∂P = 0 := by
  unfold cInd
  rw [integral_sub ((integrable_const _).indicator hA) (integrable_const _), integral_indicator_const _ hA]
  simp

lemma abs_multiset_sum_le {α : Type*} {f : α → ℝ} {c : ℝ} (hf : ∀ x, |f x| ≤ c) (S : Multiset α) :
    |(S.map f).sum| ≤ c * Multiset.card S := by
  induction S using Multiset.induction with
  | empty => simp
  | cons x S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    push_cast
    calc |f x + (S.map f).sum| ≤ |f x| + |(S.map f).sum| := abs_add_le _ _
      _ ≤ c + c * Multiset.card S := add_le_add (hf x) ih
      _ = c * (Multiset.card S + 1) := by ring

/-- The antisymmetric kernel. -/
def antiK (u v : Z → ℝ) (z z' : Z) : ℝ := u z * v z' - v z * u z'

lemma antiK_swap (u v : Z → ℝ) (z z' : Z) : antiK u v z z' = -antiK u v z' z := by unfold antiK; ring

/-- The antisymmetric rule: the antisymmetric kernel averaged over the training sample and
rescaled into `[0,1]`. -/
noncomputable def antiRule (u v : Z → ℝ) : Rule Z := fun S z =>
  1 / 2 + (S.map fun z' => antiK u v z z').sum / (4 * Multiset.card S)

lemma antiRule_mem {u v : Z → ℝ} (hu : ∀ z, |u z| ≤ 1) (hv : ∀ z, |v z| ≤ 1) (S : Multiset Z) (z : Z) :
    antiRule u v S z ∈ Icc (0 : ℝ) 1 := by
  have h1 : ∀ z', |antiK u v z z'| ≤ 2 := fun z' => by
    unfold antiK
    have a1 := mul_le_mul (hu z) (hv z') (abs_nonneg _) zero_le_one
    have a2 := mul_le_mul (hv z) (hu z') (abs_nonneg _) zero_le_one
    rw [← abs_mul] at a1 a2
    calc |u z * v z' - v z * u z'| ≤ |u z * v z'| + |v z * u z'| := abs_sub _ _
      _ ≤ 2 := by linarith
  have h2 := abs_multiset_sum_le h1 S
  have h3 : |(S.map fun z' => antiK u v z z').sum / (4 * Multiset.card S)| ≤ 1 / 2 := by
    rcases Nat.eq_zero_or_pos (Multiset.card S) with h | h
    · rw [h]; simp
    · have hc : (0 : ℝ) < Multiset.card S := by exact_mod_cast h
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Multiset.card S), div_le_iff₀ (by positivity)]
      linarith
  have := abs_le.1 h3
  unfold antiRule
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma antiRule_train (u v : Z → ℝ) (x : Pt K b → Z) (k : Fin K) (z : Z) : antiRule u v (trainSet x k) z
    = 1 / 2 + (∑ j ∈ outFold K b k, antiK u v z (x j)) / (4 * ((K - 1) * b : ℕ)) := by
  unfold antiRule trainSet
  rw [Multiset.map_map, Multiset.card_map]
  have : Multiset.card (outFold K b k).val = (K - 1) * b := card_outFold k
  rw [this]; rfl

variable [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]

lemma antiRule_risk {u v : Z → ℝ} (iu : Integrable u P) (iv : Integrable v P) (u0 : ∫ z, u z ∂P = 0)
    (v0 : ∫ z, v z ∂P = 0) (x : Pt K b → Z) (k : Fin K) : foldRisk (antiRule u v) P x k = 1 / 2 := by
  have i1 : ∀ j, Integrable (fun z => antiK u v z (x j)) P := fun j =>
    (iu.mul_const (v (x j))).sub (iv.mul_const (u (x j)))
  have e : ∀ j, ∫ z, antiK u v z (x j) ∂P = 0 := fun j => by
    unfold antiK
    rw [integral_sub (iu.mul_const _) (iv.mul_const _), integral_mul_const, integral_mul_const, u0, v0]
    ring
  have e0 : ∫ z, (∑ j ∈ outFold K b k, antiK u v z (x j)) / (4 * (((K - 1) * b : ℕ) : ℝ)) ∂P = 0 := by
    rw [integral_div, integral_finsetSum _ fun j _ => i1 j]
    simp [e]
  unfold foldRisk
  simp only [antiRule_train]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun j _ => i1 j).div_const _), e0]
  simp

lemma antiRule_sum {u v : Z → ℝ} (iu : Integrable u P) (iv : Integrable v P) (u0 : ∫ z, u z ∂P = 0)
    (v0 : ∫ z, v z ∂P = 0) (x : Pt K b → Z) : ∑ p, resid (antiRule u v) P x p = 0 := by
  have e : ∀ p : Pt K b, resid (antiRule u v) P x p
      = (∑ j, if p.1 = j.1 then 0 else antiK u v (x p) (x j)) / (4 * ((K - 1) * b : ℕ)) := fun p => by
    unfold resid lossTable
    rw [antiRule_risk iu iv u0 v0, antiRule_train, add_sub_cancel_left]
    congr 1
    unfold outFold
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : p.1 = j.1
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [e]
  rw [← Finset.sum_div]
  have h : ∑ p : Pt K b, ∑ j : Pt K b, (if p.1 = j.1 then 0 else antiK u v (x p) (x j))
      = -∑ p : Pt K b, ∑ j : Pt K b, (if p.1 = j.1 then 0 else antiK u v (x p) (x j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : p.1 = j.1
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), antiK_swap]
  rw [show ∑ p : Pt K b, ∑ j : Pt K b, (if p.1 = j.1 then 0 else antiK u v (x p) (x j)) = 0 by linarith]
  simp

theorem lower_attained (hK : 2 ≤ K) (hb : 1 ≤ b) {A₁ A₂ : Set Z} (h₁ : MeasurableSet A₁) (h₂ : MeasurableSet A₂)
    (hd : Disjoint A₁ A₂) (p₁ : 0 < P.real A₁) (p₂ : 0 < P.real A₂) (p₃ : P.real A₁ + P.real A₂ < 1) :
    ∃ ℓ : Rule Z, (∀ S z, ℓ S z ∈ Icc (0 : ℝ) 1) ∧ Measurable (lossTable (K := K) (b := b) ℓ) ∧
      (∀ x : Pt K b → Z, Rhat (lossTable ℓ x) = Rbar ℓ P x) ∧
      0 < Dn K b ℓ P ∧ Cn K b ℓ P = -Dn K b ℓ P := by
  set u := cInd A₁ (P.real A₁) with hu
  set v := cInd A₂ (P.real A₂) with hv
  have hK' : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hn : (0 : ℝ) < (K : ℝ) * b := by positivity
  have hL : (0 : ℝ) < (((K - 1) * b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hb
  have mu' : Measurable u := measurable_cInd h₁ _
  have mv' : Measurable v := measurable_cInd h₂ _
  have bu : ∀ z, |u z| ≤ 1 := abs_cInd_le p₁.le (by linarith)
  have bv : ∀ z, |v z| ≤ 1 := abs_cInd_le p₂.le (by linarith)
  have iu : Integrable u P := Integrable.of_bound mu'.aestronglyMeasurable 1 (ae_of_all _ bu)
  have iv : Integrable v P := Integrable.of_bound mv'.aestronglyMeasurable 1 (ae_of_all _ bv)
  have u0 : ∫ z, u z ∂P = 0 := integral_cInd h₁
  have v0 : ∫ z, v z ∂P = 0 := integral_cInd h₂
  have hm : Measurable (lossTable (K := K) (b := b) (antiRule u v)) := by
    refine Measurable.of_eval fun p => ?_
    have e : (fun x : Pt K b → Z => lossTable (antiRule u v) x p) = fun x =>
        1 / 2 + (∑ j ∈ outFold K b p.1, (u (x p) * v (x j) - v (x p) * u (x j))) / (4 * ((K - 1) * b : ℕ)) :=
      funext fun x => antiRule_train u v x p.1 (x p)
    rw [e]
    fun_prop
  have h2 : ∀ p : Pt K b, MemLp (fun x => lossTable (antiRule u v) x p) 2 (sampleLaw K b P) := fun p =>
    MemLp.of_bound ((measurable_pi_apply p).comp hm).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      have := antiRule_mem bu bv (trainSet x p.1) (x p)
      show |antiRule u v (trainSet x p.1) (x p)| ≤ 1
      rw [abs_of_nonneg this.1]; exact this.2)
  have hR : ∀ x : Pt K b → Z, Rhat (lossTable (antiRule u v) x) = Rbar (antiRule u v) P x := fun x => by
    have := Rhat_sub_Rbar (ℓ := antiRule u v) (P := P) (by omega : 1 ≤ K) hb x
    rw [antiRule_sum iu iv u0 v0 x, zero_div] at this
    linarith
  have hs := mse_eq (P := P) (by omega : 1 ≤ K) hb hm h2
  simp only [hR, sub_self] at hs
  have hs' : Dn K b (antiRule u v) P + Cn K b (antiRule u v) P = 0 := by
    have h0 : (0 : ℝ) = (Dn K b (antiRule u v) P + Cn K b (antiRule u v) P) / ((K : ℝ) * b) := by
      simpa using hs
    rcases div_eq_zero_iff.1 h0.symm with h | h
    · exact h
    · exact absurd h hn.ne'
  refine ⟨antiRule u v, antiRule_mem bu bv, hm, hR, ?_, by linarith⟩
  let p₀ : Pt K b := (⟨0, by omega⟩, ⟨0, by omega⟩)
  set δ := 1 - P.real A₁ - P.real A₂ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  let E : Set (Pt K b → Z) := univ.pi fun j => if j = p₀ then A₁ else A₂
  have hE : 0 < sampleLaw K b P E := by
    show 0 < Measure.pi (fun _ => P) E
    rw [Measure.pi_pi]
    refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
    split_ifs
    · exact fun h => p₁.ne' (by simp [measureReal_def, h])
    · exact fun h => p₂.ne' (by simp [measureReal_def, h])
  have hJ : ∀ x ∈ E, resid (antiRule u v) P x p₀ = δ / 4 := fun x hx => by
    have x0 : x p₀ ∈ A₁ := by simpa [E] using hx p₀ (mem_univ _)
    have x1 : ∀ j, j ≠ p₀ → x j ∈ A₂ := fun j hj => by simpa [E, hj] using hx j (mem_univ _)
    unfold resid lossTable
    rw [antiRule_risk iu iv u0 v0, antiRule_train, add_sub_cancel_left]
    have e : ∀ j ∈ outFold K b p₀.1, antiK u v (x p₀) (x j) = δ := fun j hj => by
      have hj' : j ≠ p₀ := fun h => notMem_outFold p₀ (h ▸ hj)
      have a1 : u (x p₀) = 1 - P.real A₁ := cInd_mem x0
      have a2 : v (x p₀) = -P.real A₂ := cInd_notMem (disjoint_left.1 hd x0)
      have a3 : v (x j) = 1 - P.real A₂ := cInd_mem (x1 j hj')
      have a4 : u (x j) = -P.real A₁ := cInd_notMem (disjoint_right.1 hd (x1 j hj'))
      unfold antiK
      rw [a1, a2, a3, a4, hδ]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_const, card_outFold, nsmul_eq_mul]
    field_simp
  have hpos : 0 < ∫ x, resid (antiRule u v) P x p₀ ^ 2 ∂sampleLaw K b P := by
    rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) (memLp_resid_gen hb hm h2 p₀).integrable_sq]
    refine hE.trans_le (measure_mono fun x hx => ?_)
    rw [Function.mem_support, hJ x hx]; positivity
  unfold Dn
  refine div_pos ?_ hn
  exact Finset.sum_pos' (fun p _ => integral_nonneg fun x => sq_nonneg _) ⟨p₀, Finset.mem_univ _, hpos⟩

end PriceOfTable
