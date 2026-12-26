import OneFit.Base
/-! # Averages of the centred losses are almost orthogonal

The average of the centred loss of the point `j` over the random group is centred as soon as the selection probabilities do not
depend on this point. Two such averages for different points `j` and `u` are orthogonal when the probabilities of both do not
depend on either point. The covariance of two averages is therefore the covariance of what changes when the dependence on the
other point is removed. -/

set_option linter.concreteInstances false

open MeasureTheory ProbabilityTheory Finset
open EchoFit (Ex Tame d1 cross unif pick emb)

namespace OneFit.BlkC

universe u

section Weights
variable {X : Type*} [MeasurableSpace X] {b : ℕ} {p : X → Fin b → ℝ}

/-- The weight of a group is bounded and measurable in the data. -/
theorem bm_wt (hp : ∀ i, Measurable fun x => p x i) (h0 : ∀ x i, 0 ≤ p x i) (h1 : ∀ x i, p x i ≤ 1)
    (D : Finset (Fin b)) : CVNet.BM fun x => EchoFit.wt (p x) D := by
  refine ⟨Finset.measurable_prod _ fun j _ => ?_, 1, fun x => ?_⟩
  · by_cases h : j ∈ D
    · simpa only [h, ite_true] using hp j
    · have h2 : Measurable fun x => 1 - p x j := measurable_const.sub (hp j)
      simpa only [h, ite_false] using h2
  · rw [abs_of_nonneg (EchoFit.wt_nonneg (h0 x) (h1 x) D)]
    refine Finset.prod_le_one₀ (fun j _ => ?_) fun j _ => ?_
    · split_ifs
      · exact h0 x j
      · linarith [h1 x j]
    · split_ifs
      · exact h1 x j
      · linarith [h0 x j]

/-- An average over the random group is bounded and measurable in the data. -/
theorem bm_Ex (hp : ∀ i, Measurable fun x => p x i) (h0 : ∀ x i, 0 ≤ p x i) (h1 : ∀ x i, p x i ≤ 1)
    {F : X → Finset (Fin b) → ℝ} (hF : ∀ D, CVNet.BM fun x => F x D) : CVNet.BM fun x => Ex (p x) (F x) :=
  CVNet.BM.sum _ fun D _ => (bm_wt hp h0 h1 D).mul (hF D)

end Weights

/-- **Almost orthogonal sums.** If `f i` is orthogonal to `g j i`, and `g i j` to `g j i`, for `i ≠ j`, then the covariance of
`f i` and `f j` is that of `f i - g i j` and `f j - g j i`. -/
theorem integral_sq_sum_almost {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ι → X → ℝ} {g : ι → ι → X → ℝ} (hf : ∀ i, CVNet.BM (f i)) (hg : ∀ i j, CVNet.BM (g i j))
    (h1 : ∀ i j, i ≠ j → ∫ x, f i x * g j i x ∂μ = 0) (h2 : ∀ i j, i ≠ j → ∫ x, g i j x * g j i x ∂μ = 0) :
    ∫ x, (∑ i, f i x) ^ 2 ∂μ ≤ ∑ i, ∫ x, f i x ^ 2 ∂μ + ∑ i, ∑ j, ∫ x, (f i x - g i j x) ^ 2 ∂μ := by
  obtain ⟨V, hV⟩ : ∃ V : ι → ι → ℝ, ∀ i j, V i j = ∫ x, (f i x - g i j x) ^ 2 ∂μ := ⟨_, fun _ _ => rfl⟩
  have hV0 : ∀ i j, 0 ≤ V i j := fun i j => by rw [hV]; exact integral_nonneg fun _ => sq_nonneg _
  have key : ∀ i j, ∫ x, f i x * f j x ∂μ ≤ (if i = j then ∫ x, f i x ^ 2 ∂μ else 0) + (V i j + V j i) / 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, ← sq]
      linarith [hV0 i i]
    · have b1 := (hf i).mul (hf j)
      have b2 := (hf i).mul (hg j i)
      have b3 := (hf j).mul (hg i j)
      have b4 := (hg i j).mul (hg j i)
      have e : ∫ x, (f i x - g i j x) * (f j x - g j i x) ∂μ = ∫ x, f i x * f j x ∂μ := by
        have e1 : ∀ x, (f i x - g i j x) * (f j x - g j i x)
            = f i x * f j x - f i x * g j i x - f j x * g i j x + g i j x * g j i x := fun x => by ring
        simp only [e1]
        rw [integral_add ((b1.sub b2).sub b3).integrable b4.integrable, integral_sub (b1.sub b2).integrable b3.integrable,
          integral_sub b1.integrable b2.integrable, h1 i j hij, h1 j i (Ne.symm hij), h2 i j hij]
        ring
      have c1 := (hf i).sub (hg i j)
      have c2 := (hf j).sub (hg j i)
      have h3 : ∫ x, (f i x - g i j x) * (f j x - g j i x) ∂μ
          ≤ ∫ x, ((f i x - g i j x) ^ 2 + (f j x - g j i x) ^ 2) / 2 ∂μ :=
        integral_mono (c1.mul c2).integrable (((c1.pow 2).add (c2.pow 2)).div_const 2).integrable fun x => by
          show (f i x - g i j x) * (f j x - g j i x) ≤ ((f i x - g i j x) ^ 2 + (f j x - g j i x) ^ 2) / 2
          nlinarith [sq_nonneg ((f i x - g i j x) - (f j x - g j i x))]
      rw [e, integral_div, integral_add (c1.pow 2).integrable (c2.pow 2).integrable, ← hV, ← hV] at h3
      simp only [hij, ite_false, zero_add]
      exact h3
  rw [CVNet.integral_sq_sum univ fun i _ => hf i]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j).trans (le_of_eq ?_)
  simp only [← hV, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun i j => V j i)]
  ring

section Learner
variable {Z : Type u} [MeasurableSpace Z] {K b : ℕ} (A : CVNet.CVArray Z K b)

/-- Deletion probabilities of the points of fold `k`, computed from models that have not seen the points `B` of fold `q`. -/
noncomputable def rule (s M : ℝ) (h : ℕ) (k q : Fin K) (B : Finset (Fin b)) (x : CVNet.Pt K b → Z) (i : Fin b) : ℝ :=
  incl s M b h (cross A x k q B i)

/-- With one removed point these are the probabilities `inclsOff`. -/
theorem rule_single (s M : ℝ) (h : ℕ) (k q : Fin K) (j : Fin b) (x : CVNet.Pt K b → Z) :
    rule A s M h k q {j} x = inclsOff A s M h k q x j := rfl

/-- The probabilities are measurable in the data. -/
theorem measurable_rule (s M : ℝ) (h : ℕ) (k q : Fin K) (B : Finset (Fin b)) (i : Fin b) :
    Measurable fun x => rule A s M h k q B x i :=
  measurable_const.add (measurable_const.mul (measurable_crossD A k q B i))

/-- The held-out losses of fold `k` do not depend on a point of fold `q` that has been removed. -/
theorem cross_update {k q : Fin K} (hkq : k ≠ q) {B : Finset (Fin b)} {j : Fin b} (hj : j ∈ B) (x : CVNet.Pt K b → Z) (z : Z)
    (i : Fin b) : cross A (Function.update x (q, j) z) k q B i = cross A x k q B i := by
  rw [EchoFit.cross_def, EchoFit.cross_def]
  unfold CVNet.CVArray.loss
  rw [A.phi_update x k (B.map (emb q)) (q, j) z (Or.inr (Finset.mem_map_of_mem (emb q) hj)),
    Function.update_of_ne fun h => hkq (congrArg Prod.fst h)]

/-- The probabilities do not depend on a point of fold `q` that has been removed. -/
theorem rule_update {k q : Fin K} (hkq : k ≠ q) {B : Finset (Fin b)} {j : Fin b} (hj : j ∈ B) (s M : ℝ) (h : ℕ)
    (x : CVNet.Pt K b → Z) (z : Z) : rule A s M h k q B (Function.update x (q, j) z) = rule A s M h k q B x := by
  funext i
  unfold rule
  rw [cross_update A hkq hj]

/-- Average of the centred loss of the point `j` of fold `q` over the random group with the given probabilities. -/
noncomputable def avg (P : Measure Z) (q k : Fin K) (p : (CVNet.Pt K b → Z) → Fin b → ℝ) (j : Fin b)
    (x : CVNet.Pt K b → Z) : ℝ := Ex (p x) fun D => crossJ A P x q k D j

variable {A} {P : Measure Z} [IsProbabilityMeasure P] {A₀ : ℝ} (hM : ∀ x k B ζ, |A.φ x k B ζ| ≤ A₀)
  {p : (CVNet.Pt K b → Z) → Fin b → ℝ}

/-- The average does not depend on another point of fold `q` when the probabilities do not. -/
theorem avg_update {q k : Fin K} {j u : Fin b} (huj : u ≠ j)
    (hp : ∀ x z, p (Function.update x (q, u) z) = p x) (x : CVNet.Pt K b → Z) (z : Z) :
    avg A P q k p j (Function.update x (q, u) z) = avg A P q k p j x := by
  unfold avg
  rw [hp]
  refine EchoFit.Ex_congr fun D => ?_
  exact A.J_update P x (q, j) (D.map (emb k)) (q, u) z (fun h => huj (congrArg Prod.snd h)) (Or.inl rfl)

include hM

/-- The average is bounded and measurable in the data. -/
theorem bm_avg (q k : Fin K) (hp : ∀ i, Measurable fun x => p x i) (h0 : ∀ x i, 0 ≤ p x i) (h1 : ∀ x i, p x i ≤ 1)
    (j : Fin b) : CVNet.BM (avg A P q k p j) :=
  bm_Ex hp h0 h1 fun D => A.bm_J P hM (q, j) (D.map (emb k))

/-- The average is at most `2 A₀` in absolute value. -/
theorem abs_avg_le (q k : Fin K) (h0 : ∀ x i, 0 ≤ p x i) (h1 : ∀ x i, p x i ≤ 1) (j : Fin b) (x : CVNet.Pt K b → Z) :
    |avg A P q k p j x| ≤ 2 * A₀ := by
  refine (EchoFit.abs_Ex_le (h0 x) (h1 x) _).trans ?_
  refine (EchoFit.Ex_mono (h0 x) (h1 x) fun D => A.abs_J_le P hM x (q, j) (D.map (emb k))).trans (le_of_eq ?_)
  exact EchoFit.Ex_const _ _

/-- **The average is centred**, also after multiplication with a function that does not depend on the point `j` of fold `q`. -/
theorem integral_avg_mul (q k : Fin K) (hp : ∀ i, Measurable fun x => p x i) (h0 : ∀ x i, 0 ≤ p x i)
    (h1 : ∀ x i, p x i ≤ 1) (j : Fin b) (hpu : ∀ x z, p (Function.update x (q, j) z) = p x)
    {g : (CVNet.Pt K b → Z) → ℝ} (hg : CVNet.BM g) (hgu : ∀ x z, g (Function.update x (q, j) z) = g x) :
    ∫ x, avg A P q k p j x * g x ∂CVNet.sampleLaw K b P = 0 := by
  have hw : ∀ D, CVNet.BM fun x => EchoFit.wt (p x) D * g x := fun D => (bm_wt hp h0 h1 D).mul hg
  have hJ : ∀ D : Finset (Fin b), CVNet.BM fun x => A.J P x (q, j) (D.map (emb k)) := fun D =>
    A.bm_J P hM (q, j) (D.map (emb k))
  have e : ∀ x, avg A P q k p j x * g x
      = ∑ D : Finset (Fin b), A.J P x (q, j) (D.map (emb k)) * (EchoFit.wt (p x) D * g x) := fun x => by
    unfold avg Ex
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun D _ => ?_
    show EchoFit.wt (p x) D * A.J P x (q, j) (D.map (emb k)) * g x = _
    ring
  simp only [e]
  rw [integral_finsetSum _ fun D _ => ((hJ D).mul (hw D)).integrable]
  refine Finset.sum_eq_zero fun D _ => ?_
  obtain ⟨hw1, G, hG⟩ := hw D
  exact A.integral_J_mul P hM (q, j) (D.map (emb k)) hw1 hG fun x z => by rw [hpu, hgu]

end Learner

end OneFit.BlkC
